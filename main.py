"""
리테일 브랜드 동향 DB 자동 수집기

하루 한 번 실행되어 다음을 수행한다.
1. 리테일·패션 매체 RSS에서 최근 기사 수집
2. 키워드로 1차 필터 (출점, 폐점, 팝업 등)
3. Gemini가 그룹 분류, 브랜드 추출, 한 줄 요약
4. 구글 시트 '전체 기사' 탭에 행 추가 (검수 상태: AI 제안)
"""

import json
import os
import re
import time
from datetime import datetime, timedelta, timezone

import feedparser
import gspread
import requests
from google import genai

# ---------------------------------------------------------------
# 설정
# ---------------------------------------------------------------
SHEET_ID = "1U5nagqqxw2IcCfjk-R1MnZOxq21oNrSB3af8eTE-pKI"
ARTICLE_TAB = "전체 기사"
BRAND_TAB = "브랜드 마스터"
CODE_TAB = "코드표"

# Gemini 모델 이름. 비워 두면 실행할 때 쓸 수 있는 Flash 모델을 자동으로 고른다.
GEMINI_MODEL = os.environ.get("GEMINI_MODEL", "")

# 며칠 전 기사까지 볼지 (하루 한 번 실행하지만, 실패한 날을 대비해 여유를 둔다)
LOOKBACK_DAYS = 3

# 한 번에 AI에 보내는 기사 수
BATCH_SIZE = 15

KST = timezone(timedelta(hours=9))

# 매체 이름은 시트 '코드표'의 매체 목록과 같게 쓴다.
FEEDS = [
    ("테넌트뉴스", "https://tnnews.co.kr/feed/"),
    ("리테일톡", "https://retailtalk.co.kr/rss/"),
    ("한국섬유신문", "https://www.ktnews.com/rss/allArticle.xml"),
    ("비즈워치 생활경제", "https://news.bizwatch.co.kr/rss/service/consumer"),
    # 아래 매체는 접속 방식 확인 후 추가 예정
    # ("어패럴뉴스", ""),
    # ("패션인사이트", ""),
    # ("한국경제 유통산업", ""),
]

# 1차 필터: 제목이나 요약에 하나라도 있으면 AI 분류 대상으로 넘긴다.
KEYWORDS = [
    # 개점·출점
    "출점", "오픈", "개점", "입점", "1호점", "플래그십", "단독매장", "매장", "점포",
    # 폐점·퇴점
    "폐점", "퇴점", "철수", "영업 종료", "영업종료", "계약 만료",
    # 팝업
    "팝업",
    # 리뉴얼·MD
    "리뉴얼", "재단장", "MD", "이전", "확장",
    # 국내 진출
    "국내 진출", "한국 진출", "직진출", "상륙",
    # 리테일 공간
    "백화점", "쇼핑몰", "아울렛", "스타필드", "더현대", "롯데월드몰", "상권", "성수", "한남", "명동",
]

USER_AGENT = "Mozilla/5.0 (retail-news-db; personal research bot)"


# ---------------------------------------------------------------
# 1. 수집
# ---------------------------------------------------------------
def fetch_feed(media, url):
    """RSS 하나를 읽어 기사 목록을 돌려준다. 실패하면 빈 목록."""
    try:
        resp = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=20)
        resp.raise_for_status()
    except Exception as e:
        print(f"[수집 실패] {media}: {e}")
        return []

    parsed = feedparser.parse(resp.content)
    items = []
    for entry in parsed.entries:
        title = (entry.get("title") or "").strip()
        link = (entry.get("link") or "").strip()
        if not title or not link:
            continue
        summary = re.sub(r"<[^>]+>", " ", entry.get("summary", "") or "")
        summary = re.sub(r"\s+", " ", summary).strip()[:300]
        items.append({
            "media": media,
            "title": title,
            "url": link,
            "summary": summary,
            "published": parse_date(entry),
        })
    print(f"[수집] {media}: {len(items)}건")
    return items


def parse_date(entry):
    """기사 날짜를 KST 날짜로. 읽을 수 없으면 None."""
    # 한국섬유신문처럼 '2026-11-30 21:46:52' 형식은 이미 한국 시간이므로 그대로 쓴다
    raw = entry.get("published") or entry.get("updated") or ""
    m = re.match(r"(\d{4})-(\d{2})-(\d{2})", raw)
    if m:
        return datetime(int(m[1]), int(m[2]), int(m[3])).date()
    for key in ("published_parsed", "updated_parsed"):
        t = entry.get(key)
        if t:
            return datetime(*t[:6], tzinfo=timezone.utc).astimezone(KST).date()
    return None


def keyword_hit(item):
    text = item["title"] + " " + item["summary"]
    return any(k in text for k in KEYWORDS)


# ---------------------------------------------------------------
# 2. AI 분류
# ---------------------------------------------------------------
PROMPT = """너는 한국 리테일 부동산 회사(쇼핑몰 리징, 리테일 자문)의 리서치 보조다.
아래 기사들을 하나씩 읽고 JSON 배열로만 답하라. 다른 말은 쓰지 마라.

각 기사에 대해 다음 키를 가진 객체를 만든다.
- "idx": 입력의 번호 그대로
- "relevant": 오프라인 매장·공간·유통 채널과 관련 있으면 true, 아니면 false
  (신제품 출시, 광고 캠페인, 인사, 주가처럼 공간과 무관한 기사도 리테일 기업이면 relevant=true로 두고 그룹을 맞게 고른다.
   패션·뷰티·유통과 아예 무관한 기사만 false)
- "group1": 아래 목록 중 가장 맞는 하나
- "group2": 두 번째로 해당하는 그룹이 있으면 그 이름, 없으면 ""
- "brands": 기사의 핵심 브랜드명 (여러 개면 쉼표로 구분, 없으면 "")
- "operator": 브랜드 운영사나 유통사 이름 (기사에 나온 경우만, 없으면 "")
- "summary": 무슨 일이 어디서 언제 일어나는지 한국어 한 문장, 60자 이내. 기사 문장을 그대로 베끼지 말고 직접 쓸 것
- "confidence": "높음", "중간", "낮음" 중 하나

그룹 목록 (이 이름만 사용):
{groups}

규칙:
- 기사에 없는 정보는 추측하지 말고 ""로 둔다
- 브랜드는 아래 '표준 브랜드명' 목록에 있으면 그 표기를 쓴다. 없으면 기사 표기를 쓴다
- 한 기사에 철수와 신규 입점이 같이 나오면 group1=폐점·퇴점, group2=개점·출점처럼 둘 다 적는다

표준 브랜드명 (별칭 포함):
{brands}

기사:
{articles}
"""


def pick_models(client):
    """이 API 키로 쓸 수 있는 Flash 모델 후보를 최신 버전 순으로 돌려준다."""
    if GEMINI_MODEL:
        return [GEMINI_MODEL]
    skip = ("image", "tts", "audio", "live", "embedding", "exp", "thinking", "robotics", "computer")
    found = []
    for m in client.models.list():
        name = m.name.replace("models/", "")
        actions = getattr(m, "supported_actions", None) or []
        if "flash" not in name or any(s in name for s in skip):
            continue
        if actions and "generateContent" not in actions:
            continue
        ver = re.search(r"gemini-(\d+(?:\.\d+)?)", name)
        score = (
            "preview" not in name,   # 정식 버전 우선 (미리보기 모델은 한도가 더 빡빡함)
            "lite" not in name,      # lite보다 일반 Flash 우선
            float(ver[1]) if ver else 0,  # 그다음 최신 버전 순
        )
        found.append((score, name))
    found.sort(reverse=True)
    names = [n for _, n in found]
    print(f"[모델 후보] {names[:5]}")
    return names


def classify(client, models, items, groups, brand_text):
    lines = []
    for i, it in enumerate(items):
        lines.append(f"[{i}] 매체: {it['media']}\n제목: {it['title']}\n요약: {it['summary']}")
    prompt = PROMPT.format(
        groups="\n".join(f"- {g}" for g in groups),
        brands=brand_text or "(아직 없음)",
        articles="\n\n".join(lines),
    )
    # 후보 모델을 순서대로 시도한다. 한 모델이 막히면 다음 모델로 넘어간다.
    # 성공한 모델이 맨 앞에 오도록 순서를 바꿔, 다음 묶음도 그 모델부터 쓴다.
    for model in list(models):
        for attempt in range(2):
            try:
                resp = client.models.generate_content(
                    model=model,
                    contents=prompt,
                    config={"response_mime_type": "application/json"},
                )
                data = json.loads(resp.text)
                print(f"[AI 분류] {model}: {len(data)}건 응답")
                models.remove(model)
                models.insert(0, model)
                return {d["idx"]: d for d in data if isinstance(d, dict) and "idx" in d}
            except Exception as e:
                msg = str(e)
                print(f"[AI 오류] {model} {attempt + 1}회차: {msg[:150]}")
                # 모델 없음(404), 권한 없음(403), 혼잡(503), 무료 등급 불가: 바로 다음 모델로
                if any(c in msg for c in ("404", "403", "503", "UNAVAILABLE", "limit: 0")):
                    break
                time.sleep(15)  # 그 밖의 일시적 오류(한도 초과 등)는 잠시 쉬고 한 번 더
    return {}


# ---------------------------------------------------------------
# 3. 시트
# ---------------------------------------------------------------
def open_sheet():
    creds = json.loads(os.environ["GCP_SA_KEY"])
    gc = gspread.service_account_from_dict(creds)
    return gc.open_by_key(SHEET_ID)


def main():
    today = datetime.now(KST).date()
    since = today - timedelta(days=LOOKBACK_DAYS)

    sh = open_sheet()
    art_ws = sh.worksheet(ARTICLE_TAB)

    existing = art_ws.get_all_values()
    seen_urls = {row[5] for row in existing[1:] if len(row) > 5}
    today_prefix = today.strftime("%Y%m%d")
    today_count = sum(1 for row in existing[1:] if row and row[0].startswith(today_prefix))

    groups = [g for g in sh.worksheet(CODE_TAB).col_values(1)[1:] if g]
    brand_rows = sh.worksheet(BRAND_TAB).get_all_values()[1:]
    brand_text = "\n".join(
        f"- {r[0]}" + (f" (별칭: {r[2]})" if len(r) > 2 and r[2] else "")
        for r in brand_rows if r and r[0] and not r[0].startswith("예시")
    )

    # 수집 + 필터
    candidates = []
    for media, url in FEEDS:
        for it in fetch_feed(media, url):
            if it["url"] in seen_urls:
                continue
            if it["published"] and it["published"] < since:
                continue
            if not keyword_hit(it):
                continue
            seen_urls.add(it["url"])
            candidates.append(it)
        time.sleep(2)  # 사이트에 부담을 주지 않도록 간격을 둔다
    print(f"[필터 통과] {len(candidates)}건")
    if not candidates:
        print("새 기사가 없습니다.")
        return

    # AI 분류
    client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])
    models = pick_models(client)
    if not models:
        raise SystemExit("[중단] 사용할 수 있는 Gemini 모델을 찾지 못했습니다.")
    rows = []
    skipped = 0
    for start in range(0, len(candidates), BATCH_SIZE):
        batch = candidates[start:start + BATCH_SIZE]
        result = classify(client, models, batch, groups, brand_text)
        for i, it in enumerate(batch):
            r = result.get(i)
            if r is None:
                # AI가 답하지 못한 기사는 시트에 쓰지 않는다. 다음 실행 때 다시 분류된다.
                skipped += 1
                continue
            if not r.get("relevant", True):
                continue
            g1 = r.get("group1") if r.get("group1") in groups else "기타"
            g2 = r.get("group2") if r.get("group2") in groups else ""
            today_count += 1
            rows.append([
                f"{today_prefix}-{today_count:03d}",
                today.isoformat(),
                it["published"].isoformat() if it["published"] else "",
                it["media"],
                it["title"],
                it["url"],
                g1,
                g2,
                r.get("brands", ""),
                r.get("operator", ""),
                r.get("summary", ""),
                "",
                r.get("confidence", "낮음"),
                "AI 제안",
                "",
            ])
        time.sleep(5)

    if rows:
        art_ws.append_rows(rows, value_input_option="USER_ENTERED", table_range="A1")
    print(f"[완료] 시트에 {len(rows)}건 추가, AI 미응답으로 보류 {skipped}건")
    if candidates and not rows and skipped:
        raise SystemExit("[실패] AI 분류가 모두 실패했습니다. 위 [AI 오류] 로그를 확인하세요.")


if __name__ == "__main__":
    main()
