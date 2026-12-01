"""
리테일 브랜드 동향 DB 자동 수집기

하루 한 번 실행되어 다음을 수행한다.
1. 리테일·패션 매체 RSS에서 최근 기사 수집
2. 1차 선별: 키워드에 걸리면 통과, 안 걸리면 Gemini가 제목·요약을 보고 판단
3. 기사 본문을 읽고 Gemini가 그룹·매장 변동·브랜드·장소·한 줄 요약을 채움
4. 구글 시트 '전체 기사' 탭에 행 추가 (제목은 기사 링크로)
"""

import json
import os
import re
import time
from datetime import datetime, timedelta, timezone

import feedparser
import gspread
import requests
import trafilatura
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

# 한 번에 AI에 보내는 기사 수. 본문 전체를 보내므로 무료 등급 처리량 한도를 넘지 않게 작게 둔다.
BATCH_SIZE = 5

# 기사 하나당 본문 상한. 일반 기사는 다 들어가고, 페이지를 잘못 읽어 엉뚱한 글이 길게 들어오는 경우만 막는다.
BODY_LIMIT = 8000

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
    # 개점·출점·이전
    "출점", "오픈", "개점", "입점", "1호점", "플래그십", "단독매장", "매장", "점포", "스토어", "둥지", "문 열", "이전",
    # 폐점·퇴점
    "폐점", "퇴점", "철수", "영업 종료", "영업종료", "계약 만료", "문 닫", "휴업",
    # 팝업
    "팝업",
    # 매장차별화 전략
    "리뉴얼", "재단장", "콘셉트", "컨셉", "체험형", "디지털 매장", "공간",
    # 시설 MD 개편
    "MD", "테넌트", "확장",
    # 국내·해외 진출
    "국내 진출", "한국 진출", "직진출", "상륙", "해외 진출", "글로벌", "현지", "일본", "중국", "미국", "동남아",
    # 유통 시설
    "백화점", "쇼핑몰", "아울렛", "스타필드", "더현대", "롯데월드몰", "타임스퀘어", "아이파크몰", "편의점", "마트",
    # 상권
    "상권", "명동", "을지로", "익선", "북촌", "서촌", "동대문", "도산", "압구정", "청담", "가로수길", "세로수길",
    "강남역", "코엑스", "잠실", "한남", "이태원", "용산", "홍대", "연남", "망원", "합정", "신촌", "성수", "건대",
    "여의도", "영등포", "문래",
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


def fetch_body(url):
    """기사 페이지에서 광고·메뉴·관련기사를 걷어 내고 본문만 뽑는다.
    본문은 AI 분류에만 쓰고 시트에는 저장하지 않는다."""
    try:
        resp = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=20)
        resp.raise_for_status()
        text = trafilatura.extract(resp.text, include_comments=False, include_tables=False) or ""
        return re.sub(r"\s+", " ", text).strip()[:BODY_LIMIT]
    except Exception as e:
        print(f"[본문 실패] {url}: {e}")
        return ""


def keyword_hit(item):
    text = item["title"] + " " + item["summary"]
    return any(k in text for k in KEYWORDS)


# ---------------------------------------------------------------
# 2. AI 분류
# ---------------------------------------------------------------
# 1단계 선별에서 한 번에 보내는 기사 수. 제목과 짧은 요약만 보내므로 크게 잡아도 된다.
SCREEN_BATCH = 40

SCREEN_PROMPT = """너는 한국 리테일 부동산 회사(쇼핑몰 리징, 리테일 임차 자문)의 리서치 보조다.
아래 기사 목록에서 이 회사가 볼 필요가 있는 기사를 고른다.
지금은 1차 선별이다. 고른 기사는 다음 단계에서 본문을 읽고 다시 판단하므로,
놓치는 것이 잘못 고르는 것보다 훨씬 나쁘다. 애매하면 포함한다.

포함: 아래 중 하나라도 해당하거나 해당할 가능성이 있는 기사
- 패션·뷰티·라이프스타일·외식·유통 브랜드나 기업의 소식
  (매장 출점·폐점·이전, 팝업, 매장 콘셉트·리뉴얼, 신제품, 마케팅, 실적, 투자, 인수합병)
- 백화점·쇼핑몰·아울렛·대형마트·편의점 등 유통 시설과 상권 소식
- 해외 브랜드의 국내 진출, 국내 브랜드의 해외 진출
- 처음 보는 이름이라도 매장·공간·지역명(성수, 연남, 도산 등)과 함께 나오면 포함

제외: 아래처럼 리테일 브랜드·매장·유통과 연결되지 않는 것이 분명한 기사
- 원사·원단·봉제 등 제조·생산 공정, 섬유 수출입 통계
- 주가·증시 시황, 정부 정책 일반, 업계 단체 행사 공지
- 연예인 화보·스타일링처럼 브랜드 사업과 무관한 패션 콘텐츠

각 기사는 번호, 제목, 짧은 요약으로 주어진다.
포함할 기사의 번호만 JSON 배열로 답하라. 예: [0, 2, 5]
다른 말은 쓰지 마라.

{articles}
"""

PROMPT = """너는 한국 리테일 부동산 회사(쇼핑몰 리징, 리테일 임차 자문)의 리서치 보조다.
아래 기사들의 본문을 끝까지 읽고 JSON 배열로만 답하라. 다른 말은 쓰지 마라.
제목에 쓰인 단어가 아니라, 본문이 실제로 무엇을 말하는지를 기준으로 판단한다.

각 기사에 대해 다음 키를 가진 객체를 만든다.
- "idx": 입력의 번호 그대로
- "relevant": 패션·뷰티·라이프스타일·유통·외식 등 리테일 업계 기사면 true, 아예 무관하면 false
- "group": 기사의 핵심 주제에 가장 맞는 그룹 하나
- "store_change": 기사에서 매장이 실제로 생기거나 없어졌는지. 아래 '매장 변동 목록' 중 하나
- "brands": 기사의 주인공인 브랜드명 (여러 개면 쉼표로 구분, 없으면 "")
- "operator": 브랜드 운영사나 유통사 이름. 본문에 나온 경우만, 없으면 ""
- "facility": 기사의 핵심이 되는 시설 하나의 이름 (예: 롯데백화점 울산점, 더현대 서울, 스타필드 하남). 가두 매장이거나, 본문에 없거나, 여러 매장을 나열하는 기사면 ""
- "district": 아래 '상권 목록' 중 하나. 본문에 위치가 없거나 여러 지역을 나열하면 ""
- "location_type": 아래 '입지 유형 목록' 중 하나. 본문에 없으면 ""
- "summary": 한국어 한 문장, 80자 이내. 누가, 어디서, 무엇을 했는지. 기사 문장을 그대로 베끼지 말고 직접 쓸 것

그룹 정의 (이 이름만 사용):
- 개점·출점: 브랜드가 새 매장을 열거나 입점하는 것이 기사의 핵심
- 폐점·퇴점: 브랜드가 매장을 닫거나 철수하는 것이 기사의 핵심. 시설의 휴업·폐점도 포함
- 팝업: 기간이 정해진 팝업스토어
- 매장차별화 전략: 매장을 어떻게 만들고 운영하는지에 대한 전략. 매장 포맷·콘셉트, 공간 구성, 체험 요소, 디지털 설비(ESL, 사이니지 등), 문화·전시 공간 접목 등. 신규 매장이든 리뉴얼이든 이 내용이 핵심이면 여기
- 시설 MD 개편: 쇼핑몰·백화점·아울렛 등 시설이 층이나 구역을 리뉴얼하거나 테넌트 구성을 바꿈. 주체는 시설
- 국내 진출: 해외 브랜드가 한국에 처음 들어오거나, 한국 법인을 세워 직진출로 전환하거나, 국내 유통 계약을 맺음
- 해외 진출: 한국 브랜드가 해외에 매장·팝업을 열거나, 해외 유통 채널에 입점하거나, 해외 법인·파트너 계약을 맺음
- 실적·경영: 매출, 실적, 투자, 인수합병, 조직, 사업 구조 변화
- 신제품·마케팅: 신제품, 협업 상품, 광고, 행사, 프로모션, 장식처럼 일시적인 연출
- 기타: 위 어디에도 맞지 않음

매장 변동 정의 (이 값만 사용):
- 출점: 기사에서 새 매장이 열렸거나 열릴 예정임. 팝업은 출점이 아니다
- 폐점: 기사에서 매장이 닫혔거나 닫힐 예정임
- 이전: 기존 매장이 다른 자리로 옮김
- 없음: 위에 해당하지 않음
그룹과 매장 변동은 따로 판단한다. 예: 실적 기사지만 본문에 신규 매장 개점이 나오면 group=실적·경영, store_change=출점

판단 예시:
- 기존 매장 모델을 백화점에 확대 입점했는데 본문 핵심이 ESL·디지털 사이니지·조명 거울 같은 설비 도입 → group=매장차별화 전략, store_change=출점
- 뷔페 매장에 문화 공간을 접목해 리뉴얼 오픈 → group=매장차별화 전략, store_change=없음
- 연말을 맞아 매장 외관에 장식을 설치 → group=신제품·마케팅, store_change=없음
- 한국 브랜드가 한국과 미국에서 신제품을 동시 출시 → group=신제품·마케팅 (국내 진출이 아님)

브랜드 규칙:
- 매장을 내거나 상품을 파는 패션·뷰티·라이프스타일·외식·유통 브랜드만 적는다
- 연예인, 캐릭터·IP, 기술 협업사(예: 삼성전자, 구글), 입점 장소(백화점·쇼핑몰·마트 이름)는 브랜드에 넣지 않는다
- 아래 '표준 브랜드명' 목록에 있으면 그 표기를 쓰고, 없으면 기사 표기를 쓴다

장소 규칙:
- 해외에서 일어난 일이면 district는 "해외"
- 온라인몰·앱 등 오프라인 공간이 없으면 district는 "온라인", location_type은 ""
- 상권 목록에 딱 맞는 곳이 없으면 가장 가까운 넓은 범주(기타 서울, 경기·인천, 부산, 기타 지방 등)를 고른다
- 시설이 있는 곳의 상권으로 판단한다. 헷갈리기 쉬운 예:
  더현대 서울 → 여의도 / 타임스퀘어·신세계 영등포 → 영등포 / 스타필드 코엑스몰·현대백화점 무역센터점 → 삼성·코엑스
  롯데월드몰·롯데백화점 잠실점 → 잠실 / 신세계 강남점·고속터미널 → 기타 서울 / 롯데백화점 본점·신세계 본점 → 명동
  도산공원·도산대로 일대 → 도산 / 압구정로데오역 일대 → 압구정로데오 / 청담 명품거리 → 청담
  신사동 가로수길과 세로수길은 서로 다른 상권으로 구분한다 / 성수동·서울숲·연무장길 → 성수
  더현대 대구 → 대구 / 스타필드 하남·고양·수원, 현대백화점 판교점 → 경기·인천

요약 규칙:
- 매장차별화 전략 기사는 무엇을 도입했는지(설비, 공간 구성 등)를 요약에 포함한다
- 기사에 없는 정보는 추측하지 않는다

상권 목록:
{districts}

입지 유형 목록:
{loc_types}

매장 변동 목록:
{changes}

표준 브랜드명 (별칭 포함):
{brands}

사용 가능한 그룹 이름:
{groups}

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


def ask_ai(client, models, prompt, label):
    """Gemini에게 지시문을 보내고 JSON 답을 받는다.
    후보 모델을 순서대로 시도하고, 한 모델이 막히면 다음 모델로 넘어간다.
    성공한 모델이 맨 앞에 오도록 순서를 바꿔, 다음 요청도 그 모델부터 쓴다."""
    for model in list(models):
        for attempt in range(2):
            try:
                resp = client.models.generate_content(
                    model=model,
                    contents=prompt,
                    config={"response_mime_type": "application/json"},
                )
                data = json.loads(resp.text)
                print(f"[{label}] {model}: 응답 {len(data)}건")
                models.remove(model)
                models.insert(0, model)
                return data
            except Exception as e:
                msg = str(e)
                print(f"[AI 오류] {label} {model} {attempt + 1}회차: {msg[:150]}")
                # 모델 없음(404), 권한 없음(403), 혼잡(503), 무료 등급 불가: 바로 다음 모델로
                if any(c in msg for c in ("404", "403", "503", "UNAVAILABLE", "limit: 0")):
                    break
                time.sleep(15)  # 그 밖의 일시적 오류(한도 초과 등)는 잠시 쉬고 한 번 더
    return None


def screen(client, models, items):
    """1단계: 키워드에 걸리지 않은 기사를 AI가 제목과 RSS 요약만 보고 1차 선별한다.
    포함할 기사의 번호 집합을 돌려준다. AI가 실패하면 빈 집합(다음 실행 때 다시 선별)."""
    keep = set()
    for start in range(0, len(items), SCREEN_BATCH):
        batch = items[start:start + SCREEN_BATCH]
        lines = [f"[{i}] 제목: {it['title']} / 요약: {it['summary'][:150]}" for i, it in enumerate(batch)]
        data = ask_ai(client, models, SCREEN_PROMPT.format(articles="\n".join(lines)), "1차 선별")
        if isinstance(data, list):
            keep |= {start + i for i in data if isinstance(i, int) and 0 <= i < len(batch)}
        time.sleep(3)
    return keep


def classify(client, models, items, groups, brand_text, districts, loc_types, changes):
    """2단계: 본문을 읽고 그룹·매장 변동·브랜드·장소·요약을 채운다."""
    lines = []
    for i, it in enumerate(items):
        body = it.get("body") or it["summary"]
        lines.append(f"[{i}] 매체: {it['media']}\n제목: {it['title']}\n본문: {body}")
    prompt = PROMPT.format(
        groups="\n".join(f"- {g}" for g in groups),
        districts=", ".join(districts),
        loc_types=", ".join(loc_types),
        changes=", ".join(changes),
        brands=brand_text or "(아직 없음)",
        articles="\n\n".join(lines),
    )
    data = ask_ai(client, models, prompt, "AI 분류")
    if not isinstance(data, list):
        return {}
    return {d["idx"]: d for d in data if isinstance(d, dict) and "idx" in d}


# ---------------------------------------------------------------
# 3. 시트
# ---------------------------------------------------------------
def hyperlink(url, title):
    """제목 칸에 넣을 링크 수식. 제목 속 큰따옴표는 수식이 깨지지 않게 두 번 쓴다."""
    return f'=HYPERLINK("{url.replace(chr(34), "%22")}", "{title.replace(chr(34), chr(34) * 2)}")'


def clean_facility(facility):
    """시설명은 핵심 시설 하나만. 여러 곳이 나열되면 비운다."""
    facility = (facility or "").strip()
    return "" if ("," in facility or " 및 " in facility) else facility


def clean_brands(brands, facility):
    """AI가 지시를 어기고 넣은 시설명·입점 장소를 브랜드에서 한 번 더 걸러 낸다."""
    places = ("백화점", "쇼핑몰", "아울렛", "스타필드", "타임스퀘어", "더현대", "롯데월드몰", "아이파크몰", "코엑스몰", "마트")
    kept = []
    for b in [x.strip() for x in (brands or "").split(",") if x.strip()]:
        if facility and (b in facility or facility in b):
            continue
        if any(p in b for p in places):
            continue
        kept.append(b)
    return ", ".join(kept)


def open_sheet():
    creds = json.loads(os.environ["GCP_SA_KEY"])
    gc = gspread.service_account_from_dict(creds)
    return gc.open_by_key(SHEET_ID)


def main():
    today = datetime.now(KST).date()
    since = today - timedelta(days=LOOKBACK_DAYS)

    sh = open_sheet()
    art_ws = sh.worksheet(ARTICLE_TAB)

    # 제목 칸에 =HYPERLINK("주소", "제목") 형태로 링크가 들어 있으므로, 수식 그대로 읽어 주소를 꺼낸다
    existing = art_ws.get_all_values(value_render_option="FORMULA")
    seen_urls = set()
    for row in existing[1:]:
        if len(row) > 3:
            m = re.match(r'=HYPERLINK\("([^"]+)"', str(row[3]))
            if m:
                seen_urls.add(m[1])
    today_prefix = today.strftime("%Y%m%d")
    today_count = sum(1 for row in existing[1:] if row and str(row[0]).startswith(today_prefix))

    code_ws = sh.worksheet(CODE_TAB)
    code_header = code_ws.row_values(1)

    def code_list(name):
        col = code_header.index(name) + 1
        return [v for v in code_ws.col_values(col)[1:] if v]

    groups = code_list("그룹")
    districts = code_list("상권")
    loc_types = code_list("입지 유형")
    changes = code_list("매장 변동")
    brand_rows = sh.worksheet(BRAND_TAB).get_all_values()[1:]
    brand_text = "\n".join(
        f"- {r[0]}" + (f" (별칭: {r[2]})" if len(r) > 2 and r[2] else "")
        for r in brand_rows if r and r[0] and not r[0].startswith("예시")
    )

    # 수집: 아직 시트에 없고 기간 안에 있는 새 기사
    fresh = []
    for media, url in FEEDS:
        for it in fetch_feed(media, url):
            if it["url"] in seen_urls:
                continue
            if it["published"] and it["published"] < since:
                continue
            seen_urls.add(it["url"])
            fresh.append(it)
        time.sleep(2)  # 사이트에 부담을 주지 않도록 간격을 둔다
    print(f"[새 기사] {len(fresh)}건")
    if not fresh:
        print("새 기사가 없습니다.")
        return

    client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])
    models = pick_models(client)
    if not models:
        raise SystemExit("[중단] 사용할 수 있는 Gemini 모델을 찾지 못했습니다.")

    # 1단계 선별: 키워드에 걸린 기사는 바로 통과, 나머지는 AI가 제목·요약을 보고 판단
    hits = [it for it in fresh if keyword_hit(it)]
    others = [it for it in fresh if not keyword_hit(it)]
    picked = screen(client, models, others) if others else set()
    candidates = hits + [it for i, it in enumerate(others) if i in picked]
    dropped = [it for i, it in enumerate(others) if i not in picked]
    print(f"[1차 선별] 키워드 통과 {len(hits)}건, AI 추가 통과 {len(picked)}건, 제외 {len(dropped)}건")
    for it in dropped:
        print(f"  - 제외: [{it['media']}] {it['title']}")
    if not candidates:
        print("선별된 기사가 없습니다.")
        return

    # 본문 읽기 (필터를 통과한 기사만)
    for it in candidates:
        it["body"] = fetch_body(it["url"])
        time.sleep(1)
    got = sum(1 for it in candidates if it["body"])
    print(f"[본문] {got}/{len(candidates)}건 읽음")

    # 2단계 분류: 본문을 읽고 그룹·매장 변동·브랜드·장소·요약을 채움
    rows = []
    skipped = 0
    for start in range(0, len(candidates), BATCH_SIZE):
        batch = candidates[start:start + BATCH_SIZE]
        result = classify(client, models, batch, groups, brand_text, districts, loc_types, changes)
        for i, it in enumerate(batch):
            r = result.get(i)
            if r is None:
                # AI가 답하지 못한 기사는 시트에 쓰지 않는다. 다음 실행 때 다시 분류된다
                skipped += 1
                continue
            if not r.get("relevant", True):
                continue
            group = r.get("group") if r.get("group") in groups else "기타"
            change = r.get("store_change") if r.get("store_change") in changes else "없음"
            facility = clean_facility(r.get("facility", ""))
            brands = clean_brands(r.get("brands", ""), facility)
            today_count += 1
            rows.append([
                f"{today_prefix}-{today_count:03d}",
                it["published"].isoformat() if it["published"] else "",
                it["media"],
                hyperlink(it["url"], it["title"]),
                group,
                change,
                brands,
                r.get("operator", ""),
                facility,
                r.get("district") if r.get("district") in districts else "",
                r.get("location_type") if r.get("location_type") in loc_types else "",
                r.get("summary", ""),
            ])
        time.sleep(5)

    if rows:
        art_ws.append_rows(rows, value_input_option="USER_ENTERED", table_range="A1")
    print(f"[완료] 시트에 {len(rows)}건 추가, AI 미응답으로 보류 {skipped}건")
    if candidates and not rows and skipped:
        raise SystemExit("[실패] AI 분류가 모두 실패했습니다. 위 [AI 오류] 로그를 확인하세요.")


if __name__ == "__main__":
    main()
