"""
리테일 브랜드 동향 DB 자동 수집기

하루 한 번 실행되어 다음을 수행한다.
1. 리테일·패션 매체 9곳 + 신영 일일뉴스클리핑 리테일 섹션에서 최근 기사 수집 (RSS, 뉴스 사이트맵, 목록 페이지)
2. 1차 선별: 키워드에 걸리면 통과, 안 걸리면 Gemini가 제목·요약을 보고 판단
3. 기사 본문을 읽고 Gemini가 그룹·매장 변동·브랜드·장소·한 줄 요약을 채움
4. 구글 시트 '전체 기사' 탭에 행 추가 (제목은 기사 링크로). 그룹 탭과 집계는 시트 수식이 자동으로 채운다

모델 사용 원칙 (무료 등급 일일 한도 대응)
- 1차 선별(제목 보고 고르기)은 하루 한도가 넉넉한 Flash Lite 우선
- 2단계 분류(본문 읽고 판단)는 일반 Flash만 사용. Lite로는 넘어가지 않는다
- Flash가 모두 일일 한도에 걸리면 남은 기사는 보류하고 다음 실행 때 분류한다
"""

import html
import json
import os
import re
import sys
import time
from collections import Counter
from datetime import datetime, timedelta, timezone
from urllib.parse import urljoin, urlparse

import feedparser
import gspread
import requests
import trafilatura
from lxml import html as lxml_html  # trafilatura와 함께 설치된다
from google import genai

# GitHub 실행 기록에서 줄 순서가 섞이지 않도록 출력할 때마다 바로 내보낸다
sys.stdout.reconfigure(line_buffering=True)

# ---------------------------------------------------------------
# 설정
# ---------------------------------------------------------------
SHEET_ID = "1U5nagqqxw2IcCfjk-R1MnZOxq21oNrSB3af8eTE-pKI"
ARTICLE_TAB = "전체 기사"
# '전체 기사' 열 순서 (A~L). 시트 열을 바꾸면 여기와 main()의 rows.append 순서를 함께 바꾼다.
# 그룹은 탭 배치의 유일한 기준이다(기사 하나 = 그룹 탭 하나, 12/15). 매장 변동은 탭 배치에 쓰지 않고
# '전체 기사'에서 출점·폐점 소식을 그룹과 관계없이 모아 볼 때 필터로 쓴다.
# 세부 유형(L열, 12/15)은 '제품·서비스·마케팅·행사' 그룹 안에서 기사가 어느 쪽인지 나눈다. 다른 그룹은 빈칸.
# 기존 열이 밀리지 않도록 맨 끝에 붙였다 (다른 그룹 탭 수식은 A~K만 본다)
# 팝가 대조(M열, 12/17)는 그룹이 팝업인 기사가 '팝업(팝가)'에 이미 있는 팝업을 소개만 하는지 표시한다('중복: 팝가 팝업명', 아니면 빈칸).
# 분류 때가 아니라 실행 끝 match_popga()가 채운다
ARTICLE_COLUMNS = ["게재일", "매체", "제목", "그룹", "매장 변동", "브랜드", "운영사", "시설명", "상권", "입지 유형", "한 줄 요약", "세부 유형", "팝가 대조"]
TITLE_COL = ARTICLE_COLUMNS.index("제목")  # 중복 확인용 기사 링크가 들어 있는 열
# 1차 선별 제외·무관 판정·중복으로 시트에 넣지 않은 기사를 남기는 탭.
# 여기 있는 링크는 다시 판단하지 않는다 (판단이 실행마다 뒤집히는 것을 막고 AI 사용량도 줄인다).
# 잘못 빠진 기사가 있으면 이 탭에서 그 행을 지우면 다음 실행 때 다시 판단한다 (수집 기간 3일 안에서).
EXCLUDE_TAB = "제외 기록"
EXCLUDE_COLUMNS = ["게재일", "매체", "제목", "링크", "사유"]
CODE_TAB = "코드표"
# 세부 유형을 쓰는 그룹과 그 값 (12/15 사용자 요청: 한 탭에 네 요소가 섞여 행마다 사유를 구분하려고)
DETAIL_GROUP = "제품·서비스·마케팅·행사"
DETAIL_TYPES = ["제품", "서비스", "마케팅", "행사"]
# 그룹 탭 9개. 각 탭 A2 수식이 '전체 기사'에서 그 그룹 기사를 모아 보여 준다.
# 수식 결과는 탭에 있는 행 수만큼만 보이므로, 실행마다 grow_group_tabs()가 기사 수보다 넉넉하게 행을 늘린다 (12/18)
GROUP_TABS = ["개점·출점", "폐점·퇴점", "팝업", "공간 전략", "국내 진출", "해외 진출", "실적·경영", "제품·서비스·마케팅·행사", "트렌드"]
GROUP_TAB_SPARE_ROWS = 200  # 기사 수보다 더 둘 여유 행

# Gemini 모델 이름. 비워 두면 실행할 때 쓸 수 있는 Flash 모델을 자동으로 고른다.
GEMINI_MODEL = os.environ.get("GEMINI_MODEL", "")

# 며칠 전 기사까지 볼지 (하루 한 번 실행하지만, 실패한 날을 대비해 여유를 둔다)
LOOKBACK_DAYS = 3
DUP_DAYS = 7         # 중복 판단 때 AI에게 보여 줄 시트 기사 범위(게재일 기준). 수집 범위(3일)와 따로 둔다 (12/7: 6일 차 중복을 놓친 사례)

# 한 번에 AI에 보내는 기사 수. 무료 등급에서 먼저 걸리는 것은 분당 토큰이 아니라 일일 요청 수(모델당 20회)이고,
# 혼잡(503)으로 실패한 요청도 한도에서 깎이므로 한 번에 많이 보내는 편이 낫다 (12/3에 5 → 10).
# 분류 품질이 떨어지면 다시 줄인다.
BATCH_SIZE = 10

# 2단계 분류 요청 사이 대기(초). Flash 무료 등급은 분당 5회라 12초 이상 간격을 둔다.
CLASSIFY_INTERVAL = 13

# 기사 하나당 본문 상한. 일반 기사는 다 들어가고, 페이지를 잘못 읽어 엉뚱한 글이 길게 들어오는 경우만 막는다.
BODY_LIMIT = 8000

KST = timezone(timedelta(hours=9))

# 접속에 실패한 매체를 다시 시도하기 전 대기 시간(초)
RECOLLECT_WAIT = 300

# 수집 대상. (매체 이름, 읽는 방식, 주소)
# 매체 이름은 시트 '코드표'의 매체 목록과 같게 쓴다.
# 읽는 방식:
#   rss          : RSS 피드
#   news_sitemap : 검색엔진용 뉴스 사이트맵 (최신 기사 제목·게재 시각이 들어 있어 RSS처럼 쓴다)
#   hankyung     : 한국경제 섹션 목록 페이지
#   fashioninsight: 패션인사이트 목록 페이지 (날짜가 없어 기사 페이지에서 읽는다)
#   stibee_clipping: 신영 일일뉴스클리핑(스티비 뉴스레터). 여러 언론사 기사 링크 모음이라
#                    매체 이름은 기사 주소로 정한다(MEDIA_BY_DOMAIN). 앞의 매체 이름은 실행 기록용
SOURCES = [
    ("테넌트뉴스", "rss", "https://tnnews.co.kr/feed/"),
    ("리테일톡", "rss", "https://retailtalk.co.kr/rss/"),
    ("한국섬유신문", "rss", "https://www.ktnews.com/rss/allArticle.xml"),
    ("비즈워치 생활경제", "rss", "https://news.bizwatch.co.kr/rss/service/consumer"),
    ("식품외식경제", "rss", "https://www.foodbank.co.kr/rss/allArticle.xml"),          # F&B·외식 (12/2 추가)
    ("어패럴뉴스", "news_sitemap", "https://www.apparelnews.co.kr/news_sitemap.xml"),
    ("패션비즈", "news_sitemap", "https://fashionbiz.co.kr/server-sitemap.xml"),
    ("한국경제", "hankyung", "https://www.hankyung.com/industry/1215"),   # 유통산업
    ("한국경제", "hankyung", "https://www.hankyung.com/industry/1216"),   # F&B·뷰티패션
    ("패션인사이트", "fashioninsight", "https://www.fi.co.kr/main/list.asp?SectionStr=News&page=1"),
    ("패션인사이트", "fashioninsight", "https://www.fi.co.kr/main/list.asp?SectionStr=News&page=2"),
    ("신영 클리핑", "stibee_clipping", "https://shinyoung.stibee.com/"),
    # F&B 보강 (12/18 추가, 사용자 결정: 패션 + F&B 두 축). 둘 다 RSS가 없어 목록 페이지를 읽는다
    ("브릿지경제", "viva100", "https://www.viva100.com/list/98"),                         # 프랜차이즈·창업 섹션
    ("창업경영신문", "sbiznews", "https://sbiznews.com/news/?menu=1&menuid=7&action=list"),  # 전체기사 목록   # 리테일 섹션만, 평일 오전 10시 발행 (12/16 추가)
    # 팝가(popga.co.kr)는 기사가 아니라 팝업 목록이라 아래 '4. 팝가'에서 따로 수집한다
]

# 1차 필터: 제목이나 요약에 하나라도 있으면 AI 선별을 건너뛰고 바로 본문 분류로 보낸다.
# 그래서 '매장 변화를 직접 뜻하는 표현'만 둔다. 넓은 단어(매장, 공간, 확장, 미국 등)는 넣지 않는다.
# 여기 없는 기사도 버려지지 않고 AI가 제목·요약을 보고 다시 고른다.
KEYWORDS = [
    # 개점·출점
    "출점", "개점", "입점", "1호점", "플래그십", "신규 매장", "문 열", "둥지",
    # 폐점·퇴점
    "폐점", "퇴점", "철수", "영업 종료", "영업종료", "문 닫", "휴점",
    # 팝업
    "팝업",
    # 매장·시설 공간 변화
    "리뉴얼", "재단장", "새단장", "MD 개편",
    # 국내·해외 진출
    "국내 진출", "한국 진출", "직진출", "상륙", "해외 진출",
    # 협업 상품·트렌드 (12/3 추가: Lite가 협업 컬렉션·트렌드 발표 기사를 자주 빠뜨렸다)
    "협업", "콜라보", "컬렉션", "트렌드", "올해의 컬러",
    # 물류 (12/18 추가: 유통사·플랫폼 물류 전략과 물류·풀필먼트 기업 소식을 넣기로 함)
    "물류", "풀필먼트",
]

USER_AGENT = "Mozilla/5.0 (retail-news-db; personal research bot)"


# ---------------------------------------------------------------
# 1. 수집
# ---------------------------------------------------------------
def get_page(url):
    """페이지를 받아 온다. 응답 헤더에 한글 인코딩이 없으면(패션인사이트 EUC-KR 등)
    HTML 안의 charset 표시를 읽고, 그것도 없으면 내용으로 추정한다."""
    for attempt in range(2):
        try:
            resp = requests.get(url, headers={"User-Agent": USER_AGENT}, timeout=20 if attempt == 0 else 45)
            break
        except (requests.ConnectionError, requests.Timeout) as e:
            if attempt == 1:
                raise
            print(f"[재시도] 접속 실패, 10초 뒤 더 긴 대기 시간으로 다시 시도: {url} ({type(e).__name__})")
            time.sleep(10)
    resp.raise_for_status()
    if "charset" not in (resp.headers.get("content-type") or "").lower():
        m = re.search(rb'charset=["\']?([\w-]+)', resp.content[:3000], re.I)
        resp.encoding = m[1].decode() if m else resp.apparent_encoding
    return resp


def clean_text(s, limit=300):
    """HTML 태그·엔티티·CDATA를 걷어 내고 공백을 정리한다."""
    s = (s or "").replace("<![CDATA[", "").replace("]]>", "")
    s = html.unescape(re.sub(r"<[^>]+>", " ", s))
    return re.sub(r"\s+", " ", s).strip()[:limit]


def make_item(media, title, url, summary, published):
    return {"media": media, "title": title, "url": url, "summary": summary, "published": published}


def to_kst_date(raw):
    """'2026-12-01T15:47:06+09:00', '2026.12.01 17:53' 같은 문자열을 KST 날짜로. 못 읽으면 None."""
    raw = (raw or "").strip()
    try:
        dt = datetime.fromisoformat(raw.replace("Z", "+00:00"))
        return (dt.astimezone(KST) if dt.tzinfo else dt).date()
    except ValueError:
        pass
    m = re.search(r"(\d{4})[-./](\d{1,2})[-./](\d{1,2})", raw)
    return datetime(int(m[1]), int(m[2]), int(m[3])).date() if m else None


def read_rss(media, url):
    parsed = feedparser.parse(get_page(url).content)
    items = []
    for entry in parsed.entries:
        title = (entry.get("title") or "").strip()
        link = (entry.get("link") or "").strip()
        if title and link:
            items.append(make_item(media, title, link, clean_text(entry.get("summary", "")), parse_date(entry)))
    return items


def read_news_sitemap(media, url):
    """뉴스 사이트맵: <url> 하나가 기사 하나. 제목·게재 시각(·키워드)이 들어 있다."""
    xml = get_page(url).text
    items = []
    for block in re.findall(r"<url>(.*?)</url>", xml, re.S):
        loc = re.search(r"<loc>(.*?)</loc>", block, re.S)
        title = re.search(r"<news:title>(.*?)</news:title>", block, re.S)
        if not (loc and title):
            continue
        date = re.search(r"<news:publication_date>(.*?)</news:publication_date>", block, re.S)
        keywords = re.search(r"<news:keywords>(.*?)</news:keywords>", block, re.S)
        items.append(make_item(
            media,
            clean_text(title[1]),
            html.unescape(loc[1].strip()),
            clean_text(keywords[1]) if keywords else "",
            to_kst_date(date[1]) if date else None,
        ))
    return items


def read_hankyung(media, url):
    """한국경제 섹션 목록: ul.news-list > li 마다 제목(.news-tit)·요약(.lead)·시각(.txt-date)."""
    doc = lxml_html.fromstring(get_page(url).text)
    items = []
    for li in doc.xpath('//ul[contains(@class,"news-list")]/li'):
        a = li.xpath('.//*[contains(@class,"news-tit")]//a[@href]')
        if not a:
            continue
        lead = li.xpath('.//p[contains(@class,"lead")]')
        date = li.xpath('.//p[contains(@class,"txt-date")]')
        items.append(make_item(
            media,
            clean_text(a[0].text_content()),
            urljoin(url, a[0].get("href")),
            clean_text(lead[0].text_content()) if lead else "",
            to_kst_date(date[0].text_content()) if date else None,
        ))
    return items


def read_viva100(media, url):
    """브릿지경제 섹션 목록 (12/18): div.thum_body 마다 제목(h3 a)·요약(p.description).
    목록에 날짜가 없고, 주소의 숫자 앞 8자리(예: /article/20261213500471)는 작성일이라 실제 배포일보다 며칠 이를 수 있다.
    그래서 게재일은 본문을 읽을 때 기사 페이지의 '배포일'로 채우고, 주소 날짜는 못 읽었을 때만 쓴다.
    주소 날짜가 수집 기간보다 많이 오래된 기사(목록 위쪽에 고정된 옛 기사 등)는 미리 뺀다."""
    doc = lxml_html.fromstring(get_page(url).text)
    oldest = datetime.now(KST).date() - timedelta(days=LOOKBACK_DAYS + 7)
    items, seen = [], set()
    for body in doc.xpath('//div[contains(@class,"thum_body")]'):
        a = body.xpath('.//h3//a[@href]')
        if not a:
            continue
        link = urljoin(url, a[0].get("href"))
        m = re.search(r"/article/(\d{4})(\d{2})(\d{2})", link)
        if link in seen or not m:
            continue
        seen.add(link)
        id_date = datetime(int(m[1]), int(m[2]), int(m[3])).date()
        if id_date < oldest:
            continue
        desc = body.xpath('.//p[contains(@class,"description")]')
        it = make_item(media, clean_text(a[0].text_content()), link,
                       clean_text(desc[0].text_content())[:300] if desc else "", None)
        it["fallback_date"] = id_date
        items.append(it)
    return items


# 리징(LM) 기준으로만 거르는 매체 (12/18 사용자 결정). 프랜차이즈·창업 매체는 신메뉴·할인·창업 제도 기사가 많아서
# 키워드 통과 없이 모두 LM 전용 1차 선별(LM_SCREEN_PROMPT)을 거치고, 2단계 분류에서도 LM 기준(PROMPT 안)으로 판단한다
LM_STRICT_MEDIA = {"브릿지경제", "창업경영신문"}

# 창업경영신문에서 볼 필요가 없는 메뉴 (12/18): 조세/법률/특허, 정책/제도/금융, 공지사항, 인사/동정, 생활/문화/건강
SBIZNEWS_SKIP_MENUS = {"16", "44", "27", "24", "25"}


def read_sbiznews(media, url):
    """창업경영신문 전체기사 목록 (12/18): a.news_stit1 이 제목, 같은 줄의 '[ 2026/12/18 ]'이 날짜. EUC-KR 페이지."""
    doc = lxml_html.fromstring(get_page(url).text)
    items, seen = [], set()
    for a in doc.xpath('//a[contains(@class,"news_stit1")][@href]'):
        link = urljoin(url, a.get("href"))
        m = re.search(r"menuid=(\d+).*?no=(\d+)", link)
        if not m or m[1] in SBIZNEWS_SKIP_MENUS:
            continue
        # 같은 기사가 page·skey 같은 꼬리만 달리 붙어 나오지 않게 주소를 정리한다
        link = f"https://sbiznews.com/news/process.php?action=view&menuid={m[1]}&no={m[2]}"
        if link in seen:
            continue
        seen.add(link)
        row = a.xpath('ancestor::tr[1]')
        date = to_kst_date(row[0].text_content()) if row else None
        title = re.sub(r"^\[[^\]]{1,12}\]\s*", "", clean_text(a.text_content()))  # 맨 앞 '[기획특집]' 같은 메뉴 이름
        items.append(make_item(media, title, link, "", date))
    return items


def read_fashioninsight(media, url):
    """패션인사이트 목록: 기사마다 a.inbox 안에 제목(h3.tit)·요약(p.tit_p). 날짜는 목록에 없다."""
    doc = lxml_html.fromstring(get_page(url).text)
    items = []
    for a in doc.xpath('//a[contains(@href,"view.asp?idx=")]'):
        title = a.xpath('.//h3[contains(@class,"tit")]')
        if not title:
            continue
        summary = a.xpath('.//p[contains(@class,"tit_p")]')
        items.append(make_item(
            media,
            clean_text(title[0].text_content()),
            urljoin(url, a.get("href")),
            clean_text(summary[0].text_content()) if summary else "",
            None,  # 본문을 읽을 때 기사 페이지에서 채운다
        ))
    return items


# 신영 일일뉴스클리핑 (12/16 추가) -----------------------------------
# 섹션(Capital Market, 정책·제도, 업계동향, 임대시장, 리테일, 데이터센터, 주거) 아래에
# 기사 제목이 원문 링크로 걸려 있다. 요약·매체명은 없다.
STIBEE_SECTIONS = ("리테일",)  # 가져올 섹션 (사용자 결정: 리테일만)
# 섹션 제목으로 볼 글자 (띄어쓰기·기호를 뺀 소문자). 여기 있는 글자만 단독으로 나오면 섹션이 바뀐 것으로 본다
STIBEE_HEADINGS = {
    "capitalmarket": "Capital Market", "정책·제도": "정책·제도", "정책제도": "정책·제도",
    "업계동향": "업계동향", "임대시장": "임대시장", "리테일": "리테일", "데이터센터": "데이터센터",
    "주거": "주거", "오피스": "오피스", "물류": "물류", "호텔": "호텔", "개발": "개발", "해외": "해외",
}
STIBEE_MAX_ISSUES = 5  # 목록에서 열어 볼 최근 호 수 (그중 최근 LOOKBACK_DAYS일 안의 호만 읽는다)

# 클리핑 기사의 매체 이름: 기사 주소의 도메인 → 매체 이름. 없는 도메인은 도메인을 그대로 적는다
MEDIA_BY_DOMAIN = {
    "biz.chosun.com": "조선비즈", "chosun.com": "조선일보", "newsis.com": "뉴시스", "hankyung.com": "한국경제",
    "mk.co.kr": "매일경제", "sedaily.com": "서울경제", "edaily.co.kr": "이데일리", "mt.co.kr": "머니투데이",
    "asiae.co.kr": "아시아경제", "fnnews.com": "파이낸셜뉴스", "heraldcorp.com": "헤럴드경제", "yna.co.kr": "연합뉴스",
    "joongang.co.kr": "중앙일보", "donga.com": "동아일보", "hani.co.kr": "한겨레", "khan.co.kr": "경향신문",
    "etnews.com": "전자신문", "dt.co.kr": "디지털타임스", "ajunews.com": "아주경제", "news1.kr": "뉴스1",
    "newspim.com": "뉴스핌", "bizwatch.co.kr": "비즈워치", "thebell.co.kr": "더벨", "investchosun.com": "인베스트조선",
    "inews24.com": "아이뉴스24", "ddaily.co.kr": "디지털데일리", "businesspost.co.kr": "비즈니스포스트",
    "hankookilbo.com": "한국일보", "seoul.co.kr": "서울신문", "segye.com": "세계일보", "kmib.co.kr": "국민일보",
    "munhwa.com": "문화일보", "nocutnews.co.kr": "노컷뉴스", "ytn.co.kr": "YTN", "sbs.co.kr": "SBS", "kbs.co.kr": "KBS",
    "imbc.com": "MBC", "jtbc.co.kr": "JTBC", "mbn.co.kr": "MBN", "dailian.co.kr": "데일리안", "ebn.co.kr": "EBN",
    "ceoscoredaily.com": "CEO스코어데일리", "wowtv.co.kr": "한국경제TV", "sentv.co.kr": "서울경제TV",
    "bloter.net": "블로터", "newsway.co.kr": "뉴스웨이", "metroseoul.co.kr": "메트로신문", "viva100.com": "브릿지경제",
    "econovill.com": "이코노믹리뷰", "ekn.kr": "에너지경제", "sisajournal-e.com": "시사저널e", "sisajournal.com": "시사저널",
    "newdaily.co.kr": "뉴데일리", "pinpointnews.co.kr": "핀포인트뉴스", "consumernews.co.kr": "소비자가만드는신문",
    "kizmom.hankyung.com": "한국경제", "magazine.hankyung.com": "한경비즈니스",
    "apparelnews.co.kr": "어패럴뉴스", "fashionbiz.co.kr": "패션비즈", "ktnews.com": "한국섬유신문",
    "tnnews.co.kr": "테넌트뉴스", "retailtalk.co.kr": "리테일톡", "fi.co.kr": "패션인사이트", "foodbank.co.kr": "식품외식경제",
    "sbiznews.com": "창업경영신문",
}


def media_from_url(url):
    host = urlparse(url).netloc.lower().split(":")[0]
    for domain in sorted(MEDIA_BY_DOMAIN, key=len, reverse=True):
        if host == domain or host.endswith("." + domain):
            return MEDIA_BY_DOMAIN[domain]
    return host.removeprefix("www.").removeprefix("m.")


def heading_key(text):
    return re.sub(r"[^\w·]", "", text).lower()


def read_stibee_issue(issue_url, issue_date):
    """클리핑 한 호에서 STIBEE_SECTIONS 섹션의 원문 기사 링크를 꺼낸다.
    태그 이름에 기대지 않고, 페이지를 위에서부터 읽으며 섹션 제목 글자를 만나면 섹션을 바꾼다."""
    doc = lxml_html.fromstring(get_page(issue_url).text)
    section, items, seen = None, [], set()
    for el in doc.iter():
        if not isinstance(el.tag, str) or el.tag in ("script", "style"):
            continue
        if el.tag == "a":
            if section not in STIBEE_SECTIONS:
                continue
            href = (el.get("href") or "").strip()
            title = clean_text(el.text_content())
            host = urlparse(href).netloc.lower()
            if (not href.startswith("http") or len(title) < 8 or href in seen
                    or any(x in host for x in ("stibee", "stib.ee", "shinyoung"))):
                continue
            seen.add(href)
            it = make_item(media_from_url(href), title, href, "", None)  # 게재일은 원문 페이지에서 읽는다
            it["fallback_date"] = issue_date  # 원문에서 날짜를 못 읽으면 클리핑 발행일
            it["prescreened"] = True          # 사람이 리테일로 골라 둔 기사라 1차 선별을 건너뛴다 (사용자 결정)
            items.append(it)
            continue
        if el.xpath("ancestor::a"):
            continue
        text = el.text_content().strip()
        if 0 < len(text) <= 20 and heading_key(text) in STIBEE_HEADINGS:
            section = STIBEE_HEADINGS[heading_key(text)]
    return items


def read_stibee_clipping(media, url):
    """신영 일일뉴스클리핑 목록 페이지에서 최근 호(제목 '[신영/일일뉴스클리핑] 2026년 12월 16일')를 찾아 읽는다."""
    doc = lxml_html.fromstring(get_page(url).text)
    since = datetime.now(KST).date() - timedelta(days=LOOKBACK_DAYS)
    issues = {}
    for a in doc.xpath('//a[@href]'):
        href = urljoin(url, a.get("href"))
        if not re.search(r"/p/\d+", href):
            continue
        # 날짜가 링크 글자에 없으면 바로 위 칸들에서 찾는다
        node, d = a, None
        for _ in range(4):
            d = re.search(r"(\d{4})년\s*(\d{1,2})월\s*(\d{1,2})일", node.text_content())
            if d or node.getparent() is None:
                break
            node = node.getparent()
        if d:
            issues[href] = datetime(int(d[1]), int(d[2]), int(d[3])).date()
    if not issues:
        print(f"[신영 클리핑] 목록에서 호를 찾지 못했습니다 ({url})")
        return []
    recent = sorted(issues.items(), key=lambda x: x[1], reverse=True)[:STIBEE_MAX_ISSUES]
    items = []
    for issue_url, issue_date in recent:
        if issue_date < since:
            continue
        got = read_stibee_issue(issue_url, issue_date)
        print(f"[신영 클리핑] {issue_date} 호 {', '.join(STIBEE_SECTIONS)} 섹션 {len(got)}건 ({issue_url})"
              + "".join(f"\n    - [{it['media']}] {it['title']}" for it in got))
        items += got
        time.sleep(2)
    return items


READERS = {
    "rss": read_rss,
    "news_sitemap": read_news_sitemap,
    "hankyung": read_hankyung,
    "fashioninsight": read_fashioninsight,
    "stibee_clipping": read_stibee_clipping,
    "viva100": read_viva100,
    "sbiznews": read_sbiznews,
}


def collect(media, kind, url):
    """수집 대상 하나를 읽어 기사 목록을 돌려준다.
    접속에 실패하면 None을 돌려준다 (다른 매체는 계속 수집하고, 실패한 매체는 수집 끝에 다시 시도한다)."""
    try:
        items = READERS[kind](media, url)
    except Exception as e:
        print(f"[수집 실패] {media} ({url}): {e}")
        return None
    print(f"[수집] {media}: {len(items)}건" + ("" if kind == "rss" else f" ({kind})"))
    if not items:
        print(f"[수집 경고] {media}: 0건. 사이트 구조가 바뀌었을 수 있습니다 ({url})")
    return items


def parse_date(entry):
    """RSS 기사 날짜를 KST 날짜로. 읽을 수 없으면 None."""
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


def page_date(page_html):
    """기사 페이지의 메타 정보에서 게재일을 찾는다. 못 찾으면 None."""
    m = re.search(r'(?:published_time|start_time|datePublished)[^>]*?(\d{4}-\d{2}-\d{2})', page_html)
    # 브릿지경제는 메타 정보 없이 본문 위에 '배포일 2026-12-16 07:10'으로 적는다 (12/18)
    m = m or re.search(r'배포일\s*(\d{4}-\d{2}-\d{2})', page_html)
    return to_kst_date(m[1]) if m else None


def fetch_body(it):
    """기사 페이지에서 광고·메뉴·관련기사를 걷어 내고 본문만 뽑는다.
    본문은 AI 분류에만 쓰고 시트에는 저장하지 않는다. 목록에 날짜가 없던 기사는 여기서 날짜를 채운다."""
    try:
        page = get_page(it["url"]).text
        if it["published"] is None:
            it["published"] = page_date(page) or it.get("fallback_date")
        text = trafilatura.extract(page, include_comments=False, include_tables=False) or ""
        return re.sub(r"\s+", " ", text).strip()[:BODY_LIMIT]
    except Exception as e:
        print(f"[본문 실패] {it['url']}: {e}")
        if it["published"] is None:
            it["published"] = it.get("fallback_date")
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
- 신제품·시즌 컬렉션·협업 상품 출시, 광고·모델 캠페인, 화보·룩북·스타일링 제안, PPL 성과처럼 브랜드 하나의 제품·마케팅 소식.
  작은 브랜드라도 포함한다 (예: 지센 캐시미어 컬렉션, 노스페이스 키즈 컬렉션, 팝마트 X 아이브 협업, 프로젝트엠 다운 점퍼)
- 회사의 사업 확대·신사업 본격화 (예: 신세계인터내셔날 니치 향수 사업 확대)
- 브랜드·플랫폼·유통사의 새 서비스·기술 도입 (AI 추천·검색, 앱·온라인몰 개편, 멤버십·리워드, 결제·배송, 무인·스마트 매장)
- 배달·커머스 앱의 새 서비스나 서비스 범위 확대, 배달비·이용료 등 요금 정책 변경 (예: 쿠팡이츠가 배달 권역 밖 맛집 주문 서비스를 전국으로 확대, 와우 회원 한집배달 이용료 인상)
- 플랫폼 판매 순위·인기상품 분석 (예: 어패럴뉴스 '29CM 인기상품' 같은 주간 랭킹 코너)
- 백화점·쇼핑몰·아울렛·대형마트·편의점·약국 등 유통 시설·채널과 상권 소식
- 유통사·플랫폼 사이의 입점 경쟁·분쟁 (예: 무신사가 올리브영의 뷰티 브랜드 입점 방해를 주장하며 내용증명 발송)
- 물류·배송 사업 소식: 유통사·플랫폼의 물류 투자·전략, 물류·풀필먼트 기업의 서비스·투자·제휴·거점 개설, 무인·로봇 배송
  (예: 네이버 중장기 물류 전략, 두핸즈 '품고' 미국 LA 풀필먼트 센터 오픈, 한진·GS건설 아파트 로봇 배송 협약).
  단 물류센터 건물의 매입·매각·개발·임대 같은 부동산 거래 기사와 물류 정책 일반은 제외
- 해외 브랜드의 국내 진출, 국내 브랜드의 해외 진출, 해외 브랜드의 국내 전개 방식 변화(라이선스 종료, 직수입·직진출 전환, 재진출)
- 트렌드 기사: 소재·스타일·컬러·카테고리의 유행(예: 팬톤 올해의 컬러), 패션 시장 전망 보고서(예: 맥킨지·BoF 전망),
  소비 행태 변화(예: 비싼 패딩 대신 저가 아이템을 겹쳐 입음), 상권의 변화(업종 구성·유동인구·임대료·공실)
- 여러 브랜드가 함께 여는 판매 행사·마켓·박람회형 팝업 (예: 모던한복 29개 브랜드의 한복살롱)
- 처음 보는 이름이라도 매장·공간·지역명(성수, 연남, 도산 등)과 함께 나오면 포함

제외: 아래처럼 리테일 브랜드·매장·유통과 연결되지 않는 것이 분명한 기사
- 원사·원단·봉제 등 제조·생산 공정, 섬유 수출입 통계
- 주가·증시 시황, 정부 정책 일반, 업계 단체 행사 공지
- 특정 브랜드 없이 연예인 패션·스타일을 다룬 연예 기사 (브랜드가 낸 화보·스타일링 제안은 포함)
- 임원 인사·승진·선임, 명예학위·수상·표창, 사회공헌·기부·환경 활동, 창립 기념행사처럼
  매장이나 사업 내용의 변화가 없는 기업 소식
- 기업·브랜드·제품의 수상 소식: 수출의 탑, 패션대상, 정부포상, 플랫폼 어워즈·연말 결산 시상 등.
  수출액·매출·진출 국가 수가 함께 나와도 제외한다 (예: "파켓, 3000만불 수출의 탑…믹순 65개국 진출",
  "큐텐재팬 뷰티 어워즈, K뷰티 44개 부문 석권", "토니모리 본셉, 다이소몰 뷰티 결산 5개 부문 1위", "지그재그 직잭 어워즈 개최").
  단 매체가 브랜드의 한 해 사업 성과·전략을 정리한 연말 결산 기획(예: 한국섬유신문 '2026년 결산 베스트오브베스트')은 수상이 아니므로 포함한다
- 식품·음료·주류 제조사의 제품 출시·가격 인상·제품 수상, 식재료 물가 (매장·유통 채널 이야기가 없는 것)
- 해킹·보안 사고, 공장·생산 설비 증설, 창업자 발언 논란·주가 변동
- 본사·사옥(사무실) 이전, 의약품·건강기능식품, 웨딩·교육 같은 서비스업 소식

각 기사는 번호, 제목, 짧은 요약으로 주어진다.
포함할 기사의 번호만 JSON 배열로 답하라. 예: [0, 2, 5]
다른 말은 쓰지 마라.

{articles}
"""

LM_SCREEN_PROMPT = """너는 한국 리테일 부동산 회사(쇼핑몰 리징, 리테일 임차 자문)의 리서치 보조다.
아래는 프랜차이즈·창업 전문 매체 기사 목록이다. 리테일 리징(테넌트 유치·관리) 실무에 쓸 정보가 있을 가능성이 있는 기사만 고른다.
애매하면 포함한다 (다음 단계에서 본문을 읽고 다시 판단한다).

포함:
- 외식·리테일 브랜드의 매장 출점·폐점·이전·리뉴얼, 몇 호점 개점, 특정 상권·쇼핑몰·역사·병원 같은 특수상권 입점
- 매장 포맷·콘셉트 전환(플래그십, 대형화·소형화, 배달 전문 → 홀 매장 등)
- 브랜드의 매장 수 증감, 가맹점 개점·계약종료·해지, 가맹점 평균 매출 같은 확장성·안정성 지표
- 출점 계획, 해외 출점·마스터프랜차이즈 계약, 새 브랜드 론칭
- 브랜드·가맹본부의 실적, 투자, 인수합병, 자본잠식·회생 같은 재무 위기
- 외식·상권 트렌드 (예: 프랜차이즈 브랜드 순감소, 특정 업종 출점 경쟁)

제외:
- 신메뉴·가격 인상·할인·이벤트·광고 모델처럼 매장과 무관한 제품·마케팅 소식
- 창업 지원 제도·세무·법률·정책 자금·박람회·교육·창업 일반론 칼럼
- 여러 소형 브랜드의 등록·명의변경을 나열하는 일일 목록형 기사
- 수상·표창, 사회공헌·기부, 임원 인사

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
- "relevant": 패션·뷰티·라이프스타일·유통·외식 등 리테일 업계의 브랜드·매장·유통 사업이나 소비·상권 트렌드에 관한 기사면 true.
  리테일 업계 기사라도 아래는 false (시트에 남기지 않는다):
  임원 인사·승진·선임 명단, 명예학위·수상·표창, 사회공헌·기부·환경 활동, 창립 기념행사,
  제품이 어워즈에서 상을 받았다는 소식과 그 기념 기획세트,
  기업·브랜드의 수상 소식(수출의 탑, 패션대상, 정부포상, 플랫폼 어워즈·연말 결산 시상 등). 수출액·매출·진출 국가 수가 함께 나와도 false
  (매체가 브랜드의 한 해 사업 성과·전략을 정리한 연말 결산 기획 기사는 수상이 아니므로 true. 예: 한국섬유신문 '2026년 결산 베스트오브베스트'),
  식품·음료·주류 제조사의 제품 출시·가격 인상·제품 수상, 식재료 물가,
  해킹·보안 사고, 공장·생산 설비 증설, 창업자·경영진 발언 논란, 주가 변동, 본사·사옥(사무실) 이전.
  리테일 밖 업종도 false: 의료기기·의약품·건강기능식품(먹는 이너뷰티 포함) 브랜드의 제품·마케팅, 단체급식·식자재 공급 같은 B2B 사업,
  방산·산업용 제품, 판매 없이 업계 단체·교육기관·실무자가 여는 전시·세미나·공모전,
  여러 팝업·매장 정보를 모아 소개하는 안내 콘텐츠(팝업 지도·팝업북. 실제로 팝업을 여는 기사가 아님).
  브랜드가 낸 화보 공개, 코디·착장 제안, 룩북 기사는 새 상품이 없어도 true (group=제품·서비스·마케팅·행사, detail=마케팅).
  신제품인지는 본문에 '출시', '발매', '론칭', '첫선', '새로 선보인' 같은 근거가 있는지로 판단하고, 근거 없이 요약에 '신제품'이라고 쓰지 않는다.
  판매처를 나열해도 기존 매장·온라인몰이면 새 판매 채널이 아니다.
  단, 같은 기사 본문에 매장 출점·폐점, 매장 전략 변경, 사업 철수·법인 분리 같은 변화가 함께 나오면 true.
  외식·F&B 브랜드가 매장을 열거나 매장 운영 방식을 바꾸는 기사는 true.
  패션·뷰티 ODM·OEM(제조자 개발·생산) 기업의 매출·실적이나 어떤 제품군이 잘 팔리는지 다룬 기사는 true (group=실적·경영. 예: 화장품 ODM 이미인의 디저트 콘셉트 제품 매출 증가).
  배달·커머스 앱의 서비스 변경과 배달비·이용료 등 요금 정책 변경은 true (group=제품·서비스·마케팅·행사).
  유통사·플랫폼 사이의 입점 경쟁·분쟁(입점 방해 주장, 독점 거래 요구, 내용증명·공정위 신고와 그 반박)은 true (group=실적·경영).
  물류·배송 사업 기사는 B2B여도 true (group=실적·경영, store_change="", 장소 항목은 ""): 유통사·플랫폼의 물류 투자·전략(풀필먼트 센터 확대, 도착보장, 물류 자회사·제휴),
  물류·풀필먼트 기업의 새 서비스·투자 유치·제휴·해외 거점 개설, 무인·로봇 배송. 물류 기업도 brands에 회사·서비스명을 적는다
  (예: 네이버 물류 자회사 중심 중장기 물류 전략, 테크타카 '아르고' 챗GPT 연동 풀필먼트, 올리브랩스 시드 투자, 한진·GS건설 무인 로봇 배송 협약).
  단 물류센터 건물의 매입·매각·개발·임대 같은 부동산 거래, 물류 정책·산업 전망 일반, 물류 기업의 수상·사회공헌은 false.
  고객이 쓰는 배송 서비스(퀵배송·새벽배송 확대, 배달비 변경)는 지금처럼 제품·서비스·마케팅·행사(서비스)다
  한쪽의 주장 기사와 다른 쪽의 반박 기사는 같은 사건이다
  여러 브랜드의 상품 전략 흐름(예: 색조 브랜드들이 멀티유즈·한정 구성으로 품목을 세분화)을 다룬 기사는 true (group=트렌드)
  [리징 기준 매체] 매체가 브릿지경제·창업경영신문인 기사는 리테일 리징(테넌트 유치·관리)에 쓸 정보가 있을 때만 true다:
  매장 출점·폐점·이전·리뉴얼과 입지(특수상권·쇼핑몰 입점 포함), 매장 포맷 전환, 브랜드의 매장 수 증감·가맹점 개점·계약종료·해지·가맹점 평균 매출,
  출점 계획·해외 출점·새 브랜드 론칭, 실적·투자·인수합병·재무 위기, 외식·상권 트렌드.
  같은 매체의 신메뉴·가격·할인·이벤트·광고 모델, 창업 제도·세무·법률·정책 자금·박람회·교육·창업 일반론 칼럼,
  여러 소형 브랜드의 등록·명의변경 일일 목록은 false (다른 매체 기사에는 이 줄을 적용하지 않는다)
- "group": 기사의 핵심 주제에 가장 맞는 그룹 하나
- "store_change": 기사에서 매장이 실제로 생기거나 없어졌는지. 아래 '매장 변동 목록' 중 하나. 해당 사항이 없으면 ""
- "brands": 기사의 주인공인 브랜드명 (여러 개면 쉼표로 구분, 없으면 "")
- "store_change"와 장소 항목은 본문에 근거가 있을 때만 채운다. 근거가 없으면 ""로 둔다
- "operator": 브랜드 운영사나 유통사 이름. 본문에 나온 경우만, 없으면 ""
- "facility": 기사가 직접 다루는 매장·시설 이름. 아래 '시설명 규칙'을 따른다. 없으면 ""
- "district": 아래 '상권 목록' 중 하나. 아래 '장소 규칙'을 따른다. 해당하지 않으면 ""
- "location_type": 아래 '입지 유형 목록' 중 하나. 아래 '장소 규칙'을 따른다. 해당하지 않으면 ""
- "summary": 한국어 한 문장, 80자 이내. 누가, 어디서, 무엇을 했는지. 기사 문장을 그대로 베끼지 말고 직접 쓸 것
- "detail": group이 제품·서비스·마케팅·행사일 때만 아래 '세부 유형 규칙'에 따라 제품, 서비스, 마케팅, 행사 중 하나. 다른 그룹이면 ""
- "duplicate_of": 이 기사가 이미 나온 소식과 같은 사건을 다루면 그 번호, 아니면 ""
  · 아래 '최근 기사 목록'에 있는 소식이면 그 번호 (예: "R12")
  · 이번 기사 목록의 앞 번호 기사와 같은 소식이면 그 번호 (예: "0")
  같은 사건이란 같은 브랜드·시설의 같은 매장 개점, 같은 팝업, 같은 발표(실적·인수·법인 분리 등), 같은 행사를 말한다.
  매체·제목·표현이 달라도 내용이 같은 사건이면 중복이다.
  '최근 기사 목록'과 이번 목록 앞 번호에 같은 브랜드 이름이 있으면 그 기사와 같은 사건인지 반드시 비교한다.
  예: "트루릴리젼, 더현대서울 '음양오행' 팝업 오픈"과 "아메리칸 데님 트루릴리젼, 더현대서울서 '음양오행' 팝업 연다"는 중복.
  예: 같은 팝업을 두고 "상하이 팝업 3.5만명 방문"과 "월 1만명 몰린 상하이 팝업"처럼 흥행 수치를 다르게 쓴 기사도 중복.
  단 팝업·행사·제품의 오픈(예정)·출시 기사와, 끝난 뒤 성과(매출·방문객·거래액)를 전하는 기사는 서로 다른 사건이다. 둘 다 남긴다
  (예: "W컨셉, 시부야 대형 팝업 오픈"과 "W컨셉, 시부야 팝업 효과로 日 거래액 15배"는 중복이 아님).
  같은 회사·같은 주제라도 사건이 다르면 중복이 아니다 (예: 홈플러스 휴업 소식과 홈플러스 점포 재개발 계획).
  애매하면 ""로 둔다

그룹 우선순위 (그룹을 고르기 전에 먼저 확인한다. 물리적 매장이 생기거나 없어진 소식이 우선이다):
- 국내에 구체적인 새 상설 매장(브랜드 + 위치·시설)이 열렸거나 열릴 예정이고, 그 매장이 기사의 주요 소식이면
  다른 주제가 함께 있어도 group=개점·출점. 실적·사업 계획 기사 속 새 매장, 새 매장의 공간·설비 소개,
  개점 직후(몇 주~몇 달) 성과가 모두 여기다. 매장 이전(store_change=이전)도 같다
- 단 해외 브랜드가 한국에 들어오며 여는 매장(국내 첫 매장·첫 단독 매장·첫 정식 매장, 직진출 법인의 첫 매장)은 무조건 group=국내 진출.
  이미 국내에 매장이 있는 해외 브랜드의 추가 매장(두 번째·세 번째 매장, 다른 지역 신규 부티크)은 개점·출점
- 국내 매장이 닫혔거나 닫힐 예정이고 그 폐점이 기사의 주요 소식이면 group=폐점·퇴점.
  단 부도·회생 같은 회사의 재무 위기 때문에 매장을 철수하는 기사는 실적·경영이다 (store_change="")
- 주요 소식이란 제목이나 첫 문단에 나오거나 본문에서 한 문단 이상 다루는 것이다.
  본문 끝에 근황으로 한 줄 나오거나 배경 설명으로만 나오는 매장은 주요 소식이 아니다 (store_change도 "")
- 그 밖의 예외: 해외에 새 매장을 여는 것은 해외 진출(해외 매장을 닫는 것은 폐점·퇴점). 여러 브랜드·상권의 흐름을 분석하며 매장 개점이 근거로 나오는 기사는 트렌드
  (브랜드 3곳 이상이 대등하게 나오거나 매장 위치가 특정되지 않을 때. 브랜드 1~2곳의 구체적 출점지가 제목에 나오면
  상권 흐름 분석이 곁들여져도 개점·출점).
- 쇼핑몰·백화점이 층·구역을 개편하는 기사: 구체적인 새 매장 입점이 주요 소식이면 개점·출점, 구역 구성·공간 변화가 핵심이면 공간 전략
- 팝업은 이 우선순위에 넣지 않는다. 팝업이 기사의 핵심일 때만 group=팝업이다
- 상품이 다른 회사의 매장·채널에 들어가는 홀세일 입점(슈즈 멀티숍·편집숍·H&B 스토어·약국·대형마트·온라인몰·홈쇼핑에 '입점')은
  매장 개점이 아니다. store_change="" 이고 개점·출점으로 두지 않는다.
  해외 브랜드면 group=국내 진출(국내 판매망 확대), 국내 브랜드면 group=실적·경영(판매 채널 확대).
  단 그 시설 안에 브랜드 이름을 단 단독 매장(숍인숍)을 열면 출점이다 (예: 백화점 1층 아가트 매장)

그룹 정의 (이 이름만 사용):
- 개점·출점: 브랜드가 국내에 새 상설 매장을 열거나 입점·이전하는 것이 기사의 주요 소식. 해외 브랜드의 국내 첫 매장은 국내 진출. 위 '그룹 우선순위' 참고.
  한 상권에 여러 브랜드가 잇따라 매장을 연 소식을 나열하는 기사도 여기
- 폐점·퇴점: 브랜드가 매장을 닫거나 철수하는 것이 기사의 핵심. 시설의 휴업·폐점도 포함.
  국내 브랜드가 해외 매장을 닫는 것도 여기다 (예: 롯데면세점 괌 공항점 영업 종료 → 폐점·퇴점. 해외 진출이 아님)
- 팝업: 기간이 정해진 팝업스토어가 기사의 핵심
- 공간 전략: 이미 있는 매장·시설의 공간을 어떻게 만들고 바꾸는지가 기사의 핵심. 주체는 브랜드와 시설 운영사 모두다.
  · 브랜드: 기존 매장의 같은 자리 리뉴얼, 매장 포맷·콘셉트, 공간 구성, 체험 요소·매장 안 체험 프로그램, 디지털 설비(ESL, 사이니지 등), 문화·전시 공간 접목
  · 시설: 쇼핑몰·백화점·아울렛이 층·구역을 리뉴얼하거나 테넌트 구성(MD)을 바꿈, 외관·미디어파사드·랜드마크, 체험관 같은 집객 시설
  새 매장(이전 포함)이면 개점·출점으로 두고 요약에 무엇을 도입했는지 적는다. 새 상업시설 개장도 개점·출점이다.
  매장 설비·공간이 언급돼도 기사의 핵심이 판매량·매출 같은 성과 수치면 공간 전략이 아니다.
  쇼핑몰·백화점·아울렛이 아트리움·광장 등에서 기간을 정해 여는 시즌 마켓·축제(크리스마스 마켓, 홀리데이 마켓 등)는
  공간 전략·팝업이 아니라 group=제품·서비스·마케팅·행사, detail=행사다. 참여 브랜드가 주마다 바뀌어도 같다 (예: 타임스퀘어 위클리 크리스마스 마켓)
- 국내 진출: 해외 브랜드가 한국에 처음 들어오거나, 한국 법인을 세워 직진출로 전환하거나, 국내 유통·라이선스 계약을 맺음.
  해외 브랜드가 국내 첫 매장을 여는 기사는 매장 소식이 중심이어도 여기다(개점·출점보다 우선). store_change=출점은 그대로 적는다.
  국내에 들어온 해외 브랜드가 멀티숍·편집숍·플랫폼 등 국내 판매처를 늘리는 기사도 여기다
- 해외 진출: 한국 브랜드가 해외에 매장·팝업을 열거나, 해외 유통 채널에 입점하거나, 해외 법인·파트너 계약을 맺음. 해외로 나가서 여는·넓히는 것만 해당하고, 해외 매장 폐점·철수는 폐점·퇴점
- 실적·경영: 회사·브랜드의 기간 실적(분기·반기·연간 매출과 이익, 사업부 실적), 투자, 인수합병, 법인 분리·사업부 통폐합 같은 사업 구조 변화,
  회사가 한 사업 분야를 본격적으로 키우는 사업 확대·신사업 진출, 물류·배송 사업 소식(물류 투자·전략, 풀필먼트 서비스, 물류 제휴. 12/18).
  상설 매장 하나의 개점 후 누적·연간 판매량·매출 성과(예: 플래그십 1년 누적 판매량)도 기간 실적으로 보고 여기에 둔다.
  단 개점 직후(몇 주~몇 달)의 성과는 새 매장 소식이므로 개점·출점이다.
  특정 행사·세일·팝업의 흥행 수치(방문객 수, 행사 기간 판매액·증가율)는 실적·경영이 아니라 제품·서비스·마케팅·행사다.
  한 브랜드가 신제품 라인을 내는 것은 사업 확대가 아니라 제품·서비스·마케팅·행사다.
  임원 인사 자체는 해당하지 않는다.
  부도·당좌거래 정지·회생 신청·법정관리·파산 같은 회사의 재무 위기는 매장 철수·폐점이 함께 나와도 group=실적·경영, store_change=""
  (예: 아동복 기업 이현어패럴 당좌거래 정지로 매장 19곳 철수, 편집숍 에이랜드 회생 신청과 홍대점 폐점)
- 제품·서비스·마케팅·행사: 신제품, 협업 상품, 광고, 캠페인, 행사, 세일·프로모션과 그 흥행 성과, 장식처럼 일시적인 연출.
  특정 브랜드 하나의 제품·행사가 핵심인 기사.
  브랜드·플랫폼·유통사가 매장이나 온라인에 도입한 새 서비스·기술도 여기다
  (AI 추천·검색·쇼핑 에이전트, 앱·온라인몰 개편, 멤버십·리워드, 결제·배송 서비스, 무인·스마트 매장 시스템).
  단 매장 안 설비로 그 매장의 경험을 바꾸는 것(디지털 가격표·피팅룸 등)은 공간 전략
- 트렌드: 특정 브랜드 하나가 아니라 여러 브랜드·카테고리·매장에 걸친 흐름이 기사의 핵심.
  · 소비·상품 트렌드: 소재·스타일·카테고리의 유행을 시장 데이터(거래액·검색량 등)나 여러 브랜드 사례로 설명
  · 상권 트렌드: 특정 상권의 업종 구성, 유동인구·매출, 임대료, 공실, 뜨는 상권·지는 상권처럼 상권이 왜 어떻게 바뀌는지 분석
  · 업계 전망·발표: 패션 시장 전망 보고서(맥킨지·BoF 등), 올해의 컬러(팬톤) 같은 컬러·소재 트렌드 발표, 국내외 소비·판매 통계
  · 여러 회사의 같은 움직임: 편의점들의 서비스 경쟁, 백화점들의 VIP 정책, 여러 브랜드의 일본 진출처럼 3곳 이상이 대등하게 나오는 흐름.
    한 브랜드가 주인공이고 다른 곳은 비교로만 나오면 트렌드가 아니라 그 주제의 그룹이다
  개점·출점과의 경계: 누가 어디에 열었는지를 전하는 기사는 개점·출점, 상권이 왜 바뀌는지를 분석하고 매장 개점은 그 근거로 나오는 기사는 트렌드
- 위 그룹 어디에도 맞지 않는 기사는 relevant=false로 답한다 ('기타' 그룹은 없다)

매장 변동 정의 (이 값만 사용, 해당 없으면 ""):
- 출점: 기사에서 특정 브랜드의 새 상설 매장이 열렸거나 열릴 예정이고, 본문에 그 매장의 위치나 시설이 나오며, 그 매장이 기사의 주요 소식임
- 팝업: 기간이 정해진 매장(팝업스토어)이 열렸거나 열릴 예정임. 해외 팝업도 포함. 그룹이 팝업이 아니어도 기사에 구체적인 팝업이 나오면 팝업
- 폐점: 기사에서 매장이 닫혔거나 닫힐 예정임
- 이전: 기존 매장이 다른 자리로 옮김
매장 변동이 출점·이전·폐점이고 국내 매장이면 위 '그룹 우선순위'에 따라 그룹도 개점·출점 또는 폐점·퇴점이 된다 (트렌드·해외 진출 예외. 해외 브랜드의 국내 첫 매장은 국내 진출).
아래는 모두 store_change=""이다. 이 경우를 출점으로 적는 실수가 잦으니 특히 주의한다.
- 같은 자리의 기존 매장 리뉴얼·재오픈
- 기존 매장에서 신제품·협업 상품을 발매하거나 행사를 여는 것
- 온라인몰·앱 오픈, 온라인 기획전
- "오프라인 매장 확대", "내년 5호점"처럼 위치가 없는 일반적 언급
- 멀티숍·편집숍·H&B 스토어·약국·대형마트·온라인몰에 상품이 입점하는 홀세일 (매장 개점이 아님)
- 실적·행사·사업 재편 기사 끝에 근황으로 한 줄 나오는 매장 개점·폐점 (예: 행사 실적 기사 마지막 문단의 "이달 파르나스몰에 매장 오픈",
  직진출 법인 기사 속 "기존 신촌점은 이달 영업 종료", 회생 신청 기사 속 "홍대점은 최근 영업 종료")
- 연간 성과 정리·인터뷰처럼 지난 기간에 연 매장들을 돌아보는 기사 (기사 시점의 새 매장 소식이 아니면)

판단 예시:
- 기존 매장 모델을 백화점에 확대 입점했는데 본문 핵심이 ESL·디지털 사이니지·조명 거울 같은 설비 도입 → group=개점·출점, store_change=출점 (새 매장이므로. 요약에 설비 포함)
- 해외 브랜드가 국내 첫 단독 매장을 한남동에 엶 → group=국내 진출, store_change=출점
- 국내 유통사가 해외 브랜드 독점 운영권을 확보하고 이달 백화점에 국내 첫 매장을 엶 → group=국내 진출, store_change=출점
- 해외 브랜드 한국 직진출 법인이 출범하며 다음 달 광화문 플래그십 개점을 제목에 내세움 → group=국내 진출, store_change=출점
- 일본 주얼리 브랜드가 국내 1호 매장에 이어 신세계 강남점에 두 번째 매장을 엶 → group=개점·출점, store_change=출점
- 올봄 국내에 론칭한 덴마크 러닝화가 슈마커 등 멀티숍과 러닝 전문점 입점을 늘리고 일본 진출을 준비 → group=국내 진출, store_change=""
- 국내 화장품 브랜드가 약국 100여 곳에 입점 / 론칭 3개월 된 언더웨어 브랜드가 올리브영에 입점 → group=실적·경영, store_change=""
- 브랜드가 백화점 안 매장을 1층으로 확장 이전 → group=개점·출점, store_change=이전
- 뷔페 매장에 문화 공간을 접목해 리뉴얼 오픈 → group=공간 전략, store_change=""
- 백화점이 자체 편집숍을 같은 층에서 2배로 넓혀 리뉴얼 / 아울렛이 어린이 체험관을 들임 → group=공간 전략, store_change=""
- 자문사가 개발 자문한 복합 상업시설이 그랜드 오픈 → group=개점·출점, store_change=출점, facility=그 시설
- 연말을 맞아 매장 외관에 장식을 설치하거나 매장에서 연말 파티를 엶 → group=제품·서비스·마케팅·행사, store_change=""
- 한국 브랜드가 한국과 미국에서 신제품을 동시 출시 → group=제품·서비스·마케팅·행사 (국내 진출이 아님)
- 글로벌 브랜드가 다른 브랜드와 협업 컬렉션을 온·오프라인 매장에서 출시 → group=제품·서비스·마케팅·행사, store_change=""
- 신제품 출시를 앞두고 여러 매장에서 체험 행사를 열고 그중 일부 매장에서 팝업을 운영 → group=제품·서비스·마케팅·행사, store_change=팝업, facility=체험 매장·시설 모두, district="" (여러 상권)
- 플랫폼의 할인 행사 기간 방문객·판매액 증가율을 전하는 기사 → group=제품·서비스·마케팅·행사 (실적·경영이 아님)
- 패션 플랫폼의 분기 실적 기사인데 본문에 "오프라인 매장 확대"만 있고 특정 매장이 없음 → group=실적·경영, store_change=""
- 플랫폼이 온라인 전문관을 열고, 플래그십 매장에서 다른 브랜드의 팝업과 클래스를 엶 → group=제품·서비스·마케팅·행사, store_change=팝업, brands=플랫폼과 팝업 브랜드, facility=그 플래그십, district=그 상권
- 국내 브랜드가 도쿄에 팝업을 엶 → group=해외 진출, store_change=팝업, district=해외
- 소재·스타일 유행을 플랫폼 거래액과 여러 브랜드의 신제품으로 설명 → group=트렌드, store_change="", district=""
- 한 브랜드가 유행 소재로 신제품을 출시 → group=제품·서비스·마케팅·행사
- 플랫폼이 AI 추천·검색 서비스를 도입하거나 온라인몰 화면을 개편, 대형마트가 멤버십 리워드를 출시 → group=제품·서비스·마케팅·행사
- 관광객 매출 증가로 한 상권에 외식 브랜드들이 출점·재단장하는 흐름을 분석 → group=트렌드, store_change=출점, district=그 상권
- 성수에 여러 브랜드가 잇따라 매장을 엶 → group=개점·출점, store_change=출점, district=성수, brands=그 브랜드들 모두
- "탑텐은 강남, 마르디는 명동…K패션 오프라인 전쟁": 두 브랜드의 강남역·명동 출점 계획을 외국인 수요·상권 공실률과 함께 다룸
  → group=개점·출점, store_change=출점, district="" (두 상권). 트렌드가 아님 (브랜드 2곳, 출점지가 특정됨)
- "맛집 대신 점집": 사주·풍수 체험 매장 4곳 이상이 성수·홍대에 생기는 놀이 문화 흐름 → group=트렌드
- 대형마트 체인의 다수 점포가 영업 중단 → group=폐점·퇴점, store_change=폐점, facility=본문에 이름이 나온 점포 모두, district="" (여러 지역)
- 백화점이 본점 외벽에 미디어파사드를 설치하고 랜드마크로 꾸밈 → group=공간 전략, store_change=""
- 1년 전 연 성수 플래그십의 1년 누적 판매량·외국인 비중을 전하고 해외 확장 계획을 덧붙임
  → group=실적·경영, store_change="", facility=그 플래그십, district=성수 (공간 전략이 아님)
- 새로 연 외식 매장이 개점 3주 만에 매출 1억 원 → group=개점·출점, store_change=출점 (개점 직후 성과)
- 플랫폼의 행사 실적 기사인데 마지막 문단에 이달 문 여는 매장이 한 줄 나옴 → group=제품·서비스·마케팅·행사, store_change=""
- 회사의 회생 신청 기사인데 매장 한 곳이 최근 문 닫았다고 한 줄 나옴 → group=실적·경영, store_change=""
- 패션 회사가 니치 향수 사업을 본격적으로 키우며 편집숍에서 수입 향수 팝업을 엶
  → group=실적·경영, store_change=팝업, brands=그 회사와 팝업 브랜드, facility=그 편집숍
- 아웃도어 브랜드의 신발 라인 확장 기사인데 명동 편집숍 안에서 팝업을 엶
  → group=제품·서비스·마케팅·행사, store_change=팝업, facility=그 편집숍 이름(예: 8DIVISION 명동), district=명동
- 팬톤이 올해의 컬러를 발표 / 맥킨지·BoF가 내년 패션 시장 저성장을 전망 → group=트렌드, brands=""
- 해외 아웃도어 브랜드 여럿이 라이선스 대신 직수입으로 재진출 → group=국내 진출, brands=그 브랜드들
- 뷰티 회사가 중국 티몰 광군절 행사에서 매출 462% 증가 → group=제품·서비스·마케팅·행사, district="" (온라인몰 판매라 장소 없음)

브랜드 규칙:
- 매장을 내거나 상품을 파는 패션·뷰티·라이프스타일·외식·유통 브랜드만 적는다
- 연예인, 캐릭터·IP, 기술 협업사(예: 삼성전자, 구글), 입점 장소(백화점·쇼핑몰·마트 이름)는 브랜드에 넣지 않는다
  (예: 무신사가 빅뱅×둘리 협업 컬렉션을 단독 판매 → brands=무신사. 빅뱅·둘리는 넣지 않는다)
- 회사 이름이 곧 매장·상품 브랜드인 경우(예: 팝마트, 다이소, 올리브영)는 operator에만 두지 말고 brands에도 적는다
  (예: 팝마트가 강남에 국내 최대 매장을 엶 → brands=팝마트, operator=팝마트)
- 플랫폼 안의 전문관·프로그램·기획전 이름(예: ○○랩, ○○관)은 브랜드가 아니다. 그 플랫폼 이름을 적는다
- 기사에 나온 팝업을 여는 브랜드는 브랜드에 포함한다
- 단, 유통사·유통 채널 자체가 기사의 주인공이면(예: 롯데마트가 신메뉴 출시, 이마트가 신규점 개점) 그 이름을 브랜드에 넣는다
- 브랜드명은 기사 표기를 쓴다

시설명 규칙:
- 기사가 그 매장·시설에서 일어난 일(개점·폐점·이전·팝업·행사)을 직접 다루면 그 이름을 모두 쉼표로 적는다. 개수 제한은 없다
- 판매가 없는 행사(세미나·포럼·네트워킹·시상식·기념 행사·패션쇼)를 연 호텔·컨벤션·회의장·대관 공간은 적지 않고 district·location_type도 비운다.
  매장·쇼핑시설 안에서 연 행사는 그 매장·시설을 적는다 (예: 까르띠에 메종 청담의 연말 파티 → facility=까르띠에 메종 청담)
- 쇼핑몰·백화점·아울렛·상가 건물·테마파크처럼 입점한 건물이 있으면 건물 이름만 적는다 (예: 롯데캐슬플라자, 더현대 서울, 스타필드 하남).
  그 건물 안의 매장 이름(브랜드 + 지점)은 함께 적지 않는다
  예: 무신사 킥스가 파르나스몰 B1에 4호점 개점 → facility="파르나스몰" ("무신사 킥스 파르나스몰점, 파르나스몰"이 아님)
- 가두 매장이면 매장 이름을 적는다 (예: 까르띠에 메종 청담, W한남, 세터 아페로샵)
- 편집숍·플래그십 매장 안에서 연 팝업은 그 편집숍·플래그십 이름을 적는다 (예: 8DIVISION 명동, 분더샵 청담, W한남)
- 같은 건물이 여러 번 나오면 한 번만 적는다
- 위치를 설명하려고 언급한 다른 매장·건물("○○ 인근", "○○ 옆"), 실적 순위나 사례로만 언급한 매장은 적지 않는다
- 시설명은 상권과 별개로 판단한다. 상권을 비우는 기사라도 시설명은 적는다

장소 규칙:
- district는 기사가 특정 상권 하나에서 일어난 일을 다룰 때만 그 상권을 적는다. 회사 본사 위치나 기사 주제와 무관한 지명으로 정하지 않는다
- 여러 매장·시설이 나와도 모두 같은 상권이면 그 상권을 적는다. 상권이 서로 다르면 district와 location_type 모두 ""
- 상권 트렌드 기사는 그 기사가 다루는 상권을 적는다
- 온·오프라인 병행 기사라도 본문에 오프라인 장소가 구체적으로 나오면 그 상권을 적는다
- 본문에 오프라인 장소가 없으면(실적·인사·신제품·광고·온라인 기사 등) district와 location_type 모두 ""
- 해외에서 일어난 일이면 district는 "해외". 단 해외 온라인몰(티몰·아마존 등) 판매는 오프라인 장소가 아니므로 ""
- 상권 목록에 딱 맞는 곳이 없으면 가장 가까운 넓은 범주(기타 서울, 경기·인천, 부산, 기타 지방 등)를 고른다
- location_type은 district를 정할 수 있고 매장·행사 장소가 하나로 특정될 때만 채운다
  (예: 칸·파리 등 해외 여러 도시의 쇼룸 참가 → district=해외, location_type="")
- 입지 유형 정의 (목록의 이름만 쓴다):
  · 백화점: 백화점과 백화점 명품관 (더현대 서울, 롯데백화점 본점, 에비뉴엘 등)
  · 복합쇼핑몰: 오피스·호텔·영화관·전시장 등과 함께 개발된 대형 몰 (스타필드, 롯데월드몰·롯데월드타워, 타임스퀘어, 파르나스몰, 코엑스몰, IFC몰, 아이파크몰, 롯데몰)
  · 쇼핑몰: 그 밖의 쇼핑몰·상가·패션몰·역사 쇼핑몰 (롯데캐슬플라자, 두타몰, 해외 쇼핑몰).
    이케아 매장처럼 한 브랜드가 대형 건물 전체를 쓰는 매장도 가두가 아니라 쇼핑몰 (예: 이케아 강동점 → 쇼핑몰)
  · 아울렛: 프리미엄 아울렛·도심형 아울렛
  · 마트: 대형마트·창고형 할인점 (이마트, 롯데마트, 홈플러스, 코스트코). 마트 안에 연 매장도 마트
  · 가두: 입점 시설 없이 거리에 면한 매장·쇼룸·편집숍 (서순라길 쇼룸, 성수 플래그십 등)
  · 기타: 판매 시설이 아닌 곳에서 연 매장·행사 (갤러리, 전시장, 컨벤션, 문화센터, 리조트)
- 상권은 정했고 본문에 쇼핑몰·백화점·아울렛·마트 같은 입점 시설이 나오지 않는 오프라인 매장·행사 장소는 location_type을 "가두"로 적는다
  (단 이케아처럼 대형 건물 전체를 쓰는 단독 매장은 "쇼핑몰")
- 호텔·리조트·회사가 상품이나 사업을 소개하는 기사처럼 그 장소에서 일어난 일이 기사의 주제가 아니면 facility·district·location_type 모두 ""
  (예: 호텔이 K푸드 상품과 한강 레저 상품을 강화 → 모두 "")
- 상권은 같아도 매장·시설마다 입지 유형이 다르면 location_type만 ""
- 시설이 있는 곳의 상권으로 판단한다. 헷갈리기 쉬운 예:
  더현대 서울 → 여의도 / 타임스퀘어·신세계 영등포 → 영등포 / 스타필드 코엑스몰·현대백화점 무역센터점 → 삼성·코엑스
  롯데월드몰·롯데백화점 잠실점 → 잠실 / 신세계 강남점·센트럴시티·고투몰(고속터미널 일대) → 고속터미널 / 롯데백화점 본점·신세계 본점 → 명동
  광화문광장·세종대로·종로1가(교보문고 광화문점, 디타워 등) → 광화문 (종로3가·익선동·인사동은 종로·익선)
  도산공원·도산대로 일대 → 도산 / 압구정로데오역 일대 → 압구정로데오 / 청담 명품거리 → 청담
  신사동 가로수길과 세로수길은 서로 다른 상권으로 구분한다 / 성수동·서울숲·연무장길 → 성수
  더현대 대구 → 대구 / 스타필드 하남·고양·수원, 현대백화점 판교점 → 경기·인천

세부 유형 규칙 (group=제품·서비스·마케팅·행사일 때만. 기사의 핵심 하나만 고른다):
- 제품: 새 상품이 핵심. 신제품·신메뉴, 협업 상품·컬렉션, 한정판, 새 브랜드·상품 라인 론칭, 상품 리뉴얼, 특정 상품의 판매 호조·완판
- 서비스: 고객이 쓰는 새 기능·제도. AI 추천·검색·쇼핑 에이전트, 앱·온라인몰 개편, 멤버십·리워드·포인트, 결제·배송·예약 서비스,
  배달 앱 서비스·요금 정책, 상품권·기프트카드 같은 구매 수단, 외부 플랫폼과의 서비스 연동·제휴
- 마케팅: 브랜드를 알리는 활동. 광고·캠페인 영상, 화보·룩북·코디 제안(새 상품 출시가 핵심이면 제품), 모델·앰배서더 기용, PPL·후원, 브랜드 콘텐츠,
  매장 외관·내부의 연말 장식·크리스마스 연출 같은 일시적인 연출
- 행사: 기간·장소가 정해진 이벤트. 세일·할인 프로모션·기획전, 블랙프라이데이·광군제 같은 쇼핑 행사와 그 매출 실적,
  체험 행사·클래스·워크숍·파티·전시·패션쇼·공연, 팝업 운영 결과(방문객·매출), 쇼핑몰의 기간 한정 시즌 마켓
- 섞여 있으면 제목과 첫 문단이 무엇을 전하는지로 정한다.
  예: 협업 컬렉션 출시와 함께 캠페인을 공개 → 제품 / 연말 할인 프로모션을 연다 → 행사 / 앰배서더를 발탁하고 캠페인을 전개 → 마케팅
  / 매장을 크리스마스 테마로 꾸미고 프로모션 진행 → 장식이 핵심이면 마케팅, 할인·사은품이 핵심이면 행사
  / 아마존 블프 매출 2배 → 행사 / 출시 50일 만에 88% 판매 → 제품 / AI 쇼핑 에이전트와 연동 → 서비스

요약 규칙:
- 공간 전략 기사는 무엇을 도입했는지(설비, 공간 구성 등)를 요약에 포함한다
- 행사·실적 기사라도 본문에 매장별·입지별 성과 수치가 있으면 가장 두드러진 것을 요약에 포함한다
- 기사에 없는 정보는 추측하지 않는다

상권 목록:
{districts}

입지 유형 목록:
{loc_types}

매장 변동 목록:
{changes}

사용 가능한 그룹 이름:
{groups}

최근 기사 목록 (이미 시트에 있는 기사. duplicate_of 판단에만 쓴다):
{recent}

기사:
{articles}
"""


# 이번 실행에서 일일 한도가 끝났거나 쓸 수 없는 모델. 다시 시도하지 않는다.
EXHAUSTED = set()
# 모델별 혼잡(503) 횟수
BUSY = {}
# 한 모델이 이번 실행에서 이 횟수만큼 혼잡하면 더 쓰지 않는다
BUSY_LIMIT = 3
# Lite 요청 사이 대기(초). Lite 분당 한도는 15회라 5초 간격(분당 12회)이면 걸리지 않는다
LITE_INTERVAL = 5
# 후보 모델이 모두 혼잡할 때 다음 바퀴 전 대기(초). 선별(Lite)용
BUSY_WAIT = 60
BUSY_ROUNDS = 2   # 선별: 후보가 모두 혼잡(503)하면 BUSY_WAIT초 쉬고 한 바퀴 더
# 분류(Flash)는 503이 나면 길고 드물게 다시 시도한다 (12/4).
# 503은 Google 서버가 순간적으로 요청을 다 못 받아서 나는 것이라, 1~2분 안에 몇 번 더 보내도 소용이 없고
# 실패한 요청도 하루 한도(Flash 20회)에서 깎인다. 그래서 5·10·20·30분을 기다리며 매번 모델 하나에 1회씩만 보낸다.
# 이렇게 해도 안 되면 이번 실행의 분류는 멈추고 남은 기사는 보류로 넘긴다 (다음 예약 실행이 다시 분류).
CLASSIFY_BUSY_WAITS = [5 * 60, 10 * 60, 20 * 60, 30 * 60]
# 한 실행에서 분류 혼잡으로 기다리는 시간의 합계 상한(초). 넘으면 더 기다리지 않는다
CLASSIFY_BUSY_BUDGET = 75 * 60
CLASSIFY_WAITED = 0       # 이번 실행에서 분류 혼잡으로 이미 기다린 시간(초)
CLASSIFY_STALLED = False  # 긴 재시도까지 모두 실패하면 True. 남은 묶음은 바로 보류

# 정식 모델 이름만 쓴다. omni·preview·image 같은 변형은 무료 한도가 없거나 용도가 달라 제외
# 'Gemini 3 Flash'처럼 API 이름에 -preview가 붙은 Flash도 후보에 넣되, 정식 모델 뒤에 둔다
FLASH_NAME = re.compile(r"^gemini-(\d+(?:\.\d+)?)-flash(-preview)?$")
LITE_NAME = re.compile(r"^gemini-(\d+(?:\.\d+)?)-flash-lite$")
# 다른 모델의 별칭이라 한도를 같이 쓰는 이름. 후보에서 뺀다 (별칭으로 다시 요청하면 같은 한도만 한 번 더 깎인다)
MODEL_ALIASES = {"gemini-3.7-flash": "gemini-3.8-flash", "gemini-3.5-flash": "gemini-3.6-flash"}
# 목록에는 보이지만 이 키(신규 사용자)로는 404가 나는 모델. 후보에서 뺀다 (12/3 로그: "no longer available to new users")
UNAVAILABLE_MODELS = {"gemini-2.5-flash"}


def pick_models(client):
    """이 API 키로 쓸 수 있는 모델을 조회해 용도별 후보 목록 두 개를 돌려준다. 최신 버전부터.
    - 선별용: Flash Lite만 (하루 한도가 넉넉함. Flash 한도는 분류에 남겨 둔다)
    - 분류용: Flash만 (Lite는 분류 규칙을 잘 지키지 못해 쓰지 않는다)"""
    if GEMINI_MODEL:
        return [GEMINI_MODEL], [GEMINI_MODEL]
    lite, full, seen = [], [], []
    for m in client.models.list():
        name = m.name.replace("models/", "")
        actions = getattr(m, "supported_actions", None) or []
        if "flash" in name:
            seen.append(name)
        if actions and "generateContent" not in actions:
            continue
        if name in MODEL_ALIASES or name in UNAVAILABLE_MODELS:
            continue
        if (v := FLASH_NAME.match(name)):
            full.append(((v[2] is None, float(v[1])), name))
        elif (v := LITE_NAME.match(name)):
            lite.append((float(v[1]), name))
    lite = [n for _, n in sorted(lite, reverse=True)]
    full = [n for _, n in sorted(full, reverse=True)]
    print(f"[모델 목록] 이 키로 보이는 Flash 계열 전체: {sorted(seen)}")
    # 선별·팝가 정리는 Lite만 쓴다. Lite가 분당 한도(15회)에 걸렸을 때 Flash로 넘어가면
    # 분류에 쓸 Flash 하루 한도(20회)를 깎아 먹는다 (12/2 팝가 정리에서 실제로 3.8 Flash를 씀)
    screen_models = lite or full
    print(f"[모델 후보] 선별용 {screen_models} / 분류용 {full}")
    return screen_models, full


def retry_seconds(msg):
    """429 오류 메시지에 적힌 재시도 대기 시간(초). 없으면 60초."""
    m = re.search(r"retry(?:Delay)?\D{0,10}(\d+(?:\.\d+)?)\s*s", msg, re.I)
    return min(int(float(m[1])) + 3, 90) if m else 60


def try_model(client, model, prompt, label, busy_limit=True):
    """모델 하나에 요청한다. 성공하면 JSON 답, 실패하면 None과 실패 종류("busy" 또는 "other").
    busy_limit=False면 혼잡이 반복돼도 모델을 빼지 않는다 (분류의 긴 재시도에서 씀)."""
    for attempt in range(2):
        try:
            resp = client.models.generate_content(
                model=model,
                contents=prompt,
                config={"response_mime_type": "application/json"},
            )
            return json.loads(resp.text), None
        except Exception as e:
            msg = str(e)
            if "429" in msg or "RESOURCE_EXHAUSTED" in msg:
                # 어떤 한도에 걸렸는지 알 수 있도록 429는 메시지 전체를 남긴다
                print(f"[AI 오류] {label} {model} {attempt + 1}회차 (한도 초과): {msg}")
                if "PerDay" in msg or "limit: 0" in msg or attempt == 1:
                    # 3.7 Flash가 3.8 Flash의 별칭인 것처럼, 부른 이름과 한도가 걸린 모델이 다를 수 있다.
                    # 메시지에 적힌 모델도 함께 빼서 한도가 끝난 모델에 헛요청을 보내지 않는다.
                    named = set(re.findall(r"model[\"':\s]+(gemini-[\w.\-]+)", msg))
                    for m in {model} | named:
                        if m not in EXHAUSTED:
                            EXHAUSTED.add(m)
                            print(f"[한도 소진] {m}: 이번 실행에서는 더 쓰지 않음")
                    return None, "other"
                wait = retry_seconds(msg)
                print(f"[대기] 분당 한도로 보고 {wait}초 기다린 뒤 다시 시도")
                time.sleep(wait)
                continue
            print(f"[AI 오류] {label} {model} {attempt + 1}회차: {msg[:200]}")
            if any(c in msg for c in ("404", "403", "NOT_FOUND", "PERMISSION_DENIED")):
                EXHAUSTED.add(model)
                return None, "other"
            if any(c in msg for c in ("503", "UNAVAILABLE")):
                BUSY[model] = BUSY.get(model, 0) + 1
                if busy_limit and BUSY[model] >= BUSY_LIMIT:
                    EXHAUSTED.add(model)
                    print(f"[혼잡 제외] {model}: {BUSY_LIMIT}번 혼잡해 이번 실행에서는 더 쓰지 않음")
                return None, "busy"
            time.sleep(15)  # 응답 형식 오류 등 일시적 오류는 잠시 쉬고 한 번 더
    return None, "other"


def ask_ai(client, models, prompt, label, long_wait=False):
    """Gemini에게 지시문을 보내고 (JSON 답, 사용한 모델)을 돌려준다. 모두 실패하면 (None, None).
    - 후보 모델을 순서대로 시도한다
    - 일일 한도 초과·모델 없음: 이번 실행에서 그 모델 제외 / 분당 한도: 기다렸다가 같은 모델로 한 번 더
    - 혼잡(503), 선별: 다음 모델로. 한 바퀴 동안 모두 혼잡했으면 잠시 기다렸다가 한 바퀴 더 돈다
    - 혼잡(503), 분류(long_wait=True): 한 바퀴가 모두 혼잡하면 CLASSIFY_BUSY_WAITS만큼 기다리며
      매번 모델 하나에만 1회 보낸다 (모델을 번갈아 씀). 끝까지 안 되면 CLASSIFY_STALLED를 켠다
    성공한 모델이 맨 앞에 오도록 순서를 바꿔, 다음 요청도 그 모델부터 쓴다."""
    global CLASSIFY_WAITED, CLASSIFY_STALLED

    def success(model, data):
        print(f"[{label}] {model}: 응답 {len(data)}건")
        models.remove(model)
        models.insert(0, model)
        return data, model

    if long_wait:
        any_busy = False
        for model in list(models):
            if model in EXHAUSTED:
                continue
            data, fail = try_model(client, model, prompt, label, busy_limit=False)
            if fail is None:
                return success(model, data)
            any_busy = any_busy or fail == "busy"
        if not any_busy:
            return None, None
        for n, wait in enumerate(CLASSIFY_BUSY_WAITS):
            alive = [m for m in models if m not in EXHAUSTED]
            if not alive:
                return None, None
            if CLASSIFY_WAITED + wait > CLASSIFY_BUSY_BUDGET:
                break
            model = alive[n % len(alive)]
            print(f"[대기] 분류 모델이 모두 혼잡. {wait // 60}분 기다린 뒤 {model}로 1회 다시 시도 "
                  f"(이번 실행 누적 대기 {(CLASSIFY_WAITED + wait) // 60}분)")
            time.sleep(wait)
            CLASSIFY_WAITED += wait
            data, fail = try_model(client, model, prompt, label, busy_limit=False)
            if fail is None:
                return success(model, data)
        CLASSIFY_STALLED = True
        print("[분류 중단] 긴 재시도까지 모두 혼잡. 남은 기사는 보류하고 다음 예약 실행에서 다시 분류")
        return None, None

    for round_no in range(BUSY_ROUNDS):
        any_busy = False
        for model in list(models):
            if model in EXHAUSTED:
                continue
            data, fail = try_model(client, model, prompt, label)
            if fail is None:
                return success(model, data)
            any_busy = any_busy or fail == "busy"
        if not any_busy or round_no == BUSY_ROUNDS - 1:
            break
        print(f"[대기] 후보 모델이 모두 혼잡해 {BUSY_WAIT}초 기다린 뒤 한 바퀴 더 시도")
        time.sleep(BUSY_WAIT)
    return None, None


def screen(client, models, items, prompt=None):
    """1단계: 키워드에 걸리지 않은 기사를 AI가 제목과 RSS 요약만 보고 1차 선별한다.
    포함할 기사의 번호 집합을 돌려준다. AI가 실패하면 빈 집합(다음 실행 때 다시 선별).
    prompt를 주면 그 기준으로 고른다 (리징 기준 매체는 LM_SCREEN_PROMPT, 12/18)."""
    prompt = prompt or SCREEN_PROMPT
    keep = set()
    for start in range(0, len(items), SCREEN_BATCH):
        batch = items[start:start + SCREEN_BATCH]
        lines = [f"[{i}] 제목: {it['title']} / 요약: {it['summary'][:150]}" for i, it in enumerate(batch)]
        data, _ = ask_ai(client, models, prompt.format(articles="\n".join(lines)), "1차 선별")
        if isinstance(data, list):
            keep |= {start + i for i in data if isinstance(i, int) and 0 <= i < len(batch)}
        time.sleep(LITE_INTERVAL)
    return keep


def classify(client, models, items, groups, districts, loc_types, changes, recent):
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
        articles="\n\n".join(lines),
        recent="\n".join(recent) or "(없음)",
    )
    data, model = ask_ai(client, models, prompt, "AI 분류", long_wait=True)
    if not isinstance(data, list):
        return {}, None
    out = {}
    for d in data:
        if isinstance(d, dict) and str(d.get("idx", "")).strip().isdigit():
            out[int(str(d["idx"]).strip())] = d   # 모델에 따라 번호를 "0"처럼 글자로 돌려준다 (12/3 3.6 Flash)
    if len(out) < len(items):
        print(f"[AI 분류] {model}: {len(items)}건 중 {len(out)}건만 번호를 읽음 (나머지는 보류)")
    return out, model


# 2차 중복 확인 (12/17 사용자 요청). 분류 때 AI가 중복을 놓친 기사를 한 번 더 거른다.
# 12/16 키크×대한항공 필로우디 기사가 테넌트뉴스(제목에 '키크' 없음)·패션비즈 두 건으로 들어간 사례.
# 코드가 '이번에 넣을 기사'와 '그보다 먼저 있던 기사(최근 7일 시트 기사 + 이번 실행에서 먼저 넣은 기사)' 중
# 브랜드가 하나라도 겹치는 쌍만 골라, AI에게 같은 사건인지만 다시 묻는다. 같은 사건이면 나중 기사를 뺀다.
DUP_CHECK_MAX_PAIRS = 60   # AI 요청 한 번에 보내는 쌍 수 (한 실행에 보통 1~2회)

DUP_CHECK_PROMPT = """아래는 브랜드가 겹치는 리테일 기사 쌍 목록이다. 각 쌍의 A와 B가 '같은 사건'을 다루는지 판단한다.

같은 사건이란 같은 브랜드·시설의 같은 매장 개점, 같은 팝업, 같은 신상품·협업 출시, 같은 발표(실적·인수·사명 변경 등), 같은 행사·캠페인을 말한다.
- 매체·제목·표현이 달라도, 한쪽 제목에 브랜드 이름이 없어도 내용이 같은 사건이면 같은 사건이다
  (예: "항공·여행 B2B 파트너십…패션과 모빌리티의 이색 동맹"과 "키크, 대한항공 마일리지 몰 공식 입점 · 한정판 필로우디 출시"는 요약이 같은 협업 상품이므로 같은 사건)
- 흥행 수치를 다르게 쓴 같은 팝업·같은 실적 발표도 같은 사건이다
- 팝업·행사·제품의 오픈(예정)·출시 기사와, 끝난 뒤 성과(매출·방문객·거래액)를 전하는 기사는 다른 사건이다
- 같은 브랜드라도 상품·행사·매장·발표가 다르면 다른 사건이다 (예: 이마트 창립 할인전과 이마트 스탬프 리워드 도입)
- 애매하면 다른 사건으로 본다

같은 사건인 쌍의 번호만 JSON 배열로 답한다. 예: [0, 3]. 없으면 [].

기사 쌍:
{pairs}
"""


def brand_keys(brands):
    """브랜드 칸(쉼표 구분)을 비교용 글자로. 띄어쓰기·기호·대소문자 차이를 무시한다."""
    return {k for k in (facility_key(b) for b in str(brands or "").split(",")) if len(k) >= 2}


def second_dup_check(client, models, entries):
    """entries: (게재일, 제목, 브랜드, 요약, 이번 실행 rows 번호 또는 None) 목록. 시트 기사 뒤에 이번 실행 기사가 들어간 순서.
    {중복인 rows 번호: 먼저 있던 기사 제목}을 돌려준다. AI가 실패하면 빈 결과(기사는 그대로 둔다)."""
    pairs = []
    for k, (_, _, brands, _, row_no) in enumerate(entries):
        if row_no is None:
            continue
        keys = brand_keys(brands)
        if not keys:
            continue
        for m, other in enumerate(entries):
            if m == k or (other[4] is not None and other[4] >= row_no):
                continue      # 자기 자신, 이번 실행에서 나중에 넣은 기사와는 비교하지 않는다
            if keys & brand_keys(other[2]):
                pairs.append((k, m))
    print(f"[2차 중복 확인] 브랜드가 겹치는 쌍 {len(pairs)}개")
    found = {}
    line = lambda e: f"{e[0]} | {e[1]} | 브랜드: {e[2] or '-'} | 요약: {e[3][:80]}"
    for start in range(0, len(pairs), DUP_CHECK_MAX_PAIRS):
        if CLASSIFY_STALLED or all(m in EXHAUSTED for m in models):
            print("[2차 중복 확인] 분류 모델을 쓸 수 없어 건너뜀 (기사는 그대로 둠)")
            break
        chunk = pairs[start:start + DUP_CHECK_MAX_PAIRS]
        text = "\n".join(f"[{n}]\nA: {line(entries[m])}\nB: {line(entries[k])}" for n, (k, m) in enumerate(chunk))
        data, _ = ask_ai(client, models, DUP_CHECK_PROMPT.format(pairs=text), "2차 중복 확인")
        if not isinstance(data, list):
            print("[2차 중복 확인] AI 응답 실패, 이 묶음은 건너뜀 (기사는 그대로 둠)")
            continue
        for n in data:
            n = int(n) if str(n).strip().isdigit() else -1
            if 0 <= n < len(chunk):
                k, m = chunk[n]
                found.setdefault(entries[k][4], entries[m][1])
        time.sleep(CLASSIFY_INTERVAL)
    return found


# ---------------------------------------------------------------
# 3. 시트
# ---------------------------------------------------------------
def hyperlink(url, title):
    """제목 칸에 넣을 링크 수식. 제목 속 큰따옴표는 수식이 깨지지 않게 두 번 쓴다."""
    return f'=HYPERLINK("{url.replace(chr(34), "%22")}", "{title.replace(chr(34), chr(34) * 2)}")'


# 표준 시설명 표 (코드표 '표준 시설명'·'시설 별칭' 열에서 실행마다 읽는다). [(정규화한 별칭, 표준 이름)], 긴 별칭부터
FACILITY_ALIASES = []
# 코드표 상권 목록 (실행마다 main()에서 채운다). 팝가 시설명이 상권 이름뿐인지 볼 때 쓴다
DISTRICT_NAMES = []
# 표준 시설의 상권 (코드표 '시설 상권' 열). {표준 이름: 상권}. 팝가 상권을 시설 기준으로 고정할 때 쓴다
FACILITY_DISTRICT = {}
# 표준 시설의 입지 유형 (코드표 '시설 입지 유형' 열). {표준 이름: 입지 유형}. 같은 시설이 기사마다 다른 입지 유형으로 들어가는 것을 막는다
FACILITY_LOC = {}


def facility_key(name):
    """시설명 비교용: 띄어쓰기·기호를 지우고 영문 대문자로, PLAZA는 플라자로"""
    s = re.sub(r"[\s·\-_().,&]", "", str(name or "")).upper()
    return s.replace("PLAZA", "플라자")


def load_facility_aliases(code_ws):
    """코드표의 '표준 시설명'(표준 이름)과 '시설 별칭'(쉼표 구분) 열을 읽는다. 표준 이름 자체도 별칭으로 본다."""
    header = code_ws.row_values(1)
    if "표준 시설명" not in header:
        return
    names = code_ws.col_values(header.index("표준 시설명") + 1)[1:]
    aliases = code_ws.col_values(header.index("시설 별칭") + 1)[1:] if "시설 별칭" in header else []
    districts = code_ws.col_values(header.index("시설 상권") + 1)[1:] if "시설 상권" in header else []
    locs = code_ws.col_values(header.index("시설 입지 유형") + 1)[1:] if "시설 입지 유형" in header else []
    pairs = []
    FACILITY_DISTRICT.clear()
    FACILITY_LOC.clear()
    for k, std in enumerate(names):
        std = std.strip()
        if not std:
            continue
        for a in [std] + (aliases[k].split(",") if k < len(aliases) else []):
            if facility_key(a):
                pairs.append((facility_key(a), std))
        if k < len(districts) and districts[k].strip():
            FACILITY_DISTRICT[std] = districts[k].strip()
        if k < len(locs) and locs[k].strip():
            FACILITY_LOC[std] = locs[k].strip()
    FACILITY_ALIASES[:] = sorted(pairs, key=lambda p: -len(p[0]))
    print(f"[시설명] 표준 시설명 {len(set(s for _, s in pairs))}개, 별칭 {len(pairs)}개, 상권 지정 {len(FACILITY_DISTRICT)}개, 입지 유형 지정 {len(FACILITY_LOC)}개 읽음")


# 브랜드 표기 통일 (12/18). 코드표 '표준 브랜드명'·'브랜드 별칭' 열에서 실행마다 읽는다.
# {비교용 글자: 표준 이름}. 비교용 글자는 facility_key와 같아서 띄어쓰기·기호·대소문자만 다른 표기는
# 표준 이름 한 줄만 적어 두면 별칭 없이도 맞춰진다 (예: '마리떼프랑소와저버' → '마리떼 프랑소와 저버').
# 한글·영문처럼 글자가 다른 표기는 별칭 칸에 적는다 (예: 표준 '에이피엘비', 별칭 'APLB')
BRAND_ALIASES = {}


def load_brand_aliases(code_ws):
    """코드표의 '표준 브랜드명'(표준 이름)과 '브랜드 별칭'(쉼표 구분) 열을 읽는다."""
    header = code_ws.row_values(1)
    BRAND_ALIASES.clear()
    if "표준 브랜드명" not in header:
        return
    names = code_ws.col_values(header.index("표준 브랜드명") + 1)[1:]
    aliases = code_ws.col_values(header.index("브랜드 별칭") + 1)[1:] if "브랜드 별칭" in header else []
    for k, std in enumerate(names):
        std = std.strip()
        if not std:
            continue
        for a in [std] + (aliases[k].split(",") if k < len(aliases) else []):
            if facility_key(a):
                BRAND_ALIASES[facility_key(a)] = std
    print(f"[브랜드] 표준 브랜드명 {len(set(BRAND_ALIASES.values()))}개 (별칭 포함 {len(BRAND_ALIASES)}개 표기)")


def std_brands(brands):
    """브랜드 칸(쉼표 구분)의 각 이름을 표준 브랜드명으로 바꾸고 같은 이름은 한 번만 남긴다. 표에 없으면 그대로."""
    out = []
    for b in str(brands or "").split(","):
        b = b.strip()
        b = BRAND_ALIASES.get(facility_key(b), b) if b else b
        if b and b not in out:
            out.append(b)
    return ", ".join(out)


def brand_variant_candidates(brand_cells):
    """띄어쓰기·기호·대소문자만 다른 브랜드 표기 묶음을 찾는다 (12/18).
    [(표준으로 삼을 표기, [다른 표기들])]. 표준은 시트에서 가장 많이 쓰인 표기, 같으면 띄어쓰기가 있는(긴) 표기, 그다음 가나다순."""
    seen = {}
    for cell in brand_cells:
        for b in str(cell or "").split(","):
            b = b.strip()
            if b:
                seen.setdefault(facility_key(b), Counter())[b] += 1
    groups = []
    for cnt in seen.values():
        if len(cnt) > 1:
            names = sorted(cnt, key=lambda n: (-cnt[n], -len(n), n))
            groups.append((names[0], names[1:]))
    return groups


def register_brand_variants(code_ws, groups):
    """띄어쓰기 차이 묶음을 코드표 '표준 브랜드명'·'브랜드 별칭' 끝에 자동으로 더하고 BRAND_ALIASES에도 넣는다 (12/18 사용자 결정).
    '브랜드 등록' 열에 '자동 날짜'를 적어 사람이 넣은 줄과 구분한다. 글자가 다른 표기(한글↔영문)는 사람이 직접 넣는다."""
    header = code_ws.row_values(1)
    if "표준 브랜드명" not in header or "브랜드 별칭" not in header:
        print("[브랜드] 코드표에 '표준 브랜드명'·'브랜드 별칭' 열이 없어 자동 등록을 건너뜀")
        return
    c_std = header.index("표준 브랜드명") + 1
    c_src = header.index("브랜드 등록") + 1 if "브랜드 등록" in header else None
    first = len(code_ws.col_values(c_std)) + 1
    today = datetime.now(KST).strftime("%m/%d")
    rows = [[std, ", ".join(others)] + ([f"자동 {today}"] if c_src else []) for std, others in groups]
    last_col = chr(ord("A") + c_std - 1 + len(rows[0]) - 1)
    code_ws.update(values=rows, range_name=f"{chr(ord('A') + c_std - 1)}{first}:{last_col}{first + len(rows) - 1}",
                   value_input_option="RAW")
    for std, others in groups:
        for a in [std] + others:
            BRAND_ALIASES[facility_key(a)] = std
    print(f"[브랜드] 띄어쓰기 차이 {len(groups)}묶음 코드표에 자동 등록: "
          + " / ".join(f"{std} ← {', '.join(others)}" for std, others in groups))


def std_facility(name):
    """표준 시설명 표에서 이 이름(으로 시작하는 별칭)을 찾아 표준 이름으로 바꾼다. 없으면 그대로.
    예: '용산 아이파크몰 리빙파크' → '용산 아이파크몰', 'AK PLAZA 홍대' → 'AK플라자 홍대점'"""
    key = facility_key(name)
    for alias, std in FACILITY_ALIASES:
        if key.startswith(alias):
            return std
    return (name or "").strip()


def clean_facility(facility):
    """시설명은 기사가 직접 다루는 매장·시설을 모두 쉼표로 적는다. 같은 이름은 한 번만 남긴다.
    표준 시설명 표에 있는 시설은 표준 이름으로 바꾼다."""
    seen = []
    for f in re.split(r",| 및 ", facility or ""):
        f = std_facility(f.strip())
        if f and f not in seen:
            seen.append(f)
    # 건물 안 매장 이름은 건물 이름과 함께 적지 않는다 (12/3: '무신사 킥스 파르나스몰점, 파르나스몰' → '파르나스몰').
    # 다른 시설명을 품고 '점'으로 끝나는 이름을 그 건물 안의 매장으로 본다
    keys = [facility_key(f) for f in seen]
    seen = [f for f, k in zip(seen, keys)
            if not (k.endswith("점") and any(o != k and o in k for o in keys))]
    return ", ".join(seen)


def clean_brands(brands, facility):
    """AI가 지시를 어기고 넣은 시설명·입점 장소를 브랜드에서 한 번 더 걸러 낸다.
    입점 장소는 기사에 시설명이 있을 때만 걸러 낸다. 시설명이 없는 기사에서
    '롯데마트', '이마트'처럼 유통사 자체가 주인공인 경우는 브랜드로 남긴다.
    시설명에 브랜드명이 들어 있어도(예: 시설명 '까르띠에 메종 청담', 브랜드 '까르띠에') 브랜드는 지우지 않는다."""
    places = ("백화점", "쇼핑몰", "아울렛", "스타필드", "타임스퀘어", "더현대", "롯데월드몰", "아이파크몰", "코엑스몰", "마트")
    facilities = [f.strip() for f in (facility or "").split(",") if f.strip()]
    kept = []
    for b in [x.strip() for x in (brands or "").split(",") if x.strip()]:
        if b in facilities:
            continue                 # 시설명과 똑같은 이름이 브랜드에 들어간 경우
        if facilities and any(p in b for p in places):
            continue                 # 입점 장소(백화점·몰 등) 이름
        kept.append(b)
    return std_brands(", ".join(kept))


def facility_place(facility, district, loc_type):
    """시설명이 표준 시설 하나뿐이면 코드표에 지정한 상권·입지 유형으로 맞춘다 (지정이 없는 칸은 AI 값 유지).
    시설이 여러 개면 상권·입지 유형 규칙(하나일 때만 적음)이 따로 있으므로 건드리지 않는다."""
    facs = [f.strip() for f in (facility or "").split(",") if f.strip()]
    if len(facs) == 1:
        district = FACILITY_DISTRICT.get(facs[0], district)
        loc_type = FACILITY_LOC.get(facs[0], loc_type)
    # 이름으로 입지 유형이 정해지는 대형 단독 매장 (코드표에 아직 없는 새 지점 대비)
    if district and facs and all(facility_key(f).startswith(BIG_BOX_PREFIXES) for f in facs):
        loc_type = BIG_BOX_LOC
    return district, loc_type


# 이케아처럼 건물 전체를 혼자 쓰는 대형 매장은 '입점 시설이 없으면 가두' 규칙에 걸려 가두로 들어갔다
# (12/16 이케아 강동점). 사용자 결정(12/17): 로드샵이 아니라 쇼핑몰로 본다.
# 알려진 지점은 코드표 '표준 시설명'에도 등록했고, 여기서는 시설명이 이 글자로 시작하면 새 지점도 맞춘다
BIG_BOX_PREFIXES = ("이케아", "IKEA")
BIG_BOX_LOC = "쇼핑몰"


# 물리적 매장 변화 우선 규칙(12/15)에서 빠지는 그룹: 흐름 분석, 해외 매장, 해외 브랜드의 국내 진입.
# (시설 MD 개편은 12/15 공간 전략으로 합치며 예외에서 뺐다. 몰 개편 기사도 새 매장 입점이 주요 소식이면 개점·출점)
# 국내 진출: 해외 브랜드의 국내 첫 매장은 국내 진출이 우선(12/15 사용자 결정). 첫 매장인지는 AI가 본문으로 판단한다
STORE_PRIORITY_EXEMPT = ("트렌드", "해외 진출", "국내 진출")


def fix_rules(group, change, district, loc_type):
    """프롬프트 규칙 중 AI가 자주 어기는 것을 코드로 한 번 더 맞춘다."""
    if group == "팝업" and change in ("", "출점"):
        change = "팝업"          # 팝업은 출점이 아니라 '팝업'으로 기록한다
    # 국내 매장이 생기거나 없어진 기사는 그 탭 하나에 둔다 (기사 하나 = 그룹 탭 하나, 12/15)
    if district != "해외" and group not in STORE_PRIORITY_EXEMPT:
        if change in ("출점", "이전"):
            group = "개점·출점"
        elif change == "폐점":
            group = "폐점·퇴점"
    # 해외 매장: 여는 것은 해외 진출, 닫는 것은 폐점·퇴점
    # (12/15 사용자: 해외 진출은 국내 브랜드가 해외로 나가 매장을 여는 것만. 롯데면세점 괌 공항점 영업 종료는 폐점·퇴점)
    if district == "해외":
        if group == "개점·출점":
            group = "해외 진출"
        elif change == "폐점" and group == "해외 진출":
            group = "폐점·퇴점"
    if not district:
        loc_type = ""            # 상권을 정할 수 없으면 입지 유형도 비운다
    return group, change, loc_type


def sheet_date(value):
    """시트에서 읽은 게재일. '2026-12-01' 문자열이나 날짜 일련번호(46357 등) 모두 받는다."""
    s = str(value).strip()
    if re.fullmatch(r"\d+(\.\d+)?", s):
        return (datetime(1899, 12, 30) + timedelta(days=float(s))).date()
    return to_kst_date(s)


def formula_title(cell):
    """=HYPERLINK("주소", "제목") 수식에서 (주소, 제목)을 꺼낸다."""
    m = re.match(r'=HYPERLINK\("([^"]+)",\s*"((?:[^"]|"")*)"\)', str(cell))
    return (m[1], m[2].replace('""', '"')) if m else (None, str(cell))


def recent_line(label, date, title, brands, summary):
    """중복 판단용 '최근 기사 목록'의 한 줄."""
    return f"{label} | {date} | {title} | 브랜드: {brands or '-'} | {summary[:70]}"


def exclude_sheet(sh):
    """'제외 기록' 탭을 열고, 없으면 만든다."""
    try:
        return sh.worksheet(EXCLUDE_TAB)
    except gspread.WorksheetNotFound:
        ws = sh.add_worksheet(title=EXCLUDE_TAB, rows=2000, cols=len(EXCLUDE_COLUMNS))
        ws.append_row(EXCLUDE_COLUMNS)
        return ws


def open_sheet():
    creds = json.loads(os.environ["GCP_SA_KEY"])
    gc = gspread.service_account_from_dict(creds)
    return gc.open_by_key(SHEET_ID)


# ---------------------------------------------------------------
# 4. 팝가 (팝업 일정)
# ---------------------------------------------------------------
# 팝가(popga.co.kr)의 팝업을 '팝업(팝가)' 탭에 쌓는다. 팝업만, 전국, 전체 카테고리.
# 팝가의 목록 데이터 주소(/api/...)는 해외 서버(GitHub)에서 403으로 막혀 있어 쓰지 않는다 (12/2 확인).
# 대신 누구나 볼 수 있는 공개 페이지만 읽는다:
#   1) 검색엔진용 사이트맵(/sitemap/2.xml)에서 지난번 이후 새로 생긴 상세 페이지 번호를 찾고
#   2) 새 번호의 상세 페이지(/popup/번호)를 열어 팝업(STORE)만 골라 제목·카테고리·주소·상세 위치·기간을 옮긴다
#      (공연·전시도 같은 번호 체계라 열어 봐야 구분된다)
# 마지막으로 확인한 번호는 '코드표' 탭의 '팝가 기록' 칸에 적어 둔다 (popga_cells).
POPGA_TAB = "팝업(팝가)"
# '팝업(팝가)' 탭 열 순서 (A~O). N(운영 일수)·O(상태)는 행마다 수식을 넣는다 (popga_formulas).
# '등록일'(12/14 추가)은 팝가 사이트에 팝업이 올라온 날(팝가 데이터의 createdAt, 한국 시간)이다. 우리 시트에 들어온 날이 아니다.
# 머리글 한 칸의 ARRAYFORMULA로 계산하면 엑셀로 내려받을 때 수식이 지워져서 행별 수식으로 바꿨다.
# '지역'은 주소의 시도 + 시·군·구(예: 서울 성동구, 경기 수원시 팔달구). '팝업 지역별' 탭이 이 값으로 묶어 보여 준다 (12/3 추가)
POPGA_COLUMNS = ["등록일", "팝업명", "브랜드", "소개", "카테고리(원본)", "패션", "시설명", "층", "상권", "지역", "주소", "시작일", "종료일"]


def popga_formulas(r):
    """r행의 운영 일수·상태 수식 (구글 시트와 엑셀 모두에서 동작)"""
    s, e = f"${popga_col('시작일')}{r}", f"${popga_col('종료일')}{r}"
    n = f"${popga_col('팝업명')}{r}"
    return [f'=IF(OR({n}="",{s}="",{e}=""),"",{e}-{s}+1)',
            f'=IF(OR({n}="",{s}=""),"",IF(TODAY()<{s},"운영예정",IF(OR({e}="",TODAY()<={e}),"운영중","운영종료")))']


def popga_created(d):
    """팝가 데이터의 createdAt('2026-12-10 13:32:26', 한국 시간)에서 날짜만. 없으면 빈칸"""
    m = re.match(r"\d{4}-\d{2}-\d{2}", str((d or {}).get("createdAt") or ""))
    return m.group(0) if m else ""


def popga_col(name):
    """'팝업(팝가)' 탭에서 그 열의 문자 (예: '시작일' → 'J')"""
    return chr(ord("A") + POPGA_COLUMNS.index(name))
POPGA_SITEMAP = "https://popga.co.kr/sitemap/2.xml"
POPGA_PAGE = "https://popga.co.kr/popup/{id}"
# 코드표의 팝가 기록 칸. 머리글이 '팝가 기록'인 열의 오른쪽 열('값')에서 2행이 마지막 확인 번호,
# 3행이 처음 채울 번호 목록(쉼표 구분, 다 넣으면 코드가 비운다). 12/3 코드표 정리 때 위치 대신 머리글로 찾게 바꿨다
POPGA_STATE_HEADER = "팝가 기록"


def popga_cells(code_ws):
    """코드표에서 (마지막 확인 번호 칸, 처음 채울 번호 칸) 주소. 머리글이 없으면 예전 위치(L2, L3)"""
    header = code_ws.row_values(1)
    if POPGA_STATE_HEADER not in header:
        return "L2", "L3"
    col = gspread.utils.rowcol_to_a1(1, header.index(POPGA_STATE_HEADER) + 2)[:-1]
    return f"{col}2", f"{col}3"
POPGA_FIRST_SCAN = 300            # 마지막 번호 기록이 없을 때 처음 훑을 최신 번호 수
POPGA_MAX_NEW = 600               # 한 번에 여는 새 번호 상한 (며칠 실행을 걸러도 따라잡을 정도)
POPGA_MAX_REFRESH = 150           # 날짜 변경 확인으로 다시 여는 기존 팝업 수 상한
POPGA_DELAY = 3                   # 상세 페이지 요청 사이 대기(초). 1초 간격으로는 80번쯤 뒤 429(요청 과다)가 났다 (12/2)
POPGA_429_WAITS = [60, 120, 240]  # 429가 나면 이만큼(초) 쉬고 같은 번호를 다시 연다. 응답에 Retry-After가 더 길면 그만큼
POPGA_SEED_MINUTES = 40           # 처음 채우기에 쓰는 최대 시간(분). 넘으면 남은 번호는 코드표에 남겨 다음 실행 때
POPGA_MAX_FAILS = 5               # 상세 페이지가 연속으로 이만큼 실패하면 접속이 막힌 것으로 보고 그 단계를 멈춘다
POPGA_CREATED_MAX = 50            # 등록일이 빈 기존 행을 다시 열어 채우는 예약 실행당 상한. '팝가만 실행'(수동)에서는 상한 없이 전부 (12/14)
POPGA_REFILL_MAX = 150           # 소개가 빈 기존 행을 상세 페이지를 다시 열어 채우는 한 실행당 상한
POPGA_FILL_LIMIT = 600            # 한 번에 AI로 브랜드·상권을 채우는 빈 행 수 상한
# AI에 한 번에 보내는 팝업 수 (브랜드·상권 정리. 제목과 위치만 보내므로 크게 잡아도 된다)
POPGA_AI_BATCH = 30

# '패션' 열: 팝가 카테고리(대표·세부 모두) 중 '패션'이 들어간 것이 있으면 O, 없으면 빈칸

POPGA_PROMPT = """너는 한국 리테일 부동산 회사(쇼핑몰 리징, 리테일 임차 자문)의 리서치 보조다.
아래 팝업스토어 목록의 각 팝업에 대해 브랜드와 상권을 정해 JSON 배열로만 답하라. 다른 말은 쓰지 마라.

각 객체:
- "idx": 입력 번호 그대로
- "brands": 이 팝업을 여는 주인공 이름. 여러 개면 쉼표로 구분
  · 브랜드 팝업이면 브랜드명, 캐릭터·IP 팝업이면 그 캐릭터·IP 이름(예: 치이카와, 산리오캐릭터즈), 아티스트 팝업이면 아티스트명
  · 협업 팝업은 양쪽 모두 (예: "KFC X 어벤져스" → KFC, 어벤져스)
  · 입점 장소(백화점·쇼핑몰·편집숍 이름), 운영 대행사, 이벤트 이름은 넣지 않는다
  · 브랜드 행사의 모델·앰배서더 연예인은 넣지 않는다 (예: "MLB WINTER CITY: SAVE KARINA" → MLB)
  · 굿즈숍·편집숍·마켓이 여러 IP·브랜드를 모아 파는 팝업은 그 숍 이름만 쓴다
    (예: "마리페(MARIFE) 팝업 스토어"에 애니 IP 5개 → 마리페, "텐바이텐 만지작 스토어" → 텐바이텐)
  · 영문 브랜드명은 원문 표기 그대로 쓴다 (예: YUZY → YUZY. 한글로 옮기지 않는다)
  · 도서전·전시·축제처럼 브랜드가 아닌 행사형 팝업은 주최 회사·브랜드가 제목·태그에 있으면 그 이름, 없으면 빈칸 ""
- "facility": 입점 시설의 표준 이름. 입력의 '시설명'을 보고 같은 시설은 언제나 같은 표기로 쓴다
  · 백화점·쇼핑몰은 "운영사 + 지점"까지만 쓰고 관·동 이름(유플렉스, U-PLEX, EAST, WEST, 리빙파크, 에비뉴엘, 쇼핑몰동 등)은 뺀다
    예: AK PLAZA 홍대 / 홍대 AK플라자 / AK 플라자 홍대점 → AK플라자 홍대점
        현대백화점 신촌점 유플렉스 / 현대백화점 신촌점 U-PLEX → 현대백화점 신촌점
        신세계 강남 / 신세계 강남점 센트럴 → 신세계백화점 강남점, 롯데월드몰 에비뉴엘 → 롯데월드몰
        용산아이파크 / 아이파크몰 리빙파크 → 용산 아이파크몰, 더현대서울 → 더현대 서울, 갤러리아 백화점 명품관 EAST → 갤러리아백화점 명품관
  · 단독 건물·가두 매장·카페·공원 등은 입력 이름을 그대로 둔다 (오타·띄어쓰기만 고침)
  · 시설명은 건물·매장의 고유 이름만 쓴다. 아래는 시설명이 아니므로 ""로 둔다:
    도로명·번지('성수 연무장길 81', '24-14, 아차산로 5길'), 역·출구·도보 안내('홍대입구역', '상수역 도보 1분'),
    호수('103호'), '야외', 상권·지역 이름만 있는 것('홍대'), 팝업 이름 자체('UGG 북촌 팝업스토어', '미리위크 팝업')
  · 입력 시설명이 비어 있으면 주소의 건물명(괄호 안)이 쇼핑몰·백화점일 때만 그 이름, 아니면 빈칸 ""
- "summary": 시트만 보고 무슨 팝업인지 알 수 있게 쓰는 한 줄 (40자 안팎). "어떤 브랜드인지 / 이 팝업에서 하는 일" 형식
  · 앞부분: 업종과 대표 상품(필요하면 타깃). 예: "스트리트 캐주얼 의류 브랜드", "비건 스킨케어 브랜드", "일본 애니메이션 IP"
  · 뒷부분: 팝업 내용. 예: "겨울 신상품 판매·체험", "굿즈 판매 콜라보 카페", "브랜드 전시"
  · 예: "20대 타깃 캐주얼 의류 브랜드 / FW 신상품 판매와 할인"
  · 입력의 제목·태그·카테고리·소개글에 있는 내용과 네가 확실히 아는 사실만 쓴다. 모르는 브랜드의 타깃·가격대를 지어내지 않는다.
    정보가 적으면 카테고리 수준으로만 쓴다 (예: "의류 브랜드 / 팝업스토어 판매")
  · 앞부분과 뒷부분 사이에 반드시 " / "를 넣는다. 브랜드가 없는 행사는 앞부분에 행사 종류를 쓴다 (예: "도서 박람회 / 블라인드 북 추천")
- "district": 아래 상권 목록 중 하나. 팝가 지역(시도/권역/동)과 상세 위치로 판단한다
  · 서울인데 목록에 맞는 상권이 없으면 "기타 서울", 경기·인천은 "경기·인천", 부산·대구는 그대로, 그 밖의 지방은 "기타 지방"
  · 헷갈리기 쉬운 예: 더현대 서울 → 여의도 / 타임스퀘어 → 영등포 / 코엑스·현대백화점 무역센터점 → 삼성·코엑스
    롯데월드몰·롯데백화점 잠실점 → 잠실 / 신세계 강남점·센트럴시티·고투몰(고속터미널 일대) → 고속터미널 / 롯데백화점 본점·신세계 본점 → 명동
    광화문광장·세종대로·종로1가(교보문고 광화문점, 디타워 등) → 광화문
    성수동·서울숲·연무장길 → 성수 / 연남동 → 연남 / 동교동·서교동 → 홍대 / 합정동·상수동 → 합정·상수 / 창천동·대현동 → 신촌·이대
    압구정로데오역 일대 → 압구정로데오 / 청담동 → 청담 / 도산공원·도산대로 → 도산 / 신사동 가로수길과 세로수길은 서로 다른 상권
    한남동 → 한남 / 한강로·용리단길 → 용산(용리단길) / 익선동·종로3가·인사동 → 종로·익선 / 삼청동·소격동·화동·가회동 → 북촌·삼청
    을지로6·7가·DDP → 동대문 / 화양동·자양동 건대입구 → 건대
    논현동(언주로·학동로 일대)은 강남역이 아니다: 도산대로 변이면 도산, 그 밖은 기타 서울 / 강남역은 역삼동·서초동 강남역 주변만

상권 목록:
{districts}

표준 시설명 (이 목록에 있는 시설이면 반드시 이 표기를 쓴다):
{facilities}

팝업 목록:
{items}
"""


NEXT_PUSH = re.compile(r'self\.__next_f\.push\(\[1,"((?:[^"\\]|\\.)*)"\]\)')


def popga_detail(spot_id):
    """팝가 상세 페이지를 열어 그 팝업의 데이터를 꺼낸다. 페이지에 데이터가 없으면 None.
    상세 페이지 HTML 안에 화면을 그리는 데이터가 문자열로 들어 있어, 그 문자열을 이어 붙인 뒤 해당 번호의 객체를 읽는다."""
    try:
        html = get_page(POPGA_PAGE.format(id=spot_id)).text
    except requests.HTTPError as e:
        if e.response is not None and e.response.status_code in (404, 410):
            return None   # 삭제된 페이지
        raise
    text = "".join(json.loads('"' + c + '"') for c in NEXT_PUSH.findall(html))
    i = text.find('{"id":%d,"type":' % spot_id)
    if i < 0:
        return None
    obj, _ = json.JSONDecoder().raw_decode(text, i)
    return obj


def popga_fetch(spot_id):
    """popga_detail에 429(요청 과다) 대기·재시도를 더한 것. 쉬어도 계속 429면 오류를 그대로 올린다."""
    for k in range(len(POPGA_429_WAITS) + 1):
        try:
            return popga_detail(spot_id)
        except requests.HTTPError as e:
            resp = e.response
            if resp is None or resp.status_code != 429 or k == len(POPGA_429_WAITS):
                raise
            after = (resp.headers.get("Retry-After") or "").strip()
            wait = max(POPGA_429_WAITS[k], int(after) if after.isdigit() else 0)
            print(f"[팝가 대기] 요청 과다(429). {wait}초 쉬고 다시 시도: {spot_id}")
            time.sleep(wait)


def popga_new_ids(last_id):
    """사이트맵에서 last_id보다 큰 팝가 번호를 작은 것부터 돌려준다."""
    xml = get_page(POPGA_SITEMAP).text
    ids = sorted({int(x) for x in re.findall(r"/popup/(\d+)</loc>", xml)})
    if not ids:
        raise RuntimeError("사이트맵에서 팝가 번호를 찾지 못함 (구조가 바뀌었을 수 있음)")
    if last_id is None:
        last_id = ids[-1] - POPGA_FIRST_SCAN
    new = [i for i in ids if i > last_id]
    return new[-POPGA_MAX_NEW:]


FLOOR_TOKEN = re.compile(
    r"(?:지하\s*(\d+)\s*층?"                        # 지하 2층, 지하2
    r"|(?<![A-Za-z])B\s*(\d+)\s*(?:층|F)?"           # B1, B1층, B1F
    r"|(?<![A-Za-z])L\s*(\d+)"                       # L1 (IFC몰 등 레벨 표기)
    r"|(\d+)\s*(?:층|F))"                            # 5층, 5F
    r"(?![0-9A-Za-z])")


def popga_floor(detail):
    """상세 위치에서 시설명과 층을 나눈다.
    '더현대서울 5층 웨이브서울' → ('더현대서울', '5F')
    '신세계백화점 센텀시티점 지하 2층 카카오프렌즈 매장' → ('신세계백화점 센텀시티점', 'B2')
    '1층 및 2층' → ('', '1F, 2F') / '롯데월드몰 1~2층' → ('롯데월드몰', '1F~2F')
    층이 여러 개면 모두 적고, 시설명은 첫 층 표기 앞부분(없으면 마지막 층 표기 뒷부분)으로 정한다."""
    detail = (detail or "").strip()
    # '1~2층' → '1층~2층', '지하1~2층' → '지하1층~지하2층' (범위 표기를 층 두 개로 풀어 둔다)
    norm = re.sub(r"지하\s*(\d+)\s*층?\s*~\s*(?:지하\s*)?(\d+)\s*층", r"지하\1층~지하\2층", detail)
    norm = re.sub(r"(?<![A-Za-z\d])(\d+)\s*~\s*(\d+)\s*(층|F)", r"\1\3~\2\3", norm)
    tokens = list(FLOOR_TOKEN.finditer(norm))
    if not tokens:
        return detail, ""
    floors, seps = [], []
    for k, m in enumerate(tokens):
        basement = m.group(1) or m.group(2)
        if basement and len(basement) >= 3:
            basement = basement[:-2]   # 'B101(호)' = 지하 1층 101호
        f = f"B{basement}" if basement else f"{m.group(3) or m.group(4)}F"
        if f in floors:
            continue
        if floors:
            seps.append("~" if "~" in norm[tokens[k - 1].end():m.start()] else ", ")
        floors.append(f)
    floor = floors[0] + "".join(s + f for s, f in zip(seps, floors[1:]))
    junk = " ,·-~/("
    facility = re.sub(r"(\s*(및|와|과|,|/|~|·|-))+\s*$", "", norm[:tokens[0].start()]).strip(junk)
    if not facility:
        rest = re.sub(r"^\s*\([^)]*\)", "", norm[tokens[-1].end():])   # '3층(301호)'의 괄호는 버림
        facility = re.sub(r"^\s*(및|,|/|~|·|-)+\s*", "", rest).strip(junk + ")")
    if re.fullmatch(r"[A-Za-z]?\d+\s*호?", facility):
        facility = ""   # '102호'처럼 호수만 남은 것은 시설명이 아니다
    return facility, floor


# 팝가 시설명으로 쓰면 안 되는 값 (주소·역 안내·호수·팝업 이름). 12/3 팝가 571곳 검토에서 약 25곳 발견
POPGA_NOT_FACILITY = re.compile(
    r"(역(\s*\d+번)?\s*(출구.*|앞|근처)?$"            # 홍대입구역, 홍대입구역 6번 출구 앞
    r"|도보\s*\d+\s*분"                               # 상수역 도보 1분
    r"|^\d+(-\d+)?\s*,"                              # 24-14, 아차산로 5길
    r"|(로|길)\s*\d+(-\d+)?$"                          # 성수 연무장길 81
    r"|^[A-Za-z]?\d+\s*호|\d+\s*호$"                   # 103호, 101호 (합정동), ... 210호
    r"|근처$|^야외"                                    # 서울숲 ○○ 근처, 야외, 야외 전시장
    r"|팝업\s*스토어$|팝업$)")                         # UGG 북촌 팝업스토어, 미리위크 팝업


# 팝가에 상세 위치(시설명)가 없는 팝업이 약 14%(12/4: 577곳 중 80곳). 대부분 성수 등 가두 공간이라 팝가에 주소만 있다.
# 이때 (1) 같은 주소의 다른 팝업에 적힌 시설명 → (2) 도로명 주소 괄호 안 건물명('(성수동2가, 한서빌딩)') 순으로 채운다 (12/4)
POPGA_ADDR_FAC = {}   # 주소 키 → 시설명. run_popga가 기존 행으로 채운다
NOT_BUILDING = re.compile(r"(아파트|빌라|주택|오피스텔)$")


def popga_addr_key(address):
    """같은 장소인지 비교하기 위한 주소 키. 괄호(동·건물명)와 시도 표기 차이, 띄어쓰기를 무시한다."""
    a = re.sub(r"\s*\(.*\)\s*$", "", address or "").strip()
    for long, short in SIDO_SHORT.items():
        if a.startswith(long):
            a = short + a[len(long):]
    return re.sub(r"\s+", "", a)


def popga_address_building(address):
    """도로명 주소 끝 괄호의 건물명. '서울 성동구 연무장7길 16 (성수동2가, 한서빌딩)' → '한서빌딩'. 역·아파트 등은 뺀다."""
    m = re.search(r"\(([^()]*)\)\s*$", address or "")
    parts = [x.strip() for x in m.group(1).split(",")] if m else []
    if len(parts) < 2:
        return ""
    name = parts[-1]
    if POPGA_NOT_FACILITY.search(name) or NOT_BUILDING.search(name):
        return ""
    return name


def popga_fallback_facility(address, districts=()):
    """시설명이 비었을 때 주소로 채울 이름. 없으면 ''."""
    known = POPGA_ADDR_FAC.get(popga_addr_key(address))
    if known:
        return known
    return popga_clean_facility(popga_address_building(address), districts)


def popga_clean_facility(name, districts=()):
    """시설명이 주소·안내 문구·팝업 이름이거나 상권 이름뿐이면 비운다. 아니면 표준 시설명으로 바꾼다."""
    name = (name or "").strip()
    key = facility_key(name)
    if name and any(key.startswith(alias) for alias, _ in FACILITY_ALIASES):
        return std_facility(name)   # 표준 시설명 표에 있는 시설은 문구와 상관없이 표준 이름으로 ('오프뷰티 성수메가팩토리점 1호')
    if not name or name in districts or POPGA_NOT_FACILITY.search(name):
        return ""
    return name


# 주소의 시도 표기를 짧게 통일 (서울특별시 → 서울, 경기도 → 경기 등)
SIDO_SHORT = {"서울특별시": "서울", "부산광역시": "부산", "대구광역시": "대구", "인천광역시": "인천", "광주광역시": "광주",
              "대전광역시": "대전", "울산광역시": "울산", "세종특별자치시": "세종", "경기도": "경기", "강원도": "강원",
              "강원특별자치도": "강원", "충청북도": "충북", "충청남도": "충남", "전라북도": "전북", "전북특별자치도": "전북",
              "전라남도": "전남", "경상북도": "경북", "경상남도": "경남", "제주특별자치도": "제주"}


def popga_area(address):
    """주소에서 지역(시도 + 구)을 뽑는다. 구가 있으면 구까지, 없으면 시·군까지.
    '서울 성동구 뚝섬로 …' → '서울 성동구', '경기 수원시 팔달구 …' → '경기 수원시 팔달구', '경기 파주시 문발로 …' → '경기 파주시'"""
    words = (address or "").split()
    if not words:
        return ""
    out = [SIDO_SHORT.get(words[0], words[0])]
    if out[0] not in SIDO_SHORT.values():
        return ""   # 시도 없이 도로명만 있는 주소('연무장길 35')는 지역을 정하지 않는다
    for w in words[1:3]:
        if re.fullmatch(r"\S+[시군구]", w):
            out.append(w)
            if w.endswith("구"):
                break
        else:
            break
    return " ".join(out)


# 주소 첫 단어(시도) → 상권. 서울은 상권을 시설·동으로 나눠야 해서 여기서 정하지 않는다
REGION_DISTRICT = {"경기": "경기·인천", "인천": "경기·인천", "부산": "부산", "대구": "대구"}


def popga_district(address, facility, ai_district):
    """팝가 상권: 서울 밖이면 주소 시도로, 서울이면 표준 시설의 지정 상권(코드표 '시설 상권'), 없으면 AI 판단.
    12/3 검토: 경기권 9곳이 빈칸, 같은 시설이 행마다 다른 상권(현대백화점 압구정본점 등)으로 들어간 문제를 막는다."""
    region = (address or "").strip()[:2]
    if region and region != "서울":
        return REGION_DISTRICT.get(region, "기타 지방")
    return FACILITY_DISTRICT.get(facility) or ai_district


def popga_fashion(item):
    names = [(item.get("primaryCategory") or {}).get("name") or ""]
    names += [c.get("name") or "" for c in item.get("categories") or []]
    return "O" if any("패션" in n for n in names) else ""


POPGA_TEXT_SKIP = {"title", "address", "addressDetail", "openDate", "closeDate", "tags", "categories",
                   "primaryCategory", "area", "type", "id"}


def popga_text(item, limit=300):
    """상세 데이터에서 팝업 소개글을 찾는다. 소개글이 어느 키에 있는지 확인하지 못해,
    알려진 칸을 뺀 글자 값 중 가장 긴 것(주소·링크 제외)을 소개글로 본다. HTML 태그는 지운다."""
    best = ""

    def walk(v, depth):
        nonlocal best
        if depth > 3:
            return
        if isinstance(v, dict):
            for k, x in v.items():
                if k not in POPGA_TEXT_SKIP:
                    walk(x, depth + 1)
        elif isinstance(v, list):
            for x in v[:20]:
                walk(x, depth + 1)
        elif isinstance(v, str) and not v.startswith(("http", "/", "$")):
            t = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", v)).strip()
            if len(t) > len(best):
                best = t

    walk(item, 0)
    return best[:limit] if len(best) >= 20 else ""


def popga_ai(items, districts):
    """AI(Flash Lite)로 브랜드·상권·표준 시설명·소개를 정한다. 돌려주는 값: {팝가 번호: (브랜드, 상권, 시설명, 소개)}"""
    out = {}
    if not items:
        return out
    print(f"[팝가] 소개글 예시 ({items[0]['id']}): {popga_text(items[0])[:80] or '(찾지 못함)'}")
    client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])
    screen_models, _ = pick_models(client)
    for start in range(0, len(items), POPGA_AI_BATCH):
        batch = items[start:start + POPGA_AI_BATCH]
        lines = []
        for i, it in enumerate(batch):
            area = it.get("area") or {}
            region = " / ".join(x for x in (area.get("region1Depth"), area.get("region2Depth"), area.get("region3Depth")) if x)
            facility = it["facility"] if "facility" in it else popga_floor(it.get("addressDetail"))[0]
            lines.append(f"[{i}] 제목: {it.get('title', '')} / 태그: {', '.join((it.get('tags') or [])[:8])}"
                         f" / 지역: {region or '-'} / 주소: {it.get('address') or '-'} / 상세 위치: {it.get('addressDetail') or '-'}"
                         f" / 시설명: {facility or '-'}"
                         f" / 카테고리: {', '.join(c.get('name', '') for c in it.get('categories') or []) or '-'}"
                         f" / 소개글: {popga_text(it) or '-'}")
        facilities = ", ".join(dict.fromkeys(s for _, s in FACILITY_ALIASES)) or "(없음)"
        prompt = POPGA_PROMPT.format(districts=", ".join(districts), facilities=facilities,
                                     items="\n".join(lines))
        data, _ = ask_ai(client, screen_models, prompt, "팝가 정리")
        for d in data if isinstance(data, list) else []:
            if isinstance(d, dict) and str(d.get("idx", "")).strip().isdigit():
                d["idx"] = int(str(d["idx"]).strip())
            if isinstance(d, dict) and isinstance(d.get("idx"), int) and 0 <= d["idx"] < len(batch):
                district = d.get("district") if d.get("district") in districts else ""
                out[batch[d["idx"]]["id"]] = (str(d.get("brands") or "").strip(), district,
                                              str(d.get("facility") or "").strip(),
                                              str(d.get("summary") or "").strip())
        time.sleep(LITE_INTERVAL)
    return out


def popga_row(it, brands, district, ai_facility="", summary=""):
    facility, floor = popga_floor(it.get("addressDetail"))
    # AI가 정한 이름(없으면 규칙으로 나눈 이름)에서 주소·안내 문구를 걸러 내고 표준 시설명 표로 한 번 더 통일
    facility = popga_clean_facility(ai_facility or facility, DISTRICT_NAMES)
    if not facility:
        facility = popga_fallback_facility(it.get("address"), DISTRICT_NAMES)
        if not facility:
            # 팝가 데이터에 시설 이름이 다른 칸에 있는지 확인하기 위한 기록 (짧은 글자 값만)
            extra = {k: v for k, v in it.items() if isinstance(v, str) and 0 < len(v) <= 40
                     and k not in ("title", "address", "openDate", "closeDate", "type")}
            print(f"[팝가 시설명 없음] {it.get('id')} {it.get('title', '')[:30]} | addressDetail={it.get('addressDetail')!r} | {extra}")
    district = popga_district(it.get("address"), facility, district)
    return [
        popga_created(it),
        hyperlink(POPGA_PAGE.format(id=it["id"]), it.get("title", "")),
        brands,
        summary,
        ", ".join(c.get("name", "") for c in it.get("categories") or []),
        popga_fashion(it),
        facility,
        floor,
        district,
        popga_area(it.get("address")),
        it.get("address") or "",
        it.get("openDate") or "",
        it.get("closeDate") or "",   # '추후 공지'면 비어 있다 (상태 수식이 '운영중'으로 본다)
    ]


def run_popga(sh, districts):
    """팝가 팝업을 '팝업(팝가)' 탭에 쌓는다. 실패해도 기사 수집은 계속되도록, 오류는 기록만 하고 넘어간다.
    1) 사이트맵의 새 번호를 열어 팝업이면 추가
    2) 오픈 예정이거나 종료일이 비어 있는 기존 팝업은 다시 열어 날짜가 바뀌었으면 고침
    3) 소개가 비었거나 형식이 맞지 않는 행(처음 채운 행, AI가 실패했던 행)은 AI로 다시 채움"""
    try:
        ws = sh.worksheet(POPGA_TAB)
        code_ws = sh.worksheet(CODE_TAB)
        existing = ws.get_all_values(value_render_option="FORMULA")
        row_of = {}
        for r, row in enumerate(existing[1:], start=2):
            row = row + [""] * (len(POPGA_COLUMNS) - len(row))
            url, title = formula_title(row[POPGA_COLUMNS.index("팝업명")])
            m = re.search(r"/popup/(\d+)", url or "")
            if m:
                row_of[int(m.group(1))] = (r, row, title)

        state_cell, seed_cell = popga_cells(code_ws)
        state = (code_ws.acell(state_cell).value or "").strip()
        last_id = int(state) if state.isdigit() else (max(row_of) if row_of else None)

        # 1) 새 번호
        # 사이트맵이 막혀도 처음 채우기·날짜 확인은 계속한다
        try:
            new_ids = [i for i in popga_new_ids(last_id) if i not in row_of]
            print(f"[팝가] 새 번호 {len(new_ids)}개 확인 (마지막 확인 번호 {last_id})")
        except Exception as e:
            new_ids = []
            print(f"[팝가 사이트맵 실패] {type(e).__name__}: {e} (새 번호 확인은 다음 실행 때)")
        new_items, checked, kinds, no_data = [], last_id or 0, {}, []
        for spot_id in new_ids:
            try:
                d = popga_fetch(spot_id)
            except Exception as e:
                print(f"[팝가 상세 실패] {spot_id}: {e}")
                break   # 이 번호부터 다음 실행 때 다시 본다
            checked = spot_id
            kind = (d or {}).get("type") or "데이터 없음"
            kinds[kind] = kinds.get(kind, 0) + 1
            if d and d.get("type") == "STORE":
                new_items.append(d)
            elif not d:
                no_data.append(spot_id)   # 아직 공개 전이거나 삭제된 페이지. 처음 채우기 목록(코드표 '팝가 기록')에 넣어 다음 실행 때 한 번 더 본다
            time.sleep(POPGA_DELAY)
        if kinds:
            print(f"[팝가] 새 번호 종류: {', '.join(f'{k} {v}' for k, v in kinds.items())} (STORE만 기록)")

        # 1-2) 처음 채우기: 코드표 '팝가 기록'의 '처음 채울 번호'에 적어 둔 번호(현재 진행·오픈 예정·최근 종료 팝업)
        seed_raw = (code_ws.acell(seed_cell).value or "").strip()
        seed_ids = [int(x) for x in re.findall(r"\d+", seed_raw)]
        seed_ids = [i for i in dict.fromkeys(seed_ids) if i not in row_of and i not in new_ids]
        seed_items, seed_left = [], []
        if seed_ids:
            print(f"[팝가] 처음 채우기 번호 {len(seed_ids)}개 확인 시작")
        fails, seed_start = 0, time.time()
        for n, spot_id in enumerate(seed_ids, 1):
            if fails >= POPGA_MAX_FAILS or time.time() - seed_start > POPGA_SEED_MINUTES * 60:
                seed_left.extend(seed_ids[n - 1:])
                why = (f"상세 페이지 {fails}번 연속 실패. 접속이 막힌 것으로 보고" if fails >= POPGA_MAX_FAILS
                       else f"{POPGA_SEED_MINUTES}분이 지나")
                print(f"[팝가 오류] {why} 처음 채우기를 멈춤 (실패·미확인 {len(seed_left)}개는 코드표에 남겨 다음 실행 때 다시 시도)")
                break
            try:
                d = popga_fetch(spot_id)
                fails = 0
            except Exception as e:
                fails += 1
                print(f"[팝가 상세 실패] {spot_id}: {e}")
                seed_left.append(spot_id)
                continue
            if d and d.get("type") == "STORE":
                seed_items.append(d)
            if n % 100 == 0:
                print(f"[팝가] 처음 채우기 {n}/{len(seed_ids)} 확인 (팝업 {len(seed_items)}곳)")
            time.sleep(POPGA_DELAY)
        seed_items.sort(key=lambda d: (d.get("openDate") or "", d["id"]))
        new_items = seed_items + new_items

        # 2) 날짜 변경 확인: 오픈 예정이거나 종료일이 비어 있는 팝업
        today = datetime.now(KST).date()
        start_col = POPGA_COLUMNS.index("시작일")
        updates, refresh = [], []
        for spot_id, (r, row, _) in row_of.items():
            opened = sheet_date(row[start_col]) if row[start_col] else None
            if (opened and opened > today) or not row[start_col + 1]:
                refresh.append((spot_id, r, row))
        fails = 0
        for spot_id, r, row in refresh[:POPGA_MAX_REFRESH]:
            if fails >= POPGA_MAX_FAILS:
                print(f"[팝가 오류] 상세 페이지 {fails}번 연속 실패. 날짜 변경 확인을 멈춤")
                break
            try:
                d = popga_fetch(spot_id)
                fails = 0
            except Exception as e:
                fails += 1
                print(f"[팝가 상세 실패] {spot_id}: {e}")
                continue
            time.sleep(POPGA_DELAY)
            if not d:
                continue
            old = [sheet_date(v).isoformat() if v else "" for v in row[start_col:start_col + 2]]
            new = [d.get("openDate") or "", d.get("closeDate") or ""]
            if old != new:
                updates.append({"range": f"{popga_col('시작일')}{r}:{popga_col('종료일')}{r}", "values": [new]})

        # 같은 주소의 기존 팝업 시설명 (시설명이 빈 새 팝업·기존 행을 채우는 데 씀)
        fcol0, acol0 = POPGA_COLUMNS.index("시설명"), POPGA_COLUMNS.index("주소")
        seen_fac = {}
        for _, (r, row, _) in row_of.items():
            fac = popga_clean_facility(row[fcol0], districts) if row[fcol0] else ""
            if fac and row[acol0]:
                seen_fac.setdefault(popga_addr_key(row[acol0]), {}).setdefault(fac, 0)
                seen_fac[popga_addr_key(row[acol0])][fac] += 1
        POPGA_ADDR_FAC.clear()
        POPGA_ADDR_FAC.update({k: max(v, key=v.get) for k, v in seen_fac.items()})

        # 새 팝업 기록
        ai = popga_ai(new_items, districts)
        rows = [popga_row(it, *ai.get(it["id"], ("", "", "", ""))) for it in new_items]
        if rows:
            first = len(existing) + 1
            if first + len(rows) - 1 > ws.row_count:
                ws.add_rows(first + len(rows) - 1 - ws.row_count + 100)
            rows = [row + popga_formulas(first + k) for k, row in enumerate(rows)]
            last = chr(ord("A") + len(rows[0]) - 1)
            ws.update(values=rows, range_name=f"A{first}:{last}{first + len(rows) - 1}", value_input_option="USER_ENTERED")
        if updates:
            ws.batch_update(updates, value_input_option="USER_ENTERED")
        if checked:
            code_ws.update(values=[[checked]], range_name=state_cell)
        if seed_raw or no_data:
            code_ws.update(values=[[", ".join(map(str, seed_left + no_data))]], range_name=seed_cell)

        # 2-2) 기존 행 시설명·상권을 다시 맞춤 (코드표 표준 시설명·별칭·시설 상권을 고치면 다음 실행에 과거 행까지 반영된다)
        #      시설명: 주소·안내 문구는 비우고 표준 이름으로 통일 / 상권: 서울 밖은 주소 시도, 서울은 표준 시설의 지정 상권
        fcol, dcol, acol, gcol = (POPGA_COLUMNS.index(c) for c in ("시설명", "상권", "주소", "지역"))
        restd, fixed_fac, fixed_dist = [], 0, 0
        for _, (r, row, _) in row_of.items():
            area = popga_area(row[acol])
            if area != row[gcol]:
                restd.append({"range": f"{popga_col('지역')}{r}", "values": [[area]]})
            fac = popga_clean_facility(row[fcol], districts) if row[fcol] else ""
            if not fac:
                fac = popga_fallback_facility(row[acol], districts)   # 같은 주소의 시설명 → 주소 괄호의 건물명
            dist = popga_district(row[acol], fac, row[dcol])
            if fac != row[fcol]:
                restd.append({"range": f"{popga_col('시설명')}{r}", "values": [[fac]]})
                fixed_fac += 1
            if dist != row[dcol]:
                restd.append({"range": f"{popga_col('상권')}{r}", "values": [[dist]]})
                fixed_dist += 1
        if restd:
            ws.batch_update(restd, value_input_option="USER_ENTERED")
            print(f"[팝가] 기존 행 시설명 {fixed_fac}곳, 상권 {fixed_dist}곳을 표준에 맞게 바꿈")

        # 3) 소개가 빈 기존 행 다시 채우기 (처음 채운 뒤 AI가 실패한 행, 소개 열이 생기기 전에 들어간 행)
        #    상세 페이지를 다시 열어 행 전체(A~K)를 새로 쓴다. 브랜드·상권·시설명도 최신 규칙으로 다시 정해진다
        #    소개가 '어떤 브랜드인지 / 하는 일' 형식(" / ")이 아닌 행도 다시 쓴다 (12/3: 약 30곳)
        blank = [(spot_id, r) for spot_id, (r, row, _) in row_of.items()
                 if " / " not in row[POPGA_COLUMNS.index("소개")]][:POPGA_REFILL_MAX]
        refill_items, refill_row, fails = [], {}, 0
        for spot_id, r in blank:
            if fails >= POPGA_MAX_FAILS:
                print(f"[팝가 오류] 상세 페이지 {fails}번 연속 실패. 기존 행 다시 채우기를 멈춤")
                break
            try:
                d = popga_fetch(spot_id)
                fails = 0
            except Exception as e:
                fails += 1
                print(f"[팝가 상세 실패] {spot_id}: {e}")
                continue
            time.sleep(POPGA_DELAY)
            if d:
                refill_items.append(d)
                refill_row[d["id"]] = r
        filled = popga_ai(refill_items, districts) if refill_items else {}
        last = chr(ord("A") + len(POPGA_COLUMNS) + 1)
        fills = [{"range": f"A{refill_row[it['id']]}:{last}{refill_row[it['id']]}",
                  "values": [popga_row(it, *filled[it["id"]]) + popga_formulas(refill_row[it["id"]])]}
                 for it in refill_items if it["id"] in filled]
        if fills:
            ws.batch_update(fills, value_input_option="USER_ENTERED")

        # 4) 등록일이 빈 기존 행: 상세 페이지를 다시 열어 createdAt을 채운다 (12/14 열 추가 때 기존 행 채우기용).
        #    팝가에서 지워진 페이지는 날짜를 알 수 없어 '삭제됨'으로 적고 다시 열지 않는다
        ccol = POPGA_COLUMNS.index("등록일")
        need = [(spot_id, r) for spot_id, (r, row, _) in row_of.items() if not str(row[ccol]).strip()]
        cap = None if os.environ.get("POPGA_ONLY") == "예" else POPGA_CREATED_MAX
        if need:
            print(f"[팝가] 등록일 빈 행 {len(need)}곳 중 {len(need) if cap is None else min(cap, len(need))}곳 확인 시작")
        created, gone, fails = [], 0, 0
        for n, (spot_id, r) in enumerate(need[:cap], 1):
            if fails >= POPGA_MAX_FAILS:
                print(f"[팝가 오류] 상세 페이지 {fails}번 연속 실패. 등록일 채우기를 멈춤 (남은 행은 다음 실행 때)")
                break
            try:
                d = popga_fetch(spot_id)
                fails = 0
            except Exception as e:
                fails += 1
                print(f"[팝가 상세 실패] {spot_id}: {e}")
                continue
            day = popga_created(d) if d else "삭제됨"
            gone += day == "삭제됨"
            if day:
                created.append({"range": f"{popga_col('등록일')}{r}", "values": [[day]]})
            if len(created) >= 100:   # 중간에 멈춰도 채운 만큼은 남도록 100곳마다 저장
                ws.batch_update(created, value_input_option="USER_ENTERED")
                created = []
                print(f"[팝가] 등록일 {n}곳 확인")
            time.sleep(POPGA_DELAY)
        if created:
            ws.batch_update(created, value_input_option="USER_ENTERED")
        if need:
            print(f"[팝가] 등록일 채우기 끝 (삭제된 페이지 {gone}곳은 '삭제됨')")

        missing = sum(1 for it in new_items if it["id"] not in ai)
        print(f"[팝가 완료] 새 팝업 {len(rows)}곳 추가 (AI 정리 실패 {missing}곳은 브랜드·상권 빈칸), "
              f"날짜 변경 {len(updates)}곳, 기존 행 다시 채움 {len(fills)}곳, 마지막 확인 번호 {checked}")
    except Exception as e:
        print(f"[팝가 오류] {type(e).__name__}: {e} (기사 수집은 계속합니다)")

ART_WS = None  # 실행 끝에 '전체 기사'를 정렬하려고 main()이 연 탭을 담아 둔다


# ---------------------------------------------------------------
# 5. 팝업 기사 ↔ 팝가 대조 (12/17 사용자 요청)
# ---------------------------------------------------------------
# '팝업' 탭에서 팝가에 이미 있는 팝업을 소개만 하는 기사를 아래로 내리려고, '전체 기사' M열 '팝가 대조'에
# '중복: 팝가 팝업명'을 적는다. 빈칸은 팝가에 없는 팝업이거나, 팝가에 있어도 팝가에 없는 정보(성과 수치·브랜드 전략 등)가
# 핵심인 기사다(사용자 결정: 이것도 새 정보로 본다).
# 1) 코드가 후보를 고른다: 기사 게재일이 팝가 기간 근처이고, 브랜드가 겹치거나 같은 시설이거나 같은 상권에서 이름이 비슷한 팝가 행.
#    (브랜드 글자만으로는 안 됨: 기사 '쿠테만테' / 팝가 '쿠테망트', 같은 롯데 잠실점의 미케네·캉골이 짝지어지는 문제)
# 2) 후보가 있는 기사만 AI(Lite)가 같은 팝업인지, 팝가에 없는 새 정보가 핵심인지 판단한다.
# 빈칸 행은 게재일부터 POPGA_MATCH_DAYS일 동안 실행마다 다시 대조한다(팝가 등록이 기사보다 늦을 수 있음). '중복'은 다시 보지 않는다.
POPGA_MATCH_COL = "팝가 대조"
POPGA_MATCH_DAYS = 14
POPGA_MATCH_BATCH = 15     # AI 요청 한 번에 보내는 기사 수
POPGA_MATCH_MAX_CANDS = 6  # 기사 하나에 보여 줄 팝가 후보 수

POPGA_MATCH_PROMPT = """너는 리테일 기사와 팝업 목록(팝가)을 대조하는 보조다.
각 기사에 대해 아래 팝가 후보 중 기사가 다루는 팝업과 '같은 팝업'이 있는지, 그리고 기사에 팝가에 없는 새 정보가 핵심인지 판단한다.

같은 팝업: 같은 브랜드(표기가 조금 달라도 됨, 예: 쿠테만테=쿠테망트, NESS=네스)가 같은 장소에서 겹치는 기간에 여는 팝업.
- 같은 시설·같은 기간이라도 브랜드가 다르면 다른 팝업이다 (예: 롯데백화점 잠실점의 미케네 팝업 ≠ 캉골 팝업)
- 같은 브랜드라도 장소가 다르면 다른 팝업이다
- 확실하지 않으면 같은 팝업이 아니다

새 정보(new_info): 같은 팝업이 있을 때만 판단한다. 기사 제목·요약의 핵심이 팝가가 알려 주지 않는 정보면 true.
- true: 팝업 성과(방문객·매출·완판·성료), 브랜드 실적·전략·사업 계획(예: '연매출 100억 정조준'), 첫 진출·유통 확대의 의미
- false: 팝업을 연다는 소개, 기간·장소·상품·이벤트·포토존 안내

답은 JSON 배열만. 기사마다 하나씩:
[{{"idx": 0, "match": "P3", "new_info": false}}, {{"idx": 1, "match": "", "new_info": false}}]

{articles}
"""


def popga_match_candidates(art, popga_rows):
    """기사 하나(dict)에 대해 날짜·브랜드·시설·상권으로 팝가 후보를 고른다. 브랜드가 겹치는 행을 앞에 둔다."""
    import difflib
    d = art["date"]
    bkeys = brand_keys(art["brands"]) | ({facility_key(art["title"])} if not art["brands"] else set())
    fac = {std_facility(f.strip()) for f in art["facility"].split(",") if f.strip()}
    strong, weak = [], []
    for p in popga_rows:
        start, end = p["start"], p["end"] or (p["start"] + timedelta(days=60) if p["start"] else None)
        if not start or not (start - timedelta(days=30) <= d <= end + timedelta(days=14)):
            continue
        ptext = facility_key(p["name"] + p["brands"])
        if any(k in ptext for k in bkeys) or any(k and k in bkeys for k in brand_keys(p["brands"])):
            strong.append(p)
        elif fac and p["facility"] and std_facility(p["facility"]) in fac:
            weak.append(p)
        elif art["district"] and art["district"] == p["district"] and any(
                difflib.SequenceMatcher(None, k, pk).ratio() >= 0.5
                for k in bkeys for pk in brand_keys(p["brands"]) | {facility_key(p["name"])}):
            weak.append(p)
    return (strong + weak)[:POPGA_MATCH_MAX_CANDS]


def match_popga(art_ws):
    """'전체 기사' 팝업 기사의 '팝가 대조' 칸을 채운다. 실패해도 다른 작업에 영향이 없게 호출하는 쪽에서 오류를 잡는다."""
    sh = art_ws.spreadsheet
    values = art_ws.get_all_values()
    header = values[0] if values else []
    col = ARTICLE_COLUMNS.index(POPGA_MATCH_COL)
    letter = chr(ord("A") + col)
    full = len(header) <= col or header[col] != POPGA_MATCH_COL
    if full:
        # 처음 실행: 머리글을 만들고 지난 팝업 기사까지 모두 대조한다
        art_ws.update(range_name=f"{letter}1", values=[[POPGA_MATCH_COL]])
        print(f"[팝가 대조] '{POPGA_MATCH_COL}' 열을 새로 만들고 지난 팝업 기사 전체를 대조")
    today = datetime.now(KST).date()
    c = {n: i for i, n in enumerate(ARTICLE_COLUMNS)}
    updates, targets = [], []
    for r, row in enumerate(values[1:], start=2):
        row = row + [""] * (len(ARTICLE_COLUMNS) - len(row))
        if row[c["그룹"]] != "팝업":
            if row[col]:
                updates.append({"range": f"{letter}{r}", "values": [[""]]})  # 그룹이 바뀐 행은 비운다
            continue
        if row[col]:
            continue                 # 이미 '중복'으로 정한 행
        d = sheet_date(row[c["게재일"]]) if row[c["게재일"]] else None
        if not d or (not full and d < today - timedelta(days=POPGA_MATCH_DAYS)):
            continue
        targets.append({"row": r, "date": d, "title": row[c["제목"]], "brands": row[c["브랜드"]],
                        "facility": row[c["시설명"]], "district": row[c["상권"]], "summary": row[c["한 줄 요약"]]})

    pv = sh.worksheet(POPGA_TAB).get_all_values()
    pc = {n: i for i, n in enumerate(pv[0])} if pv else {}
    popga_rows = []
    for row in pv[1:]:
        row = row + [""] * (len(pv[0]) - len(row))
        get = lambda n: row[pc[n]] if n in pc else ""
        date = lambda n: sheet_date(get(n)) if re.match(r"\d", get(n)) else None
        popga_rows.append({"name": get("팝업명"), "brands": get("브랜드"), "intro": get("소개"), "facility": get("시설명"),
                           "floor": get("층"), "district": get("상권"), "start": date("시작일"), "end": date("종료일")})

    asks = []
    for t in targets:
        cands = popga_match_candidates(t, popga_rows)
        if cands:
            asks.append((t, cands))
    print(f"[팝가 대조] 대상 팝업 기사 {len(targets)}건, 팝가 후보가 있는 기사 {len(asks)}건")

    if asks:
        client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])
        models, _ = pick_models(client)
        n_dup = 0
        for start in range(0, len(asks), POPGA_MATCH_BATCH):
            batch = asks[start:start + POPGA_MATCH_BATCH]
            blocks = []
            for i, (t, cands) in enumerate(batch):
                lines = [f"  P{k}: {p['name']} | 브랜드: {p['brands'] or '-'} | {p['facility'] or '-'} {p['floor']} ({p['district'] or '-'}) "
                         f"| {p['start']}~{p['end'] or '미정'} | {p['intro'][:60]}" for k, p in enumerate(cands)]
                blocks.append(f"[{i}] 기사 ({t['date']}) {t['title']}\n  브랜드: {t['brands'] or '-'} | 시설: {t['facility'] or '-'} "
                              f"({t['district'] or '-'})\n  요약: {t['summary']}\n  팝가 후보:\n" + "\n".join(lines))
            data, _ = ask_ai(client, models, POPGA_MATCH_PROMPT.format(articles="\n\n".join(blocks)), "팝가 대조")
            if not isinstance(data, list):
                print("[팝가 대조] AI 응답 실패, 이 묶음은 다음 실행에서 다시 대조")
                continue
            for d in data:
                if not isinstance(d, dict) or not str(d.get("idx", "")).strip().isdigit():
                    continue
                i = int(str(d["idx"]).strip())
                m = re.fullmatch(r"P(\d+)", str(d.get("match") or "").strip())
                if i >= len(batch) or not m or int(m[1]) >= len(batch[i][1]):
                    continue
                t, cands = batch[i]
                p = cands[int(m[1])]
                if d.get("new_info") is True:
                    print(f"  - 팝가에 있지만 새 정보: {t['title']}  ↔ {p['name']}")
                    continue
                updates.append({"range": f"{letter}{t['row']}", "values": [[f"중복: {p['name']}"]]})
                n_dup += 1
                print(f"  - 중복: {t['title']}  ↔ {p['name']}")
            time.sleep(LITE_INTERVAL)
        print(f"[팝가 대조] 중복 {n_dup}건 표시")
    if updates:
        art_ws.batch_update(updates, value_input_option="RAW")


def sort_articles(ws):
    """'전체 기사'를 게재일 최신순으로 정렬한다 (머리글 제외).
    새 기사는 append_rows로 맨 아래에 붙으므로, 그대로 두면 탭 위쪽에 옛 기사가 남는다 (12/7).
    시트의 정렬 기능(sortRange)을 쓰므로 제목 링크·드롭다운은 행과 함께 움직인다.
    12/11~12/13에 새 기사가 정렬되지 않고 맨 아래에 남았다 (12/14). 예전에는 범위 끝을
    ws.row_count(탭을 연 순간의 행 수)로 잡아서, 그 뒤에 붙은 행이 범위 밖에 놓일 수 있었다.
    이제 범위 끝(endRowIndex)을 아예 적지 않는다. 그러면 시트가 2행부터 탭 맨 끝까지 정렬한다."""
    ws.spreadsheet.batch_update({"requests": [{"sortRange": {
        "range": {
            "sheetId": ws.id,
            "startRowIndex": 1,  # 머리글(1행) 제외
            "startColumnIndex": 0,
            "endColumnIndex": len(ARTICLE_COLUMNS),
        },
        "sortSpecs": [{"dimensionIndex": ARTICLE_COLUMNS.index("게재일"), "sortOrder": "DESCENDING"}],
    }}]})
    print(f"[정렬] '{ARTICLE_TAB}' 게재일 최신순으로 정렬")


def grow_group_tabs(art_ws):
    """그룹 탭 행 수를 '전체 기사' 기사 수 + 여유분 이상으로 늘리고, A열(게재일) 날짜 서식을 다시 건다 (12/18).
    그룹 탭은 1000행으로 만들어져 있어, 한 그룹 기사가 1000건을 넘으면 수식 결과가 들어갈 자리가 없다.
    날짜 서식도 탭을 만들 때 2~200행에만 걸려 201행부터 46363 같은 숫자로 보였다(12/18 사용자 지적).
    한 그룹 기사 수는 전체 기사 수를 넘을 수 없으므로 전체 기사 수를 기준으로 잡는다."""
    need = len(art_ws.col_values(1)) + GROUP_TAB_SPARE_ROWS  # 머리글·팝업 탭 구분 행 포함해도 충분
    sh = art_ws.spreadsheet
    requests, grown = [], []
    for ws in sh.worksheets():
        if ws.title not in GROUP_TABS:
            continue
        if ws.row_count < need:
            requests.append({"appendDimension": {"sheetId": ws.id, "dimension": "ROWS", "length": need - ws.row_count}})
            grown.append(f"{ws.title} {ws.row_count}→{need}")
        requests.append({"repeatCell": {
            "range": {"sheetId": ws.id, "startRowIndex": 1, "startColumnIndex": 0, "endColumnIndex": 1},
            "cell": {"userEnteredFormat": {"numberFormat": {"type": "DATE", "pattern": "yyyy-mm-dd"}}},
            "fields": "userEnteredFormat.numberFormat",
        }})
    if requests:
        sh.batch_update({"requests": requests})
    print(f"[그룹 탭] 행 늘림: {', '.join(grown)}" if grown else f"[그룹 탭] 행 충분 (기준 {need}행)")


MEDIA_CODE_ROWS = 300  # 매체 드롭다운이 읽는 코드표 범위 끝 행


def add_media_codes(code_ws, code_header, names):
    """신영 클리핑은 기사마다 매체가 달라 코드표 매체 목록에 없는 이름이 나온다.
    '전체 기사' 매체 드롭다운과 맞도록 없는 이름을 목록 끝에 더한다 (12/16)."""
    if "매체" not in code_header:
        return
    col = code_header.index("매체") + 1
    have = code_ws.col_values(col)
    new = sorted(n for n in names if n and n not in have)
    if new:
        code_ws.update(range_name=gspread.utils.rowcol_to_a1(len(have) + 1, col), values=[[n] for n in new])
        print(f"[코드표] 매체 목록에 추가: {', '.join(new)}")
        # '전체 기사' 매체 드롭다운은 코드표 F2:F20만 보고 있었다. 매체가 늘어나도 드롭다운에 보이도록 범위를 넓힌다
        letter = gspread.utils.rowcol_to_a1(1, col).rstrip("1")
        art = code_ws.spreadsheet.worksheet(ARTICLE_TAB)
        code_ws.spreadsheet.batch_update({"requests": [{"setDataValidation": {
            "range": {"sheetId": art.id, "startRowIndex": 1, "endRowIndex": art.row_count,
                      "startColumnIndex": ARTICLE_COLUMNS.index("매체"), "endColumnIndex": ARTICLE_COLUMNS.index("매체") + 1},
            "rule": {"condition": {"type": "ONE_OF_RANGE",
                                   "values": [{"userEnteredValue": f"='{CODE_TAB}'!${letter}$2:${letter}${MEDIA_CODE_ROWS}"}]},
                     "strict": False, "showCustomUi": True},
        }}]})


def main():
    global ART_WS
    today = datetime.now(KST).date()
    since = today - timedelta(days=LOOKBACK_DAYS)

    sh = open_sheet()
    art_ws = sh.worksheet(ARTICLE_TAB)
    ART_WS = art_ws

    # 제목 칸에 =HYPERLINK("주소", "제목") 형태로 링크가 들어 있으므로, 수식 그대로 읽어 주소를 꺼낸다
    existing = art_ws.get_all_values(value_render_option="FORMULA")
    seen_urls = set()
    recent = []  # 중복 판단용: 최근 DUP_DAYS일 안에 시트에 들어간 기사
    col = {name: i for i, name in enumerate(ARTICLE_COLUMNS)}
    for row in existing[1:]:
        if len(row) <= TITLE_COL:
            continue
        url, title = formula_title(row[TITLE_COL])
        if url:
            seen_urls.add(url)
        row = row + [""] * (len(ARTICLE_COLUMNS) - len(row))
        date = sheet_date(row[col["게재일"]]) if row[col["게재일"]] else None
        if date and date >= today - timedelta(days=DUP_DAYS):
            recent.append((date, title, row[col["브랜드"]], row[col["한 줄 요약"]]))
    recent.sort(key=lambda r: r[0], reverse=True)
    # 2차 중복 확인용으로 같은 기사를 칸별로도 들고 있는다 (마지막 칸: 이번 실행 rows 번호, 시트 기사는 None)
    recent_info = [(d.isoformat(), t, b, s, None) for d, t, b, s in recent[:300]]
    recent = [recent_line(f"R{n}", d, t, b, s) for n, (d, t, b, s, _) in enumerate(recent_info, 1)]

    # 제외 기록에 있는 기사도 다시 판단하지 않는다
    ex_ws = exclude_sheet(sh)
    seen_urls |= {u for u in ex_ws.col_values(EXCLUDE_COLUMNS.index("링크") + 1)[1:] if u}
    excluded = []  # 이번 실행에서 제외한 기사 (마지막에 '제외 기록'에 남긴다)

    def exclude(it, reason):
        excluded.append([
            it["published"].isoformat() if it["published"] else "",
            it["media"], it["title"], it["url"], reason,
        ])

    code_ws = sh.worksheet(CODE_TAB)
    code_header = code_ws.row_values(1)
    load_facility_aliases(code_ws)
    load_brand_aliases(code_ws)

    # 이미 쌓인 기사의 시설명도 표준 시설명 표로 통일하고, 표준 시설 하나만 다루는 기사는 코드표의 상권·입지 유형으로 맞춘다
    # (코드표에 별칭·시설 상권·시설 입지 유형을 더하면 다음 실행에 과거 행까지 반영된다)
    fac_col, dist_col, loc_col = (ARTICLE_COLUMNS.index(c) for c in ("시설명", "상권", "입지 유형"))
    brand_col = ARTICLE_COLUMNS.index("브랜드")
    letter = lambda c: chr(ord("A") + c)
    restd, n_place, n_brand = [], 0, 0
    # 띄어쓰기만 다른 브랜드 표기는 코드표에 자동 등록한 뒤 아래에서 함께 통일한다 (12/18)
    try:
        variants = brand_variant_candidates(
            std_brands((row + [""] * len(ARTICLE_COLUMNS))[brand_col]) for row in existing[1:])
        if variants:
            register_brand_variants(code_ws, variants)
    except Exception as e:
        print(f"[브랜드 자동 등록 실패] {e}")
    for r, row in enumerate(existing[1:], start=2):
        row = row + [""] * (len(ARTICLE_COLUMNS) - len(row))
        # 브랜드 표기 통일 (12/18): 코드표에 표준 브랜드명·별칭을 더하면 다음 실행에 과거 행까지 반영된다
        new_brands = std_brands(row[brand_col])
        if new_brands != row[brand_col]:
            restd.append({"range": f"{letter(brand_col)}{r}", "values": [[new_brands]]})
            n_brand += 1
        if not row[fac_col]:
            continue
        new = clean_facility(row[fac_col])
        if new != row[fac_col]:
            restd.append({"range": f"{letter(fac_col)}{r}", "values": [[new]]})
        dist, loc = facility_place(new, row[dist_col], row[loc_col])
        if (dist, loc) != (row[dist_col], row[loc_col]):
            restd.append({"range": f"{letter(dist_col)}{r}:{letter(loc_col)}{r}", "values": [[dist, loc]]})
            n_place += 1
    if restd:
        art_ws.batch_update(restd, value_input_option="USER_ENTERED")
        print(f"[시설명] 전체 기사 시설명·장소·브랜드 {len(restd)}칸 수정 (상권·입지 유형을 코드표에 맞춘 기사 {n_place}건, 브랜드 표기 통일 {n_brand}건)")

    def code_list(name):
        col = code_header.index(name) + 1
        return [v for v in code_ws.col_values(col)[1:] if v]

    groups = code_list("그룹")
    districts = code_list("상권")
    DISTRICT_NAMES[:] = districts
    loc_types = code_list("입지 유형")
    changes = code_list("매장 변동")

    # 팝가 팝업 일정 (실패해도 기사 수집은 계속한다)
    run_popga(sh, districts)
    if os.environ.get("POPGA_ONLY") == "예":
        print("[팝가만 실행] 기사 수집은 건너뜁니다")
        return

    # 수집: 아직 시트에 없고 기간 안에 있는 새 기사
    fresh = []
    failed = []

    def add_fresh(items):
        for it in items:
            if it["url"] in seen_urls:
                continue
            if it["published"] and it["published"] < since:
                continue
            seen_urls.add(it["url"])
            fresh.append(it)

    for media, kind, url in SOURCES:
        items = collect(media, kind, url)
        if items is None:
            failed.append((media, kind, url))
        else:
            add_fresh(items)
        time.sleep(2)  # 사이트에 부담을 주지 않도록 간격을 둔다

    # 접속에 실패한 매체는 잠시 뒤 한 번 더 시도한다.
    # 어패럴뉴스처럼 평소에는 열리는데 특정 시점에만 응답이 없는 사이트가 있어서다 (12/2 진단 결과)
    if failed:
        print(f"[재수집 대기] 접속 실패 {len(failed)}곳, {RECOLLECT_WAIT}초 뒤 다시 시도: " + ", ".join(m for m, _, _ in failed))
        time.sleep(RECOLLECT_WAIT)
        for media, kind, url in failed:
            items = collect(media, kind, url)
            if items is None:
                print(f"[재수집 실패] {media}: 오늘 저녁 실행이나 다음 실행 때 다시 수집됩니다")
            else:
                add_fresh(items)
            time.sleep(2)
    print(f"[새 기사] {len(fresh)}건")
    if not fresh:
        print("새 기사가 없습니다.")
        return

    client = genai.Client(api_key=os.environ["GEMINI_API_KEY"])
    screen_models, classify_models = pick_models(client)
    if not classify_models:
        raise SystemExit("[중단] 분류에 쓸 Gemini Flash 모델을 찾지 못했습니다.")

    # 1단계 선별: 키워드에 걸린 기사는 바로 통과, 나머지는 AI가 제목·요약을 보고 판단
    # 신영 클리핑 리테일 섹션 기사(prescreened)는 사람이 이미 골랐으므로 키워드 통과와 같이 바로 보낸다
    # 리징 기준 매체(LM_STRICT_MEDIA)는 키워드 통과 없이 모두 LM 전용 선별을 거친다 (12/18)
    strict = [it for it in fresh if it["media"] in LM_STRICT_MEDIA]
    normal = [it for it in fresh if it["media"] not in LM_STRICT_MEDIA]
    passed = lambda it: it.get("prescreened") or keyword_hit(it)
    hits = [it for it in normal if passed(it)]
    others = [it for it in normal if not passed(it)]
    picked = screen(client, screen_models, others) if others else set()
    lm_picked = screen(client, screen_models, strict, LM_SCREEN_PROMPT) if strict else set()
    candidates = (hits + [it for i, it in enumerate(others) if i in picked]
                  + [it for i, it in enumerate(strict) if i in lm_picked])
    dropped = ([it for i, it in enumerate(others) if i not in picked]
               + [it for i, it in enumerate(strict) if i not in lm_picked])
    print(f"[1차 선별] 키워드·신영 클리핑 통과 {len(hits)}건, AI 추가 통과 {len(picked)}건, 제외 {len(dropped)}건"
          + (f" (리징 기준 매체 {len(strict)}건 중 통과 {len(lm_picked)}건)" if strict else ""))
    for it in dropped:
        print(f"  - 제외: [{it['media']}] {it['title']}")
        exclude(it, "1차 선별 제외")
    if not candidates:
        print("선별된 기사가 없습니다.")
        if excluded:
            ex_ws.append_rows(excluded, value_input_option="USER_ENTERED")
        return

    # 본문 읽기 (필터를 통과한 기사만)
    for it in candidates:
        it["body"] = fetch_body(it)
        time.sleep(1)
    got = sum(1 for it in candidates if it["body"])
    print(f"[본문] {got}/{len(candidates)}건 읽음")

    # 2단계 분류: 본문을 읽고 그룹·매장 변동·브랜드·장소·요약을 채움
    rows = []
    row_items = []  # rows와 같은 순서의 원래 기사 (2차 중복 확인에서 뺄 때 제외 기록에 남기려고)
    skipped = 0
    irrelevant = []
    duplicates = []
    for start in range(0, len(candidates), BATCH_SIZE):
        batch = candidates[start:start + BATCH_SIZE]
        if CLASSIFY_STALLED or all(m in EXHAUSTED for m in classify_models):
            # 분류용 Flash가 모두 일일 한도에 걸렸거나 긴 재시도까지 혼잡. Lite로 넘어가지 않고 남은 기사는 다음 실행으로 미룬다
            skipped += len(batch)
            continue
        result, used = classify(client, classify_models, batch, groups, districts, loc_types, changes, recent)
        accepted = set()  # 이 묶음에서 시트에 넣기로 한 기사 번호 (묶음 안 중복 판단용)
        for i, it in enumerate(batch):
            r = result.get(i)
            if r is None:
                # AI가 답하지 못한 기사는 시트에 쓰지 않는다. 다음 실행 때 다시 분류된다
                skipped += 1
                continue
            if not r.get("relevant", True):
                irrelevant.append(it)
                exclude(it, "무관 판정")
                continue
            dup = str(r.get("duplicate_of") or "").strip()
            original = None
            if re.fullmatch(r"R\d+", dup) and int(dup[1:]) <= len(recent):
                original = recent[int(dup[1:]) - 1].split(" | ")[2]
            elif dup.isdigit() and int(dup) < i and int(dup) in accepted:
                original = batch[int(dup)]["title"]
            if original:
                # 같은 소식이 이미 시트에 있으면 건너뛴다 (A안: 처음 들어온 기사만 남긴다)
                duplicates.append((it, original))
                exclude(it, f"중복: {original}")
                continue
            group = r.get("group")
            if group not in groups:
                # '기타' 그룹은 없앴다 (12/4). 맞는 그룹이 없으면 시트에 넣지 않고 제외 기록으로 보낸다
                irrelevant.append(it)
                exclude(it, f"무관 판정 (맞는 그룹 없음: {group or '-'})")
                continue
            change = r.get("store_change") if r.get("store_change") in changes else ""
            facility = clean_facility(r.get("facility", ""))
            brands = clean_brands(r.get("brands", ""), facility)
            district = r.get("district") if r.get("district") in districts else ""
            loc_type = r.get("location_type") if r.get("location_type") in loc_types else ""
            district, loc_type = facility_place(facility, district, loc_type)
            group, change, loc_type = fix_rules(group, change, district, loc_type)
            # 세부 유형은 그 그룹일 때만, 정해진 네 값만 남긴다 (fix_rules가 그룹을 옮겼으면 비운다)
            detail = str(r.get("detail") or "").strip()
            if group != DETAIL_GROUP or detail not in DETAIL_TYPES:
                detail = ""
            # 실행 기록 확인용: 어떤 모델이 어떻게 분류했는지 로그에 남긴다 (제외·분류 사유를 따질 때 씀)
            print(f"  - ({used}) {group}{'(' + detail + ')' if detail else ''} / {change} / {district or '-'} | [{it['media']}] {it['title']}")
            # 열 순서는 시트 '전체 기사'와 같아야 한다 (ARTICLE_COLUMNS 참고)
            rows.append([
                it["published"].isoformat() if it["published"] else "",
                it["media"],
                hyperlink(it["url"], it["title"]),
                group,
                change,
                brands,
                r.get("operator", ""),
                facility,
                district,
                loc_type,
                r.get("summary", ""),
                detail,
                "",          # 팝가 대조: 실행 끝 match_popga()가 채운다
            ])
            row_items.append(it)
            accepted.add(i)
            # 다음 묶음이 이 기사와의 중복도 알아볼 수 있게 최근 목록에 더한다
            recent.append(recent_line(f"R{len(recent) + 1}", rows[-1][0], it["title"], brands, r.get("summary", "")))
            recent_info.append((rows[-1][0], it["title"], brands, r.get("summary", ""), len(rows) - 1))
        time.sleep(CLASSIFY_INTERVAL)

    # 2차 중복 확인: 분류 때 AI가 놓친 중복을 브랜드가 겹치는 쌍만 다시 물어 거른다 (12/17)
    if rows:
        dup_rows = second_dup_check(client, classify_models, recent_info)
        for row_no in sorted(dup_rows):
            duplicates.append((row_items[row_no], dup_rows[row_no]))
            exclude(row_items[row_no], f"중복(2차 확인): {dup_rows[row_no]}")
        rows = [row for n, row in enumerate(rows) if n not in dup_rows]

    for it in irrelevant:
        print(f"  - 무관 판정(시트 제외): [{it['media']}] {it['title']}")
    for it, original in duplicates:
        print(f"  - 중복(시트 제외): [{it['media']}] {it['title']}  ← 이미 있음: {original}")
    if rows:
        art_ws.append_rows(rows, value_input_option="USER_ENTERED", table_range="A1")
        add_media_codes(code_ws, code_header, {row[1] for row in rows})  # 붙인 행까지 드롭다운이 덮이도록 추가 뒤에 부른다
    if excluded:
        ex_ws.append_rows(excluded, value_input_option="USER_ENTERED")
    print(f"[완료] 시트에 {len(rows)}건 추가, 무관 판정 {len(irrelevant)}건, 중복 {len(duplicates)}건, "
          f"보류 {skipped}건 (보류는 다음 실행 때 다시 분류, 제외한 기사는 '{EXCLUDE_TAB}' 탭에 기록)")
    if candidates and not rows and skipped:
        raise SystemExit("[실패] AI 분류가 모두 실패했습니다. 위 [AI 오류]·[한도 소진] 로그를 확인하세요.")


if __name__ == "__main__":
    try:
        main()
    finally:
        # 새 기사 없음·팝가만 실행·분류 실패로 일찍 끝나도 정렬은 한다. 정렬 오류가 원래 결과를 가리지 않게 따로 잡는다
        if ART_WS is not None:
            # 팝업 기사 ↔ 팝가 대조 (12/17). 정렬 전에 한다(행 번호로 칸을 적기 때문). 실패해도 정렬은 한다
            try:
                match_popga(ART_WS)
            except Exception as e:
                print(f"[팝가 대조 실패] {e}")
            try:
                sort_articles(ART_WS)
            except Exception as e:
                print(f"[정렬 실패] {e}")
            # 그룹 탭 행 수·날짜 서식 (12/18)
            try:
                grow_group_tabs(ART_WS)
            except Exception as e:
                print(f"[그룹 탭 행 늘리기 실패] {e}")
