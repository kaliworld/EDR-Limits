"""Build one or all print editions with Windows fonts and vector mathematics."""

import argparse
import os
import re
from functools import lru_cache
from io import BytesIO
from pathlib import Path

from matplotlib import rcParams
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

if __package__:
    from .editions import table_rows
else:
    from editions import table_rows

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "output" / "pdf"
EDITIONS = {
    # File suffix, running title, text, headings and bold font, base size and leading
    "en": (".en", "Computability and endpoint security", "times.ttf", "segoeui.ttf", "segoeuib.ttf", 12, 17.4),
    "zh": ("", "可计算性与终端安全", "simsun.ttc", "msyh.ttc", "msyhbd.ttc", 11.8, 20),
    "ja": (".ja", "計算可能性とエンドポイントセキュリティ", "YuGothR.ttc", "YuGothR.ttc", "YuGothB.ttc", 11.2, 18.8),
    "ko": (".ko", "계산 가능성과 엔드포인트 보안", "malgun.ttf", "malgun.ttf", "malgunbd.ttf", 11.4, 18.9),
    "ru": (".ru", "Вычислимость и защита конечных точек", "times.ttf", "segoeui.ttf", "segoeuib.ttf", 12, 17.4),
}
FONTS = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
W, H = A4
X = 56
WIDTH = W - 2 * X
INK, TEAL, DARK, MUTED, LINE, TINT = map(
    HexColor, ["#192D3D", "#006D6B", "#103753", "#526A7E", "#CAD8DE", "#EEF6F5"]
)
for name, file in [("Latin", "times.ttf"), ("Mono", "consola.ttf")]:
    pdfmetrics.registerFont(TTFont(name, str(FONTS / file)))

rcParams["mathtext.fontset"] = "stix"
parser = MathTextParser("path")


@lru_cache(None)
def formula(tex, size):
    tex = tex.strip().replace("\n", " ").replace(r"\land", r"\wedge")
    data = parser.parse("$" + tex + "$", dpi=72, prop=FontProperties(size=size))
    for face, *_ in data.glyphs:
        if face.postscript_name not in pdfmetrics.getRegisteredFontNames():
            pdfmetrics.registerFont(TTFont(face.postscript_name, face.fname))
    return data


def face_name(font):
    return font + "_" + language if font in {"Body", "Sans", "Bold"} else font


def width_of(text, font, size):
    return pdfmetrics.stringWidth(text, face_name(font), size)


def put(x, y, s, font, size, color=INK):
    font = face_name(font)
    glyphs = pdfmetrics.getFont(font).face.charToGlyph
    for c in s:
        if ord(c) not in glyphs:
            raise ValueError(f"Missing glyph U+{ord(c):04X} ({c}) in {font}")
    canvas.setFillColor(color)
    canvas.setFont(font, size)
    canvas.drawString(float(x), float(y), s)


def math_at(x, y, tex, size, color):
    data = formula(tex, size)
    for face, pt, code, dx, dy in data.glyphs:
        put(x + dx, y + dy, chr(code), face.postscript_name, float(pt), color)
    for dx, dy, w, h in data.rects:
        canvas.setFillColor(color)
        canvas.rect(x + dx, y + dy, w, h, fill=1, stroke=0)


def rule(left, right, y, color=LINE, weight=0.55):
    canvas.setStrokeColor(color)
    canvas.setLineWidth(weight)
    canvas.line(left, y, right, y)


def units(s, size, face="Body", url=None):
    """Keep a formula, identifier or Latin word together during CJK wrapping."""
    s = s.replace("\n", " ")
    for token in re.findall(r"\$[^$]+\$|`[^`]+`|\*\*.+?\*\*|\[[^]]+\]\(https?://[^)]+\)|"
                            r"[A-Za-zА-Яа-яЁё가-힣0-9_]+(?:[.:'’/-][A-Za-zА-Яа-яЁё가-힣0-9_]+)*|.", s):
        if token.startswith("**"):
            yield from units(token[2:-2], size * .96, "Bold")
            continue
        if token.startswith("[") and "](" in token:
            title, link = token[1:-1].split("](")
            yield from units(title, size, "Latin", link)
            continue
        font, pt, color = face, size, TEAL if url else INK
        if token.startswith("$"):
            font, pt, token = "math", size * 1.09, token[1:-1]
            width = float(formula(token, pt).width) + 2
        else:
            if token.startswith("`"):
                font, pt, token, color = "Mono", size * .91, token[1:-1], TEAL
            elif face == "Bold":
                color = DARK
            elif token.isascii() and face == "Body" and language in ("zh", "ja", "ko"):
                font, pt = "Latin", size * 1.045
            width = width_of(token, font, pt)
        yield token, font, pt, color, width, url


def wrap(s, size, width, face="Body"):
    lines, cur, used = [], [], 0
    for item in units(s, size, face):
        if not cur and item[0] == " ":
            continue
        if cur and used + item[4] > width + .01:
            carry = []
            while cur and (cur[-1][0] in "（《“「«([" or
                           (not carry and item[0] in "。；，、）”》？！.,]?!:」»)")):
                carry.insert(0, cur.pop())
            lines.append(cur)
            cur, used = carry, sum(t[4] for t in carry)
            if item[0] == " ":
                continue
        cur.append(item)
        used += item[4]
    if cur:
        lines.append(cur)
    return lines


def draw_rows(lines, x, y, leading, width):
    for line in lines:
        xx = x
        links = {}
        for text, font, size, color, dx, link in line:
            if font == "math":
                math_at(xx + 1, y, text, size, color)
            else:
                put(xx, y, text, font, size, color)
                if link:
                    start = links[link][0] if link in links else xx
                    links[link] = (start, y - 2, xx + dx, y + size)
            xx += dx
        for link, rect in links.items():
            canvas.linkURL(link, rect, relative=0)
        if xx > x + width + .1:
            raise ValueError(f"Overflow of {xx - x - width:.1f}pt in {''.join(t[0] for t in line)}")
        y -= leading


def table(block, y, index):
    ratios = [.23, .45, .32] if index == 1 else [.21, .24, .55]
    rows = table_rows(block, f"{language} page {index}", len(ratios))
    for num, row in enumerate(rows):
        font = "Bold" if num == 0 else "Sans"
        cells = [wrap(s, 9.5, WIDTH * r - 14, font) for s, r in zip(row, ratios, strict=True)]
        height = 14 * max(map(len, cells)) + 10
        if num == 0:
            canvas.setFillColor(TINT)
            canvas.rect(X, y - height, WIDTH, height, stroke=0, fill=1)
            rule(X, X + WIDTH, y, TEAL, 1.1)
        x = X
        for lines, ratio in zip(cells, ratios, strict=True):
            draw_rows(lines, x + 7, y - 15.5, 14, WIDTH * ratio - 14)
            x += ratio * WIDTH
        y -= height
        rule(X, X + WIDTH, y)
    return y - 14


def heading(text, y, font, size, color):
    size = min(size, size * WIDTH / width_of(text, font, size))
    if size < 10.5:
        raise ValueError(f"Heading too long: {text}")
    put(X, y, text, font, size, color)


def render_page(index, page, size, leading):
    canvas.bookmarkPage(str(index))
    title = page.strip().splitlines()[0].lstrip("# ")
    canvas.addOutlineEntry(title, str(index))
    put(X, H - 37, EDITIONS[language][1], "Bold", 9.5, DARK)
    label = "FORMAL METHODS     /     LEAN 4"
    put(W - X - pdfmetrics.stringWidth(label, "Mono", 8.4), H - 37, label, "Mono", 8.4, TEAL)
    rule(X, X + WIDTH, H - 47, DARK, .8)
    rule(X, X + 44, H - 47, TEAL, 2.2)
    y = H - 68
    for i, block in enumerate(page.strip().split("\n\n")):
        if block.startswith("# "):
            heading(block[2:], y - 24, "Bold", 25, DARK)
            y -= 40
        elif index == 1 and i == 1:
            heading(block.strip("*"), y - 8, "Sans", 13, TEAL)
            y -= 21
        elif index == 1 and i == 2:
            heading(block, y - 8, "Sans", 11.3, DARK)
            y -= 27
        elif block.startswith("## "):
            pt = 16 if i == 0 else 14
            heading(block[3:], y - pt, "Bold", pt, DARK)
            y -= pt + 15
        elif block.startswith("### "):
            heading(block[4:], y - 12, "Bold", 12.1, TEAL)
            y -= 24
        elif block.startswith("|"):
            y = table(block, y, index)
        elif block.startswith("$$"):
            tex, pt = block[2:-2], 14.2
            data = formula(tex, pt)
            if data.width > WIDTH:
                raise ValueError(tex)
            math_at(X + (WIDTH - data.width) / 2, y - data.height + data.depth - 2,
                    tex, pt, DARK)
            y -= float(data.height) + 16
        elif block.startswith("> "):
            lines = wrap(block[2:], size, WIDTH - 28)
            height = leading * len(lines) + 13
            canvas.setFillColor(TINT)
            canvas.rect(X, y - height, WIDTH, height, stroke=0, fill=1)
            canvas.setFillColor(TEAL)
            canvas.rect(X, y - height, 2.4, height, stroke=0, fill=1)
            draw_rows(lines, X + 14, y - size - 7, leading, WIDTH - 28)
            y -= height + 12
        elif block.startswith("["):
            lines = wrap(block, 9.3, WIDTH - 2, "Latin")
            draw_rows(lines, X, y - 9, 12.2, WIDTH)
            y -= 12.2 * len(lines) + 4
        else:
            lines = wrap(block, size, WIDTH)
            draw_rows(lines, X, y - size, leading, WIDTH)
            y -= leading * len(lines) + 7.5
    rule(X, X + WIDTH, 45)
    put(X, 28, paper_title, "Sans", 8.6, MUTED)
    put(X + WIDTH - 34, 28, f"{index:02} / {len(PAGES):02}", "Mono", 9, TEAL)
    canvas.showPage()
    return y


def build(lang, check=False):
    global language, canvas, PAGES, paper_title
    language = lang
    suffix, subject, body, sans, bold, base, line = EDITIONS[lang]
    stem = "EDR" + suffix
    for name, filename in (("Body", body), ("Sans", sans), ("Bold", bold)):
        pdfmetrics.registerFont(TTFont(face_name(name), str(FONTS / filename)))
    text = (HERE / (stem + ".md")).read_text("utf-8")
    # GitHub's language switcher precedes the paper and is not part of the PDF.
    text = text[re.search(r"^# ", text, re.M).start():]
    PAGES = text.split("<!-- page -->")
    paper_title = PAGES[0].splitlines()[0][2:]
    # The byline below the subtitle is also the PDF's author field.
    byline = PAGES[0].split("\n\n", 3)[2].strip()
    if not byline or byline.startswith("#"):
        raise ValueError(f"{stem} is missing its author byline")
    if len(PAGES) != 7:
        raise ValueError(f"{stem} must have seven sections")
    # Try the same type sizes on all pages, then fit longer sections individually.
    layouts = []
    for i, page in enumerate(PAGES, 1):
        for step in range(13):
            size = base - step * .15
            leading = line - step * .32
            canvas = Canvas(BytesIO(), pagesize=A4, invariant=1)
            end = render_page(i, page, size, leading)
            if end >= 61:
                layouts.append((size, leading))
                print(f"{stem} {i}: {size:.2f} pt, gap above footer {end - 45:.1f} pt")
                break
        else:
            raise ValueError(f"{stem} page {i} does not fit")
    buffer = BytesIO()
    canvas = Canvas(buffer, pagesize=A4, invariant=1, lang=lang)
    canvas.setTitle(paper_title)
    canvas.setSubject(subject)
    canvas.setAuthor(byline)
    canvas.setCreator("EDR / Lean 4")
    for i, page in enumerate(PAGES, 1):
        render_page(i, page, *layouts[i - 1])
    canvas.save()
    path = OUT / (stem + ".pdf")
    if check:
        if not path.is_file() or path.read_bytes() != buffer.getvalue():
            raise SystemExit(f"{path} is missing or differs from this build")
        print(f"{stem}: PDF matches")
    else:
        OUT.mkdir(parents=True, exist_ok=True)
        path.write_bytes(buffer.getvalue())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("language", nargs="?", choices=[*EDITIONS, "all"], default="all")
    cli.add_argument("--check", action="store_true",
                     help="Compare with the saved PDFs without writing files")
    args = cli.parse_args()
    for edition in EDITIONS if args.language == "all" else [args.language]:
        build(edition, check=args.check)
