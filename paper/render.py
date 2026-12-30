"""Build the print edition of EDR.md with Windows fonts and vector mathematics."""

import os
import re
from functools import lru_cache
from pathlib import Path

from matplotlib import rcParams
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.lib.colors import HexColor
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "output" / "pdf" / "EDR.pdf"
PAGES = (HERE / "EDR.md").read_text("utf-8").split("<!-- page -->")
FONTS = Path(os.environ.get("WINDIR", "C:/Windows")) / "Fonts"
W, H = A4
X = 56
WIDTH = W - 2 * X
INK, TEAL, DARK, MUTED, LINE, TINT = map(
    HexColor, ["#192D3D", "#006D6B", "#103753", "#526A7E", "#CAD8DE", "#EEF6F5"]
)
for name, file in [
    ("Song", "simsun.ttc"), ("Sans", "msyh.ttc"), ("Bold", "msyhbd.ttc"),
    ("Latin", "times.ttf"), ("Mono", "consola.ttf"),
]:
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


def put(x, y, s, font, size, color=INK):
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


def units(s, size, face="Song", url=None):
    """Keep a formula, identifier or Latin word together during CJK wrapping."""
    for token in re.findall(r"\$[^$]+\$|`[^`]+`|\*\*.+?\*\*|\[[^]]+\]\(https?://[^)]+\)|"
                            r"[A-Za-z0-9_]+(?:[.:'/-][a-zA-Z0-9_]+)*|.", s):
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
            elif token.isascii() and face == "Song":
                font, pt = "Latin", size * 1.045
            width = pdfmetrics.stringWidth(token, font, pt)
        yield token, font, pt, color, width, url


def wrap(s, size, width, face="Song"):
    lines, cur, used = [], [], 0
    for item in units(s, size, face):
        if not cur and item[0] == " ":
            continue
        if cur and used + item[4] > width + .01:
            carry = []
            while cur and (cur[-1][0] in "（《“「" or
                           (not carry and item[0] in "。；，、）”》？！.,]")):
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
        for text, font, size, color, dx, link in line:
            if font == "math":
                math_at(xx + 1, y, text, size, color)
            else:
                put(xx, y, text, font, size, color)
                if link:
                    canvas.linkURL(link, (xx, y - 2, xx + dx, y + size), relative=0)
            xx += dx
        if xx > x + width + .1:
            raise ValueError(f"Overflow of {xx - x - width:.1f}pt in {line}")
        y -= leading


def table(block, y, index):
    ratios = [.245, .43, .325] if index == 1 else [.225, .32, .455]
    rows = [r.strip("|").split("|") for r in block.splitlines()]
    for num, row in enumerate(rows):
        if num == 1:
            continue
        font = "Bold" if num == 0 else "Sans"
        cells = [wrap(s.strip(), 9.5, WIDTH * r - 14, font) for s, r in zip(row, ratios)]
        height = 14 * max(map(len, cells)) + 10
        if num == 0:
            canvas.setFillColor(TINT)
            canvas.rect(X, y - height, WIDTH, height, stroke=0, fill=1)
            rule(X, X + WIDTH, y, TEAL, 1.1)
        x = X
        for lines, ratio in zip(cells, ratios):
            draw_rows(lines, x + 7, y - 15.5, 14, WIDTH * ratio - 14)
            x += ratio * WIDTH
        y -= height
        rule(X, X + WIDTH, y)
    return y - 14


def render_page(index, page, size, leading):
    canvas.bookmarkPage(str(index))
    title = page.strip().splitlines()[0].lstrip("# ")
    canvas.addOutlineEntry(title, str(index))
    put(X, H - 37, "可计算性与终端安全", "Bold", 9.5, DARK)
    label = "FORMAL METHODS     /     LEAN 4"
    put(W - X - pdfmetrics.stringWidth(label, "Mono", 8.4), H - 37, label, "Mono", 8.4, TEAL)
    rule(X, X + WIDTH, H - 47, DARK, .8)
    rule(X, X + 44, H - 47, TEAL, 2.2)
    y = H - 68
    for i, block in enumerate(page.strip().split("\n\n")):
        if block.startswith("# "):
            put(X, y - 24, block[2:], "Bold", 25, DARK)
            y -= 40
        elif index == 1 and i == 1:
            put(X, y - 8, block.strip("*"), "Sans", 13, TEAL)
            y -= 29
        elif block.startswith("## "):
            pt = 16 if i == 0 else 14
            put(X, y - pt, block[3:], "Bold", pt, DARK)
            y -= pt + 15
        elif block.startswith("### "):
            put(X, y - 12, block[4:], "Bold", 12.1, TEAL)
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
    print(f"Page {index}   room above footer {y - 45:5.1f} pt")
    rule(X, X + WIDTH, 45)
    put(X, 28, "从停机问题到病毒检测", "Sans", 8.6, MUTED)
    put(X + WIDTH - 34, 28, f"{index:02} / {len(PAGES):02}", "Mono", 9, TEAL)
    canvas.showPage()
    return y


if __name__ == "__main__":
    OUT.parent.mkdir(parents=True, exist_ok=True)
    canvas = Canvas(str(OUT), pagesize=A4, invariant=1)
    canvas.setTitle(PAGES[0].splitlines()[0][2:])
    canvas.setSubject("终端检测与响应、停机问题、Lean 4")
    canvas.setAuthor("")
    canvas.setCreator("EDR / Lean 4")
    sizes = [(12, 21), (11.5, 19), (11.8, 20), (11.8, 20),
             (12, 21), (11.8, 20), (11.5, 19)]
    ends = [render_page(i, page, *sizes[i - 1]) for i, page in enumerate(PAGES, 1)]
    if min(ends) < 43:
        raise ValueError("Content extends into the footer")
    canvas.save()
