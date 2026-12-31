"""Run with python -m unittest discover -s paper -v. No fonts or packages needed."""

import re
import unittest
from pathlib import Path

if __package__:
    from .editions import table_rows
else:
    from editions import table_rows

ROOT = Path(__file__).resolve().parents[1]
EDITIONS = {
    "en": ("README.md", "EDR.en"),
    "zh": ("README.zh-CN.md", "EDR"),
    "ja": ("README.ja.md", "EDR.ja"),
    "ko": ("README.ko.md", "EDR.ko"),
    "ru": ("README.ru.md", "EDR.ru"),
}


def read(path):
    return path.read_text(encoding="utf-8")


def tables(text):
    return [block for block in text.strip().split("\n\n") if block.startswith("|")]


def local_links(path):
    return {path.parent.joinpath(s.split("#")[0]).resolve()
            for s in re.findall(r"\]\(([^)]+)\)", read(path)) if not s.startswith(("https://", "#"))}


class Tables(unittest.TestCase):
    example = ["| Result | File | Name |", "| --- | --- | --- |", "| 1 | A | a |"]

    def test_reject_extra_and_missing_columns_in_every_row(self):
        for row in range(3):
            for bad in ("| a | b |", "| a | b | c | d |", "| a | b | c ||"):
                with self.subTest(row=row, bad=bad):
                    lines = self.example.copy()
                    lines[row] = bad
                    with self.assertRaisesRegex(ValueError, f"zh page 7, table row {row + 1}: expected 3"):
                        table_rows("\n".join(lines), "zh page 7", 3)

    def test_reject_missing_separator(self):
        with self.assertRaisesRegex(ValueError, "invalid separator"):
            table_rows("\n".join(self.example[::2]), "en page 1", 3)

    def test_preserve_cells(self):
        self.assertEqual(table_rows("\n".join(self.example), "ja page 7", 3),
                         [["Result", "File", "Name"], ["1", "A", "a"]])


class Editions(unittest.TestCase):
    def test_github_math(self):
        # GitHub rejects \operatorname even when a local TeX renderer accepts it.
        for name, stem in EDITIONS.values():
            for path in (ROOT / name, ROOT / "paper" / (stem + ".md")):
                with self.subTest(file=path.name):
                    for number, line in enumerate(read(path).splitlines(), 1):
                        self.assertNotIn(r"\operatorname", line, f"{path.name}:{number}")

    def test_reader_sections(self):
        notes = {
            "en": ("To the reader", "by a human", "The reduction"),
            "zh": ("写给读者的话", "人类编写", "归约如何工作"),
            "ja": ("読者の皆さまへ", "人間が執筆", "帰着の仕組み"),
            "ko": ("독자 여러분께", "사람이 직접 작성", "환원 방법"),
            "ru": ("Читателям", "написан человеком", "Как устроено сведение"),
        }
        for lang, (name, _) in EDITIONS.items():
            with self.subTest(lang=lang):
                title, byline, heading = notes[lang]
                text = read(ROOT / name)
                self.assertTrue(text.startswith("# EDR Limits\n"))
                intro, note = text.split('<a name="to-the-reader"></a>\n\n')
                self.assertIn(f"[{title}](#to-the-reader)", intro)
                quote, section, _ = note.partition(f"\n\n## {heading}\n")
                self.assertTrue(section)
                credit, _, body = quote.partition("\n>\n")
                self.assertTrue(credit.startswith(f"> **{title}**"))
                self.assertIn(byline, credit)
                self.assertRegex(body, r"^> \S")
                self.assertTrue(all(line.startswith(">") for line in body.splitlines()))
                if lang != "zh":
                    self.assertIn("(README.zh-CN.md#to-the-reader)", credit)
                    self.assertIn("ИИ" if lang == "ru" else "AI", credit)

    def test_links_and_navigation(self):
        readmes = {ROOT / name for name, _ in EDITIONS.values()}
        for lang, (name, stem) in EDITIONS.items():
            with self.subTest(lang=lang):
                readme = ROOT / name
                paper = ROOT / "paper" / (stem + ".md")
                pdf = ROOT / "output" / "pdf" / (stem + ".pdf")
                self.assertLessEqual(readmes - {readme}, local_links(readme))
                for path in (readme, paper):
                    targets = local_links(path)
                    for target in targets:
                        self.assertTrue(target.is_file(), f"{path.name} links to {target}")
                    self.assertIn(pdf, targets)
                    self.assertIn(paper if path == readme else readme, targets)

    def test_translations(self):
        reference = read(ROOT / "paper" / "EDR.en.md")
        commands = re.findall(r"```(.*?)```", read(ROOT / "README.md"), re.S)
        for lang, (name, stem) in EDITIONS.items():
            with self.subTest(lang=lang):
                text = read(ROOT / "paper" / (stem + ".md"))
                self.assertEqual(len(text.split("<!-- page -->")), 7)
                self.assertEqual(text.split("\n\n")[3], reference.split("\n\n")[3])
                for pattern in (r"\$\$(.*?)\$\$", r"`([^`\n]+)`", r"\]\((https://[^)]+)\)"):
                    self.assertEqual(re.findall(pattern, text, re.S),
                                     re.findall(pattern, reference, re.S))
                readme = read(ROOT / name)
                self.assertEqual(re.findall(r"```(.*?)```", readme, re.S), commands)
                for block, columns in zip(tables(readme), (3, 2), strict=True):
                    table_rows(block, name, columns)
                for theorem in ("unbounded_release_errors", "unbounded_gap_errors"):
                    self.assertIn(f"`{theorem}`", readme)
                    self.assertIn(f"`{theorem}`", text)

    def test_paper_tables_and_lean_index(self):
        claims = read(ROOT / "PaperClaims.lean")
        for lang, (_, stem) in EDITIONS.items():
            with self.subTest(lang=lang):
                pages = read(ROOT / "paper" / (stem + ".md")).split("<!-- page -->")
                indices = []
                for page, text in enumerate(pages, 1):
                    if page in (1, 7):
                        self.assertEqual(len(tables(text)), 1, f"missing table on page {page}")
                    for block in tables(text):
                        rows = table_rows(block, f"{lang} page {page}", 3)
                        if page == 7:
                            indices.extend(rows[1:])
                self.assertTrue(indices)
                for _, filename, declarations in indices:
                    lean = read(ROOT / "EDR" / filename.strip("`"))
                    names = re.findall(r"`([^`]+)`", declarations)
                    self.assertTrue(names, filename)
                    for name in names:
                        self.assertRegex(lean, rf"\btheorem {re.escape(name)}\b")
                        self.assertRegex(claims, rf"\bEDR\.{re.escape(name)}\b")


if __name__ == "__main__":
    unittest.main()
