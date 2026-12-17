"""Checks for the Krzakala--Zdeborova book: the second book that shares this converter and theme."""
import json
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import make_index
from sample_files import MINI_TEX, read_sample
from tex2typ.cli import convert, load_book_config
from tex2typ.emit import Emitter
from tex2typ.index import Index
from tex2typ.parser import Parser

REPO = Path(__file__).resolve().parents[3]
CHAPTER = REPO / "blueprint" / "src" / "chapters" / "inference_zdeborova.tex"
CONFIG = REPO / "book" / "zdeborova" / "book.toml"
TYPST = shutil.which("typst")


def convert_chapter(directory: str, config: bool = True) -> dict:
    return convert(CHAPTER, Path(directory), config=load_book_config(CONFIG) if config else None)


class SourceTagChecks(unittest.TestCase):
    def test_zksource_is_a_source_tag(self):
        tex = ("\\chapter{C}\\label{chap:c}\n\\section{S}\\label{sec:s}\n"
               "\\begin{lemma}[T]\\label{lem:x}\n\\zksource{Introduction}\nStatement.\n\\end{lemma}\n")
        document = Parser(tex, "x.tex").parse_document()
        env = next(b for b in document.sections[0] if getattr(b, "label", None) == "lem:x")
        self.assertTrue(env.source, "the \\zksource text must be kept as the source of the box")

    def test_source_label_is_emitted_only_for_other_books(self):
        document = Parser(read_sample(MINI_TEX), "mini.tex").parse_document()
        default = Emitter(Index(document), 1).blocks(document.sections[0])
        other = Emitter(Index(document), 1, "Somebody").blocks(document.sections[0])
        self.assertNotIn("source-label", default)
        self.assertIn('source-label: "Somebody"', other)


class ChapterChecks(unittest.TestCase):
    def test_converts_with_the_book_settings(self):
        with tempfile.TemporaryDirectory() as directory:
            summary = convert_chapter(directory)
            # every `\label` of the chapter becomes a label of the book (no hard-coded count,
            # which went stale as the chapter grew)
            self.assertEqual(summary["labels"],
                             CHAPTER.read_text(encoding="utf-8").count("\\label{"))
            body = (Path(directory) / "body" / "s01.typ").read_text(encoding="utf-8")
            self.assertIn('source-label: "Krzakala--Zdeborová"', body)
            self.assertNotIn("[Talagrand", body)
            book = (Path(directory) / "book.typ").read_text(encoding="utf-8")
            self.assertIn("doc-title:", book)
            self.assertIn("Krzakala and Zdeborová", book)

    def test_without_settings_it_would_be_labelled_as_talagrand(self):
        with tempfile.TemporaryDirectory() as directory:
            convert_chapter(directory, config=False)
            body = (Path(directory) / "body" / "s01.typ").read_text(encoding="utf-8")
            self.assertNotIn("source-label", body)

    def test_every_lean_name_is_registered_in_lean_decls(self):
        with tempfile.TemporaryDirectory() as directory:
            summary = convert_chapter(directory)
        registered = set((REPO / "blueprint" / "lean_decls").read_text(encoding="utf-8").split())
        self.assertEqual(set(summary["lean_names"]) - registered, set())

    def test_proof_and_display_environments_balance(self):
        tex = CHAPTER.read_text(encoding="utf-8")
        # Lean names can contain subscripts such as `toBlocks₁₁`; the text itself must be ASCII.
        self.assertTrue(re.sub(r"\\lean\{[^}]*\}", "", tex).isascii())
        self.assertEqual(tex.count("\\begin{proof}"), tex.count("\\end{proof}"))
        self.assertEqual(tex.count("\\["), tex.count("\\]"))
        self.assertEqual(tex.count("{") - tex.count("}"), 0)
        for kind in ("theorem", "lemma", "definition", "remark"):
            self.assertEqual(tex.count("\\begin{%s}" % kind), tex.count("\\end{%s}" % kind), kind)

    def test_chapter_is_included_after_the_talagrand_chapters(self):
        content = (REPO / "blueprint" / "src" / "content.tex").read_text(encoding="utf-8")
        inputs = re.findall(r"\\input\{chapters/([^}]*)\.tex\}", content)
        self.assertIn("inference_zdeborova", inputs)
        talagrand = [i for i, name in enumerate(inputs) if name.startswith("spinglasses_talagrand")]
        self.assertGreater(inputs.index("inference_zdeborova"), max(talagrand))

    @unittest.skipUnless(TYPST, "typst is not installed")
    def test_compiles_with_typst(self):
        # The generated files import the shared theme by a path relative to book/, so they must live
        # below it; a temporary directory beside the real one keeps the checked-in output untouched.
        build = REPO / "book" / "zdeborova" / ".check-build"
        shutil.rmtree(build, ignore_errors=True)
        try:
            convert(CHAPTER, build, config=load_book_config(CONFIG))
            result = subprocess.run(
                [TYPST, "compile", "--root", str(REPO / "book"), "--input", "lean-discover=true",
                 str(build / "book.typ"), str(build / "check.pdf")],
                capture_output=True, text=True, cwd=REPO,
                env={"TYPST_PACKAGE_PATH": str(REPO / "book" / "typstverso" / "packages"),
                     "PATH": __import__("os").environ["PATH"]})
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue((build / "check.pdf").stat().st_size > 1000)
        finally:
            shutil.rmtree(build, ignore_errors=True)


class LandingPageChecks(unittest.TestCase):
    def test_lead_is_configurable(self):
        sections = {"title": "T", "sections": [{"id": "s00", "part": 0, "title": "Intro"}]}
        page = make_index.render(sections, None, "A custom lead.")
        self.assertIn('<p class="lead">A custom lead.</p>', page)
        self.assertNotIn("Talagrand", page)

    def test_default_lead_is_the_talagrand_one(self):
        sections = {"title": "T", "sections": [{"id": "s00", "part": 0, "title": "Intro"}]}
        self.assertIn("Talagrand", make_index.render(sections, None))


if __name__ == "__main__":
    unittest.main()
