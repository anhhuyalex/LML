# The Krzakala--Zdeborov\'a book

A second Typst book, separate from the Talagrand book, built from the blueprint chapter
`blueprint/src/chapters/inference_zdeborova.tex` (statistical physics and inference, following the lecture
notes *Statistical Physics Methods in Optimization and Machine Learning* by Florent Krzakala and Lenka
Zdeborov\'a, source text in `docs/Zdeborova_Krzkala_source_text.md`). The chapter is included in the blueprint
website after the Talagrand chapters (`blueprint/src/content.tex`).

It is published at `home_page/zdeborova/`: one HTML page per section (hoverable Lean code) and one PDF.

## How it differs from the Talagrand book

It does not duplicate the pipeline. The converter `book/talagrand/tex2typ`, the theme
`book/talagrand/theme.typ`, the landing page and contents scripts and the checks are shared; only the
settings differ.

| | Talagrand book | this book |
|---|---|---|
| chapter files | `spinglasses_talagrand*.tex` (four chapters) | `inference_zdeborova.tex` |
| source tag | `\talsource{...}` shown as `[Talagrand, ...]` | `\zksource{...}` shown as `[Krzakala--Zdeborov\'a, ...]` |
| settings | built-in defaults | `book/zdeborova/book.toml` (`source-label`, `subtitle`, `doc-title`) |
| statement numbers | Talagrand's number and the blueprint number | the blueprint number only (the notes have no numbered statements) |
| build script | `scripts/build_talagrand_book.sh` | `scripts/build_zdeborova_book.sh` |
| output | `home_page/talagrand` | `home_page/zdeborova` |

The Lean signature cache `book/typstverso/typst/lean.json` is shared; it holds the declarations of both books.

## Building and testing

Needs `typst` >= 0.15, python >= 3.11 (the repository `.venv`) and, for the full build, the built Lean project.

```sh
scripts/build_zdeborova_book.sh --check   # convert and compile without Lean data (seconds)
scripts/build_zdeborova_book.sh           # full build into home_page/zdeborova
PYTHONPATH=book/talagrand python3 -m unittest discover -s book/talagrand/checks -p 'check_*.py'
```

`checks/check_zdeborova_book.py` tests the second book: the `\zksource` tag, the source label, the book
settings, that every `\lean` name is registered in `blueprint/lean_decls`, that the chapter is ASCII with
balanced environments, that it is included after the Talagrand chapters, and that the generated Typst compiles.

## Adding material

Add sections (or further chapter files, listed in `chapters=(...)` of the build script and in the cache key
of `.github/workflows/build.yml`) to the `.tex`; never edit `generated/`. Every statement needs `\zksource`,
`\lean`, `\leanok` and proofs as in the Talagrand chapters; record differences from the notes in a remark.
