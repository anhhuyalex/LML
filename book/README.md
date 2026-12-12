# The Talagrand book

A book version of the blueprint chapters on Talagrand's *Spin Glasses*, Volume I, in
`blueprint/src/chapters/`: `spinglasses_talagrand.tex` (Chapter 1, the Sherrington–Kirkpatrick
model at high temperature), `spinglasses_talagrand_perceptron.tex` (Chapter 2, the perceptron),
`spinglasses_talagrand_shcherbina_tirozzi.tex` (Chapter 3, the Shcherbina–Tirozzi model),
`spinglasses_talagrand_hopfield.tex` (Chapter 4, the Curie–Weiss and Hopfield models),
`spinglasses_talagrand_vstatistics.tex` (Chapter 5, the V-statistics model),
`spinglasses_talagrand_diluted.tex` (Chapter 6, the diluted SK model) and
`spinglasses_talagrand_assignment.tex` (Chapter 7, an assignment problem), typeset with
[Typst](https://typst.app) and the
[TypstVerso](https://github.com/Shreyas4991/TypstVerso) Lean tooling.

It is published at <https://anhhuyalex.github.io/LML/talagrand/>: one HTML page per section
(with hoverable Lean code) and one PDF of the whole book (it has no hover information).

## What the book shows

* Every statement carries **both numbers**: Talagrand's (`Lemma 1.6.3`, taken from the
  `\talsource` tag) and the blueprint's running number (`(Lemma 41)`). Cross-references use
  Talagrand's number; when several Lean statements share one book number, the running number
  is added (`1.6.3 [#41]`) so the right piece is identified.
* Below each statement, the **Lean signature** of every `\lean{...}` declaration, exactly as
  `#check` prints it, with hover information for the types and documentation.
* Proofs are the blueprint's informal proofs. Lean proofs are not included.

## The Contents pane

Every section page has a Contents pane on the left. It lists all sections of the book (the
current one open, the heading on screen in bold), links back to the landing page, and can be
resized (drag the line between pane and pages; arrow keys, Home/End and double-click also work on it)
or hidden (Hide button, or `Alt+C`; the "Contents" button at the top left brings it back). Width
and visibility are remembered in the browser. The code is `typstverso/templates/html/book-nav.js` and
`book-nav.css`; `talagrand/make_toc.py` writes `toc.json` after all sections are built. Without
`toc.json` (for example a page opened from disk) the pane shows only the current section.

## How it works

```
blueprint/src/chapters/spinglasses_talagrand{,_perceptron,_shcherbina_tirozzi,_hopfield}.tex   (the only sources)
        │  book/talagrand/tex2typ  (LaTeX subset -> Typst; fails on anything it does not know)
        ▼
book/talagrand/generated/   s00.typ … sNN.typ, book.typ, labels.json, lean-names.json   (not committed)
        │  book/typstverso/build.py  (SubVerso/Lean `#check` of every name, Typst export)
        ▼
home_page/talagrand/        s00.html … sNN.html, spin-glasses-talagrand.pdf, index.html
```

The chapter files are listed, in order, in `scripts/build_talagrand_book.sh` (`chapters=(...)`).
Sections are numbered continuously across chapters: chapter 1 gives sections 1–15 (plus the
introduction `s00`), the perceptron chapter 16–21, Chapter 3 gives 22–28, Chapter 4 gives 29–38,
Chapter 5 gives 39–41 and Chapter 6 gives 42–46. A later chapter's title and introduction open its
first section's page. Statement numbers restart in each chapter, and carry the chapter number from the
second chapter on (`Lemma 2.3`, as on the blueprint website). To add a chapter, append its file to that
list (and to the cache key in `.github/workflows/build.yml`).

Never edit `generated/`. Change the `.tex` (or the theme) and rebuild.

| Path | Purpose |
|---|---|
| `talagrand/tex2typ/` | the converter: `parser` (LaTeX → AST), `index` (numbering), `emit` (AST → Typst), `cli` |
| `talagrand/theme.typ` | boxes, references, page setup (all styling lives here) |
| `talagrand/overrides.toml` | manual corrections of Talagrand numbers |
| `talagrand/verify_signatures.py` | fails if a cited Lean name has no signature (renamed/private) |
| `talagrand/make_index.py` | the landing page |
| `talagrand/make_toc.py` | `toc.json`: the contents of the whole book, shown in every page's Contents pane |
| `talagrand/checks/` | tests (`check_*.py`; the repository ignores `test*` names; `check_nav.cjs` is run by `check_nav_js.py` and needs `node`) |
| `typstverso/` | vendored TypstVerso with small changes, see `typstverso/VENDORED.md` |
| `../scripts/build_talagrand_book.sh` | the whole pipeline |

## Building locally

Needs `typst` ≥ 0.15 and, for the full build, the Lean project built (`lake build`).

```sh
scripts/build_talagrand_book.sh                 # full build into home_page/talagrand
scripts/build_talagrand_book.sh --check         # convert + compile only, no Lean (seconds)
BOOK_REFRESH=1 scripts/build_talagrand_book.sh  # extract the Lean signatures again
python3 -m unittest discover -s book/talagrand/checks -p 'check_*.py'   # with PYTHONPATH=book/talagrand
```

The first full build asks Lean to `#check` about 2 400 declarations in one process (a few
minutes) and stores the results in `book/typstverso/typst/lean.json` (about 25 MB, not
committed). Later builds reuse it. The sections are typeset in parallel (`BOOK_JOBS`, default
all cores); on a 44-core machine the whole script takes about 20 minutes with a cold cache. The cache is keyed on the toolchain and dependency pins, not
on the Lean sources: after changing Lean code, rebuild the oleans and run with `BOOK_REFRESH=1`
(the build warns when sources are newer than the cache). CI keys its cache on the sources.

## Adding or changing content

* New LaTeX constructs: the converter stops with `file:line: unsupported command \foo`. Add it to
  `parser.py` (and a test in `checks/`); do not work around it in the `.tex` unless it is wrong.
* A wrong Talagrand number (a tag citing several statements): add the label to
  `talagrand/overrides.toml`.
* Styling: `talagrand/theme.typ`. Namespaces opened when Lean prints a statement: `lean-opens`.
