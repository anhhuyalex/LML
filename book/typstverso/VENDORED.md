# Vendored TypstVerso

Source: <https://github.com/Shreyas4991/TypstVerso> at commit
`e00a419e35ac2fa4ebec5c6bbdc22b74480642e0` (Apache-2.0, see `LICENSE.txt`).
Only what the Talagrand book needs is copied: `build.py`, `ExportLean.lean`, `typst/lean.typ`,
`templates/html/{book.html,reader.js,tooltips.js,tooltips.css}` (plus the new `book-nav.js`/`book-nav.css`). The sample documents, the other
templates, the demo Lean project and the SubVerso patch are **not** used.

`packages/preview/mitex/0.2.7/` is the Typst package [mitex](https://typst.app/universe/package/mitex)
(Apache-2.0), vendored so that builds work offline. `scripts/build_talagrand_book.sh` points
`TYPST_PACKAGE_PATH` at it.

## Why not the stock workflow

TypstVerso expects its own Lean project and quotes whole declarations, which needs a patched
SubVerso. LML already builds its Lean code, and the book shows only statements. So the book asks
Lean for `#check <name>` (through `ExportLean.lean --commands`) in the already
built LML environment. This needs no patch and does not touch LML's SubVerso, which verso uses.

## Changes (all marked `LML:` in the files)

`ExportLean.lean`
* `withFreshBinderIds`: each pretty-printer run names its binders with its own prefix. Without this,
  SubVerso's second print of a subterm reuses the ids of binders already in its context, a variable's
  type then mentions itself, and Lean 4.36.0-rc2's type class cache (`SynthNorm.addFVars`) recurses
  until `Stack overflow detected. Aborting.` Seen on
  `#check SpinGlasses.exists_coupling_fibre_removedSitesDensity_good`. Drop it once Lean or SubVerso
  keeps the ids apart.

`build.py`
* `--prebuilt`: do not run `lake update` or patch SubVerso, and build only the two SubVerso modules
  that `ExportLean.lean` imports (`SubVerso.Module`, `SubVerso.Signature`); the project is built.
  The cache fingerprint then covers the toolchain/dependency pins (by content) and `ExportLean.lean`,
  not `build.py` or the Lean sources (see `CACHE_FORMAT`); a warning reports stale sources.
* `--export-script`: `ExportLean.lean` lives next to `build.py`, not in the Lean project.
* Several entry files in one run: all requests are discovered first, so Lean runs once.
* `lean.json` is compact: shared tooltip table (`compact_cache`/`expand_cache`), raw `fragments`
  dropped (25 MB instead of 160 MB).
* HTML export also collects `book-link` / `book-anchor` metadata (cross-references and their targets).
* `--light-pdf`: no Lean hover annotations, no hover boxes (`lean-plain` input) and no accessibility
  tags (`--no-pdf-tags`). A whole book has over 100 000 hover regions; the full PDF was 103 MB
  and is 7 MB this way.
* `--jobs N`: export entry files in parallel (they are independent Typst runs). Up to `EXTRACTION_JOBS`
  Lean processes also share the inline commands.
* `split_data`: each entry gets a data file with only the Lean results it uses (`typst/entry-data/`);
  every Typst run parses its whole data file. One `typst eval` answers the three questions about a
  laid-out document instead of three runs.
* `is_current`/`write_stamp`: an HTML page is kept if nothing it was made from has changed. Its stamp
  (`build/.stamps/`) records the contents of every file Typst read, the templates, `build.py`, the
  Typst version, the fonts and the page itself.

`typst/lean.typ`
* `lean-data` input: the file with the Lean results (default `lean.json`).
* `lean-plain` input (hover boxes off), `lean-command(source: false)`, and `lean-signature(name, opens:, width:)` (a `#check` with
  `format.width` and `open … in`).
* `lean-tooltip(part)` resolves the shared tooltip table.
* `lean-inline-index`: saved inline commands are looked up in a dictionary. Upstream searches the whole
  list for each command, and Typst keeps every comparison in its cache; with 5400 signatures the
  whole-book PDF ran out of memory on the CI runner.
* `lean-merge-tokens`: with `lean-plain`, neighbouring tokens of one colour are one piece of text, and
  no token is wrapped in `context`.

`templates/html/`
* `tooltips.js`/`tooltips.css`: `<a class="book-link">` overlays; `reader.js`: anchor targets.
* `book.html`: the Contents pane is a three-column grid (pane, splitter, pages) with a hide button,
  a "Book home" link and a container for the whole-book tree. Pages link to the new
  `book-nav.js`/`book-nav.css` (new files, not inlined: the script is shared by all pages).
* `book-nav.js`/`book-nav.css` (new): resizable and collapsible pane, whole-book contents read from
  `toc.json` (written by `talagrand/make_toc.py`). Tests: `talagrand/checks/check_nav.cjs`.

## Updating

Copy the new upstream files over, re-apply the changes above (search for `LML:`), run
`python3 -m unittest discover -s book/talagrand/checks -p 'check_*.py'` and a full build.
`lml-changes.patch` is the exact difference to the pinned upstream commit (it applies with
`patch -p1` to a checkout of that commit).
