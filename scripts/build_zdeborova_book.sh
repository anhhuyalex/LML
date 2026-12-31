#!/usr/bin/env bash
# Build the Krzakala--Zdeborova book: per-section HTML pages and a whole-book PDF.
#
#   scripts/build_zdeborova_book.sh [OUTPUT_DIR]         full build (needs the built Lean project)
#   scripts/build_zdeborova_book.sh --check [OUTPUT_DIR] only convert and compile without Lean data
#
# OUTPUT_DIR defaults to home_page/zdeborova. It is the same pipeline as build_talagrand_book.sh:
# the converter, theme, landing page and checks of book/talagrand are shared, and book/zdeborova/book.toml
# holds the settings of this book (source tag, subtitle). Set BOOK_REFRESH=1 to extract the Lean
# signatures again (cached in book/typstverso/typst/lean.json, shared with the Talagrand book).
# Run it from anywhere; it needs `typst` (>= 0.15), python3 (>= 3.11) and, for the full build, `lake`.
set -euo pipefail

cd "$(dirname "$0")/.."
check_only=false
if [[ "${1:-}" == "--check" ]]; then
  check_only=true
  shift
fi
output="${1:-home_page/zdeborova}"

chapters=(blueprint/src/chapters/inference_zdeborova.tex)
shared=book/talagrand          # converter, theme and page scripts used by every book
book=book/zdeborova
viewer=book/typstverso
pdf_name=statistical-physics-inference.pdf
lead="A book version of the Lean blueprint chapter on the lecture notes <em>Statistical Physics Methods in Optimization and Machine Learning</em> by Krzakala and Zdeborov&aacute;. Every statement shows the signature of the Lean declaration that proves it; hover over Lean code for types and documentation."
export TYPST_PACKAGE_PATH="$PWD/$viewer/packages"

echo "== Converting ${chapters[*]} to Typst"
PYTHONPATH="$shared" python3 -m tex2typ "${chapters[@]}" --out "$book/generated" \
  --overrides "$book/overrides.toml" --book-config "$book/book.toml"

if $check_only; then
  echo "== Compiling without Lean results"
  typst compile --root book --input lean-discover=true "$book/generated/book.typ" "$book/generated/check.pdf"
  rm -f "$book/generated/check.pdf"
  exit 0
fi

jobs="${BOOK_JOBS:-$(nproc 2>/dev/null || echo 2)}"

refresh=()
if [[ "${BOOK_REFRESH:-}" == "1" ]]; then refresh=(--refresh); fi

build() {  # build FORMAT ENTRY...
  local format="$1"; shift
  python3 "$viewer/build.py" "$@" --document "$book" --project . --module LeanMachineLearning \
    --prebuilt --library "$viewer/typst" --templates "$viewer/templates/html" --template book \
    --format "$format" --output "$book/build" --light-pdf --jobs "$jobs" ${refresh[@]+"${refresh[@]}"}
}

echo "== Building the HTML sections (extracts Lean signatures on the first run)"
sections=$(cd "$book" && ls generated/s??.typ)
build html $sections
# A restored cache can hold pages of sections that no longer exist.
for page in "$book"/build/s??.html; do
  [[ ! -e "$page" || -e "$book/generated/$(basename "$page" .html).typ" ]] || rm -- "$page"
done
echo "== Checking that every cited Lean declaration has a signature"
python3 "$shared/verify_signatures.py" "$book/generated/lean-names.json" "$viewer/typst/lean.json"
echo "== Checking that every cross-reference reaches an anchor"
python3 "$shared/verify_links.py" "$book/build"
echo "== Building the whole-book PDF"
build pdf generated/book.typ

echo "== Assembling $output"
mkdir -p "$output"
cp "$book"/build/s??.html "$output"/
cp "$book/build/book.pdf" "$output/$pdf_name"
cp "$viewer"/templates/html/book-nav.{js,css} "$output"/
python3 "$shared/make_toc.py" "$book/generated/sections.json" "$output" --pdf "$pdf_name"
python3 "$shared/make_index.py" "$book/generated/sections.json" "$output" --pdf "$pdf_name" --lead "$lead"
for file in book-nav.js book-nav.css toc.json index.html; do
  [[ -s "$output/$file" ]] || { echo "error: $output/$file is missing" >&2; exit 1; }
done
echo "Done: $output/index.html"
