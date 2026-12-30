#!/usr/bin/env python3
"""Count source patterns that the Mathlib conventions discourage or recommend, by library area.

The counts are a guide for reviews and not a pass or fail check. Comments and strings are removed
first, so only code is counted. Declarations and tactics are recognized by their keywords, which
makes the numbers approximate; they are meant to be compared between revisions.

Usage: python3 scripts/audit_mathlib_conventions.py [--root DIR] [--total] [--list PATTERN]

  --root DIR      the library folder (default: LeanMachineLearning); for a comparison with Mathlib
                  use `--root .lake/packages/mathlib/Mathlib --total`
  --total         print only the total, not one column for each folder of the library
  --list PATTERN  print the file and line of each match of the named pattern instead of counts

The report that uses these counts is docs/LML_mathlib_conventions_audit.md.
"""
import argparse
import collections
import os
import re

DECL = r"^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|nonrec)\s+)*"
PATTERNS = {
    "theorem or lemma": DECL + r"(?:theorem|lemma)\b",
    "definition": DECL + r"(?:noncomputable\s+)?(?:def|abbrev|structure|class)\b",
    "noncomputable section": r"^noncomputable section\b",
    "sorry": r"\bsorry\b",
    "erw": r"\berw\b",
    "simp_all": r"\bsimp_all\b",
    "simp at *": r"\bsimp\w*[^\n;]*\bat \*",
    "simp only": r"\bsimp only\b",
    "convert": r"\bconvert\b",
    "convert without using": r"\bconvert\b(?![^\n]*\busing\b)[^\n]*$",
    "rw [show ...]": r"\brw \[\s*(?:← )?show\b",
    "consecutive rw": r"^([ \t]+)rw \[[^\]\n]*\]\n(?=\1rw \[)",
    "have": r"\bhave\b",
    "one-use have ... exact h": r"\bhave (\w+) :=[^\n]*(?:\n[^\n]*)?\n[ \t]*exact \1[ \t]*$",
    "by exact": r"\bby\s+exact\b",
    "by rfl": r"\bby\s+rfl\b",
    "fun ... =>": r"\bfun\b[^\n|]*?=>",
    "fun ... ↦": r"\bfun\b[^\n|]*?↦",
    "Type _ or Sort _": r"\b(?:Type|Sort) _",
    "set_option": r"^\s*set_option\b",
    "maxHeartbeats": r"\bmaxHeartbeats\b",
    "import of Tau Ceti": r"^(?:public )?import TauCeti\b",
}
REGEX = {name: re.compile(p, re.M) for name, p in PATTERNS.items()}
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
LONG_FILE = 1000


def code(text):
    """The text with comments and strings blanked; line breaks are kept."""
    out, pos, depth, start = [], 0, 0, 0
    blank = lambda s: re.sub(r"[^\n]", " ", s)
    while m := TOKEN.search(text, pos):
        token = m.group()
        if depth == 0:
            out.append(text[start:m.start()])
            start = m.start()
        if token == "/-":
            depth += 1
        elif token == "-/":
            depth = max(depth - 1, 0)
        elif depth > 0:
            # inside a block comment only the delimiters count
            pos = m.start() + 1
            continue
        pos = m.end()
        if depth == 0:
            out.append(blank(text[start:pos]))
            start = pos
    out.append(text[start:] if depth == 0 else blank(text[start:]))
    return "".join(out)


def files(root):
    """The Lean files below the folder `root`, sorted."""
    for folder, subfolders, names in os.walk(root):
        subfolders.sort()
        for name in sorted(names):
            if name.endswith(".lean"):
                yield os.path.join(folder, name)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", default="LeanMachineLearning")
    parser.add_argument("--total", action="store_true")
    parser.add_argument("--list", choices=PATTERNS, metavar="PATTERN")
    args = parser.parse_args()
    counts = collections.defaultdict(collections.Counter)
    for path in files(args.root):
        with open(path, encoding="utf-8") as f:
            text = f.read()
        source = code(text)
        if args.list:
            for m in REGEX[args.list].finditer(source):
                number = source.count("\n", 0, m.start()) + 1
                print(f"{path}:{number}: {text.splitlines()[number - 1].strip()}")
            continue
        parts = os.path.relpath(path, args.root).split(os.sep)
        area = parts[0] if len(parts) > 1 else "(top level)"
        count = collections.Counter({k: len(r.findall(source)) for k, r in REGEX.items()})
        lines = text.count("\n")
        count.update({"files": 1, "lines": lines, f"files over {LONG_FILE} lines": lines > LONG_FILE,
                      "files without module docstring": "/-!" not in text})
        counts["total"] += count
        if not args.total:
            counts[area] += count
    if args.list:
        return
    areas = sorted((a for a in counts if a != "total"), key=lambda a: -counts[a]["lines"])
    areas = ["total", *areas]
    rows = ["files", "lines", f"files over {LONG_FILE} lines", "files without module docstring",
            *PATTERNS]
    print("| Pattern | " + " | ".join(areas) + " |")
    print("|---|" + "---:|" * len(areas))
    for row in rows:
        print(f"| {row} | " + " | ".join(f"{counts[a][row]:,}" for a in areas) + " |")


if __name__ == "__main__":
    main()
