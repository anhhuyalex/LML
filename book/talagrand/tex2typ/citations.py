"""Short forms of citations: the authors and the year of an entry of ``biblio.bib``.

The books have no bibliography page, so a citation is typeset as ``Bayati and Montanari (2011)``.
"""
from __future__ import annotations

import re
from functools import cache
from pathlib import Path

BIBLIOGRAPHY = Path(__file__).resolve().parents[3] / "blueprint/src/biblio.bib"
ENTRY = re.compile(r"^@\w+\s*\{\s*([^,\s]+)\s*,", re.MULTILINE)


def field(entry: str, name: str) -> str:
    """The value of a field, a number or a text in braces, or the empty string."""
    match = re.search(rf"\b{name}\s*=\s*(\d+|\{{)", entry, re.IGNORECASE)
    if not match:
        return ""
    if match.group(1) != "{":
        return match.group(1)
    depth, end = 1, match.end()
    while depth and end < len(entry):
        depth += {"{": 1, "}": -1}.get(entry[end], 0)
        end += 1
    return entry[match.end():end - 1]


def surname(author: str) -> str:
    """The surname of an author in the form ``M. Bayati`` or ``Bayati, M.``."""
    author = " ".join(author.split())
    return author.split(",")[0] if "," in author else author.rsplit(" ", 1)[-1]


def read_bibliography(text: str) -> dict[str, tuple[str, str]]:
    """The authors, in LaTeX, and the year of each entry."""
    starts = list(ENTRY.finditer(text))
    entries = {}
    for match, following in zip(starts, [*starts[1:], None]):
        entry = text[match.end():following.start() if following else len(text)]
        names = [surname(a) for a in re.split(r"\s+and\s+", field(entry, "author").strip()) if a]
        if len(names) > 3:
            authors = names[0] + " et al."
        else:
            authors = " and ".join(filter(None, [", ".join(names[:-1]), *names[-1:]]))
        entries[match.group(1)] = (authors, field(entry, "year").strip())
    return entries


@cache
def bibliography() -> dict[str, tuple[str, str]]:
    return read_bibliography(BIBLIOGRAPHY.read_text(encoding="utf-8"))
