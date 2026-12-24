"""LaTeX -> AST for the blueprint subset (see ``model``).

The parser works on one source string and passes ``(lo, hi)`` windows around, so every
error can report the line of the original file.
"""
from __future__ import annotations

import re
import unicodedata
from typing import Iterator

from .citations import bibliography
from .errors import ConversionError
from .model import (Block, Center, DisplayMath, Document, Environment, Heading, Inline, LineBreak, Link,
                    ListBlock, ListItem, Math, Meta, Paragraph, Proof, Ref, RunInHead, Styled, Table,
                    TableCell, TableRow, Text)
from .scanner import find_matching_end, read_group, read_optional, skip_space

NBSP = "\u00a0"
THEOREM_KINDS = {"theorem", "lemma", "proposition", "corollary", "definition", "remark"}
HEADING_LEVELS = {"chapter": 0, "section": 1, "subsection": 2, "subsubsection": 3}
STYLES = {"emph": "emph", "textit": "emph", "textbf": "strong", "texttt": "mono"}
IGNORED_COMMANDS = {"medskip", "smallskip", "bigskip", "noindent", "newpage", "clearpage"}
FLAG_COMMANDS = {"leanok", "notready", "mathlibok"}
# The source tags: ``\talsource`` (Talagrand) and ``\zksource`` (Krzakala--Zdeborova).
SOURCE_COMMANDS = {"talsource", "zksource"}
NUMBERED_EQUATION = re.compile(r"\\begin\{equation\}(?P<body>.*?)\\end\{equation\}", re.DOTALL)
EQUATION_LABEL = re.compile(r"\\label\{([^}]*)\}")
# Commands whose single argument is a comma separated list of names or labels.
LIST_COMMANDS = {"lean", "uses"}
ACCENTS = {'"': "\u0308", "'": "\u0301", "`": "\u0300", "^": "\u0302", "~": "\u0303",
           "H": "\u030b", "c": "\u0327", "v": "\u030c"}
LETTER_SYMBOLS = {"l": "ł", "L": "Ł", "o": "ø", "O": "Ø", "ss": "ß", "dots": "…", "ldots": "…",
                  "textbackslash": "\\"}
ESCAPED_CHARACTERS = set("_{}%&#$")
# A backslash at the end of a line is TeX's control space (``a.e.\`` before a newline).
SPACING = {" ": " ", "\n": " ", ",": "\u2009", ";": " ", ":": " ", "-": "", "/": ""}
REF_PREFIX = re.compile(r"\b(Theorem|Lemma|Proposition|Corollary|Definition|Remark|Section)" + NBSP + r"$")

# Tokens that end a run of plain text: math (to be skipped over), environments, headings.
BLOCK_TOKEN = re.compile(r"""
    (?P<dollar2>(?<!\\)\$\$)
  | (?P<dollar>(?<!\\)\$)
  | (?P<bracket>(?<!\\)\\\[)
  | (?P<begin>\\begin\{(?P<env>[A-Za-z*]+)\})
  | (?P<heading>\\(?P<hkind>chapter|section|subsection|subsubsection)\*?\s*\{)
  | (?P<para>\\paragraph\s*\{)
""", re.X)
BLANK_LINE = re.compile(r"\n[ \t]*\n")
LIST_TOKEN = re.compile(r"\\item\b|\\begin\{(?:itemize|enumerate)\}|\\end\{(?:itemize|enumerate)\}")
COMMENT = re.compile(r"(?<!\\)%[^\n]*")


def strip_comments(text: str) -> str:
    """Blank out ``%`` comments, keeping offsets (and so line numbers) unchanged."""
    return COMMENT.sub(lambda m: " " * len(m.group()), text)


class Parser:
    def __init__(self, text: str, filename: str = "<tex>"):
        self.text = tag_equations(strip_comments(text))
        self.filename = filename

    # ------------------------------------------------------------------ helpers
    def error(self, message: str, offset: int) -> ConversionError:
        return ConversionError(message, self.text, offset, self.filename)

    def group(self, pos: int) -> tuple[int, int, int]:
        return read_group(self.text, pos, self.filename)

    def closing_dollar(self, start: int, double: bool) -> int:
        """Index of the ``$`` (or ``$$``) closing the math that starts at ``start``."""
        needle = "$$" if double else "$"
        i = start
        while True:
            i = self.text.find(needle, i)
            if i < 0:
                raise self.error("unterminated math", start)
            if self.text[i - 1] == "\\" and self.text[i - 2] != "\\":
                i += 1
                continue
            return i

    # ------------------------------------------------------------------- inline
    def parse_inline(self, lo: int, hi: int) -> list[Inline]:
        out: list[Inline] = []
        buffer: list[str] = []

        def flush_text() -> None:
            if buffer:
                out.append(Text(self.typographic("".join(buffer))))
                buffer.clear()

        pos = lo
        while pos < hi:
            c = self.text[pos]
            if c == "$":
                double = self.text.startswith("$$", pos)
                skip = 2 if double else 1
                end = self.closing_dollar(pos + skip, double)
                flush_text()
                if double:
                    raise self.error("display math ($$) inside running text", pos)
                out.append(Math(self.text[pos + 1:end].strip()))
                pos = end + 1
            elif c == "\\":
                pos = self.parse_command(pos, hi, out, buffer, flush_text)
            elif c == "~":
                buffer.append(NBSP)
                pos += 1
            elif c in "{}":
                pos += 1  # plain TeX grouping has no visible effect here
            else:
                buffer.append(c)
                pos += 1
        flush_text()
        return out

    @staticmethod
    def typographic(text: str) -> str:
        """TeX quotes: ``quoted'' -> “quoted”."""
        return text.replace("``", "\u201c").replace("''", "\u201d").replace("`", "\u2018")

    def parse_command(self, pos: int, hi: int, out: list[Inline], buffer: list[str], flush_text) -> int:
        """Handle the command at ``text[pos] == '\\'``; return the next position."""
        m = re.compile(r"\\([A-Za-z]+)").match(self.text, pos)
        if not m:  # control symbol such as \\ \_ \" \,
            return self.parse_control_symbol(pos, hi, out, buffer, flush_text)
        name = m.group(1)
        after = m.end()
        if name in STYLES or name == "text":
            lo_, hi_, after = self.group(skip_space(self.text, after))
            children = self.parse_inline(lo_, hi_)
            flush_text()
            if name == "text":
                out.extend(children)
            else:
                out.append(Styled(STYLES[name], children))
            return after
        if name == "href":
            url_lo, url_hi, after = self.group(skip_space(self.text, after))
            lo_, hi_, after = self.group(skip_space(self.text, after))
            url = re.sub(r"\\([_{}%&#$])", r"\1", self.text[url_lo:url_hi].strip())
            flush_text()
            out.append(Link(url, self.parse_inline(lo_, hi_)))
            return after
        if name == "ref":
            lo_, hi_, after = self.group(after)
            prefix_match = REF_PREFIX.search("".join(buffer))
            prefix = None
            if prefix_match:
                prefix = prefix_match.group(1)
                kept = "".join(buffer)[:prefix_match.start()]
                buffer.clear()
                buffer.append(kept)
            flush_text()
            out.append(Ref(self.text[lo_:hi_].strip(), prefix))
            return after
        if name == "label":
            lo_, hi_, after = self.group(after)
            flush_text()
            out.append(Meta("label", self.text[lo_:hi_].strip()))
            return after
        if name in LIST_COMMANDS:
            lo_, hi_, after = self.group(skip_space(self.text, after))
            names = [n.strip() for n in self.text[lo_:hi_].split(",") if n.strip()]
            flush_text()
            out.append(Meta(name, names))
            return after
        if name in SOURCE_COMMANDS:
            lo_, hi_, after = self.group(after)
            flush_text()
            out.append(Meta("talsource", self.parse_inline(lo_, hi_)))  # a source tag of any book
            return after
        if name == "litsource":
            # Any other source, named in full. It is typeset in place, as the LaTeX macro does, and it
            # does not number the statement: its numbers are not those of the book.
            lo_, hi_, after = self.group(after)
            flush_text()
            out.append(Styled("strong", [Text("["), *self.parse_inline(lo_, hi_), Text("]")]))
            return after
        if name == "cite":
            flush_text()
            return self.parse_citation(pos, after, out)
        if name == "texorpdfstring":
            # `\texorpdfstring{typeset}{bookmark}`: the document keeps the typeset form
            lo_, hi_, after = self.group(skip_space(self.text, after))
            _, _, after = self.group(skip_space(self.text, after))
            flush_text()
            out.extend(self.parse_inline(lo_, hi_))
            return after
        if name in FLAG_COMMANDS:
            flush_text()
            out.append(Meta("flag", name))
            return after
        if name in IGNORED_COMMANDS:
            return after
        if name in LETTER_SYMBOLS:
            buffer.append(LETTER_SYMBOLS[name])
            if self.text.startswith("{}", after):
                after += 2  # `Lata\l{}a`: the empty group only terminates the command
            elif name == "textbackslash":
                after = skip_space(self.text, after)  # TeX drops the space after a control word
            return after
        if name in ACCENTS:
            return self.parse_accent(ACCENTS[name], skip_space(self.text, after), buffer)
        raise self.error(f"unsupported command \\{name}", pos)

    def parse_citation(self, pos: int, after: int, out: list[Inline]) -> int:
        """``\\cite[note]{keys}`` becomes ``Authors (year, note)`` for each key."""
        note: list[Inline] = []
        after = skip_space(self.text, after)
        if self.text.startswith("[", after):
            close = self.text.find("]", after)
            if close < 0:
                raise self.error("unterminated optional argument", pos)
            note, after = [Text(", "), *self.parse_inline(after + 1, close)], close + 1
        lo_, hi_, after = self.group(skip_space(self.text, after))
        keys = [key.strip() for key in self.text[lo_:hi_].split(",") if key.strip()]
        for i, key in enumerate(keys):
            if key not in bibliography():
                raise self.error(f"citation of an unknown entry {key}", pos)
            authors, year = bibliography()[key]
            names = Parser(authors, f"biblio.bib, {key}")
            out += [Text("; ")] * (i > 0) + names.parse_inline(0, len(names.text))
            out += [Text(f" ({year}"), *(note if i == len(keys) - 1 else []), Text(")")]
        return after

    def parse_control_symbol(self, pos: int, hi: int, out: list[Inline], buffer: list[str], flush_text) -> int:
        if pos + 1 >= hi:
            raise self.error("dangling backslash", pos)
        c = self.text[pos + 1]
        if c == "\\":
            flush_text()
            out.append(LineBreak())
            return pos + 2
        if c in ESCAPED_CHARACTERS:
            buffer.append(c)
            return pos + 2
        if c in SPACING:
            buffer.append(SPACING[c])
            return pos + 2
        if c in ACCENTS:
            return self.parse_accent(ACCENTS[c], pos + 2, buffer)
        raise self.error(f"unsupported control symbol \\{c}", pos)

    def parse_accent(self, combining: str, pos: int, buffer: list[str]) -> int:
        """``\\"o`` or ``\\"{o}``: append the composed character."""
        if self.text[pos] == "{":
            lo, hi, after = self.group(pos)
            letter = self.text[lo:hi]
        else:
            letter, after = self.text[pos], pos + 1
        buffer.append(unicodedata.normalize("NFC", letter + combining))
        return after

    # ------------------------------------------------------------------- blocks
    def parse_blocks(self, lo: int, hi: int) -> list[Block]:
        blocks: list[Block] = []
        flush_from = pos = lo
        while True:
            m = BLOCK_TOKEN.search(self.text, pos, hi)
            if m is None:
                break
            if m.group("dollar"):  # inline math: part of the running text, skip over it
                pos = self.closing_dollar(m.end(), False) + 1
                continue
            blocks.extend(self.paragraphs(flush_from, m.start()))
            if m.group("dollar2"):
                end = self.closing_dollar(m.end(), True)
                blocks.append(DisplayMath(self.text[m.end():end].strip()))
                pos = end + 2
            elif m.group("bracket"):
                end = self.text.find("\\]", m.end())
                if end < 0 or end > hi:
                    raise self.error("unterminated \\[", m.start())
                blocks.append(DisplayMath(self.text[m.end():end].strip()))
                pos = end + 2
            elif m.group("begin"):
                block, pos = self.parse_environment(m, hi)
                blocks.append(block)
            elif m.group("heading"):
                block, pos = self.parse_heading(m)
                blocks.append(block)
            else:  # \paragraph{...}
                lo_, hi_, pos = self.group(m.end() - 1)
                blocks.append(RunInHead(self.parse_inline(lo_, hi_)))
            flush_from = pos
        blocks.extend(self.paragraphs(flush_from, hi))
        return blocks

    def paragraphs(self, lo: int, hi: int) -> Iterator[Paragraph]:
        """Running text between block tokens, split at blank lines."""
        start = lo
        for blank in list(BLANK_LINE.finditer(self.text, lo, hi)) + [None]:
            end = hi if blank is None else blank.start()
            if self.text[start:end].strip():
                yield Paragraph(self.parse_inline(start, end))
            if blank is not None:
                start = blank.end()

    def parse_heading(self, m: re.Match) -> tuple[Heading, int]:
        lo, hi, pos = self.group(m.end() - 1)
        title = self.parse_inline(lo, hi)
        label = None
        probe = skip_space(self.text, pos)
        if self.text.startswith("\\label", probe):
            lo, hi, pos = self.group(probe + len("\\label"))
            label = self.text[lo:hi].strip()
        return Heading(HEADING_LEVELS[m.group("hkind")], title, label), pos

    def parse_environment(self, m: re.Match, hi: int) -> tuple[Block, int]:
        name = m.group("env")
        body_lo = m.end()
        end = find_matching_end(self.text, name, body_lo, self.filename)
        after = end + len(f"\\end{{{name}}}")
        if name in THEOREM_KINDS:
            title = None
            optional = read_optional(self.text, body_lo, self.filename)
            if optional:
                title = self.parse_inline(optional[0], optional[1])
                body_lo = optional[2]
            return self.make_environment(name, title, self.parse_blocks(body_lo, end)), after
        if name == "proof":
            blocks = self.parse_blocks(body_lo, end)
            harvest_meta(blocks)  # \leanok / \uses carry nothing for the book
            return Proof(blocks), after
        if name in {"itemize", "enumerate"}:
            return ListBlock(name == "enumerate", self.parse_items(body_lo, end)), after
        if name == "align*":
            return DisplayMath(self.text[m.start():after].strip()), after
        if name in {"center", "table"}:
            blocks = self.parse_blocks(body_lo, end)
            return Center(blocks), after
        if name == "tabular":
            return self.parse_tabular(body_lo, end), after
        raise self.error(f"unsupported environment {name}", m.start())

    def parse_tabular(self, body_lo: int, end: int) -> Table:
        pos = skip_space(self.text, body_lo)
        optional = read_optional(self.text, pos, self.filename)
        if optional:
            pos = skip_space(self.text, optional[2])
        col_lo, col_hi, content_lo = self.group(pos)
        col_spec = self.text[col_lo:col_hi]
        align_map = {"l": "left", "c": "center", "r": "right"}
        alignments = [align_map[c] for c in col_spec if c in align_map]
        if not alignments:
            alignments = ["left"]

        rows: list[TableRow] = []
        current_cells: list[TableCell] = []
        cell_lo = content_lo
        depth = 0
        in_math = False
        hline_before = False
        i = content_lo

        while i < end:
            c = self.text[i]
            if c == "\\":
                if i + 6 <= end and self.text[i:i + 6] == r"\hline":
                    s_sub = self.text[cell_lo:i].strip()
                    if not current_cells and not s_sub and not rows:
                        hline_before = True
                    elif rows and not current_cells and not s_sub:
                        rows[-1].hline_after = True
                    i += 6
                    cell_lo = i
                    continue
                elif i + 2 <= end and self.text[i:i + 2] == r"\\":
                    cell_inlines = self.parse_inline(cell_lo, i)
                    current_cells.append(TableCell(cell_inlines))
                    rows.append(TableRow(current_cells, hline_after=False))
                    current_cells = []
                    i += 2
                    cell_lo = i
                    continue
                else:
                    i += 2
                    continue
            elif c == "$":
                in_math = not in_math
            elif not in_math:
                if c == "{":
                    depth += 1
                elif c == "}":
                    depth -= 1
                elif depth == 0 and c == "&":
                    cell_inlines = self.parse_inline(cell_lo, i)
                    current_cells.append(TableCell(cell_inlines))
                    i += 1
                    cell_lo = i
                    continue
            i += 1

        if cell_lo < end and self.text[cell_lo:end].strip():
            cell_inlines = self.parse_inline(cell_lo, end)
            current_cells.append(TableCell(cell_inlines))
        if current_cells:
            rows.append(TableRow(current_cells, hline_after=False))

        return Table(alignments, rows, hline_before=hline_before)

    def parse_items(self, lo: int, hi: int) -> list[ListItem]:
        """Split a list body at its own ``\\item`` tokens (nested lists are skipped)."""
        starts: list[int] = []
        depth = 0
        for m in LIST_TOKEN.finditer(self.text, lo, hi):
            if m.group().startswith("\\begin"):
                depth += 1
            elif m.group().startswith("\\end"):
                depth -= 1
            elif depth == 0:
                starts.append(m.start())
        if not starts or self.text[lo:starts[0]].strip():
            raise self.error("list body must start with \\item", lo)
        items = []
        for index, start in enumerate(starts):
            stop = starts[index + 1] if index + 1 < len(starts) else hi
            body_lo = start + len("\\item")
            marker = None
            optional = read_optional(self.text, skip_space(self.text, body_lo), self.filename)
            if optional:
                marker = self.parse_inline(optional[0], optional[1])
                body_lo = optional[2]
            items.append(ListItem(marker, self.parse_blocks(body_lo, stop)))
        return items

    def make_environment(self, kind: str, title: list[Inline] | None, blocks: list[Block]) -> Environment:
        meta = harvest_meta(blocks)
        return Environment(kind, title, meta.get("label"), meta.get("lean", []),
                           meta.get("talsource"), blocks)

    # ----------------------------------------------------------------- document
    def parse_document(self) -> Document:
        blocks = self.parse_blocks(0, len(self.text))
        chapters = [b for b in blocks if isinstance(b, Heading) and b.level == 0]
        if len(chapters) != 1 or blocks[0] is not chapters[0]:
            raise ConversionError("expected exactly one \\chapter at the start", self.text, 0, self.filename)
        document = Document(chapters[0].title, chapters[0].label)
        current = document.front
        for block in blocks[1:]:
            if isinstance(block, Heading) and block.level == 1:
                current = []
                document.sections.append(current)
            current.append(block)
        return document


def tag_equations(text: str) -> str:
    """Replace numbered equations by tagged displays, so that they need no counter in the book.

    The ``n``-th ``equation`` of a file becomes ``\\[ ... \\tag{En} \\]`` and ``\\eqref`` to its label
    becomes ``(En)``. Line numbers do not change.
    """
    names: dict[str, str] = {}
    count = 0

    def display(m: re.Match) -> str:
        nonlocal count
        count += 1
        body = m.group("body")
        for label in EQUATION_LABEL.findall(body):
            names[label] = f"E{count}"
        body = EQUATION_LABEL.sub("", body)
        return f"\\[{body}\\tag{{E{count}}}\\]"

    text = NUMBERED_EQUATION.sub(display, text)
    return re.sub(r"\\eqref\{([^}]*)\}",
                  lambda m: f"({names[m.group(1)]})" if m.group(1) in names else m.group(), text)


def harvest_meta(blocks: list[Block]) -> dict:
    """Remove ``Meta`` inline nodes from the top-level paragraphs and return their values.

    Paragraphs left empty (they only held ``\\label``/``\\lean``/... commands) are dropped.
    """
    found: dict = {}
    for block in list(blocks):
        if not isinstance(block, Paragraph):
            continue
        kept = []
        for node in block.inlines:
            if not isinstance(node, Meta):
                kept.append(node)
            elif node.kind == "lean":
                found.setdefault("lean", []).extend(node.value)
            elif node.kind in {"label", "talsource"}:
                found[node.kind] = node.value
        block.inlines = kept
        if all(isinstance(n, Text) and not n.value.strip() for n in kept):
            blocks.remove(block)
    return found


def parse_file(path) -> Document:
    from pathlib import Path
    path = Path(path)
    return Parser(path.read_text(encoding="utf-8"), str(path)).parse_document()
