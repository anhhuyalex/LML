#!/usr/bin/env python3
"""Check the `\\uses{...}` dependency graph of the blueprint before `leanblueprint web` runs.

plasTeX's dependency graph fails in two ways that only show up in CI:

* `Label '...' could not be resolved` when a `\\uses` target has no matching `\\label`
  (typically a wrong prefix such as `thm:` for a `prop:` label);
* `RecursionError: maximum recursion depth exceeded` in `depgraph.ancestors` when the `\\uses`
  graph has a cycle (for example a special case that `\\uses` the general theorem while the
  general theorem `\\uses` the special case).

This script collects, for every labelled environment in `blueprint/src/**/*.tex`, the `\\uses`
targets of the environment and of the proof that follows it, then reports unresolved targets
and every cycle.

It also reports chapters that `content.tex` does not include, because they are never rendered, and
every `\\ref`, `\\eqref` or `\\cref` whose label is not in an included file.

Usage: python3 scripts/check_blueprint_uses.py   (exit 1 if there is any problem)
"""
import glob
import os
import re
import sys

SRC = "blueprint/src"
TEX = f"{SRC}/**/*.tex"
ENV = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition|remark|example|exercise|"
    r"conjecture|proof)\}")
LABEL = re.compile(r"\\label\{([^}]*)\}")
USES = re.compile(r"\\uses\{([^}]*)\}")
COMMENT = re.compile(r"(?<!\\)%.*")
INPUT = re.compile(r"\\input\{([^}]*)\}")
REF = re.compile(r"\\(?:ref|eqref|[cC]ref|autoref)\{([^}]*)\}")


def read(path):
    """The text of a file without TeX comments (from an unescaped % on); lines are kept."""
    with open(path, encoding="utf-8") as f:
        return COMMENT.sub("", f.read())


def included(name, seen):
    """Adds the path of `name` and of the files it includes to the list `seen`."""
    path = os.path.join(SRC, name if name.endswith(".tex") else name + ".tex")
    if path not in seen and os.path.exists(path):
        seen.append(path)
        for child in INPUT.findall(read(path)):
            included(child, seen)
    return seen


def rendering_problems():
    """Chapters with content that are not included, and references to labels that are not rendered."""
    files = included("content.tex", [])
    texts = {path: read(path) for path in files}
    labels = {x for text in texts.values() for x in LABEL.findall(text)}
    for path in sorted(glob.glob(f"{SRC}/chapters/*.tex") + glob.glob(f"{SRC}/appendix/*.tex")):
        if path not in texts and "\\begin{" in read(path):
            yield f"{path} is not included in content.tex"
    for path, text in texts.items():
        for m in REF.finditer(text):
            for x in (x.strip() for x in m.group(1).split(",")):
                if x and x not in labels:
                    yield (f"reference to {x!r}, which has no rendered label, in "
                           f"{path}:{text.count(chr(10), 0, m.start()) + 1}")


def graph():
    edges, where = {}, {}
    for path in sorted(glob.glob(TEX, recursive=True)):
        text = read(path)
        starts = [(m.start(), m.group(1)) for m in ENV.finditer(text)]
        current = None
        for i, (pos, env) in enumerate(starts):
            block = text[pos:starts[i + 1][0] if i + 1 < len(starts) else len(text)]
            uses = {u.strip() for g in USES.findall(block) for u in g.split(",") if u.strip()}
            label = LABEL.search(block)
            if env != "proof" and label:
                current = label.group(1)
                where[current] = f"{path}:{text.count(chr(10), 0, pos) + 1}"
                edges.setdefault(current, set()).update(uses)
            elif env == "proof" and current:
                edges[current].update(uses)
    return edges, where


def cycles(edges, where):
    found, colour, stack = [], {}, []
    for root in edges:
        if root in colour:
            continue
        colour[root] = 1
        stack.append(root)
        todo = [iter(sorted(edges[root]))]
        while todo:
            nxt = next(todo[-1], None)
            if nxt is None:
                todo.pop()
                colour[stack.pop()] = 2
                continue
            if nxt not in where:
                continue
            if colour.get(nxt) == 1:
                found.append(stack[stack.index(nxt):] + [nxt])
            elif nxt not in colour:
                colour[nxt] = 1
                stack.append(nxt)
                todo.append(iter(sorted(edges.get(nxt, ()))))
    return found


def main():
    edges, where = graph()
    bad = 0
    for src, targets in sorted(edges.items()):
        for t in sorted(targets - where.keys()):
            print(f"unresolved \\uses target {t!r} in {src} ({where[src]})")
            bad += 1
    for cyc in cycles(edges, where):
        print("cycle: " + " -> ".join(cyc))
        for node in cyc[:-1]:
            print(f"    {node} at {where[node]}")
        bad += 1
    for problem in rendering_problems():
        print(problem)
        bad += 1
    print("OK: no unresolved \\uses targets and no cycles." if bad == 0 else f"{bad} problem(s).")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
