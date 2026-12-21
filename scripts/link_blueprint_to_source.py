#!/usr/bin/env python3
"""Point the blueprint's Lean links at the source code on GitHub.

leanblueprint links every name in a ``\\lean{...}`` tag to ``<dochome>/find/#doc/<name>``, a page
of the API documentation (doc-gen4). This site does not build that documentation, so this script
rewrites each such link to the lines of the declaration on GitHub, as a permalink:

* declarations of this repository, at the commit given by ``--rev`` (by default ``HEAD``);
* declarations of a dependency (Mathlib, Tau Ceti, ...), at the commit ``lake-manifest.json`` pins;
* declarations of Lean itself (``Init``, ``Std``, ``Lean``), at the tag of ``lean-toolchain``.

The module and lines of each declaration come from ``scripts/declaration_ranges.lean``:

    lake env lean --run scripts/declaration_ranges.lean LeanMachineLearning blueprint/lean_decls \\
        > ranges.tsv
    python3 scripts/link_blueprint_to_source.py ranges.tsv blueprint/web

The HTML files under the web directory are rewritten in place. A link to a name without a known
source location is an error (status 1), so that a broken link never reaches the site.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

# A link leanblueprint makes for a Lean name, whatever `\dochome` is.
DOC_LINK = re.compile(r'href="[^"]*/find/#doc/([^"]+)"')

# Lean's own libraries, found under `src/` in the leanprover/lean4 repository.
LEAN_CORE_ROOTS = {"Init", "Std", "Lean", "Lake"}


class Repository(NamedTuple):
    """A GitHub repository at a fixed commit, with the folder of its checkout."""

    url: str
    rev: str
    checkout: Path | None
    source_dir: str = ""

    def blob_url(self, path: str, first: int, last: int) -> str:
        lines = f"L{first}" if first == last else f"L{first}-L{last}"
        return f"{self.url}/blob/{self.rev}/{self.source_dir}{path}#{lines}"


def github_url(remote: str) -> str:
    """The web address of a GitHub remote given as an HTTPS or SSH URL."""
    remote = remote.strip().removesuffix(".git")
    if remote.startswith("git@github.com:"):
        remote = "https://github.com/" + remote.removeprefix("git@github.com:")
    return remote


def git(project: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(project), *args], check=True, capture_output=True,
                          text=True).stdout.strip()


def dependencies(project: Path) -> list[Repository]:
    """The git dependencies of the Lake project, from its manifest."""
    manifest = json.loads((project / "lake-manifest.json").read_text())
    packages_dir = project / manifest.get("packagesDir", ".lake/packages")
    return [Repository(github_url(package["url"]), package["rev"], packages_dir / package["name"])
            for package in manifest["packages"] if package.get("type") == "git"]


def lean_core(project: Path) -> Repository:
    """The leanprover/lean4 repository at the project's toolchain tag."""
    toolchain = (project / "lean-toolchain").read_text().strip()
    return Repository("https://github.com/leanprover/lean4", toolchain.split(":")[-1], None, "src/")


def module_source(module: str, project: Path, own: Repository, deps: list[Repository],
                  core: Repository) -> tuple[Repository, str] | None:
    """The repository holding a module, and the module's path in it."""
    path = module.replace(".", "/") + ".lean"
    if module.split(".")[0] in LEAN_CORE_ROOTS:
        return core, ("lake/" + path if module.startswith("Lake") else path)
    for repository in [own, *deps]:
        if repository.checkout is not None and (repository.checkout / path).is_file():
            return repository, path
    return None


def read_ranges(path: Path) -> dict[str, tuple[str, int, int]]:
    """Name -> (module, first line, last line), from the output of declaration_ranges.lean."""
    ranges = {}
    for line in path.read_text().splitlines():
        if line.strip():
            name, module, first, last = line.split("\t")
            ranges[name] = (module, int(first), int(last))
    return ranges


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("ranges", type=Path, help="output of scripts/declaration_ranges.lean")
    parser.add_argument("web", type=Path, help="folder of the blueprint's HTML pages")
    parser.add_argument("--project", type=Path, default=Path("."), help="the Lake project root")
    parser.add_argument("--repository", help="GitHub URL of this project (default: remote origin)")
    parser.add_argument("--rev", help="commit of this project to link to (default: HEAD)")
    args = parser.parse_args()

    project = args.project.resolve()
    own = Repository(github_url(args.repository or git(project, "remote", "get-url", "origin")),
                     args.rev or git(project, "rev-parse", "HEAD"), project)
    deps, core = dependencies(project), lean_core(project)
    ranges = read_ranges(args.ranges)

    urls: dict[str, str | None] = {}

    def source_url(name: str) -> str | None:
        if name not in urls:
            urls[name] = None
            if name in ranges:
                module, first, last = ranges[name]
                found = module_source(module, project, own, deps, core)
                if found is not None:
                    repository, path = found
                    urls[name] = repository.blob_url(path, first, last)
        return urls[name]

    missing: set[str] = set()
    rewritten = 0

    def rewrite(match: re.Match[str]) -> str:
        nonlocal rewritten
        name = html.unescape(match.group(1))
        url = source_url(name)
        if url is None:
            missing.add(name)
            return match.group(0)
        rewritten += 1
        return f'href="{html.escape(url)}"'

    for page in sorted(args.web.rglob("*.html")):
        text = page.read_text(encoding="utf-8")
        new_text = DOC_LINK.sub(rewrite, text)
        if new_text != text:
            page.write_text(new_text, encoding="utf-8")

    print(f"Pointed {rewritten} links ({len(urls) - len(missing)} declarations) at their source.")
    if missing:
        print(f"No source location for {len(missing)} names:", file=sys.stderr)
        for name in sorted(missing):
            print(f"  {name}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
