#!/usr/bin/env python3
"""Keep LML's Lean toolchain and Mathlib commit equal to those of the Tau Ceti tag it requires.

LML requires Tau Ceti at one of its tags (`lakefile.toml`): a toolchain tag such as `v4.38.0-rc2`,
or a daily tag `main-YYYY-MM-DD`. Tau Ceti publishes compiled files for both kinds, so neither has
to be compiled here. List them with
`git ls-remote --tags https://github.com/TauCetiProject/TauCeti`. Tau Ceti and LML must then
build against the same Lean toolchain and the same Mathlib commit, and Mathlib's own dependencies
(Batteries, Aesop, ...) follow from that commit.

Usage, from the root of the LML checkout:

    python3 scripts/sync_tauceti_pins.py set v4.39.0-rc1
        Point `lakefile.toml` at the Tau Ceti tag `v4.39.0-rc1`, and copy that tag's Lean
        toolchain and Mathlib commit into `lean-toolchain` and `lakefile.toml`. Then run
        `lake update TauCeti mathlib` and `lake exe cache get`, and rebuild.

    python3 scripts/sync_tauceti_pins.py check
        Compare `lean-toolchain` and `lake-manifest.json` with those of the Tau Ceti checkout in
        `.lake/packages/TauCeti`. Exit with status 1 if a package both projects use is at a
        different commit, or if the toolchains differ.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

TAU_CETI_CHECKOUT = Path(".lake/packages/TauCeti")
LAKEFILE = Path("lakefile.toml")
TOOLCHAIN = Path("lean-toolchain")
MANIFEST = Path("lake-manifest.json")


def manifest_revisions(manifest_text: str) -> dict[str, str]:
    """The commit of each package in a `lake-manifest.json`, by package name."""
    return {package["name"]: package["rev"] for package in json.loads(manifest_text)["packages"]}


def tau_ceti_file_at(tag: str, path: str) -> str:
    """The content of `path` in Tau Ceti at `tag`, fetched into the local Tau Ceti checkout."""
    git = ["git", "-C", str(TAU_CETI_CHECKOUT)]
    subprocess.run(git + ["fetch", "--quiet", "origin", "tag", tag, "--no-tags"], check=True)
    return subprocess.run(git + ["show", f"{tag}:{path}"], check=True,
                          capture_output=True, text=True).stdout


def set_require_rev(lakefile: str, package: str, rev: str) -> str:
    """Replace the `rev` line of the `[[require]]` block of `package` in `lakefile.toml`."""
    block = re.compile(r'(\[\[require\]\]\nname = "' + re.escape(package) + r'"\n(?:[^\[\n].*\n)*?)'
                       r'rev = "[^"]*"')
    new_lakefile, count = block.subn(lambda match: f'{match.group(1)}rev = "{rev}"', lakefile)
    if count != 1:
        sys.exit(f"error: no unique `[[require]]` block with a `rev` line for {package!r}")
    return new_lakefile


def set_pins(tag: str) -> None:
    toolchain = tau_ceti_file_at(tag, "lean-toolchain")
    mathlib_rev = manifest_revisions(tau_ceti_file_at(tag, "lake-manifest.json"))["mathlib"]
    lakefile = set_require_rev(LAKEFILE.read_text(), "TauCeti", tag)
    LAKEFILE.write_text(set_require_rev(lakefile, "mathlib", mathlib_rev))
    TOOLCHAIN.write_text(toolchain)
    print(f"Tau Ceti {tag}: toolchain {toolchain.strip()}, Mathlib {mathlib_rev}.")
    print("Next: `lake update TauCeti mathlib`, `lake exe cache get`, then "
          "`python3 scripts/sync_tauceti_pins.py check` and a full build.")


def check_pins() -> None:
    tau_ceti = manifest_revisions((TAU_CETI_CHECKOUT / "lake-manifest.json").read_text())
    lml = manifest_revisions(MANIFEST.read_text())
    problems = [f"{name}: LML has {lml[name][:12]}, Tau Ceti has {rev[:12]}"
                for name, rev in sorted(tau_ceti.items()) if name in lml and lml[name] != rev]
    lml_toolchain = TOOLCHAIN.read_text().strip()
    tau_ceti_toolchain = (TAU_CETI_CHECKOUT / "lean-toolchain").read_text().strip()
    if lml_toolchain != tau_ceti_toolchain:
        problems.append(f"toolchain: LML has {lml_toolchain}, Tau Ceti has {tau_ceti_toolchain}")
    for problem in problems:
        print(problem)
    if problems:
        sys.exit(1)
    print(f"All {len(tau_ceti)} packages that Tau Ceti pins, and the toolchain, agree.")


def main() -> None:
    match sys.argv[1:]:
        case ["set", tag]:
            set_pins(tag)
        case ["check"]:
            check_pins()
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
