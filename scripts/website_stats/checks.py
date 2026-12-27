"""Meaningful small examples for counting, Referee compatibility, links and HTML edits."""
from __future__ import annotations

import copy
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, call

from build_stats import build
from profile_stats import measure_command
from .example import REPOSITORY, REVISION, make_fixture, make_dataset_fixture, sample_report
from .metrics import reuse
from .profiling import timing_metric, validate_report
from .reader import authored, catalog, decode
from .render import PageParts, add_navigation


class StatsChecks(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.project, self.site, self.path, self.data = make_fixture(pathlib.Path(self.temp.name))

    def catalog(self):
        return catalog(self.data, self.site, self.project, REPOSITORY, REVISION)

    def test_distinct_users_and_public_population(self):
        declarations, excluded = self.catalog()
        counts = reuse(declarations, self.data)
        self.assertEqual(counts["A"], 4)  # B, D's statement, E's proof, explicitly named instance
        self.assertEqual(counts["B"], 1)  # C; B's self-reference is ignored
        self.assertEqual(counts["C"], 0)
        self.assertEqual(counts["Z000"], 0)
        self.assertNotIn("instFact", counts)
        self.assertNotIn("A.match_1", counts)
        self.assertNotIn("_private.Example.0.hidden", counts)
        self.assertEqual(sum(excluded.values()), 3)
        self.assertTrue(all(f"/blob/{REVISION}/" in d["source"] for d in declarations))

    def test_real_json_envelope_and_nested_sharing(self):
        self.assertEqual(decode(json.loads(self.path.read_text())), self.data)
        self.assertEqual(decode({"version": 16, "interned": [], "data": self.data}), self.data)
        for bad in [-1, 0, "0", True]:
            with self.assertRaisesRegex(ValueError, "reference"):
                decode({"version": 16, "interned": [], "data": {"$i": bad}})

    def test_refuse_unknown_format_and_partial_library(self):
        for mutation in [{"version": 17}, {"scope": {"mode": "claims"}},
                         {"scope": {"mode": "single"}}, {"thinDecls": [{}]}]:
            data = {**self.data, **mutation}
            with self.assertRaises(ValueError):
                decode({"version": 16, "interned": [], "data": data})

    def test_missing_docs_or_source_lines_fail(self):
        (self.site / "example/decl-A/index.html").unlink()
        with self.assertRaisesRegex(ValueError, "documentation"):
            self.catalog()
        self.data["decls"][0]["source"]["endLine"] = 10000
        with self.assertRaisesRegex(ValueError, "source lines"):
            self.catalog()

    def test_mismatched_site_and_unsafe_paths_fail(self):
        extra = copy.deepcopy(self.data["decls"][0])
        extra["name"] = "Missing"
        self.data["decls"].append(extra)
        with self.assertRaisesRegex(ValueError, "different declarations"):
            self.catalog()
        self.data["decls"].pop()
        self.data["decls"][0]["source"]["relPath"] = "../secret.lean"
        with self.assertRaisesRegex(ValueError, "source path"):
            self.catalog()

    def test_written_name_not_comments_or_generated_companion(self):
        self.assertTrue(authored("Ns.good", '/- theorem fake /- nested -/ -/\n theorem good : True := by trivial'))
        self.assertTrue(authored("Ns.quoted name", 'theorem «quoted name» : True := by trivial'))
        self.assertFalse(authored("Ns.good.match_1", 'theorem good : True := by trivial'))
        self.assertFalse(authored("Ns.hidden", 'private theorem hidden : True := by trivial'))
        self.assertFalse(authored("instFact", 'instance : Fact True := ⟨by trivial⟩'))
        self.assertTrue(authored("Ns.named", 'instance (priority := 100) named : Fact True := ⟨by trivial⟩'))
        self.assertFalse(authored("instFact", 'instance (priority := 100) : Fact True := ⟨by trivial⟩'))
        self.assertTrue(authored("Ns.left", 'alias ⟨Ns.left, Ns.right⟩ := pair_iff'))
        self.assertTrue(authored("Ns.right", 'alias ⟨Ns.left, Ns.right⟩ := pair_iff'))
        self.assertTrue(authored("Ns.Object", 'class inductive Object : Type | unit'))

    def test_timing_statistics_and_missing_reports(self):
        bundle = build(self.path, self.site, self.project, REPOSITORY, REVISION)
        self.assertIsNone(bundle["metrics"][1]["summary"])
        report = sample_report(bundle)
        path = self.project / "profile.json"
        path.write_text(json.dumps(report))
        with_timings = build(self.path, self.site, self.project, REPOSITORY, REVISION, profiles=path)
        self.assertEqual(with_timings["profiling"], report)
        self.assertEqual(with_timings["metrics"][0], bundle["metrics"][0])
        timing = with_timings["metrics"][1]
        self.assertEqual(timing["values"], {"A": 0, "B": 125, "C": 59000})
        self.assertEqual(timing["summary"], {"median": 125, "p90": 59000})
        self.assertEqual(timing["eligible"], len(bundle["declarations"]))
        for field in ("revision", "catalog_sha256", "mode"):
            path.write_text(json.dumps({**report, field: "wrong"}))
            without = build(self.path, self.site, self.project, REPOSITORY, REVISION, profiles=path)
            self.assertNotIn("profiling", without)
            self.assertEqual(without["metrics"], bundle["metrics"])
        for bad in (None, [1, 2], [True, 0, 0], "pilot", "made_up"):
            invalid = {**report, "readings": {**report["readings"], "A": bad}}
            with self.assertRaises(ValueError):
                validate_report(invalid, bundle["build"], bundle["declarations"])
        report["readings"] = dict.fromkeys(report["readings"], "budget")
        validate_report(report, bundle["build"], bundle["declarations"])
        self.assertEqual(timing_metric(report, bundle["declarations"])["values"], {})
        self.assertIsNone(timing_metric(report, bundle["declarations"])["summary"])

    def test_collector_reads_beam_profile_time(self):
        beam = Mock()
        snippet = "@[simp] theorem A : True := by trivial"
        row = {"id": "A", "line": 3, "character": 1}
        beam.file_call.side_effect = [
            {"success": True, "elapsed_ms": 999, "profile": {"elapsed_ms": value}}
            for value in (2.1, 0, 1.8)
        ]
        self.assertEqual(measure_command(beam, "Example.lean", 2, row, snippet, 0), [21, 0, 18])
        self.assertEqual(beam.file_call.call_args_list, [
            call("lean_run_at", "Example.lean", 0, version=2, line=3, character=1,
                 text=snippet, profile=True),
        ] * 3)
        beam.file_call.side_effect = [{"success": False}]
        self.assertEqual(measure_command(beam, "Example.lean", 2, row, snippet, 0), "rejected")

    def test_navigation_after_sorries_and_repeatable_build(self):
        original = (self.site / "index.html").read_text()
        updated = add_navigation(original)
        parts = PageParts(updated)
        self.assertEqual(len(parts.stats), 1)
        self.assertEqual(parts.sorries[0][1], parts.stats[0][0])
        self.assertEqual(add_navigation(updated), updated)
        self.assertIn('<h1>Example</h1>', updated)
        with self.assertRaisesRegex(ValueError, "Sorries"):
            add_navigation(original.replace('href="sorries/#sorries"', 'href="gone/"'))
        for _ in range(2):
            bundle = build(self.path, self.site, self.project, REPOSITORY, REVISION)
            self.assertEqual(bundle["metrics"][0]["values"]["A"], 4)
            for path in self.site.rglob("*.html"):
                self.assertEqual(len(PageParts(path.read_text()).stats), 1)

    def test_command_entrypoints_outside_repository(self):
        # CI invokes the scripts directly. Package imports must work without a caller's
        # PYTHONPATH, current directory, or cached modules accidentally supplying files.
        scripts = pathlib.Path(__file__).resolve().parent.parent
        environment = {key: value for key, value in os.environ.items()
                       if key not in ("PYTHONPATH", "PYTHONHOME")}
        for command in ("build_stats.py", "check_stats.py", "profile_stats.py"):
            with self.subTest(command=command):
                completed = subprocess.run(
                    [sys.executable, "-B", "-E", "-s", str(scripts / command), "--help"],
                    cwd=self.temp.name, env=environment, capture_output=True, text=True,
                )
                self.assertEqual(completed.returncode, 0, completed.stderr)
                self.assertIn("usage:", completed.stdout)


class DatasetChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import importlib.util
        if importlib.util.find_spec("evidence_core") is None:
            raise unittest.SkipTest("Dataset adapter tests require the Referee tools")

    def test_expand_generated_helpers_but_not_authored_private_or_instance_bodies(self):
        import struct
        with tempfile.TemporaryDirectory() as tmp:
            project, site, dataset, legacy = make_dataset_fixture(pathlib.Path(tmp))
            ids = {decl["name"]: index for index, decl in enumerate(legacy["decls"])}
            private = "_private.Example.0.hidden"
            references = {"C": ["A.match_1", private, "instFact"],
                          private: ["B"], "instFact": ["B"]}
            edges = [(ids[decl["name"]], ids[name]) for decl in legacy["decls"]
                     for name in references.get(decl["name"], decl["deps"]) if name in ids]
            (dataset / "edges/term.bin").write_bytes(
                b"".join(struct.pack("<ii", *edge) for edge in edges))
            counts = build(dataset, site, project, REPOSITORY, REVISION)["metrics"][0]["values"]
            self.assertEqual(counts["A"], 5)  # C uses A through generated code.
            self.assertEqual(counts["B"], 0)  # Authored helpers do not add indirect uses.

    def test_dataset_and_legacy_counts_agree_across_toolchain_bumps(self):
        with tempfile.TemporaryDirectory() as tmp:
            project, site, dataset, legacy = make_dataset_fixture(pathlib.Path(tmp))
            expected = reuse(catalog(legacy, site, project, REPOSITORY, REVISION)[0], legacy)
            for toolchain in ["leanprover/lean4:v4.36.0-rc2", "leanprover/lean4:v99.0.0"]:
                (project / "lean-toolchain").write_text(toolchain + "\n")
                meta = json.loads((dataset / "meta.json").read_text())
                meta["toolchain"] = toolchain
                (dataset / "meta.json").write_text(json.dumps(meta))
                info = json.loads((site / "data/site.json").read_text())
                info["toolchain"] = toolchain
                (site / "data/site.json").write_text(json.dumps(info))
                bundle = build(dataset, site, project, REPOSITORY, REVISION)
                self.assertEqual(bundle["metrics"][0]["values"], expected)
                self.assertEqual(bundle["build"]["lean"], toolchain)
            self.assertEqual((site / "index.html").read_text().count(
                'data-lml-stats-navigation="true"'), 1)

    def test_a_second_root_changes_no_count(self):
        """A dataset that also has Statlib as a root, and the site of its LML slice."""
        import struct
        with tempfile.TemporaryDirectory() as tmp:
            project, site, dataset, legacy = make_dataset_fixture(pathlib.Path(tmp))
            expected = build(dataset, site, project, REPOSITORY, REVISION)
            index = len(legacy["decls"])
            with (dataset / "decls.jsonl").open("a") as nodes:
                nodes.write(json.dumps({"id": index, "name": "Statlib.lemma", "kind": "theorem",
                                        "module": "Statlib.Example", "scope": "project"}) + "\n")
            with (dataset / "facets/source.jsonl").open("a") as sources:
                sources.write(json.dumps({"decl": "Statlib.lemma", "path": "Statlib/Example.lean",
                                          "keyword": "theorem", "start": [1, 0], "end": [1, 9]}) + "\n")
            ids = {decl["name"]: i for i, decl in enumerate(legacy["decls"])}
            with (dataset / "edges/term.bin").open("ab") as edges:
                edges.write(struct.pack("<iiii", ids["A"], index, index, ids["A"]))
            rows = json.loads((site / "data/decls.json").read_text())
            (site / "data/decls.json").write_text(json.dumps(rows + [[index, "Statlib.lemma", "Theorem"]]))
            info = json.loads((site / "data/site.json").read_text())
            for modules in (["Statlib"], ["LeanMachineLearning"]):
                info["scope"] = {"mode": "modules", "modules": modules}
                (site / "data/site.json").write_text(json.dumps(info))
                if modules == ["Statlib"]:
                    with self.assertRaisesRegex(ValueError, "full-library"):
                        build(dataset, site, project, REPOSITORY, REVISION)
            bundle = build(dataset, site, project, REPOSITORY, REVISION)
            self.assertEqual(bundle["declarations"], expected["declarations"])
            self.assertEqual(bundle["metrics"], expected["metrics"])
            self.assertEqual(bundle["population"], expected["population"])

    def test_schema_and_provenance_errors_are_explicit(self):
        from .dataset import load_dataset
        with tempfile.TemporaryDirectory() as tmp:
            project, site, dataset, _ = make_dataset_fixture(pathlib.Path(tmp))
            with self.assertRaisesRegex(ValueError, "revisions differ"):
                load_dataset(dataset, project, "f" * 40)
            info = json.loads((site / "data/site.json").read_text())
            info["toolchain"] = "mismatched-toolchain"
            (site / "data/site.json").write_text(json.dumps(info))
            with self.assertRaisesRegex(ValueError, "toolchains differ"):
                build(dataset, site, project, REPOSITORY, REVISION)
            meta = json.loads((dataset / "meta.json").read_text())
            meta["spec"] = "unknown-format"
            (dataset / "meta.json").write_text(json.dumps(meta))
            with self.assertRaisesRegex(ValueError, "schema"):
                load_dataset(dataset, project, REVISION)


if __name__ == "__main__":
    unittest.main()
