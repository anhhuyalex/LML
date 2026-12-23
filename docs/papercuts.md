# Papercuts: tooling and elaboration traps

* **A dependent state space defined by `Sum.elim` (or a `match`) breaks `rw`.** With
  `abbrev State : ι ⊕ F → Type u := Sum.elim (fun _ => Λ) fun a => scope a → Λ`, a term `s : Λ` is
  accepted where `State (inl i)` is expected by `exact`, but `rw`/`simp` pattern matching works at
  reducible transparency and reports "Application type mismatch" or "failed to synthesize
  DecidableEq (State …)". State the helper lemmas with `s : Λ`/`y : scope a → Λ` and integrals over
  `State …`, and finish with `exact`. A `@[reducible] def` by `match` breaks the instances
  `MeasurableSpace (State … (inl i))` instead. (`FactorGraph.lean`, `FactorGraphBethe.lean`.)
* `if_pos`, `if_neg`, `dif_pos`, `ite_cond_eq_true` are deprecated: use `simp only [h, ↓reduceIte]`,
  `ite_eq_right_iff`, `ite_eq_left_iff`.
* `Finset.sum_div` for fields needs `Mathlib.Algebra.BigOperators.Field`; `open Finset` finds the
  protected `Nat.sum_div` first.
* `HasDerivAt.fun_finsetProd` (not `finset_prod`) is the product rule over a `Finset`.
* `SimpleGraph` fields `symm`/`loopless` are `Std.Symm`/`Std.Irrefl` structures: write `⟨…⟩`.

## macOS `sed -i ''` with the `i\` command

`sed -i '' '8i\<text>'` on a file inserts the text without a trailing newline, gluing it to the next
line (`...DerivUpdatepublic import ...`). Insert lines with a short Python script instead.

## `Fintype G.edgeSet` for all graphs

Replacing `open Classical in` by `[∀ G : SimpleGraph V, DecidableRel G.Adj]` makes goals mention
`⊤.edgeFinset` with a different `Fintype` instance than the lemmas, and `rw` then fails (see R15 in
`docs/Zdeborova_plan.md`).

- `open Real` makes `π` the constant `Real.pi`: a measure called `π` in a file that opens `Real` fails
  to parse as a binder (use `γ`).
- `simp`/`simpa` on large integral expressions (a coupling integral inside an integral) times out;
  state the equalities with `have` and use `rw`/`exact`.
- `omit [IsProbabilityMeasure ρ] in` goes before the docstring, not after it.
- Inside `namespace SimpleGraph`, once `Mathlib.Combinatorics.SimpleGraph.Metric` is imported (through
  `SparseFreeEntropy`), `edist x y` resolves to `SimpleGraph.edist`; write `EDist.edist x y` and
  `PseudoEMetricSpace.edist_comm` for the extended distance of a metric space.
- `hasDerivAt_integral_of_dominated_loc_of_deriv_le` is in `Mathlib.Analysis.Calculus.ParametricIntegral`,
  which `Mathlib.MeasureTheory.Integral...` does not import.
- In a `notation`, projections `x.1`, `(σ l).2` and `if … then … else` fail the `quotPrecheck`;
  write `Prod.fst x`, `Prod.snd (σ l)`, `Subtype.val` and `ite c a b`. A lambda in a notation needs
  a binder type (`fun (σ : _ → (Fin N → ℤˣ) × _) l l' => …`), otherwise "Function expected".
- Compiling one file or module does not detect a name clash with a module it does not import; only
  the root build does ("environment already contains"). Grep the library for a new name first.
- The unused-instance linter of the build reports `[Fintype κ]`/`[DecidableEq κ]` that a statement
  does not use; replace them by `[Finite κ]` and `have := Fintype.ofFinite κ` in the proof, but keep
  `[Fintype R]` when the statement uses `Measure.pi` or `∏ r : R`.
- `Monotone.IccExtend` and `IccExtend_of_mem` take `h : a ≤ b` implicitly: write `(h := hab)`.

## `{i | p i}` can elaborate as a `Set`

Inside a `have` or a lemma statement, `{i | i ∈ x c}` may become `↑{i | …}` or a `Set` even where a
`Finset` is meant, and later `rw`s fail to match. Write `univ.filter fun i => …`.

## `#count_heartbeats in` and `@[to_additive /-- … -/]`

The command cannot precede a declaration that starts with the attribute and its doc comment
("unexpected token '#count_heartbeats'; expected 'lemma'"): measure such declarations by hand.

## No slow-proof tool in this checkout

`docs/portkey_autoformalization_prompt.md` mentions `agent/tools/slow_proofs`, `lean-slow-proofs/`
and `docs/LML_slow_proofs_audit.md`; none of them exists here. Copy the file to a scratch directory,
add `import Mathlib.Util.CountHeartbeats` after the public imports and prefix each declaration with
`#count_heartbeats in`.

## Unifying a local quantity with a `classical` instance times out

Passing a graph quantity `f` built under `classical` (its `Fintype G.edgeSet` instance) to a general
lemma whose conclusion is then matched against a goal built from `DecidableRel (graph vert P).Adj`
can time out in `whnf`. State the conclusion with `have h := theLemma …` and close the goal by
`convert h using 8`, which identifies the instances by `Subsingleton.elim`.

## A `def` of a dependency is opaque unless it is exposed

Tau Ceti files are `module`s with `public section`, not `@[expose] public section`, so the body of
a `def` there is invisible here: `Finpartition.IsPairing P` does not unfold to `∀ B ∈ P.parts, #B = 2`,
and `P.property B hB` or `(h : ∀ B ∈ P.parts, #B = 2) : P.IsPairing` fails with "Function expected" or
a type mismatch. Convert with the module's own lemma (`Finpartition.isPairing_iff`).

## Finding the declarations that two libraries both define

The root build reports one clash at a time, and only for modules that are imported together. To list
them all, scan both source trees for `theorem`/`lemma`/`def` names with their namespaces. Track
`namespace A.B` as two components (and pop two at `end A.B`), or `HasSubgaussianMGF.mono`-style
clashes are missed; `instance` declarations without a name are not found by name at all (build).
Declarations that live in a `TauCeti.` namespace never clash, so they stay duplicates unless one
compares statements.

## `open … in` before a declaration that was deleted

A script that deletes a declaration with its docstring must also delete the `open … in` line above
it, or the file ends with "unexpected end of input".

## `.gitignore` swallowed files whose name starts with `fix`

`.gitignore` had the unanchored pattern `fix*`, which (case-insensitively on macOS) ignored
`FixedCardinalityTransfer.lean` at any depth: it built locally, was never committed, and was absent
from CI. Symptoms: `lake exe mk_all --check` out of date locally only, and a plan item that said the
file does not exist. Fixed on 2026-12-21 by anchoring the pattern to the repository root (`/fix*`)
and registering the file in `LeanMachineLearning.lean`. Check with `git check-ignore -v <file>`
before concluding that a file is tracked; `test*`, `get*` and `scratch*` have the same problem.

## `set φ := fun B => ...` before `exact (hc.comp hp)` can time out in `isDefEq`

Unifying a `set`-bound function with `g ∘ f` of a `regularBethe`-valued map hit the heartbeat limit.
Introduce the function with `obtain ⟨φ, hφ⟩ : ∃ φ, ∀ B, φ B = ... := ⟨_, fun _ => rfl⟩` and finish
with `Tendsto.congr`. Inside `namespace SimpleGraph`, `dist` resolves to `SimpleGraph.dist`: write
`Dist.dist` and `Real.dist_eq`.

## Dual copyright headers fail `linter.style.header`

A file adapted from Tau Ceti with two `Copyright` lines is rejected ("Second copyright line should
be Released under ..."). Use one line: `Copyright (c) 2026 The Tau Ceti contributors and LML
Contributors. All rights reserved.` and keep `Authors:` on one line.

A scripted edit that does `s.index(anchor)` without a start position finds the *first* occurrence of the
anchor in the file. When the same `let`/`have` line appears in several theorems, a cut `s[:a] + s[b:]`
with `b < a` duplicates half of the file and produces dozens of unrelated errors ("already declared").
Always pass the start position (`s.index(anchor, start_of_the_theorem)`) and `assert s.count(...) == 1`
on the slice; keep a copy of the file in the scratchpad before editing (`git show HEAD:<path>` only helps
for committed text).

A registered library file that does not compile breaks the whole-library import in CI. Move a draft out of
`LeanMachineLearning/` (and out of `LeanMachineLearning.lean`) while it is broken; compile it with
`lake env lean <scratch path>`, which sees the built `.olean` files of every registered module but only
those, so a new module you import must be built with `lake build <Module>` first.

`rw [integral_finsetSum _ fun i _ => (h i)]` produces the measure in the form of `h i`'s type. If the goal was
stated with a `set γ := Measure.pi ...`, later `simp [hterm]` with `hterm` stated for `γ` fails with
"simp made no progress"; ascribe the type (`(h i : Integrable _ γ)`) or state `hterm` for the explicit measure.

## Axiom checks and private Mathlib proofs

With Lean 4.38.0-rc2, `#print axioms` in a scratch file that starts with `module` can list
`dist_nonneg'✝`. Mathlib proves this private theorem in
`Mathlib/Topology/MetricSpace/Pseudo/Defs.lean`. Rerun the scratch check without `module` to load
the private proof and inspect its actual axioms.

## Book navigation tests under Node 26

`check_nav.cjs` uses CommonJS `require` to load `book-nav.js`. Under Node 26.6.0 the
surrounding package marks the script as an ES module, so it enters the browser branch and reports
`ReferenceError: window is not defined`. A test using the same source in a temporary CommonJS
directory can check the pure functions independently of that package setting.

## Waiting for a running build with `pgrep -f`

`while pgrep -f "lake build"; do sleep 15; done` never ends when the shell's own command line
contains the text `lake build`, because `pgrep -f` matches full argument lists. Wait for the
background task's completion notice instead.
