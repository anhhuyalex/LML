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
* `lake exe mk_all` must be rerun after adding files; never run two `lake build`s at once.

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
- In a `notation`, projections `x.1`, `(σ l).2` fail the `quotPrecheck`; write `Prod.fst x`,
  `Prod.snd (σ l)` and `Subtype.val`. A lambda in a notation needs a binder type
  (`fun (σ : _ → (Fin N → ℤˣ) × _) l l' => …`), otherwise "Function expected".
- `bash lean.sh File.lean` (one file against built oleans) does not see a name clash with a module
  that the file does not import; only the root build does ("environment already contains"). Grep the
  whole library for a new name before adding it.
- The unused-instance linter of the build reports `[Fintype κ]`/`[DecidableEq κ]` that a statement
  does not use; replace them by `[Finite κ]` and `have := Fintype.ofFinite κ` in the proof, but keep
  `[Fintype R]` when the statement uses `Measure.pi` or `∏ r : R`.
- `Monotone.IccExtend` and `IccExtend_of_mem` take `h : a ≤ b` implicitly: write `(h := hab)`.
