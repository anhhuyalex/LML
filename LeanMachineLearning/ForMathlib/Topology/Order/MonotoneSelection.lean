/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Metrizable.Basic
public import LeanMachineLearning.ForMathlib.Topology.Order.MonotoneTendstoOfRat

/-!
# Helly's selection theorem

* `exists_subseq_tendsto_of_countable`: a sequence of functions from a countable type into a compact
  subset of a metrizable space has a subsequence converging at every point (diagonal extraction).
* `exists_subseq_monotone_tendsto`: **Helly's selection theorem**. A sequence of nondecreasing
  functions `ℝ → ℝ` with values in `[c, B]` has a subsequence converging at every point to a
  nondecreasing function with values in `[c, B]`.
* `exists_subseq_monotoneOn_tendsto`: the same for functions nondecreasing on `[a, b]`, with
  convergence at every point of `[a, b]`.

The proof extracts a subsequence converging on the rationals, so that it converges at every
continuity point of the monotone envelope of the limit (`tendsto_apply_of_monotone_of_tendsto_rat`),
and then extracts once more on the countably many discontinuities of that envelope.
Almost-everywhere convergence for any measure follows, so no measure enters the statement.
-/

@[expose] public section

open Filter Topology Set

/-- **Diagonal extraction on a countable set.** A sequence of functions from a countable type into
a compact subset `K` of a metrizable space has a subsequence that converges at every point. -/
theorem exists_subseq_tendsto_of_countable {T X : Type*} [Countable T] [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] {K : Set X} (hK : IsCompact K) {d : ℕ → T → X}
    (hd : ∀ m t, d m t ∈ K) :
    ∃ (φ : ℕ → ℕ) (L : T → X), StrictMono φ ∧ (∀ t, L t ∈ K) ∧
      ∀ t, Tendsto (fun m => d (φ m) t) atTop (𝓝 (L t)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨L, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun m t => (⟨d m t, hd m t⟩ : K)) fun _ => mem_univ _
  exact ⟨φ, fun t => L t, hφ, fun t => (L t).property, fun t =>
    continuous_subtypeVal.tendsto (L t) |>.comp ((continuous_apply t).tendsto L |>.comp hlim)⟩

/-- **Helly's selection theorem.** A sequence of nondecreasing functions `ℝ → ℝ` with values in
`[c, B]` has a subsequence that converges at every point, to a nondecreasing function with values
in `[c, B]`. -/
theorem exists_subseq_monotone_tendsto {c B : ℝ} {d : ℕ → ℝ → ℝ} (hmono : ∀ m, Monotone (d m))
    (hbd : ∀ m x, d m x ∈ Icc c B) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Monotone g ∧ (∀ x, g x ∈ Icc c B) ∧
      ∀ x, Tendsto (fun m => d (φ m) x) atTop (𝓝 (g x)) := by
  classical
  -- convergence on the rationals
  obtain ⟨φ₁, L, hφ₁, hLbd, hL⟩ := exists_subseq_tendsto_of_countable isCompact_Icc
    (d := fun m (q : ℚ) => d m q) fun m q => hbd m q
  have hLmono : Monotone L := fun q q' hqq' => le_of_tendsto_of_tendsto (hL q) (hL q')
    (.of_forall fun m => hmono _ (by exact_mod_cast hqq'))
  -- the monotone envelope `F` of `L`; the subsequence converges at its continuity points
  let F : ℝ → ℝ := fun x => sSup (L '' {q | (q : ℝ) ≤ x})
  have hbdd : ∀ x, BddAbove (L '' {q | (q : ℝ) ≤ x}) :=
    fun x => ⟨B, forall_mem_image.2 fun q _ => (hLbd q).2⟩
  have hne : ∀ x, (L '' {q | (q : ℝ) ≤ x}).Nonempty := fun x =>
    let ⟨q, hq⟩ := exists_rat_lt x; ⟨L q, q, hq.le, rfl⟩
  have hFq : ∀ q : ℚ, F q = L q := fun q => le_antisymm
    (csSup_le (hne q) (forall_mem_image.2 fun q' hq' => hLmono (by exact_mod_cast hq')))
    (le_csSup (hbdd q) ⟨q, show (q : ℝ) ≤ q from le_rfl, rfl⟩)
  have hFmono : Monotone F := fun x y hxy =>
    csSup_le_csSup (hbdd y) (hne x) (image_mono fun q hq => le_trans hq hxy)
  have hcont : ∀ x, ContinuousAt F x → Tendsto (fun m => d (φ₁ m) x) atTop (𝓝 (F x)) :=
    fun x hx => tendsto_apply_of_monotone_of_tendsto_rat (fun m => hmono (φ₁ m))
      (fun q => hFq q ▸ hL q) tendsto_const_nhds hx
  -- a second extraction on the countably many discontinuities of `F`
  have : Countable {x | ¬ ContinuousAt F x} := hFmono.countable_not_continuousAt.to_subtype
  obtain ⟨φ₂, L₂, hφ₂, -, hL₂⟩ := exists_subseq_tendsto_of_countable isCompact_Icc
    (d := fun m (x : {x | ¬ ContinuousAt F x}) => d (φ₁ m) x) fun m x => hbd _ x
  let g : ℝ → ℝ := fun x => if h : ContinuousAt F x then F x else L₂ ⟨x, h⟩
  have hconv : ∀ x, Tendsto (fun m => d (φ₁ (φ₂ m)) x) atTop (𝓝 (g x)) := fun x => by
    by_cases h : ContinuousAt F x
    · simp only [g, h, dite_true]
      exact (hcont x h).comp hφ₂.tendsto_atTop
    · simp only [g, h, dite_false]
      exact hL₂ ⟨x, h⟩
  exact ⟨φ₁ ∘ φ₂, g, hφ₁.comp hφ₂,
    fun x y hxy => le_of_tendsto_of_tendsto (hconv x) (hconv y) (.of_forall fun m => hmono _ hxy),
    fun x => isClosed_Icc.mem_of_tendsto (hconv x) (.of_forall fun m => hbd _ x), hconv⟩

/-- **Helly's selection theorem on an interval.** A sequence of functions that are nondecreasing on
`[a, b]` with values in `[c, B]` has a subsequence that converges at every point of `[a, b]`, to a
function nondecreasing on `[a, b]` with values in `[c, B]`. -/
theorem exists_subseq_monotoneOn_tendsto {a b c B : ℝ} {d : ℕ → ℝ → ℝ}
    (hmono : ∀ m, MonotoneOn (d m) (Icc a b)) (hbd : ∀ m, ∀ x ∈ Icc a b, d m x ∈ Icc c B) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ MonotoneOn g (Icc a b) ∧
      (∀ x ∈ Icc a b, g x ∈ Icc c B) ∧
      ∀ x ∈ Icc a b, Tendsto (fun m => d (φ m) x) atTop (𝓝 (g x)) := by
  rcases lt_or_ge b a with hba | hab
  · have hI : ∀ x, x ∉ Icc a b := fun x hx => (hx.1.trans hx.2).not_gt hba
    exact ⟨id, 0, strictMono_id, fun x hx => (hI x hx).elim, fun x hx => (hI x hx).elim,
      fun x hx => (hI x hx).elim⟩
  obtain ⟨φ, g, hφ, hg, hgbd, hconv⟩ := exists_subseq_monotone_tendsto
    (d := fun m => IccExtend hab fun t => d m t) (fun m => Monotone.IccExtend (h := hab)
    fun s t hst => hmono m s.property t.property hst)
    fun m x => hbd m _ (projIcc a b hab x).property
  refine ⟨φ, g, hφ, hg.monotoneOn _, fun x _ => hgbd x, fun x hx => ?_⟩
  simpa [IccExtend_of_mem (h := hab) _ hx] using hconv x
