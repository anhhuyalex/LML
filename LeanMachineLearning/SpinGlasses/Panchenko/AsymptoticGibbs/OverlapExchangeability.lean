/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef

/-!
# The overlap array: positive semidefiniteness and exchangeability (Panchenko §1.3, Eq. (1.74))

Replicas `σ¹, σ², … ∈ Σ_N` drawn independently from the (random) Gibbs measure `G` have the
*overlap array* `R = (R_{l,l'})_{l,l' ≥ 1}`, `R_{l,l'} = N⁻¹ σˡ ⬝ σˡ'`.  This file proves the two
properties of its annealed law `𝔼 G^{⊗∞}` that the Dovbysh–Sudakov theorem (§1.4–1.5 of the book)
needs:

* `R` is **positive semidefinite** (all finite principal submatrices) with diagonal `1`, hence
  symmetric with entries in `[-1, 1]`: the law is concentrated on the set of these arrays, which is
  compact (`Matrix.isCompact_setOf_posSemidef_diag_mem`);
* `R` is **exchangeable**: `(R_{π l, π l'}) =_d (R_{l, l'})` for every permutation `π` of the
  replicas (Eq. (1.74)), because a mixture of i.i.d. sequences is exchangeable
  (`MeasureTheory.Measure.measurePreserving_comp_bind_infinitePi`).

Both are proved in `ForMathlib/Probability/Exchangeable/GramArrayLaw.lean` for an arbitrary
measurable family of probability measures `ν : Ω → Measure α` (a random Gibbs measure) and an
arbitrary positive semidefinite kernel `c : α → α → ℝ` (`R_{l,l'} = c (σˡ) (σˡ')`), and specialized
here to the SK model in `sk_annealed_gram_array`.  No
definition is introduced: the annealed law is a hypothesis-defined `Measure (ℕ → ℕ → ℝ)`.

## Main declarations

* `SpinGlasses.posSemidef_overlap_and_self_eq_one`: the overlap of the SK model is a positive
  semidefinite kernel with diagonal `1`.
* `SpinGlasses.sk_annealed_gram_array`: `ProbabilityTheory.annealed_gram_array` for the SK overlap
  `N⁻¹ σ ⬝ τ` and the Gibbs measures `Measure.count.tilted (f ω)`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.74).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix Function
open scoped Matrix

namespace SpinGlasses

section SK

/-- For `N > 0` the overlap `R σ τ = N⁻¹ σ ⬝ τ` of spin configurations is a positive semidefinite
kernel, and the overlap of a configuration with itself is `1`. -/
theorem posSemidef_overlap_and_self_eq_one {N : ℕ} (hN : 0 < N)
    (R : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ)
    (hR : ∀ σ τ, R σ τ = (N : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) :
    (Matrix.of R).PosSemidef ∧ ∀ σ, R σ σ = 1 := by
  refine ⟨?_, fun a => ?_⟩
  · have h := Matrix.posSemidef_of_const_mul_dotProduct
      (fun (σ : Fin N → ℤˣ) (i : Fin N) => ((σ i : ℤ) : ℝ))
      (inv_nonneg.2 (Nat.cast_nonneg N) : (0 : ℝ) ≤ (N : ℝ)⁻¹)
    simp_rw [← hR] at h
    exact h
  · rw [hR]
    exact inv_mul_units_dotProduct_self (by simp) (by positivity) a

/-- **The annealed overlap array of the SK model.**  For `N > 0`, random energies `f ω σ`
(measurable in the disorder `ω`, e.g. `f ω σ = β H_N(ω, σ)` or the auxiliary `β H'_N`), the Gibbs
measure `Measure.count.tilted (f ω)` on `Σ_N = {±1}^N` and the overlap `R σ τ = N⁻¹ σ ⬝ τ`: the
annealed law of the array `(R (σˡ) (σˡ'))` of i.i.d. replicas is a probability measure on arrays,
concentrated on positive semidefinite arrays with diagonal `1`, and invariant under every injective
re-indexing of the replicas, in particular under every permutation (Eq. (1.74)).  The replicas are
indexed by any countable type; the book has `T = ℕ`. -/
theorem sk_annealed_gram_array {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → (Fin N → ℤˣ) → ℝ)
    (hf : ∀ σ, Measurable fun ω => f ω σ) (R : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ)
    (hR : ∀ σ τ, R σ τ = (N : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))
    {T : Type*} [Countable T] {Λ : Measure (T → T → ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : T =>
      (Measure.count : Measure (Fin N → ℤˣ)).tilted (f ω)).map fun σ l l' => R (σ l) (σ l')) :
    IsProbabilityMeasure Λ ∧
      (∀ᵐ A ∂Λ, (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1) ∧
      ∀ e : T → T, Injective e → Λ.map (fun A l l' => A (e l) (e l')) = Λ :=
  have h := posSemidef_overlap_and_self_eq_one hN R hR
  annealed_gram_array (measurable_count_tilted f hf) (c := R) Measurable.of_discrete h.1
    (measurableSet_singleton 1) h.2 hΛ

end SK

end SpinGlasses
