/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasure
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw

/-!
# The overlap array: positive semidefiniteness and exchangeability (Panchenko §1.3, Eq. (1.74))

Replicas `σ¹, σ², … ∈ Σ_N` drawn independently from the (random) Gibbs measure `G` have the
*overlap array* `R = (R_{l,l'})_{l,l' ≥ 1}`, `R_{l,l'} = N⁻¹ σˡ ⬝ σˡ'`.  This file proves the two
properties of its annealed law `𝔼 G^{⊗∞}` that the Dovbysh–Sudakov theorem (§1.4–1.5 of the book)
needs:

* `R` is **positive semidefinite** (all finite principal submatrices), symmetric, with entries in
  `[-1, 1]` and diagonal `1`: the law is concentrated on the compact set
  `{A | A symmetric, A l l = 1, |A l l'| ≤ 1, every finite principal submatrix PSD}`
  (`isCompact_setOf_gram_array`, `annealed_gram_array`);
* `R` is **exchangeable**: `(R_{π l, π l'}) =_d (R_{l, l'})` for every permutation `π` of the
  replicas (Eq. (1.74)), because a mixture of i.i.d. sequences is exchangeable
  (`MeasureTheory.Measure.bind_infinitePi_map_comp_equiv`).

Both are proved in `ForMathlib/Probability/Exchangeable/GramArrayLaw.lean` for an arbitrary
measurable family of probability measures `ν : Ω → Measure α` (a random Gibbs measure) and an
arbitrary positive semidefinite kernel `c : α → α → ℝ` (`R_{l,l'} = c (σˡ) (σˡ')`), and specialized
here to the SK model in `sk_annealed_gram_array`.  No
definition is introduced: the annealed law is a hypothesis-defined `Measure (ℕ → ℕ → ℝ)`.

## Main declarations

* `SpinGlasses.sk_annealed_gram_array`: `ProbabilityTheory.annealed_gram_array` for the SK overlap
  `N⁻¹ σ ⬝ τ` and the Gibbs measures `Measure.count.tilted (f ω)`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.74).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped Matrix

namespace SpinGlasses

section SK

/-- **The annealed overlap array of the SK model.**  For `N > 0`, random energies `f ω σ`
(measurable in the disorder `ω`, e.g. `f ω σ = β H_N(ω, σ)` or the auxiliary `β H'_N`), the Gibbs
measure `Measure.count.tilted (f ω)` on `Σ_N = {±1}^N` and the overlap `R σ τ = N⁻¹ σ ⬝ τ`: the
annealed law of the array `(R (σˡ) (σˡ'))` of i.i.d. replicas is a probability measure on arrays,
concentrated on Gram-type arrays, and invariant under every permutation of the replicas
(Eq. (1.74)). -/
theorem sk_annealed_gram_array {N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Ω → (Fin N → ℤˣ) → ℝ)
    (hf : ∀ σ, Measurable fun ω => f ω σ) (R : (Fin N → ℤˣ) → (Fin N → ℤˣ) → ℝ)
    (hR : ∀ σ τ, R σ τ = (N : ℝ)⁻¹ *
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)))
    {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ =>
      (Measure.count : Measure (Fin N → ℤˣ)).tilted (f ω)).map fun σ l l' => R (σ l) (σ l')) :
    IsProbabilityMeasure Λ ∧
      Λ {A : ℕ → ℕ → ℝ | (∀ l l', A l l' = A l' l) ∧ (∀ l, A l l = 1) ∧
        (∀ l l', |A l l'| ≤ 1) ∧ ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef} =
        1 ∧
      ∀ e : ℕ ≃ ℕ, Λ.map (fun A l l' => A (e l) (e l')) = Λ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine annealed_gram_array (measurable_count_tilted f hf) (c := R) Measurable.of_discrete
    (fun a => ?_) (fun k a => ?_) hΛ
  · rw [hR]
    simpa using card_inv_mul_dotProduct_self_eq_one (ι := Fin N) (fun i => ((a i : ℤ) : ℝ))
      fun i => units_cast_sq _
  · simp_rw [hR]
    exact Matrix.posSemidef_of_const_mul_dotProduct (fun l i => ((a l i : ℤ) : ℝ))
      (inv_nonneg.2 (Nat.cast_nonneg _))

end SK

end SpinGlasses
