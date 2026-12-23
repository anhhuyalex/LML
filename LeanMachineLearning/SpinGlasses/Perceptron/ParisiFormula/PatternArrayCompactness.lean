/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternIntegrationByParts

/-!
# Limits of the sampled arrays of the perceptron exist along subsequences

Proposition 6.2 of the paper concerns the weak limits of the laws of the sampled arrays: the
overlaps, the empirical covariances `B_N` and the corrections `C_N`. When the number of patterns is
at most a constant times the number of spins and the activation functions are bounded, every entry
of these arrays is bounded by a constant, so the arrays lie in one compact product of intervals. By
Prokhorov's theorem every sequence of such laws has a weakly convergent subsequence.

## Main results

* `SpinGlasses.exists_tendsto_subseq_patternArray`: the convergent subsequence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Topology

namespace SpinGlasses

open scoped IsingPerturbation

/-- If `M / N ≤ A`, a sum of `M` terms of absolute value at most `C`, divided by `N`, is at most
`A C` in absolute value. -/
theorem abs_inv_mul_sum_le_of_div_le {M N : ℕ} {A : ℝ} (hMN : (M : ℝ) / N ≤ A) {C : ℝ}
    {g : Fin M → ℝ} (hg : ∀ a, |g a| ≤ C) (hC : 0 ≤ C) : |(N : ℝ)⁻¹ * ∑ a, g a| ≤ A * C := by
  refine (Finset.abs_mul_sum_le_mul_card_mul_of_abs_le (by positivity) Finset.univ g
    fun a _ => hg a).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_right hMN hC

/-- **The laws of the sampled arrays have a convergent subsequence.** Consider perceptrons with
`N i` spins, `M i ≤ A N i` patterns and any independent additional energy `H i`. If `u'` and
`u'' - x u'` are bounded, the laws of the arrays of overlaps, empirical covariances and corrections
converge weakly along a subsequence. -/
theorem exists_tendsto_subseq_patternArray {N M : ℕ → ℕ} {A : ℝ}
    (hMN : ∀ i, (M i : ℝ) / N i ≤ A) {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {Q : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → (Fin (N i) → ℤˣ) → ℝ}
    (hH : ∀ i σ, Measurable fun q => H i q σ)
    {u u' u'' : ℝ → ℝ} (hu : Measurable u) (hu'm : Measurable u') (hu''m : Measurable u'')
    {D₁ D₂ : ℝ} (hu'b : ∀ x, |u' x| ≤ D₁) (hgb : ∀ x, |u'' x - x * u' x| ≤ D₂)
    {Λ : ℕ → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      (patternLaw[M i, N i].prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
          ∑ b, u patternField[N i, σ, ω.1 b] + H i ω.2 σ).map fun σ =>
            patternArray[N i, u', u'', ω.1, σ]) :
    ∃ (θ : ℕ → ℕ) (Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), StrictMono θ ∧
      Tendsto (Λ ∘ θ) atTop (𝓝 Λ') := by
  -- every sampled array lies in a fixed product of compact intervals
  obtain ⟨K, hK, hmem⟩ : ∃ K : Set ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)), IsCompact K ∧
      ∀ i (ω : (Fin (M i) → Fin (N i) → ℝ) × Ω i) (σ : ℕ → Fin (N i) → ℤˣ),
        patternArray[N i, u', u'', ω.1, σ] ∈ K := by
    refine ⟨(Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1 ×ˢ
        Set.Icc (-(A * (D₁ * D₁))) (A * (D₁ * D₁))) ×ˢ
          Set.univ.pi fun _ => Set.Icc (-(A * D₂)) (A * D₂),
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc), fun i ω σ =>
      ⟨fun k _ k' _ => ⟨abs_le.1 (abs_inv_mul_units_dotProduct_le_one (by simp) _ _),
        abs_le.1 (abs_inv_mul_sum_le_of_div_le (hMN i) (fun a => ?_) (mul_self_nonneg _))⟩,
      fun k _ => abs_le.1 (abs_inv_mul_sum_le_of_div_le (hMN i) (fun a => hgb _)
        ((abs_nonneg _).trans (hgb 0)))⟩⟩
    rw [abs_mul]
    exact mul_le_mul (hu'b _) (hu'b _) (abs_nonneg _) ((abs_nonneg _).trans (hu'b 0))
  obtain ⟨θ, Λ', hθ, -, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK Λ
    fun i => (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 <| by
      rw [hΛ i]
      exact (Measure.ae_bind_map_iff (Measure.measurable_infinitePi_const
        (measurable_count_tilted _ fun σ => by have := hH i σ; fun_prop)) (by fun_prop)
        hK.isClosed.measurableSet).2 (.of_forall fun ω => .of_forall (hmem i ω))
  exact ⟨θ, Λ', hθ, hlim⟩

end SpinGlasses
