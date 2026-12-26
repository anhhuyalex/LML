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

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

namespace SpinGlasses

/-- **The laws of the sampled arrays have a convergent subsequence.** Consider systems of size `N i`
with `M i ≤ A N i` patterns, whose types may be random, and any independent additional energy `H i`.
If `u'` and `u'' - x u'` are bounded, the laws of the arrays of the covariances of the fields, of
the empirical covariances and of the corrections converge weakly along a subsequence. -/
theorem exists_tendsto_subseq_patternArray {Θ : Type*} [MeasurableSpace Θ] {X S Ω : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Finite (S i)] [∀ i, Nonempty (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, DiscreteMeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
    {κ : ∀ i, Measure (X i)} {ν : ℕ → Measure Θ} {θ : ∀ i, X i → Θ} {g : ∀ i, S i → X i → ℝ}
    {q : ∀ i, S i → S i → ℝ} (hg : ∀ i, IsTypedGaussianField (κ i) (ν i) (θ i) (g i) (q i))
    (hq : ∀ i s s', |q i s s'| ≤ 1) {N M : ℕ → ℕ} {A : ℝ} (hMN : ∀ i, (M i : ℝ) / N i ≤ A)
    {Q : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → S i → ℝ} (hH : ∀ i s, Measurable fun z => H i z s)
    {u u' u'' : Θ → ℝ → ℝ} (hu : Measurable (uncurry u)) (hu'm : Measurable (uncurry u'))
    (hu''m : Measurable (uncurry u'')) {D₁ D₂ : ℝ} (hu'b : ∀ t x, |u' t x| ≤ D₁)
    (hwb : ∀ t x, |u'' t x - x * u' t x| ≤ D₂)
    {Λ : ℕ → ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))}
    (hΛ : ∀ i, (Λ i : Measure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))) =
      ((Measure.pi fun _ : Fin (M i) => κ i).prod (Q i)).bind fun ω =>
        (Measure.infinitePi fun _ : ℕ => typedGibbs[u, θ i, g i, H i, ω]).map fun σ =>
          typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ]) :
    ∃ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ))), StrictMono φ ∧
      Tendsto (Λ ∘ φ) atTop (𝓝 Λ') := by
  have := (hg 0).isProbabilityMeasure_type
  obtain ⟨t₀⟩ := (ν 0).nonempty_of_neZero
  have hsum (i : ℕ) {C : ℝ} (hC : 0 ≤ C) {v : Fin (M i) → ℝ} (hv : ∀ a, |v a| ≤ C) :
      |(N i : ℝ)⁻¹ * ∑ a, v a| ≤ A * C :=
    Finset.abs_inv_mul_sum_le_of_div_le (Finset.card_fin _).le (hMN i) hC fun a _ => hv a
  -- every sampled array lies in a fixed product of compact intervals
  obtain ⟨K, hK, hmem⟩ : ∃ K : Set ((ℕ → ℕ → ℝ × ℝ) × (ℕ → ℝ)), IsCompact K ∧
      ∀ i (ω : (Fin (M i) → X i) × Ω i) (σ : ℕ → S i),
        typedArray[N i, q i, θ i, g i, u', u'', ω.1, σ] ∈ K := by
    refine ⟨(Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1) 1 ×ˢ
        Set.Icc (-(A * (D₁ * D₁))) (A * (D₁ * D₁))) ×ˢ
          Set.univ.pi fun _ => Set.Icc (-(A * D₂)) (A * D₂),
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_Icc), fun i ω σ =>
      ⟨fun k _ k' _ => ⟨abs_le.1 (hq i _ _),
        abs_le.1 (hsum i (mul_self_nonneg D₁) fun a => ?_)⟩,
      fun k _ => abs_le.1 (hsum i ((abs_nonneg _).trans (hwb t₀ 0)) fun a => hwb _ _)⟩⟩
    rw [abs_mul]
    exact mul_le_mul (hu'b _ _) (hu'b _ _) (abs_nonneg _) ((abs_nonneg _).trans (hu'b t₀ 0))
  obtain ⟨φ, Λ', hφ, -, hlim⟩ := ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one hK Λ
    fun i => (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).1 <| by
      rw [hΛ i]
      exact (Measure.ae_bind_map_iff (Measure.measurable_infinitePi_const (measurable_typedGibbs hu
        (hg i).measurable_type (hg i).measurable_field (hH i)))
        (measurable_typedArray (hg i).measurable_type (hg i).measurable_field _ hu'm hu''m _)
        hK.isClosed.measurableSet).2 (.of_forall fun ω => .of_forall (hmem i ω))
  exact ⟨φ, Λ', hφ, hlim⟩

end SpinGlasses
