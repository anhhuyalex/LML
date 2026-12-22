/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# The strong law, uniformly over an equi-Lipschitz family

For pairwise independent, identically distributed `Y 0, Y 1, …` and functions `f t`, indexed by a
separable pseudometric space, such that every `t ↦ f t x` is `L`-Lipschitz, almost surely
`N⁻¹ ∑ᵢ f t (Y i) → 𝔼 f t (Y 0)` for every parameter `t` at once.

## Main results

* `LipschitzWith.inv_card_smul_sum`: an average of `L`-Lipschitz functions is `L`-Lipschitz.
* `ProbabilityTheory.ae_forall_tendsto_inv_smul_sum_of_lipschitzWith`

## References

* N. Etemadi, *An elementary proof of the strong law of large numbers*, 1981.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped NNReal

/-- An average of finitely many `L`-Lipschitz functions is `L`-Lipschitz. The average over the
empty set is the zero function. -/
theorem LipschitzWith.inv_card_smul_sum {ι α E : Type*} [PseudoMetricSpace α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → α → E} {L : ℝ≥0}
    (hf : ∀ i ∈ s, LipschitzWith L (f i)) :
    LipschitzWith L fun x => (#s : ℝ)⁻¹ • ∑ i ∈ s, f i x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (#s : ℝ)⁻¹)]
  calc (#s : ℝ)⁻¹ * dist (∑ i ∈ s, f i x) (∑ i ∈ s, f i y)
      ≤ (#s : ℝ)⁻¹ * (#s * (L * dist x y)) := by
        gcongr
        exact (dist_sum_sum_le s _ _).trans ((sum_le_card_nsmul _ _ _ fun i hi =>
          (hf i hi).dist_le_mul x y).trans_eq (nsmul_eq_mul _ _))
    _ ≤ L * dist x y := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) inv_mul_le_one

namespace ProbabilityTheory

/-- **The strong law of large numbers, simultaneously for all parameters** of an equi-Lipschitz
family. -/
theorem ae_forall_tendsto_inv_smul_sum_of_lipschitzWith {Ω S T F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [PseudoMetricSpace T] [TopologicalSpace.SeparableSpace T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → S}
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) {f : T → S → F} (hf : ∀ t, Measurable (f t))
    {L : ℝ≥0} (hL : ∀ x, LipschitzWith L fun t => f t x)
    (hint : ∀ t, Integrable (fun ω => f t (Y 0 ω)) P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω)) atTop
      (𝓝 (∫ ω, f t (Y 0 ω) ∂P)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ D, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω))
      atTop (𝓝 (∫ ω, f t (Y 0 ω) ∂P)) :=
    (ae_ball_iff hDc).2 fun t _ => strong_law_ae (fun i ω => f t (Y i ω)) (hint t)
      (fun i j hij => (hindep hij).comp (hf t) (hf t)) fun i => (hident i).comp (hf t)
  have hcont : Continuous fun t => ∫ ω, f t (Y 0 ω) ∂P := by
    refine (LipschitzWith.of_dist_le_mul (K := L) fun t t' => ?_).continuous
    rw [dist_eq_norm, ← integral_sub (hint t) (hint t')]
    refine (norm_integral_le_of_norm_le_const (C := L * dist t t')
      (Eventually.of_forall fun ω => ?_)).trans_eq (by simp)
    rw [← dist_eq_norm]
    exact (hL _).dist_le_mul t t'
  filter_upwards [hae] with ω hω t
  have hlip (N : ℕ) : LipschitzWith L fun t => (N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω) := by
    simpa only [card_range] using LipschitzWith.inv_card_smul_sum (s := range N)
      (f := fun i t => f t (Y i ω)) fun i _ => hL _
  have hclosed := (LipschitzWith.uniformEquicontinuous _ L hlip).equicontinuous
    |>.isClosed_setOfPred_tendsto (l := atTop) hcont
  exact hclosed.closure_subset_iff.2 (fun t ht => hω t ht) (hDd t)

end ProbabilityTheory
