/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.Probability.Independence.LargeValues
import TauCeti.Probability.Moments.Variance

/-!
# The mean deviation of a sum of nonnegative independent variables

Let `Z` be the sum of independent nonnegative variables `X i`, and let `M` be the largest of them.
Then `E (Z - E Z)₊ ≤ √(E M * E Z) / 2 + E M`. This is the case `q = 1` of a bound for
`‖(Z - E Z)₊‖_q` whose usual proof, by the entropy method, needs `q ≥ 2`.

The proof truncates the variables at the level `E M`. The sum of the truncated variables has a
variance of at most `E M * E Z`, and the excesses add up to at most `E M` in the mean.

## Main results

* `ProbabilityTheory.integral_max_sub_integral_le_sqrt_variance`: half the standard deviation.
* `ProbabilityTheory.iIndepFun.integral_max_sum_sub_integral_le`: the bound above.
* `ProbabilityTheory.integral_max_integral_sub_sum_le`: a bound with second moments.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 15.10 for `q = 1`, where the proof covers `q ≥ 2` only.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The one-sided mean deviations are at most half the standard deviation. -/
theorem integral_max_sub_integral_le_sqrt_variance [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : MemLp Z 2 μ) : ∫ ω, max (Z ω - ∫ ω, Z ω ∂μ) 0 ∂μ ≤ √Var[Z; μ] / 2 := by
  rw [(integral_max_sub_integral_eq (hZ.integrable one_le_two)).1]
  exact div_le_div_of_nonneg_right (TauCeti.integral_abs_sub_integral_le_sqrt_variance hZ)
    two_pos.le

private lemma memLp_two_min_of_nonneg [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) (h0 : 0 ≤ᵐ[μ] Y) {c : ℝ} (hc : 0 ≤ c) :
    MemLp (fun ω ↦ min (Y ω) c) 2 μ :=
  .of_bound (hY.aemeasurable.min aemeasurable_const).aestronglyMeasurable c
    (h0.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (le_min hω hc)]
      exact min_le_right _ _)

/-- The variance of a sum of truncated nonnegative variables. -/
private lemma iIndepFun.variance_sum_min_le {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    (hi : ∀ i, Integrable (X i) μ) (h0 : ∀ i, 0 ≤ᵐ[μ] X i) {c : ℝ} (hc : 0 ≤ c) :
    Var[fun ω ↦ ∑ i, min (X i ω) c; μ] ≤ c * ∫ ω, ∑ i, X i ω ∂μ := by
  have := hind.isProbabilityMeasure
  have hY2 (i : ι) := memLp_two_min_of_nonneg (hi i).aestronglyMeasurable (h0 i) hc
  have h1 := hind.comp (fun _ x ↦ min x c) fun _ ↦ measurable_id.min measurable_const
  have h2 : (fun ω ↦ ∑ i, min (X i ω) c) = ∑ i, fun ω ↦ min (X i ω) c := by
    ext ω
    simp
  rw [h2, IndepFun.variance_sum (fun i _ ↦ hY2 i) fun i _ j _ hij ↦ h1.indepFun hij,
    integral_finsetSum _ fun i _ ↦ hi i, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦
    (variance_le_expectation_sq (hY2 i).aestronglyMeasurable).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hY2 i).integrable_sq ((hi i).const_mul c) ((h0 i).mono fun ω hω ↦ ?_)
  simp only [Pi.pow_apply, sq]
  exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min hω hc) hc

/-- **Mean deviation of a sum of nonnegative variables.** Let `Z` be the sum of independent,
nonnegative and integrable variables `X i`, and let `M` be the largest of them. Then
`E (Z - E Z)₊ ≤ √(E M * E Z) / 2 + E M`. No second moments are needed. -/
theorem iIndepFun.integral_max_sum_sub_integral_le {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    (hi : ∀ i, Integrable (X i) μ) (h0 : ∀ i, 0 ≤ᵐ[μ] X i) :
    ∫ ω, max (∑ i, X i ω - ∫ ω, ∑ i, X i ω ∂μ) 0 ∂μ ≤
      √((∫ ω, ⨆ i, X i ω ∂μ) * ∫ ω, ∑ i, X i ω ∂μ) / 2 + ∫ ω, ⨆ i, X i ω ∂μ := by
  have := hind.isProbabilityMeasure
  set K := ∫ ω, ⨆ i, X i ω ∂μ with hK
  have hK0 : 0 ≤ K := integral_nonneg_of_ae
    ((ae_all_iff.2 h0).mono fun ω hω ↦ Real.iSup_nonneg hω)
  have hY2 (i : ι) := memLp_two_min_of_nonneg (hi i).aestronglyMeasurable (h0 i) hK0
  have hYi (i : ι) := (hY2 i).integrable one_le_two
  have hRi (i : ι) : Integrable (fun ω ↦ max (X i ω - K) 0) μ :=
    ((hi i).sub (integrable_const K)).pos_part
  have hsplit (ω : Ω) : ∑ i, X i ω = ∑ i, min (X i ω) K + ∑ i, max (X i ω - K) 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (X i ω) K with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h), add_sub_cancel]
  have hYs := integrable_finsetSum Finset.univ fun i _ ↦ hYi i
  have hRs := integrable_finsetSum Finset.univ fun i _ ↦ hRi i
  have hR : ∫ ω, ∑ i, max (X i ω - K) 0 ∂μ ≤ K := by
    rw [integral_finsetSum _ fun i _ ↦ hRi i]
    exact hind.sum_integral_max_sub_le hi h0 le_rfl
  have hR0 (ω : Ω) : 0 ≤ ∑ i, max (X i ω - K) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hE : ∫ ω, ∑ i, X i ω ∂μ =
      ∫ ω, ∑ i, min (X i ω) K ∂μ + ∫ ω, ∑ i, max (X i ω - K) 0 ∂μ := by
    simp only [hsplit]
    exact integral_add hYs hRs
  have hvar : Var[fun ω ↦ ∑ i, min (X i ω) K; μ] ≤ K * ∫ ω, ∑ i, X i ω ∂μ :=
    hind.variance_sum_min_le hi h0 hK0
  have hmain := integral_mono (((integrable_finsetSum Finset.univ fun i _ ↦ hi i).sub
    (integrable_const _)).pos_part) ((hYs.sub (integrable_const _)).pos_part.add hRs)
    fun ω ↦ show max (∑ i, X i ω - ∫ ω, ∑ i, X i ω ∂μ) 0 ≤
      max (∑ i, min (X i ω) K - ∫ ω, ∑ i, min (X i ω) K ∂μ) 0 + ∑ i, max (X i ω - K) 0 from ?_
  · refine hmain.trans ((integral_add (hYs.sub (integrable_const _)).pos_part hRs).trans_le
      (add_le_add ((integral_max_sub_integral_le_sqrt_variance
        (memLp_finsetSum _ fun i _ ↦ hY2 i)).trans ?_) hR))
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hvar) two_pos.le
  · rw [hE, hsplit]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (hR0 ω))
    linarith [le_max_left (∑ i, min (X i ω) K - ∫ ω, ∑ i, min (X i ω) K ∂μ) 0,
      integral_nonneg (μ := μ) (f := fun ω ↦ ∑ i, max (X i ω - K) 0) hR0]

/-- **Lower mean deviation of a sum.** For pairwise independent and square integrable variables
`X i` with the sum `Z`, `E (E Z - Z)₊ ≤ √(∑ i, E (X i)²) / 2`. The variables need not be
nonnegative. -/
theorem integral_max_integral_sub_sum_le [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) :
    ∫ ω, max (∫ ω, ∑ i, X i ω ∂μ - ∑ i, X i ω) 0 ∂μ ≤ √(∑ i, ∫ ω, X i ω ^ 2 ∂μ) / 2 := by
  have hZ : MemLp (fun ω ↦ ∑ i, X i ω) 2 μ := memLp_finsetSum _ fun i _ ↦ hX i
  have h1 : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by
    ext ω
    simp
  obtain ⟨h2, h3⟩ := integral_max_sub_integral_eq (hZ.integrable one_le_two)
  refine ((h3.trans h2.symm).trans_le (integral_max_sub_integral_le_sqrt_variance hZ)).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) two_pos.le)
  rw [h1, IndepFun.variance_sum (fun i _ ↦ hX i) fun i _ j _ hij ↦ hind hij]
  exact Finset.sum_le_sum fun i _ ↦ variance_le_expectation_sq (hX i).aestronglyMeasurable

end ProbabilityTheory

end
