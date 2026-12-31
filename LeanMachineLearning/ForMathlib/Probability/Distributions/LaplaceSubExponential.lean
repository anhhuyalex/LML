/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Laplace.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialLpNorm

/-!
# Sums of independent Laplace variables

A variable with a Laplace law is sub-exponential. This gives bounds for the moments of weighted sums
of independent Laplace variables. The largest weights contribute through their sum and the other
weights through their `ℓ²` norm.

## Main results

* `ProbabilityTheory.hasSubexponentialMGF_id_laplaceMeasure`: the Laplace law is sub-exponential.
* `ProbabilityTheory.eLpNorm_sum_mul_le_of_hasLaw_laplaceMeasure`: moments of weighted sums.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 15.7.
-/

public section

open MeasureTheory TauCeti.Probability

namespace ProbabilityTheory

/-- **The Laplace law is sub-exponential.** The centered Laplace law with the scale `c` has the
parameters `8 c² / 3` and `2 c`. -/
theorem hasSubexponentialMGF_id_laplaceMeasure {c : ℝ} (hc : 0 < c) :
    HasSubexponentialMGF id (8 / 3 * c ^ 2) (2 * c) (laplaceMeasure 0 c) := by
  have hmem {t : ℝ} (ht : 2 * c * |t| ≤ 1) : t ∈ Set.Ioo (-c⁻¹) c⁻¹ := by
    refine abs_lt.1 ?_
    rw [← one_div, lt_div_iff₀' hc]
    linarith
  refine ⟨fun t ht ↦ (integrable_exp_mul_laplaceMeasure_iff hc 0 t).2 (hmem ht), fun t ht ↦ ?_⟩
  rw [mgf_id_laplaceMeasure 0 (hmem ht), zero_mul, Real.exp_zero, ← mul_pow]
  have h1 : (c * t) ^ 2 ≤ 1 / 4 := by
    have h2 : |c * t| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos hc]; linarith
    calc (c * t) ^ 2 = |c * t| ^ 2 := (sq_abs _).symm
      _ ≤ (1 / 2) ^ 2 := by gcongr
      _ = 1 / 4 := by norm_num
  rw [div_le_iff₀ (by linarith)]
  have h3 := Real.add_one_le_exp (4 / 3 * (c * t) ^ 2)
  rw [show 8 / 3 * c ^ 2 * t ^ 2 / 2 = 4 / 3 * (c * t) ^ 2 by ring]
  calc 1 ≤ (4 / 3 * (c * t) ^ 2 + 1) * (1 - (c * t) ^ 2) := by
        nlinarith only [h1, sq_nonneg (c * t)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)

/-- **Moments of a weighted sum of Laplace variables** (Boucheron, Lugosi and Massart,
Exercise 15.7). Let the `Y i` be independent with the centered Laplace law of scale `c`, and let `J`
be a set of indices such that no weight is larger than the sum of the absolute weights in `J`. Then
`‖∑ s i Y i‖_p ≤ 4 c (p ∑_J |s i| + √(p ∑_{Jᶜ} (s i)²))` for `p ≥ 2`. -/
theorem eLpNorm_sum_mul_le_of_hasLaw_laplaceMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {Y : ι → Ω → ℝ} {c p : ℝ} (hc : 0 < c)
    (hY : ∀ i, HasLaw (Y i) (laplaceMeasure 0 c) P) (hind : iIndepFun Y P) {s : ι → ℝ}
    {J : Finset ι} (hs : ∀ i, |s i| ≤ ∑ j ∈ J, |s j|) (hp : 2 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, s i * Y i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (4 * c * (p * ∑ i ∈ J, |s i| + √(p * ∑ i ∈ Jᶜ, s i ^ 2))) := by
  have hsub (i : ι) : HasSubexponentialMGF (Y i) (8 / 3 * c ^ 2) (2 * c) P := by
    refine HasSubexponentialMGF.of_map (X := id) (hY i).aemeasurable ?_
    rw [(hY i).map_eq]
    exact hasSubexponentialMGF_id_laplaceMeasure hc
  refine (HasSubexponentialMGF.eLpNorm_sum_mul_le_sum_add_sqrt_of_iIndepFun hind hsub
    (by positivity) hs hp).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : √(p * (8 / 3 * c ^ 2)) ≤ 2 * c * p := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith only [mul_nonneg (mul_nonneg (by linarith : 0 ≤ p) (sq_nonneg c))
      (by linarith : 0 ≤ p - 2 / 3)]
  have h2 : √(p * (8 / 3 * c ^ 2) * ∑ i ∈ Jᶜ, s i ^ 2) ≤ 4 * c * √(p * ∑ i ∈ Jᶜ, s i ^ 2) := by
    have h3 : 0 ≤ p * ∑ i ∈ Jᶜ, s i ^ 2 := by positivity
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * c), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith only [mul_nonneg h3 (sq_nonneg c)]
  have h4 := mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun i (_ : i ∈ J) ↦ abs_nonneg (s i))
  linarith only [h2, h4]

end ProbabilityTheory
