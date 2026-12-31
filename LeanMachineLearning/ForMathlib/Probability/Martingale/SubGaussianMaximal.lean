/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Martingale.ConvexFunction
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Martingale.Difference.Independent
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# The maximal inequality for sub-Gaussian submartingales

If a submartingale is sub-Gaussian at a time `T`, then the Chernoff bound for its value at `T` also
holds for its supremum up to time `T`. Nothing is lost in the constant. The proof applies Doob's
inequality to the exponential of the submartingale. No exponential moment before the time `T` has to
be assumed.

## Main results

* `MeasureTheory.Submartingale.measureReal_exists_mem_le_le_exp_mul_mgf`: the Chernoff bound for the
  supremum.
* `MeasureTheory.Submartingale.measureReal_exists_mem_le_le_exp`: its sub-Gaussian form.
* `ProbabilityTheory.iIndepFun.measureReal_exists_le_sum_range_le_exp`: the maximum of the partial
  sums of independent centred sub-Gaussian variables.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.14(b).
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

public section

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

namespace MeasureTheory.Submartingale

variable {ι : Type*} [LinearOrder ι] {ℱ : Filtration ι m0} {f : ι → Ω → ℝ}

/-- **The Chernoff bound for the supremum of a submartingale** over a countable set of times up to
`T`: `P (∃ t ∈ S, ε ≤ f t) ≤ exp (-r ε) E exp (r f T)` for `r ≥ 0`. -/
theorem measureReal_exists_mem_le_le_exp_mul_mgf [IsFiniteMeasure μ] (hf : Submartingale f ℱ μ)
    {S : Set ι} (hS : S.Countable) {T : ι} (hST : ∀ t ∈ S, t ≤ T) {r : ℝ} (hr : 0 ≤ r)
    (hint : Integrable (fun ω ↦ exp (r * f T ω)) μ) (ε : ℝ) :
    μ.real {ω | ∃ t ∈ S, ε ≤ f t ω} ≤ exp (-r * ε) * mgf (f T) μ r := by
  have hφ : ConvexOn ℝ univ fun x ↦ exp (r * x) :=
    convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ r)
  have hφm : Monotone fun x ↦ exp (r * x) := fun x y h ↦
    exp_le_exp.2 (mul_le_mul_of_nonneg_left h hr)
  have hτ : Monotone fun t ↦ min t T := fun s t h ↦ min_le_min_right T h
  have hsub := (hf.comp hτ).comp_convexOn_of_monotone hφ hφm fun t ↦
    hf.integrable_comp_convexOn_of_le hφ hφm (fun _ ↦ (exp_pos _).le) (min_le_right t T) hint
  have h := (hsub.mul_measure_exists_mem_le_le_setIntegral_of_countable
    (fun _ _ ↦ (exp_pos _).le) ⟨exp (r * ε), (exp_pos _).le⟩ hS hST).trans
    (ENNReal.ofReal_le_ofReal (setIntegral_le_integral (by simpa only [min_self] using hint)
      (ae_of_all _ fun _ ↦ (exp_pos _).le)))
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (exp_pos _).le)] at h1
  simp only [min_self] at h1
  have h2 : μ.real {ω | ∃ t ∈ S, ε ≤ f t ω} ≤
      μ.real {ω | ∃ t ∈ S, exp (r * ε) ≤ exp (r * f (min t T) ω)} :=
    measureReal_mono fun ω ⟨t, ht, hω⟩ ↦ ⟨t, ht, hφm (by rwa [min_eq_left (hST t ht)])⟩
  rw [neg_mul, exp_neg, inv_mul_eq_div, le_div_iff₀' (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans h1

/-- **The sub-Gaussian maximal inequality.** If a submartingale is sub-Gaussian at the time `T`,
with variance proxy `c`, then `P (∃ t ∈ S, ε ≤ f t) ≤ exp (-ε² / (2 c))` for every countable set `S`
of times up to `T`. -/
theorem measureReal_exists_mem_le_le_exp [IsFiniteMeasure μ] (hf : Submartingale f ℱ μ)
    {S : Set ι} (hS : S.Countable) {T : ι} (hST : ∀ t ∈ S, t ≤ T) {c : ℝ≥0}
    (hT : HasSubgaussianMGF (f T) c μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ t ∈ S, ε ≤ f t ω} ≤ exp (-ε ^ 2 / (2 * c)) := by
  refine (hf.measureReal_exists_mem_le_le_exp_mul_mgf hS hST (div_nonneg hε c.coe_nonneg)
    (hT.integrable_exp_mul _) ε).trans ((mul_le_mul_of_nonneg_left (hT.mgf_le _)
      (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  rcases eq_or_ne (c : ℝ) 0 with hc | hc
  · simp [hc]
  · refine le_of_eq ((eq_div_iff (mul_ne_zero two_ne_zero hc)).2 ?_)
    linear_combination (ε / c * c - ε) * div_mul_cancel₀ ε hc

end MeasureTheory.Submartingale

namespace ProbabilityTheory

/-- **The maximum of sub-Gaussian random walks.** The bound for one partial sum of independent
centred sub-Gaussian variables holds for the maximum of the partial sums. -/
theorem iIndepFun.measureReal_exists_le_sum_range_le_exp {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    {c : ℕ → ℝ≥0} {n : ℕ} (hX : ∀ i < n, HasSubgaussianMGF (X i) (c i) μ)
    (hmean : ∀ i < n, ∫ ω, X i ω ∂μ = 0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ k ≤ n, ε ≤ ∑ i ∈ Finset.range k, X i ω} ≤
      exp (-ε ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ))) := by
  have := hind.isProbabilityMeasure
  obtain ⟨Y, hY, heq, hY0, hindY⟩ :=
    hind.exists_measurable_ae_eq (s := Iio n) (fun i hi ↦ (hX i hi).aemeasurable) 0
  have hYi (i : ℕ) : Integrable (Y i) μ ∧ ∫ ω, Y i ω ∂μ = 0 := by
    by_cases hi : i < n
    · exact ⟨(hX i hi).integrable.congr (heq i hi),
        (integral_congr_ae (heq i hi)).symm.trans (hmean i hi)⟩
    · simp [hY0 i hi]
  have hmart := hindY.martingale_partialSum (fun i ↦ (hY i).stronglyMeasurable)
    (fun i ↦ (hYi i).1) fun i ↦ (hYi i).2
  have h := hmart.submartingale.measureReal_exists_mem_le_le_exp (S := Iic n) (T := n)
    (Set.to_countable _) (fun _ h ↦ h) (c := ∑ i ∈ Finset.range n, c i) ?_ hε
  · rw [NNReal.coe_sum] at h
    refine (measureReal_congr ?_).trans_le h
    filter_upwards [(ae_ball_iff (Set.to_countable (Iio n))).2 heq] with ω hω
    refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
    rw [TauCeti.Probability.partialSum_apply,
      Finset.sum_congr rfl fun i hi ↦ hω i ((Finset.mem_range.1 hi).trans_le hk)]
  · rw [show TauCeti.Probability.partialSum Y n = fun ω ↦ ∑ i ∈ Finset.range n, Y i ω from
      funext (TauCeti.Probability.partialSum_apply Y n)]
    exact HasSubgaussianMGF.sum_of_iIndepFun hindY fun i hi ↦
      (hX i (Finset.mem_range.1 hi)).congr (heq i (Finset.mem_range.1 hi))

end ProbabilityTheory

end
