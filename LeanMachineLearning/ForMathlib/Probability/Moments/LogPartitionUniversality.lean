/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.InnerPowMoments
public import LeanMachineLearning.ForMathlib.Probability.Moments.FluctuationDissipation
public import LeanMachineLearning.ForMathlib.Probability.Moments.LindebergReplacement

/-!
# Universality of the log-partition function

Let `a k` be functions on a finite measure space with `|a k| ≤ A k`. For independent random
variables `X k`, consider the random log-partition function `log ∫ exp (∑ₖ X k a k) dη`. Its average
depends on the laws of the `X k` only through the first two moments, up to a multiple of
`∑ₖ A k ^ 3 𝔼 |X k|³`. The proof is the Lindeberg replacement method: the third derivative in one
variable is a third central moment under a tilted measure, so it is at most `2 A k ^ 3`.

## Main results

* `ProbabilityTheory.abs_integral_log_integral_exp_sum_mul_sub_le_of_moments_eq`: the comparison for
  two product measures.
* `ProbabilityTheory.abs_integral_log_integral_exp_sum_mul_sub_le_of_iIndepFun`: the comparison for
  two families of independent random variables.
* `ProbabilityTheory.abs_integral_log_integral_exp_sum_mul_sub_gaussian_le`: the comparison with
  standard Gaussian variables.

## References

* [P. Carmona, Y. Hu, *Universality in Sherrington-Kirkpatrick's spin glass model*, Ann. Inst. H.
  Poincaré Probab. Statist. 42, 2006].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.8.
-/

@[expose] public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η]
  [NeZero η] {a : ι → α → ℝ} {A : ι → ℝ}

omit [NeZero η] in
/-- A linear combination of functions that are bounded almost everywhere has an integrable
exponential. -/
theorem integrable_exp_sum_mul_of_ae_abs_le (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) (x : ι → ℝ) :
    Integrable (fun σ => Real.exp (∑ k, x k * a k σ)) η := by
  refine integrable_exp_of_ae_le (C := ∑ k, |x k| * A k)
    (Finset.aemeasurable_fun_sum _ fun k _ => (ha k).const_mul _) ?_
  filter_upwards [ae_all_iff.2 hA] with σ hσ
  exact Finset.sum_le_sum fun k _ => (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hσ k) (abs_nonneg _))

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ x k a k) dη` satisfies a Lipschitz bound. -/
theorem abs_log_integral_exp_sum_mul_sub_le (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) (x y : ι → ℝ) :
    |Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) -
      Real.log (∫ σ, Real.exp (∑ k, y k * a k σ) ∂η)| ≤ ∑ k, |x k - y k| * A k := by
  refine abs_log_integral_exp_sub_le (integrable_exp_sum_mul_of_ae_abs_le ha hA x)
    (integrable_exp_sum_mul_of_ae_abs_le ha hA y) ?_
  filter_upwards [ae_all_iff.2 hA] with σ hσ
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hσ k) (abs_nonneg _)

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ x k a k) dη` is continuous. -/
theorem continuous_log_integral_exp_sum_mul (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) :
    Continuous fun x : ι → ℝ => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun x => abs_log_integral_exp_sum_mul_sub_le ha hA x y) ?_
  have : Continuous fun x : ι → ℝ => ∑ k, |x k - y k| * A k := by fun_prop
  simpa using this.tendsto y

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ x k a k) dη` is integrable for a product of laws
with finite first moments. -/
theorem integrable_log_integral_exp_sum_mul (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {μ : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, Integrable (fun x => x) (μ k)) :
    Integrable (fun x : ι → ℝ => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η))
      (Measure.pi μ) := by
  have hLip := abs_log_integral_exp_sum_mul_sub_le ha hA
  refine ((integrable_finsetSum Finset.univ fun k _ =>
    ((integrable_comp_eval (i := k) (hμ k)).abs.mul_const (A k))).add (integrable_const
      |Real.log (∫ σ, Real.exp (∑ k, (0 : ι → ℝ) k * a k σ) ∂η)|)).mono'
      (continuous_log_integral_exp_sum_mul ha hA).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have := hLip x 0
  simp only [Pi.zero_apply, sub_zero] at this
  simp only [Pi.add_apply, Pi.zero_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η))
    (Real.log (∫ σ, Real.exp (∑ k, (0 : ℝ) * a k σ) ∂η))]

/-- **Universality of the log-partition function.** Let `x` and `y` have independent coordinates,
with the same means, the same second moments and finite third moments. If `|a k| ≤ A k`, then the
averages of `log ∫ exp (∑ₖ x k a k) dη` and `log ∫ exp (∑ₖ y k a k) dη` differ by at most
`∑ₖ (A k ^ 3 / 3) (𝔼 |x k|³ + 𝔼 |y k|³)`. -/
theorem abs_integral_log_integral_exp_sum_mul_sub_le_of_moments_eq
    (ha : ∀ k, AEMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k)
    {μ ν : ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (hμ : ∀ k, Integrable (fun x => |x| ^ 3) (μ k)) (hν : ∀ k, Integrable (fun x => |x| ^ 3) (ν k))
    (h1 : ∀ k, ∫ x, x ∂μ k = ∫ x, x ∂ν k) (h2 : ∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k) :
    |(∫ x, Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ∂Measure.pi ν| ≤
      ∑ k, A k ^ 3 / 3 * ((∫ x, |x| ^ 3 ∂μ k) + ∫ x, |x| ^ 3 ∂ν k) := by
  classical
  let e : ι → (ι → ℝ) → α → ℝ := fun k x σ => ∑ i ∈ Finset.univ.erase k, x i * a i σ
  have he : ∀ k x t σ, ∑ i, update x k t i * a i σ = e k x σ + t * a k σ := fun k x t σ => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), update_self, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [update_of_ne (Finset.ne_of_mem_erase hi)]
  have hexp := integrable_exp_sum_mul_of_ae_abs_le ha hA
  have hexpe : ∀ k x, Integrable (fun σ => Real.exp (e k x σ)) η := fun k x => by
    simpa [he] using hexp (update x k 0)
  have hP : ∀ k x, IsProbabilityMeasure (η.tilted (e k x)) := fun k x =>
    isProbabilityMeasure_tilted (hexpe k x)
  have hak : ∀ k x, AEMeasurable (a k) (η.tilted (e k x)) := fun k x =>
    (ha k).mono_ac (tilted_absolutelyContinuous _ _)
  have hAk : ∀ k x, ∀ᵐ σ ∂η.tilted (e k x), |a k σ| ≤ A k := fun k x =>
    (tilted_absolutelyContinuous _ _).ae_le (hA k)
  have hT : ∀ k x t, (η.tilted fun σ => ∑ i, update x k t i * a i σ) =
      (η.tilted (e k x)).tilted fun σ => t * a k σ := fun k x t => by
    rw [tilted_tilted (hexpe k x)]
    simp only [he]
    rfl
  have hlog : ∀ k x t, Real.log (∫ σ, Real.exp (∑ i, update x k t i * a i σ) ∂η) =
      Real.log (∫ σ, Real.exp (e k x σ) ∂η) +
        Real.log (∫ σ, Real.exp (t * a k σ) ∂η.tilted (e k x)) := fun k x t => by
    have h0 := integral_exp_pos (hexpe k x)
    have h1 : 0 < ∫ σ, Real.exp (∑ i, update x k t i * a i σ) ∂η := integral_exp_pos (hexp _)
    rw [integral_exp_tilted, Real.log_div (by simpa [he] using h1.ne') h0.ne']
    simp [he]
  have key := norm_integral_pi_sub_integral_pi_le_of_moments_eq hμ hν h1 h2
    (f := fun x => Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η))
    (f' := fun k x => ∫ σ, a k σ ∂η.tilted fun σ => ∑ i, x i * a i σ)
    (f'' := fun k x => Var[a k; η.tilted fun σ => ∑ i, x i * a i σ])
    (L := fun k => 2 * A k ^ 3) (fun s => ?_) (fun k x => ?_) (fun k x => ?_) fun k x t => ?_
  · refine key.trans_eq (Finset.sum_congr rfl fun k _ => by ring)
  · have : ∀ i, IsProbabilityMeasure (s.piecewise μ ν i) := fun i =>
      s.piecewise_cases μ ν (fun ρ => IsProbabilityMeasure ρ) inferInstance inferInstance
    exact integrable_log_integral_exp_sum_mul ha hA fun i =>
      s.piecewise_cases μ ν (fun ρ => Integrable (fun x => x) ρ)
        (integrable_and_integrable_sq_of_integrable_abs_pow_three (hμ i)).1
        (integrable_and_integrable_sq_of_integrable_abs_pow_three (hν i)).1
  · simp only [hlog]
    have := (hasDerivAt_log_integral_exp_mul_of_ae_abs_le (hak k x) (hAk k x) (x k)).const_add
      (Real.log (∫ σ, Real.exp (e k x σ) ∂η))
    rwa [← hT, update_eq_self] at this
  · simp only [hT]
    have := hasDerivAt_integral_tilted_mul_self_of_ae_abs_le (hak k x) (hAk k x) (x k)
    rwa [← hT, update_eq_self] at this
  · simp only [hT]
    simpa using abs_variance_tilted_mul_sub_le (hak k x) (hAk k x) t 0
/-- For independent random variables `X k`, the average of the log-partition function is an integral
over the product of the laws. -/
theorem integral_log_integral_exp_sum_mul_eq_integral_pi (ha : ∀ k, AEMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : iIndepFun X P) (hXm : ∀ k, AEMeasurable (X k) P) :
    ∫ ω, Real.log (∫ σ, Real.exp (∑ k, X k ω * a k σ) ∂η) ∂P =
      ∫ x, Real.log (∫ σ, Real.exp (∑ k, x k * a k σ) ∂η) ∂Measure.pi fun k => P.map (X k) := by
  have := hX.isProbabilityMeasure
  rw [← (iIndepFun_iff_map_fun_eq_pi_map hXm).1 hX, integral_map (.of_eval hXm)
    (continuous_log_integral_exp_sum_mul ha hA).aestronglyMeasurable]

/-- **Universality of the log-partition function for independent random variables.** The families
`X` and `Y` can be defined on different probability spaces. They have independent members with the
same means, the same second moments and finite third moments. -/
theorem abs_integral_log_integral_exp_sum_mul_sub_le_of_iIndepFun
    (ha : ∀ k, AEMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ} (hX : iIndepFun X P) (hY : iIndepFun Y P')
    (hXm : ∀ k, AEMeasurable (X k) P) (hYm : ∀ k, AEMeasurable (Y k) P')
    (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P)
    (hY3 : ∀ k, Integrable (fun ω => |Y k ω| ^ 3) P')
    (h1 : ∀ k, ∫ ω, X k ω ∂P = ∫ ω, Y k ω ∂P')
    (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = ∫ ω, Y k ω ^ 2 ∂P') :
    |(∫ ω, Real.log (∫ σ, Real.exp (∑ k, X k ω * a k σ) ∂η) ∂P) -
      ∫ ω, Real.log (∫ σ, Real.exp (∑ k, Y k ω * a k σ) ∂η) ∂P'| ≤
      ∑ k, A k ^ 3 / 3 * ((∫ ω, |X k ω| ^ 3 ∂P) + ∫ ω, |Y k ω| ^ 3 ∂P') := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have := fun k => (Measure.isProbabilityMeasure_map_iff (hXm k)).2 inferInstance
  have := fun k => (Measure.isProbabilityMeasure_map_iff (hYm k)).2 inferInstance
  have m1 : Measurable fun x : ℝ => |x| ^ 3 := by fun_prop
  have m0 : Measurable fun x : ℝ => x := measurable_id
  have m2 : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  have iX := fun k => integral_map (hXm k) m1.aestronglyMeasurable
  have iY := fun k => integral_map (hYm k) m1.aestronglyMeasurable
  rw [integral_log_integral_exp_sum_mul_eq_integral_pi ha hA hX hXm,
    integral_log_integral_exp_sum_mul_eq_integral_pi ha hA hY hYm]
  simp only [← iX, ← iY]
  refine abs_integral_log_integral_exp_sum_mul_sub_le_of_moments_eq ha hA
    (fun k => (integrable_map_measure m1.aestronglyMeasurable (hXm k)).2 (hX3 k))
    (fun k => (integrable_map_measure m1.aestronglyMeasurable (hYm k)).2 (hY3 k))
    (fun k => ?_) (fun k => ?_)
  · rw [integral_map (hXm k) m0.aestronglyMeasurable, integral_map (hYm k) m0.aestronglyMeasurable]
    exact h1 k
  · rw [integral_map (hXm k) m2.aestronglyMeasurable, integral_map (hYm k) m2.aestronglyMeasurable]
    exact h2 k

/-- **Comparison with a Gaussian disorder.** Let the variables `X k` be independent, with mean zero,
variance one and finite third moments. If `|a k| ≤ A k`, then the average of
`log ∫ exp (∑ₖ X k a k) dη` changes by at most `∑ₖ A k ^ 3 𝔼 |X k|³` if the `X k` are replaced by
independent standard Gaussian variables. -/
theorem abs_integral_log_integral_exp_sum_mul_sub_gaussian_le
    (ha : ∀ k, AEMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, |a k σ| ≤ A k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} (hX : iIndepFun X P)
    (hXm : ∀ k, AEMeasurable (X k) P) (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P)
    (h1 : ∀ k, ∫ ω, X k ω ∂P = 0) (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) :
    |(∫ ω, Real.log (∫ σ, Real.exp (∑ k, X k ω * a k σ) ∂η) ∂P) -
      ∫ g, Real.log (∫ σ, Real.exp (∑ k, g k * a k σ) ∂η)
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1)| ≤ ∑ k, A k ^ 3 * ∫ ω, |X k ω| ^ 3 ∂P := by
  have := hX.isProbabilityMeasure
  have := fun k => (Measure.isProbabilityMeasure_map_iff (hXm k)).2 inferInstance
  have m3 : Measurable fun x : ℝ => |x| ^ 3 := by fun_prop
  have m0 : Measurable fun x : ℝ => x := measurable_id
  have m2 : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  obtain ⟨i3, hg3⟩ := integrable_abs_pow_three_gaussianReal_and_le
  rw [integral_log_integral_exp_sum_mul_eq_integral_pi ha hA hX hXm]
  refine (abs_integral_log_integral_exp_sum_mul_sub_le_of_moments_eq ha hA
    (fun k => (integrable_map_measure m3.aestronglyMeasurable (hXm k)).2 (hX3 k)) (fun _ => i3)
    (fun k => ?_) (fun k => ?_)).trans (Finset.sum_le_sum fun k _ => ?_)
  · rw [integral_map (hXm k) m0.aestronglyMeasurable, integral_id_gaussianReal]
    exact h1 k
  · rw [integral_map (hXm k) m2.aestronglyMeasurable, integral_sq_gaussianReal_zero_one]
    exact h2 k
  · rw [integral_map (hXm k) m3.aestronglyMeasurable]
    have hA0 : 0 ≤ A k := by
      obtain ⟨σ, hσ⟩ := (hA k).exists
      exact (abs_nonneg _).trans hσ
    have hM := one_le_integral_abs_pow_three (hX3 k) (h2 k)
    have := pow_nonneg hA0 3
    nlinarith

end ProbabilityTheory
