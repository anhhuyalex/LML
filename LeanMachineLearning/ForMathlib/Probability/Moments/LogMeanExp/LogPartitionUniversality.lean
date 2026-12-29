/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.FluctuationDissipation
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture

/-!
# Universality of the log-partition function

Let `a k` be functions on a finite measure space with values in Hilbert spaces and `‖a k‖ ≤ A k`.
For independent random vectors `X k`, consider the random log-partition function
`log ∫ exp (∑ₖ ⟪X k, a k⟫) dη`. Its average depends on the laws of the `X k` only through the first
two moments, up to a multiple of `∑ₖ A k ^ 3 𝔼 ‖X k‖³`. The proof is the Lindeberg replacement
method. The second-order expansion in one vector is the expansion of a cumulant generating function.

## Main results

* `ProbabilityTheory.abs_integral_log_integral_exp_sum_inner_sub_le_of_moments_eq`: the comparison
  for two product measures.
* `ProbabilityTheory.abs_integral_log_integral_exp_sum_inner_sub_le_of_iIndepFun`: the comparison
  for two families of independent random vectors.
* `ProbabilityTheory.abs_integral_log_integral_exp_sum_mul_sub_gaussian_le`: the comparison of real
  random variables with standard Gaussian variables.

## References

* [P. Carmona, Y. Hu, *Universality in Sherrington-Kirkpatrick's spin glass model*, Ann. Inst. H.
  Poincaré Probab. Statist. 42, 2006].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.8.
-/

@[expose] public section

open MeasureTheory Function
open scoped RealInnerProductSpace

namespace ProbabilityTheory

open scoped RealInnerProductSpace

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η]
  {F : ι → Type*} [∀ k, NormedAddCommGroup (F k)] [∀ k, InnerProductSpace ℝ (F k)]
  {a : ∀ k, α → F k} {A : ι → ℝ}

omit [IsFiniteMeasure η] in
/-- A sum of inner products with bounded vectors is bounded. -/
theorem ae_abs_sum_inner_le (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) (x : ∀ k, F k) :
    ∀ᵐ σ ∂η, |∑ k, ⟪x k, a k σ⟫| ≤ ∑ k, ‖x k‖ * A k := by
  filter_upwards [ae_all_iff.2 hA] with σ hσ
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hσ k) (norm_nonneg _)))

/-- A sum of inner products with vectors that are bounded almost everywhere has an integrable
exponential. -/
theorem integrable_exp_sum_inner_of_ae_norm_le (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) (x : ∀ k, F k) :
    Integrable (fun σ => Real.exp (∑ k, ⟪x k, a k σ⟫)) η :=
  integrable_exp_of_ae_le (Finset.aemeasurable_fun_sum _ fun k _ =>
    ((ha k).const_inner).aemeasurable)
    ((ae_abs_sum_inner_le hA x).mono fun _ h => (le_abs_self _).trans h)

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` satisfies a Lipschitz bound. -/
theorem abs_log_integral_exp_sum_inner_sub_le [NeZero η] (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) (x y : ∀ k, F k) :
    |Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) -
      Real.log (∫ σ, Real.exp (∑ k, ⟪y k, a k σ⟫) ∂η)| ≤ ∑ k, ‖x k - y k‖ * A k := by
  refine abs_log_integral_exp_sub_le (integrable_exp_sum_inner_of_ae_norm_le ha hA x)
    (integrable_exp_sum_inner_of_ae_norm_le ha hA y) ?_
  filter_upwards [ae_abs_sum_inner_le hA fun k => x k - y k] with σ hσ
  simpa only [inner_sub_left, Finset.sum_sub_distrib] using hσ

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` is continuous. -/
theorem continuous_log_integral_exp_sum_inner (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) :
    Continuous fun x : ∀ k, F k => Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simpa using continuous_const
  have : NeZero η := ⟨hη⟩
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun x => abs_log_integral_exp_sum_inner_sub_le ha hA x y) ?_
  have : Continuous fun x : ∀ k, F k => ∑ k, ‖x k - y k‖ * A k := by fun_prop
  simpa using this.tendsto y

variable [∀ k, MeasurableSpace (F k)] [∀ k, BorelSpace (F k)] [∀ k, SecondCountableTopology (F k)]

/-- The log-partition function `x ↦ log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` is integrable for a product of
laws with finite first moments. -/
theorem integrable_log_integral_exp_sum_inner (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) {μ : ∀ k, Measure (F k)} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, Integrable (fun x => ‖x‖) (μ k)) :
    Integrable (fun x : ∀ k, F k => Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η))
      (Measure.pi μ) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  have : NeZero η := ⟨hη⟩
  have hLip := abs_log_integral_exp_sum_inner_sub_le ha hA
  refine ((integrable_finsetSum Finset.univ fun k _ =>
    ((integrable_comp_eval (i := k) (hμ k)).mul_const (A k))).add (integrable_const
      |Real.log (∫ σ, Real.exp (∑ k, ⟪(0 : ∀ k, F k) k, a k σ⟫) ∂η)|)).mono'
      (continuous_log_integral_exp_sum_inner ha hA).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have := hLip x 0
  simp only [Pi.zero_apply, sub_zero] at this
  simp only [Pi.add_apply, Pi.zero_apply, Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η))
    (Real.log (∫ σ, Real.exp (∑ k, ⟪(0 : F k), a k σ⟫) ∂η))]

/-- **The second-order expansion of the log-partition function in one block.** The linear part is
the inner product with the Gibbs average of `a k`. The quadratic part is one half of the covariance
of `a k` under the Gibbs measure. The remainder is at most `A k ^ 3 ‖y‖³ / 3`. -/
theorem exists_abs_log_integral_exp_sum_inner_update_sub_le [DecidableEq ι] [NeZero η]
    [∀ k, CompleteSpace (F k)]
    (ha : ∀ k, AEStronglyMeasurable (a k) η) (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) (k : ι)
    (x : ∀ k, F k) : ∃ (c : ℝ) (ℓ : F k →L[ℝ] ℝ) (B : F k →L[ℝ] F k →L[ℝ] ℝ), ∀ y,
      ‖Real.log (∫ σ, Real.exp (∑ i, ⟪update x k y i, a i σ⟫) ∂η) - (c + ℓ y + B y y)‖ ≤
        A k ^ 3 / 3 * ‖y‖ ^ 3 := by
  let e : α → ℝ := fun σ => ∑ i ∈ Finset.univ.erase k, ⟪x i, a i σ⟫
  have he : ∀ y σ, ∑ i, ⟪update x k y i, a i σ⟫ = e σ + ⟪y, a k σ⟫ := fun y σ =>
    (Finset.sum_apply_update (Finset.mem_univ k) (fun i z => ⟪z, a i σ⟫) x y).trans (add_comm _ _)
  have hexp := integrable_exp_sum_inner_of_ae_norm_le ha hA
  have hexpe : Integrable (fun σ => Real.exp (e σ)) η := by simpa [he] using hexp (update x k 0)
  have := isProbabilityMeasure_tilted hexpe
  have hac := tilted_absolutelyContinuous η e
  have ham := (ha k).mono_ac hac
  have hAk : ∀ᵐ σ ∂η.tilted e, ‖a k σ‖ ≤ A k := hac.ae_le (hA k)
  have hid : MemLp id 2 ((η.tilted e).map (a k)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id ham.aemeasurable).2
      (memLp_top_of_bound ham (A k) hAk |>.mono_exponent le_top)
  refine ⟨Real.log (∫ σ, Real.exp (e σ) ∂η), innerSL ℝ (∫ σ, a k σ ∂η.tilted e),
    (1 / 2 : ℝ) • covarianceBilin ((η.tilted e).map (a k)), fun y => ?_⟩
  have hb : ∀ᵐ σ ∂η.tilted e, |⟪y, a k σ⟫| ≤ ‖y‖ * A k := hAk.mono fun σ hσ =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hσ (norm_nonneg _))
  have := abs_cgf_sub_le ham.const_inner.aemeasurable hb 1
  have h0 := integral_exp_pos hexpe
  have h1 := integral_exp_pos (hexp (update x k y))
  have hlog : Real.log (∫ σ, Real.exp (∑ i, ⟪update x k y i, a i σ⟫) ∂η) =
      Real.log (∫ σ, Real.exp (e σ) ∂η) + cgf (fun σ => ⟪y, a k σ⟫) (η.tilted e) 1 := by
    rw [cgf, mgf, integral_exp_tilted, Real.log_div (by simpa [he] using h1.ne') h0.ne']
    simp [he]
  rw [hlog, smul_apply, smul_apply, covarianceBilin_self hid, innerSL_apply_apply,
    real_inner_comm, ← integral_inner (memLp_top_of_bound ham (A k) hAk |>.integrable le_top),
    variance_map (by fun_prop) ham.aemeasurable]
  simp only [one_mul, one_pow, abs_one, mul_one, mul_pow] at this
  rw [Real.norm_eq_abs, add_assoc, add_sub_add_left_eq_sub]
  exact this.trans_eq (by ring)

/-- **Universality of the log-partition function.** Let `x` and `y` be two families of independent
random vectors in Hilbert spaces, with the same first two moments and finite third moments. If
`‖a k‖ ≤ A k`, then the averages of `log ∫ exp (∑ₖ ⟪x k, a k⟫) dη` and
`log ∫ exp (∑ₖ ⟪y k, a k⟫) dη` differ by at most `∑ₖ (A k ^ 3 / 3) (𝔼 ‖x k‖³ + 𝔼 ‖y k‖³)`. -/
theorem abs_integral_log_integral_exp_sum_inner_sub_le_of_moments_eq [NeZero η]
    [∀ k, CompleteSpace (F k)] (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) {μ ν : ∀ k, Measure (F k)} [∀ k, IsProbabilityMeasure (μ k)]
    [∀ k, IsProbabilityMeasure (ν k)] (hμ : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (μ k))
    (hν : ∀ k, Integrable (fun x => ‖x‖ ^ 3) (ν k))
    (h1 : ∀ k, ∀ ℓ : F k →L[ℝ] ℝ, ∫ x, ℓ x ∂μ k = ∫ x, ℓ x ∂ν k)
    (h2 : ∀ k, ∀ B : F k →L[ℝ] F k →L[ℝ] ℝ, ∫ x, B x x ∂μ k = ∫ x, B x x ∂ν k) :
    |(∫ x, Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) ∂Measure.pi μ) -
      ∫ x, Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) ∂Measure.pi ν| ≤
      ∑ k, A k ^ 3 / 3 * ((∫ x, ‖x‖ ^ 3 ∂μ k) + ∫ x, ‖x‖ ^ 3 ∂ν k) := by
  classical
  refine norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le hμ hν h1 h2 (fun s => ?_)
    (exists_abs_log_integral_exp_sum_inner_update_sub_le ha hA)
  have hn : ∀ (k) (ρ : Measure (F k)) [IsProbabilityMeasure ρ],
      Integrable (fun x => ‖x‖ ^ 3) ρ → Integrable (fun x => ‖x‖) ρ := fun k ρ _ hρ => by
    simpa using integrable_norm_pow_of_le (f := fun x : F k => x)
      aestronglyMeasurable_id (by norm_num : 1 ≤ 3) hρ
  have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν) s
  exact integrable_log_integral_exp_sum_inner ha hA fun i =>
    s.piecewise_cases μ ν (fun ρ => Integrable (fun x => ‖x‖) ρ) (hn i _ (hμ i)) (hn i _ (hν i))

/-- For independent random variables `X k`, the average of the log-partition function is an integral
over the product of the laws. -/
theorem integral_log_integral_exp_sum_inner_eq_integral_pi (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ∀ k, Ω → F k} (hX : iIndepFun X P) (hXm : ∀ k, AEMeasurable (X k) P) :
    ∫ ω, Real.log (∫ σ, Real.exp (∑ k, ⟪X k ω, a k σ⟫) ∂η) ∂P =
      ∫ x, Real.log (∫ σ, Real.exp (∑ k, ⟪x k, a k σ⟫) ∂η) ∂Measure.pi fun k => P.map (X k) := by
  have := hX.isProbabilityMeasure
  rw [← (iIndepFun_iff_map_fun_eq_pi_map hXm).1 hX, integral_map (.of_eval hXm)
    (continuous_log_integral_exp_sum_inner ha hA).aestronglyMeasurable]

/-- **Universality of the log-partition function for independent random vectors.** The families `X`
and `Y` can be defined on different probability spaces. -/
theorem abs_integral_log_integral_exp_sum_inner_sub_le_of_iIndepFun [NeZero η]
    [∀ k, CompleteSpace (F k)] (ha : ∀ k, AEStronglyMeasurable (a k) η)
    (hA : ∀ k, ∀ᵐ σ ∂η, ‖a k σ‖ ≤ A k)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : ∀ k, Ω → F k} {Y : ∀ k, Ω' → F k} (hX : iIndepFun X P) (hY : iIndepFun Y P')
    (hXm : ∀ k, AEMeasurable (X k) P) (hYm : ∀ k, AEMeasurable (Y k) P')
    (hX3 : ∀ k, Integrable (fun ω => ‖X k ω‖ ^ 3) P)
    (hY3 : ∀ k, Integrable (fun ω => ‖Y k ω‖ ^ 3) P')
    (h1 : ∀ k, ∀ ℓ : F k →L[ℝ] ℝ, ∫ ω, ℓ (X k ω) ∂P = ∫ ω, ℓ (Y k ω) ∂P')
    (h2 : ∀ k, ∀ B : F k →L[ℝ] F k →L[ℝ] ℝ,
      ∫ ω, B (X k ω) (X k ω) ∂P = ∫ ω, B (Y k ω) (Y k ω) ∂P') :
    |(∫ ω, Real.log (∫ σ, Real.exp (∑ k, ⟪X k ω, a k σ⟫) ∂η) ∂P) -
      ∫ ω, Real.log (∫ σ, Real.exp (∑ k, ⟪Y k ω, a k σ⟫) ∂η) ∂P'| ≤
      ∑ k, A k ^ 3 / 3 * ((∫ ω, ‖X k ω‖ ^ 3 ∂P) + ∫ ω, ‖Y k ω‖ ^ 3 ∂P') := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have := fun k => (Measure.isProbabilityMeasure_map_iff (hXm k)).2 inferInstance
  have := fun k => (Measure.isProbabilityMeasure_map_iff (hYm k)).2 inferInstance
  have m3 : ∀ (k) (ρ : Measure (F k)), AEStronglyMeasurable (fun x : F k => ‖x‖ ^ 3) ρ :=
    fun k ρ => by fun_prop
  rw [integral_log_integral_exp_sum_inner_eq_integral_pi ha hA hX hXm,
    integral_log_integral_exp_sum_inner_eq_integral_pi ha hA hY hYm]
  refine (abs_integral_log_integral_exp_sum_inner_sub_le_of_moments_eq ha hA
    (fun k => (integrable_map_measure (m3 k _) (hXm k)).2 (hX3 k))
    (fun k => (integrable_map_measure (m3 k _) (hYm k)).2 (hY3 k))
    (fun k ℓ => ?_) (fun k B => ?_)).trans_eq (Finset.sum_congr rfl fun k _ => ?_)
  · rw [integral_map (hXm k) (by fun_prop), integral_map (hYm k) (by fun_prop)]
    exact h1 k ℓ
  · rw [integral_map (hXm k) (by fun_prop), integral_map (hYm k) (by fun_prop)]
    exact h2 k B
  · rw [integral_map (hXm k) (m3 k _), integral_map (hYm k) (m3 k _)]

/-- **Comparison with a Gaussian disorder.** Let the variables `X k` be independent, with mean zero,
variance one and finite third moments. If `|a k| ≤ A k`, then the average of
`log ∫ exp (∑ₖ X k a k) dη` changes by at most `∑ₖ A k ^ 3 𝔼 |X k|³` if the `X k` are replaced by
independent standard Gaussian variables. -/
theorem abs_integral_log_integral_exp_sum_mul_sub_gaussian_le [NeZero η]
    {a : ι → α → ℝ}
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
  have ha' := fun k => (ha k).aestronglyMeasurable
  have e1 := integral_log_integral_exp_sum_inner_eq_integral_pi ha' hA hX hXm
  have hmom := fun k => integral_clm_eq_and_integral_clm_apply_self_eq (E := ℝ)
    (μ := P.map (X k)) (ν := gaussianReal 0 1)
    (by rw [integral_map (hXm k) m0.aestronglyMeasurable, integral_id_gaussianReal]; exact h1 k)
    (by rw [integral_map (hXm k) m2.aestronglyMeasurable, integral_sq_gaussianReal_zero_one]
        exact h2 k)
  have key := abs_integral_log_integral_exp_sum_inner_sub_le_of_moments_eq ha' hA
    (fun k => (integrable_map_measure m3.aestronglyMeasurable (hXm k)).2 (hX3 k)) (fun _ => i3)
    (fun k => (hmom k).1) (fun k => (hmom k).2)
  rw [← e1] at key
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (a _ _)] at key
  refine key.trans (Finset.sum_le_sum fun k _ => ?_)
  simp only [Real.norm_eq_abs]
  rw [integral_map (hXm k) m3.aestronglyMeasurable]
  have hA0 : 0 ≤ A k := by
    obtain ⟨σ, hσ⟩ := (hA k).exists
    exact (abs_nonneg _).trans hσ
  have hM := one_le_integral_abs_pow_of_integral_sq_eq_one (by norm_num) (hX3 k) (h2 k)
  have := pow_nonneg hA0 3
  nlinarith

end ProbabilityTheory
