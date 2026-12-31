/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.IsoperimetricProfile
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.Probability.CubeIsoperimetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IsoperimetricProfileScaling
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Concentration.Poincare.CompactSupport

/-!
# From Bobkov's inequality to logarithmic Sobolev inequalities

Let `I` be the Gaussian isoperimetric function, and let `h ≥ 0` be a bounded function on a
probability space. Suppose that `I (∫ ε h ∂μ) ≤ ∫ √(I (ε h) ^ 2 + (ε G) ^ 2) ∂μ` for
arbitrarily small `ε > 0`. Then the entropy of `h` is at most `(∫ G ^ 2 / h ∂μ) / 2`. No structure
of the space is used. The function `G` can be the norm of a derivative or of a discrete gradient.

For a measure on a normed space with Bobkov's inequality, `h = f ^ 2` gives the logarithmic Sobolev
inequality. For the uniform measure on the cube the result is
`Ent f ≤ (1 / 8) ∫ ∑ i, (f - f ∘ flip i) ^ 2 / f` for positive functions. With `f ^ 2` in place of
`f` this is weaker than the logarithmic Sobolev inequality on the cube, because
`(a ^ 2 - b ^ 2) ^ 2 / a ^ 2` is not bounded by a multiple of `(a - b) ^ 2`.

## The proof

Let `ρ (x) = I (x) / x`. The square root is at most `I (ε h) + ε G ^ 2 / (2 h ρ (ε h))`. We divide
by `ε`, subtract `ρ (ε) ∫ h ∂μ` on both sides and multiply by `ρ (ε)`. In the limit `ε → 0` the
terms `a ρ (ε) (ρ (ε a) - ρ (ε))` become `- a log a`, and `ρ (ε) / ρ (ε h)` becomes `1`.

## Main results

* `ProbabilityTheory.entropy_le_integral_div_two_of_frequently_gaussianIsoperimetricProfile_le`:
  the general result.
* `ProbabilityTheory.logSobolevInequality_of_gaussianIsoperimetricProfile_le`: measures on a normed
  space.
* `ProbabilityTheory.entropy_pi_bool_le_integral_sum_sq_div`: the uniform measure on the cube.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 10.10.
-/

public section

open Filter MeasureTheory Real Set TauCeti.Probability
open scoped Topology ContDiff

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The function `a ρ (ε) (ρ (ε a) - ρ (ε))` with `ρ (x) = I (x) / x`, without a division by `a`. -/
private noncomputable def profileGap (ε a : ℝ) : ℝ :=
  gaussianIsoperimetricProfile ε / ε *
    (gaussianIsoperimetricProfile (ε * a) / ε - a * (gaussianIsoperimetricProfile ε / ε))

private lemma profileGap_eq {ε a : ℝ} (ha : a ≠ 0) : profileGap ε a =
    a * (gaussianIsoperimetricProfile ε / ε *
      (gaussianIsoperimetricProfile (ε * a) / (ε * a) - gaussianIsoperimetricProfile ε / ε)) := by
  rw [profileGap]
  field

private lemma profileGap_zero (ε : ℝ) : profileGap ε 0 = 0 := by simp [profileGap]

private lemma tendsto_profileGap {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun ε => profileGap ε a) (𝓝[>] 0) (𝓝 (-(a * log a))) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa only [profileGap_zero, zero_mul, neg_zero] using tendsto_const_nhds
  · simp only [profileGap_eq ha.ne']
    rw [← mul_neg]
    exact (tendsto_gaussianIsoperimetricProfile_div_mul_sub ha).const_mul a

private lemma abs_profileGap_le {ε a : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (h : ε * a < 1) :
    |profileGap ε a| ≤ 2 * |a * log a| := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [profileGap_zero]
  · have := abs_gaussianIsoperimetricProfile_div_mul_sub_le hε ⟨mul_pos hε.1 ha, h⟩
    rw [log_mul hε.1.ne' ha.ne', add_sub_cancel_left] at this
    rw [profileGap_eq ha.ne', abs_mul, abs_mul a, mul_left_comm]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg a)

omit [IsProbabilityMeasure μ] in
private lemma integral_profileGap {h : Ω → ℝ} {ε : ℝ} (hh : Integrable h μ)
    (hI : Integrable (fun x => gaussianIsoperimetricProfile (ε * h x)) μ) :
    ∫ x, profileGap ε (h x) ∂μ = gaussianIsoperimetricProfile ε / ε *
      ((∫ x, gaussianIsoperimetricProfile (ε * h x) ∂μ) / ε -
        (∫ x, h x ∂μ) * (gaussianIsoperimetricProfile ε / ε)) := by
  simp only [profileGap]
  rw [integral_const_mul, integral_sub (hI.div_const ε) (hh.mul_const _), integral_div,
    integral_mul_const]

/-- The square root in Bobkov's inequality is at most the profile plus a linear term. -/
private lemma sqrt_sq_add_sq_le {ε M a g k : ℝ} (hε : 0 < ε) (hM : 0 < M) (hεM : ε * M < 1)
    (ha0 : 0 ≤ a) (haM : a ≤ M) (hk : 0 ≤ k) (hg : g ^ 2 ≤ k * a) :
    √(gaussianIsoperimetricProfile (ε * a) ^ 2 + (ε * g) ^ 2) ≤
      gaussianIsoperimetricProfile (ε * a) +
        ε * k / (2 * (gaussianIsoperimetricProfile (ε * M) / (ε * M))) := by
  have hMmem : ε * M ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hε hM, hεM⟩
  have hR : 0 < gaussianIsoperimetricProfile (ε * M) / (ε * M) :=
    div_pos (gaussianIsoperimetricProfile_pos_iff.2 hMmem) hMmem.1
  have hI : ε * a * (gaussianIsoperimetricProfile (ε * M) / (ε * M)) ≤
      gaussianIsoperimetricProfile (ε * a) := by
    rcases ha0.eq_or_lt with rfl | ha
    · simp
    · have h := mul_le_mul_of_nonneg_left haM hε.le
      exact (le_div_iff₀' (mul_pos hε ha)).1 (antitoneOn_gaussianIsoperimetricProfile_div
        ⟨mul_pos hε ha, h.trans_lt hεM⟩ hMmem h)
  generalize gaussianIsoperimetricProfile (ε * M) / (ε * M) = R at *
  generalize gaussianIsoperimetricProfile (ε * a) = I at *
  have hI0 : 0 ≤ I := (by positivity : 0 ≤ ε * a * R).trans hI
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : (ε * g) ^ 2 ≤ I * (ε * k / R) := by
    calc (ε * g) ^ 2 = ε ^ 2 * g ^ 2 := mul_pow _ _ _
      _ ≤ ε ^ 2 * (k * a) := mul_le_mul_of_nonneg_left hg (sq_nonneg ε)
      _ = ε * a * R * (ε * k / R) := by field
      _ ≤ I * (ε * k / R) := mul_le_mul_of_nonneg_right hI (by positivity)
  have h2 : (I + ε * k / (2 * R)) ^ 2 = I ^ 2 + I * (ε * k / R) + (ε * k / (2 * R)) ^ 2 := by
    field
  linarith only [h1, h2, sq_nonneg (ε * k / (2 * R))]

/-- **From Bobkov's inequality to the entropy** (Boucheron, Lugosi and Massart, Exercise 10.10,
there for the Gaussian measure). Let `0 ≤ h ≤ M` and `G ^ 2 ≤ K h`. If
`I (∫ ε h ∂μ) ≤ ∫ √(I (ε h) ^ 2 + (ε G) ^ 2) ∂μ` for arbitrarily small `ε > 0`, then the entropy of
`h` is at most `(∫ K ∂μ) / 2`. -/
theorem entropy_le_integral_div_two_of_frequently_gaussianIsoperimetricProfile_le {h G K : Ω → ℝ}
    {M : ℝ} (hm : AEStronglyMeasurable h μ) (h0 : ∀ x, 0 ≤ h x) (hM : ∀ x, h x ≤ M)
    (hK : Integrable K μ) (hK0 : ∀ x, 0 ≤ K x) (hG : ∀ x, G x ^ 2 ≤ K x * h x)
    (hB : ∃ᶠ ε in 𝓝[>] (0 : ℝ), gaussianIsoperimetricProfile (∫ x, ε * h x ∂μ) ≤
      ∫ x, √(gaussianIsoperimetricProfile (ε * h x) ^ 2 + (ε * G x) ^ 2) ∂μ) :
    μ.entropy h ≤ (∫ x, K x ∂μ) / 2 := by
  wlog hM0 : 0 < M generalizing M
  · exact this (fun x => (hM x).trans (le_max_left M 1)) (lt_max_of_lt_right one_pos)
  have hh : Integrable h μ := .of_mem_Icc 0 M hm.aemeasurable (.of_forall fun x => ⟨h0 x, hM x⟩)
  have hprof (ε : ℝ) : Integrable (fun x => gaussianIsoperimetricProfile (ε * h x)) μ :=
    .of_mem_Icc 0 (gaussianPDFReal 0 1 0)
      (continuous_gaussianIsoperimetricProfile.measurable.comp_aemeasurable
        (hm.aemeasurable.const_mul ε))
      (.of_forall fun x =>
        ⟨gaussianIsoperimetricProfile_nonneg _, gaussianIsoperimetricProfile_le _⟩)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 ∧ ε * M < 1 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (inv_pos.2 hM0)] with ε h1 h2
    exact ⟨h1, by simpa [hM0.ne'] using mul_lt_mul_of_pos_right h2.2 hM0⟩
  obtain ⟨B, hB'⟩ : ∃ B, ∀ a ∈ Icc 0 M, |a * log a| ≤ B :=
    (isCompact_Icc.exists_bound_of_continuousOn continuous_mul_log.continuousOn)
  have hlim1 := tendsto_profileGap (integral_nonneg h0 : 0 ≤ ∫ x, h x ∂μ)
  have hlim2 : Tendsto (fun ε => ∫ x, profileGap ε (h x) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, -(h x * log (h x)) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * B)
      (.of_forall fun ε => ?_) ?_ (integrable_const _)
      (.of_forall fun x => tendsto_profileGap (h0 x))
    · exact (((hprof ε).1.mul_const ε⁻¹).sub (hm.mul_const _)).const_mul _
    · filter_upwards [hsmall] with ε hε
      refine .of_forall fun x => (abs_profileGap_le hε.1 (h0 x) ?_).trans
        (mul_le_mul_of_nonneg_left (hB' _ ⟨h0 x, hM x⟩) two_pos.le)
      exact (mul_le_mul_of_nonneg_left (hM x) hε.1.1.le).trans_lt hε.2
  have hlim3 := ((tendsto_gaussianIsoperimetricProfile_div_div hM0).inv₀ one_ne_zero).mul_const
    ((∫ x, K x ∂μ) / 2)
  have hfin := le_of_tendsto_of_tendsto_of_frequently hlim1 (hlim2.add hlim3)
    ((hB.and_eventually hsmall).mono fun ε ⟨h1, hε, hεM⟩ => ?_)
  · rw [integral_neg, inv_one, one_mul] at hfin
    rw [Measure.entropy_def]
    linarith only [hfin]
  have hε0 : 0 < ε := hε.1
  have hr : 0 < gaussianIsoperimetricProfile ε / ε :=
    div_pos (gaussianIsoperimetricProfile_pos_iff.2 hε) hε0
  have h2 := h1.trans (integral_mono_of_nonneg (.of_forall fun x => sqrt_nonneg _)
    ((hprof ε).add ((hK.const_mul ε).div_const _)) (.of_forall fun x =>
      sqrt_sq_add_sq_le hε0 hM0 hεM (h0 x) (hM x) (hK0 x) (hG x)))
  rw [integral_const_mul, integral_add' (hprof ε) ((hK.const_mul ε).div_const _), integral_div,
    integral_const_mul] at h2
  rw [integral_profileGap hh (hprof ε), profileGap]
  generalize gaussianIsoperimetricProfile (ε * M) / (ε * M) = R at *
  generalize gaussianIsoperimetricProfile ε / ε = r at *
  have h4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hε0.le) hr.le
  refine (sub_le_sub_right h4 (r * ((∫ x, h x ∂μ) * r))).trans' (by rw [mul_sub]) |>.trans_eq ?_
  field

/-- **Bobkov's inequality implies the logarithmic Sobolev inequality** with the same constant
(Boucheron, Lugosi and Massart, Exercise 10.10, there for the Gaussian measure). Bobkov's inequality
is only needed for smooth functions with compact support. -/
theorem logSobolevInequality_of_gaussianIsoperimetricProfile_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      gaussianIsoperimetricProfile (∫ x, f x ∂μ) ≤
        ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + C * ‖fderiv ℝ f x‖ ^ 2) ∂μ) :
    μ.LogSobolevInequality C := by
  refine Measure.logSobolevInequality_iff_forall_hasCompactSupport.2 fun f hf hc => ?_
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hf.continuous
  have hfd := hf.differentiable (by simp)
  have hM (x : E) : f x ^ 2 ≤ A ^ 2 + 1 :=
    (sq_le_sq' (abs_le.1 (hA x)).1 (abs_le.1 (hA x)).2).trans (le_add_of_nonneg_right zero_le_one)
  have hderiv (x : E) : ‖fderiv ℝ (fun x => f x ^ 2) x‖ ^ 2 = 4 * ‖fderiv ℝ f x‖ ^ 2 * f x ^ 2 := by
    rw [fderiv_fun_pow 2 (hfd x), norm_smul, mul_pow]
    simp only [norm_eq_abs, sq_abs]
    norm_num
    ring
  have hK : Integrable (fun x => 4 * C * ‖fderiv ℝ f x‖ ^ 2) μ := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).const_mul _
    · exact (hf.continuous_fderiv (by simp)).norm.pow 2
    · exact (hc.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  refine (entropy_le_integral_div_two_of_frequently_gaussianIsoperimetricProfile_le
    (h := fun x => f x ^ 2) (G := fun x => √C * ‖fderiv ℝ (fun x => f x ^ 2) x‖)
    (hf.continuous.pow 2).aestronglyMeasurable
    (fun x => sq_nonneg _) hM hK (fun x => by positivity) (fun x => ?_) ?_).trans_eq ?_
  · rw [mul_pow, sq_sqrt hC, hderiv]
    exact (by ring : _ = _).le
  · refine Eventually.frequently ?_
    have hM0 : 0 < A ^ 2 + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hM0)] with ε hε
    refine (hμ (fun x => ε * f x ^ 2) (contDiff_const.mul (hf.pow 2)) ?_ fun x =>
      ⟨mul_nonneg hε.1.le (sq_nonneg _), ?_⟩).trans_eq ?_
    · exact hc.comp_left (g := fun t : ℝ => ε * t ^ 2) (by simp)
    · exact (mul_le_mul_of_nonneg_left (hM x) hε.1.le).trans
        ((mul_le_mul_of_nonneg_right hε.2.le hM0.le).trans_eq (inv_mul_cancel₀ hM0.ne'))
    · refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [fderiv_const_mul ((hfd x).fun_pow 2), norm_smul, mul_pow ‖ε‖]
      simp only [norm_eq_abs, sq_abs]
      congr 2
      rw [mul_pow, mul_pow, sq_sqrt hC]
      ring
  · rw [integral_const_mul]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **An entropy inequality on the cube.** For independent fair bits and a positive function `f`,
the entropy of `f` is at most one eighth of the mean of `∑ i, (f (x) - f (x')) ^ 2 / f (x)`, where
`x'` is `x` with the bit `i` flipped. -/
theorem entropy_pi_bool_le_integral_sum_sq_div (ν : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, (ν i).real {true} = 1 / 2)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 < f x) :
    (Measure.pi ν).entropy f ≤
      1 / 8 * ∫ x, (∑ i, (f x - f (Function.update x i !(x i))) ^ 2) / f x ∂Measure.pi ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le f
  have hM0 : 0 < M := (hf fun _ => false).trans_le (hM _)
  refine (entropy_le_integral_div_two_of_frequently_gaussianIsoperimetricProfile_le
    (G := fun x => √(∑ i, ((f x - f (Function.update x i !(x i))) / 2) ^ 2))
    (K := fun x => 1 / 4 * ((∑ i, (f x - f (Function.update x i !(x i))) ^ 2) / f x))
    (Measurable.of_discrete).aestronglyMeasurable (fun x => (hf x).le) hM .of_finite
    (fun x => by have := hf x; positivity) (fun x => ?_) ?_).trans_eq ?_
  · rw [sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ (hf x).ne', Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => by ring).le
  · refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hM0)] with ε hε
    refine (gaussianIsoperimetricProfile_integral_pi_bool_le_of_uniform ν hν
      (f := fun x => ε * f x) fun x => ⟨mul_nonneg hε.1.le (hf x).le, ?_⟩).trans_eq ?_
    · exact (mul_le_mul_of_nonneg_left (hM x) hε.1.le).trans
        ((mul_le_mul_of_nonneg_right hε.2.le hM0.le).trans_eq (inv_mul_cancel₀ hM0.ne'))
    · refine integral_congr_ae (.of_forall fun x => ?_)
      beta_reduce
      rw [mul_pow ε, sq_sqrt (by positivity), Finset.mul_sum]
      congr 3 with i
      ring
  · rw [integral_const_mul]
    ring

end ProbabilityTheory
