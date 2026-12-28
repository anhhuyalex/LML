/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormInterpolation
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Hypercontractivity
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.VarianceRepresentation
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Talagrand's `L¹`–`L²` inequality for the Gaussian law

For a Lipschitz function `f` of a standard Gaussian vector,
`Var f ≤ 2 ∑ᵢ ‖∂ᵢ f‖₂² / (1 + log (‖∂ᵢ f‖₂ / ‖∂ᵢ f‖₁))`. The bound improves the Poincaré inequality
`Var f ≤ ∑ᵢ ‖∂ᵢ f‖₂²` when each partial derivative is concentrated on a small set. The proof writes
the variance as an integral along the Ornstein–Uhlenbeck semigroup and bounds
`‖P_t (∂ᵢ f)‖₂` by `‖∂ᵢ f‖_{1 + e^(-2t)}`, by Nelson's theorem.

## Main results

* `ProbabilityTheory.variance_stdGaussian_le_sum_lpNorm_sq_div_log`: the inequality.
* `ProbabilityTheory.variance_stdGaussian_le_sum_lpNorm_sq_div_log_sum`: the improvement on the
  Poincaré inequality in terms of the ratio of `∑ᵢ ‖∂ᵢ f‖₁²` and `∑ᵢ ‖∂ᵢ f‖₂²`.
* `ProbabilityTheory.sq_norm_integral_fderiv_le_variance_stdGaussian`: the lower bound
  `‖∫ Df dγ‖² ≤ Var f`, and `ProbabilityTheory.sum_sq_lpNorm_one_fderiv_le_variance_stdGaussian`,
  its form for functions with nonnegative partial derivatives.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Corollary 8.18 and
  Problem 8.11.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {f g : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}

/-- `t ↦ ‖P_t g‖₂²` is measurable. -/
private theorem measurable_sq_lpNorm_ouSemigroup (hg : Measurable g) :
    Measurable fun t ↦ ∫ x, ouSemigroup t g x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have h1 : StronglyMeasurable fun p : ℝ × EuclideanSpace ℝ ι ↦ ouSemigroup p.1 g p.2 := by
    simp_rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian]
    exact StronglyMeasurable.integral_prod_right
      (f := fun (p : ℝ × EuclideanSpace ℝ ι) z ↦
        g (exp (-p.1) • p.2 + √(1 - exp (-2 * p.1)) • z))
      (hg.comp (by fun_prop)).stronglyMeasurable
  have h2 : StronglyMeasurable (Function.uncurry fun (t : ℝ) x ↦ ouSemigroup t g x ^ 2) := h1.pow 2
  exact h2.integral_prod_right.measurable

/-- **Hypercontractivity between `1 + e^(-2t)` and `2`**, for a bounded measurable `g`:
`∫ (P_t g)² dγ ≤ ‖g‖²_{1 + e^(-2t)}`. -/
private theorem integral_sq_ouSemigroup_le (hg : Measurable g) (hK : ∀ x, ‖g x‖ ≤ K) {t : ℝ}
    (ht : 0 ≤ t) : ∫ x, ouSemigroup t g x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      lpNorm g (ENNReal.ofReal (1 + exp (-(2 * t)))) (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
  have hmem (r : ℝ≥0∞) : MemLp g r (stdGaussian (EuclideanSpace ℝ ι)) :=
    .of_bound hg.aestronglyMeasurable K (.of_forall hK)
  have h := eLpNorm_ouSemigroup_le_eLpNorm_of_le (p := 1 + exp (-(2 * t))) (q := 2) ht
    (le_add_of_nonneg_right (exp_nonneg _)) (by rw [add_sub_cancel_left, ← exp_add]; norm_num) g
  rw [ENNReal.ofReal_ofNat] at h
  have h2 := memLp_ouSemigroup ht one_le_two (hmem 2)
  have h3 : ∫ x, ouSemigroup t g x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      lpNorm (ouSemigroup t g) 2 (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 := by
    simp [sq_lpNorm_two_eq_integral_norm_sq h2.aestronglyMeasurable]
  rw [h3]
  exact pow_le_pow_left₀ lpNorm_nonneg (ENNReal.toReal_mono (hmem _).eLpNorm_ne_top h) 2

/-- **Talagrand's `L¹`–`L²` inequality for the Gaussian law** (van Handel, Corollary 8.18, with the
constant `2`): for a Lipschitz function `f`, with `∂ᵢ f` the derivative along the `i`-th coordinate,
which exists almost everywhere,
`Var f ≤ 2 ∑ᵢ ‖∂ᵢ f‖₂² / (1 + log (‖∂ᵢ f‖₂ / ‖∂ᵢ f‖₁))`. -/
theorem variance_stdGaussian_le_sum_lpNorm_sq_div_log [DecidableEq ι] (hf : LipschitzWith K f) :
    Var[f; stdGaussian (EuclideanSpace ℝ ι)] ≤ 2 * ∑ i,
      lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 2
          (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 /
        (1 + log (lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 2
            (stdGaussian (EuclideanSpace ℝ ι)) /
          lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 1
            (stdGaussian (EuclideanSpace ℝ ι)))) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set g : ι → EuclideanSpace ℝ ι → ℝ := fun i x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)
  have hg (i : ι) : Measurable (g i) := measurable_fderiv_apply_const ℝ f _
  have hgK (i : ι) (x : EuclideanSpace ℝ ι) : ‖g i x‖ ≤ K := by
    refine ((fderiv ℝ f x).le_opNorm _).trans ?_
    simpa using norm_fderiv_le_of_lipschitz ℝ hf
  have hmem (i : ι) (r : ℝ≥0∞) : MemLp (g i) r γ :=
    .of_bound (hg i).aestronglyMeasurable K (.of_forall (hgK i))
  -- the contribution of the `i`-th coordinate at the time `s = 2t`
  set G : ι → ℝ → ℝ := fun i s ↦ exp (-s) * ∫ x, ouSemigroup (s / 2) (g i) x ^ 2 ∂γ
  have hG0 (i : ι) (s : ℝ) : 0 ≤ G i s := by positivity
  have hGle (i : ι) : ∀ s ∈ Ioi (0 : ℝ), G i s ≤ exp (-s) *
      lpNorm (g i) (ENNReal.ofReal (1 + exp (-(2 * (1 / 2) * s)))) γ ^ 2 := fun s hs ↦ by
    have h := integral_sq_ouSemigroup_le (hg i) (hgK i) (half_pos hs).le
    rw [show 2 * (s / 2) = 2 * (1 / 2) * s by ring] at h
    exact mul_le_mul_of_nonneg_left h (exp_nonneg _)
  have hGi (i : ι) : IntegrableOn (G i) (Ioi 0) := by
    refine ((integrableOn_exp_neg_Ioi 0).mul_const ((K : ℝ) ^ 2)).mono'
      ((measurable_exp.comp measurable_neg).mul ((measurable_sq_lpNorm_ouSemigroup (hg i)).comp
        (measurable_id.div_const 2))).aestronglyMeasurable (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hG0 i s)]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (exp_nonneg _)
    have hP : ∀ᵐ x ∂γ, ‖ouSemigroup (s / 2) (g i) x ^ 2‖ ≤ (K : ℝ) ^ 2 := .of_forall fun x ↦ ?_
    · exact (norm_integral_le_of_norm_le_const hP).trans_eq (by rw [probReal_univ, mul_one])
    rw [norm_pow, ouSemigroup_def]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using norm_integral_le_of_norm_le_const (μ := ouKernel (s / 2) x) (.of_forall (hgK i))
  have hsum : Var[f; γ] = ∫ s in Ioi 0, ∑ i, G i s := by
    have hcv := integral_comp_mul_left_Ioi' (fun s ↦ ∑ i, G i s) 0 two_pos
    rw [mul_zero] at hcv
    rw [variance_eq_integral_Ioi_ouSemigroup hf, integral_const_mul, ← hcv, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hi (i : ι) : Integrable (fun x ↦ ouSemigroup t (g i) x ^ 2) γ :=
      (memLp_ouSemigroup (le_of_lt ht) one_le_two (hmem i 2)).integrable_sq
    simp only [G, mul_div_cancel_left₀ t (two_ne_zero' ℝ), ← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ ↦ (hi i).const_mul _]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [EuclideanSpace.norm_sq_eq_sum_apply_single_sq,
      fderiv_ouSemigroup_apply_of_lipschitzWith hf ht, mul_pow, ← exp_natCast_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [g]; push_cast; ring_nf
  rw [hsum, integral_finsetSum _ fun i _ ↦ hGi i, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (integral_Ioi_le_lpNorm_two_sq_div_log (hmem i 2) one_half_pos le_rfl
    (fun s _ ↦ hG0 i s) (hGle i)).trans_eq ?_
  rw [← div_div]
  ring

/-- **When the Poincaré inequality can be improved** (van Handel, Problem 8.11(b), with the constant
`2`): if `A = ∑ᵢ ‖∂ᵢ f‖₁²` is much smaller than `B = ∑ᵢ ‖∂ᵢ f‖₂²`, then the bound
`Var f ≤ 2 B / (1 + log (B / A) / 2)` improves on the Poincaré inequality `Var f ≤ B`. -/
theorem variance_stdGaussian_le_sum_lpNorm_sq_div_log_sum [DecidableEq ι]
    (hf : LipschitzWith K f) :
    Var[f; stdGaussian (EuclideanSpace ℝ ι)] ≤
      2 * ((∑ i, lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 2
          (stdGaussian (EuclideanSpace ℝ ι)) ^ 2) /
        (1 + log ((∑ i, lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 2
            (stdGaussian (EuclideanSpace ℝ ι)) ^ 2) /
          ∑ i, lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 1
            (stdGaussian (EuclideanSpace ℝ ι)) ^ 2) / 2)) := by
  refine (variance_stdGaussian_le_sum_lpNorm_sq_div_log hf).trans
    (mul_le_mul_of_nonneg_left (sum_sq_lpNorm_two_div_log_le _ fun i _ ↦ ?_) zero_le_two)
  refine .of_bound (measurable_fderiv_apply_const ℝ f _).aestronglyMeasurable K (.of_forall
    fun x ↦ ((fderiv ℝ f x).le_opNorm _).trans ?_)
  simpa using norm_fderiv_le_of_lipschitz ℝ hf

/-- **A lower bound for the variance** (van Handel, Problem 8.11(c)): for a Lipschitz function `f`,
`‖∫ Df dγ‖² ≤ Var_γ f`, so `∑ᵢ (E ∂ᵢ f)² ≤ Var_γ f`. -/
theorem sq_norm_integral_fderiv_le_variance_stdGaussian (hf : LipschitzWith K f) :
    ‖∫ x, fderiv ℝ f x ∂stdGaussian (EuclideanSpace ℝ ι)‖ ^ 2 ≤
      Var[f; stdGaussian (EuclideanSpace ℝ ι)] := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set v := ∫ x, fderiv ℝ f x ∂γ
  have hi : Integrable (fderiv ℝ f) γ := .of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
    (.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  have hle {t : ℝ} (ht : 0 < t) : 2 * exp (-2 * t) * ‖v‖ ^ 2 ≤
      2 * ∫ x, ‖fderiv ℝ (ouSemigroup t f) x‖ ^ 2 ∂γ := by
    have hb (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ (ouSemigroup t f) x‖ ≤ K := by
      have h : ‖∫ y, fderiv ℝ f y ∂ouKernel t x‖ ≤ K := by
        simpa using norm_integral_le_of_norm_le_const (μ := ouKernel t x)
          (.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hf)
      rw [(hasFDerivAt_ouSemigroup_of_lipschitzWith hf ht x).fderiv, norm_smul,
        Real.norm_of_nonneg (exp_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (by linarith))).trans h
    have hm := (measurable_fderiv ℝ (ouSemigroup t f)).aestronglyMeasurable (μ := γ)
    have hv : ∫ x, fderiv ℝ (ouSemigroup t f) x ∂γ = exp (-t) • v := by
      ext w
      rw [ContinuousLinearMap.integral_apply (.of_bound hm K (.of_forall hb)), smul_apply,
        ContinuousLinearMap.integral_apply hi]
      simp only [fderiv_ouSemigroup_apply_of_lipschitzWith hf ht]
      rw [integral_const_mul, integral_ouSemigroup ht.le (hi.apply_continuousLinearMap w),
        smul_eq_mul]
    have h1 := norm_integral_le_integral_norm (μ := γ) (fderiv ℝ (ouSemigroup t f))
    rw [hv, norm_smul, Real.norm_of_nonneg (exp_nonneg _)] at h1
    have h2 := (pow_le_pow_left₀ (by positivity) h1 2).trans
      (sq_integral_le_integral_sq (.of_bound (hm.norm.pow 2) (K ^ 2) (.of_forall fun x ↦ by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)))
    rw [mul_pow, ← exp_natCast_mul] at h2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 zero_le_two)
    push_cast
    ring_nf
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (-2 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  rw [variance_eq_integral_Ioi_ouSemigroup hf]
  refine le_of_eq_of_le ?_ (setIntegral_mono_on ((hexp.const_mul 2).mul_const (‖v‖ ^ 2))
    (integrableOn_Ioi_integral_sq_norm_fderiv_ouSemigroup hf) measurableSet_Ioi
      fun t ht ↦ hle ht)
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
  norm_num

/-- The lower bound for the variance in coordinates (van Handel, Problem 8.11(c)):
`∑ᵢ (E ∂ᵢ f)² ≤ Var_γ f` for a Lipschitz function `f`. -/
theorem sum_sq_integral_fderiv_le_variance_stdGaussian [DecidableEq ι] (hf : LipschitzWith K f) :
    ∑ i, (∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤
      Var[f; stdGaussian (EuclideanSpace ℝ ι)] := by
  have hi : Integrable (fderiv ℝ f) (stdGaussian (EuclideanSpace ℝ ι)) :=
    .of_bound (measurable_fderiv ℝ f).aestronglyMeasurable K
      (.of_forall fun y ↦ norm_fderiv_le_of_lipschitz ℝ hf)
  refine le_of_eq_of_le ?_ (sq_norm_integral_fderiv_le_variance_stdGaussian hf)
  simp only [EuclideanSpace.norm_sq_eq_sum_apply_single_sq, ContinuousLinearMap.integral_apply hi]

/-- **Monotone functions** (van Handel, Problem 8.11(d)): if all partial derivatives are
nonnegative, then `∑ᵢ ‖∂ᵢ f‖₁² ≤ Var_γ f`. So for monotone functions the condition
`∑ᵢ ‖∂ᵢ f‖₁² ≪ ∑ᵢ ‖∂ᵢ f‖₂²` is necessary for an improvement on the Poincaré inequality. -/
theorem sum_sq_lpNorm_one_fderiv_le_variance_stdGaussian [DecidableEq ι] (hf : LipschitzWith K f)
    (h : ∀ i, ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ ι),
      0 ≤ fderiv ℝ f x (EuclideanSpace.single i 1)) :
    ∑ i, lpNorm (fun x ↦ fderiv ℝ f x (EuclideanSpace.single i 1)) 1
      (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤ Var[f; stdGaussian (EuclideanSpace ℝ ι)] := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ ↦ ?_)
    (sum_sq_integral_fderiv_le_variance_stdGaussian hf)
  rw [lpNorm_one_eq_integral_norm (measurable_fderiv_apply_const ℝ f _).aestronglyMeasurable]
  congr 1
  exact integral_congr_ae ((h i).mono fun x hx ↦ Real.norm_of_nonneg hx)

end ProbabilityTheory
