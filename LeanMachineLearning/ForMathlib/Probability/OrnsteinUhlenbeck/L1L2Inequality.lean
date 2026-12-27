/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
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

## References

* R. van Handel, *Probability in High Dimension*, Corollary 8.18.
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

end ProbabilityTheory
