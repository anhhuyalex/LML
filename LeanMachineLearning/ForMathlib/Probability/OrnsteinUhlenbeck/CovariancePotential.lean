/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Potential
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.VarianceRepresentation
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# The Gaussian covariance and the Ornstein–Uhlenbeck potential

Let `γ` be the standard Gaussian law on `ℝⁿ` and `𝒢 h` the potential of the Ornstein–Uhlenbeck
semigroup, which solves the Poisson equation `L (𝒢 h) = ∫ h dγ - h`. Integration by parts gives the
covariance identity `Cov_γ(g, h) = ∫ ⟪∇ g, ∇ (𝒢 h)⟫ dγ`. The gradient of the potential is an average
of values of `∇ h`, so its norm in `L²(γ)` is at most the one of `∇ h`. For `g = h` the
Cauchy–Schwarz inequality gives a proof of the Poincaré inequality `Var_γ g ≤ ∫ ‖∇ g‖² dγ`, which
is `ProbabilityTheory.memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian` in this library.

## Main results

* `ProbabilityTheory.covariance_eq_integral_inner_gradient_ouPotential`: the covariance identity.
* `ProbabilityTheory.lintegral_sq_enorm_fderiv_ouPotential_le`: the bound for the gradient of the
  potential, for every Lipschitz function.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 9.21 and
  Problem 9.10.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {f h : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}

/-- **The covariance identity of Stein's method** (van Handel, Lemma 9.21):
`Cov_γ(g, h) = ∫ ⟪∇ g, ∇ (𝒢 h)⟫ dγ`, where `h` is Lipschitz and `g` is a differentiable function
whose derivative grows at most polynomially. -/
theorem covariance_eq_integral_inner_gradient_ouPotential {g : EuclideanSpace ℝ ι → ℝ}
    (hg : Differentiable ℝ g) {C : ℝ} {m : ℕ} (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ m)
    (hh : LipschitzWith K h) :
    cov[g, h; stdGaussian (EuclideanSpace ℝ ι)] =
      ∫ x, ⟪∇ g x, ∇ (ouPotential h) x⟫ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hC := contDiff_ouPotential hh
  have h1 := integral_mul_ouGenerator hg hg'
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)) (C₂ := K * √(2 / π))
    (m₂ := 0) fun x ↦ by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, pow_zero, mul_one]
      exact norm_fderiv_fderiv_ouPotential_le hh x
  have hg2 : MemLp g 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le hg.continuous.aestronglyMeasurable
      (hg.norm_le_mul_one_add_norm_pow_succ hg') (by simp)
  have hh2 : MemLp h 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.hasGaussianLaw_id.memLp_comp_of_norm_le hh.continuous.aestronglyMeasurable
      (hh.norm_le_max_mul_one_add_norm_pow one_ne_zero) (by simp)
  rw [← neg_eq_iff_eq_neg.2 h1, covariance_eq_sub hg2 hh2, ← integral_neg]
  simp only [ouGenerator_ouPotential hh, mul_sub, neg_sub, Pi.mul_apply]
  rw [← integral_mul_const]
  exact (integral_sub (hg2.integrable_mul hh2) ((hg2.integrable one_le_two).mul_const _)).symm

/-- The gradient of the potential at `x` is at most an average of values of the gradient. -/
private theorem enorm_fderiv_ouPotential_le (hf : LipschitzWith K f) (x : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (ouPotential f) x‖ₑ ≤ ∫⁻ p : ℝ × EuclideanSpace ℝ ι,
      ENNReal.ofReal (exp (-p.1)) *
        ‖fderiv ℝ f (exp (-p.1) • x + √(1 - exp (-2 * p.1)) • p.2)‖ₑ
        ∂(volume.restrict (Ioi 0)).prod (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hm := measurable_fderiv ℝ f
  rw [(hasFDerivAt_ouPotential hf x).fderiv, lintegral_prod _ (by fun_prop)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
  rw [(hasFDerivAt_ouSemigroup_of_lipschitzWith hf ht x).fderiv, eNorm_smul,
    integral_ouKernel_eq_integral_stdGaussian, Real.eNorm_of_nonneg (exp_nonneg _)]
  dsimp only
  rw [lintegral_const_mul _ (by fun_prop)]
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

/-- **The potential does not increase the Dirichlet energy:** `∫ ‖D(𝒢 f)‖² dγ ≤ ∫ ‖Df‖² dγ` for
every Lipschitz function `f`. -/
theorem lintegral_sq_enorm_fderiv_ouPotential_le (hf : LipschitzWith K f) :
    ∫⁻ x, ‖fderiv ℝ (ouPotential f) x‖ₑ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hm := measurable_fderiv ℝ f
  have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-t)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (.of_forall fun _ ↦ exp_nonneg _), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let G : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ := fun p x ↦
    ‖fderiv ℝ f (exp (-p.1) • x + √(1 - exp (-2 * p.1)) • p.2)‖ₑ
  calc ∫⁻ x, ‖fderiv ℝ (ouPotential f) x‖ₑ ^ 2 ∂γ
    _ ≤ ∫⁻ x, ∫⁻ p, ENNReal.ofReal (exp (-p.1)) * G p x ^ 2
          ∂(volume.restrict (Ioi 0)).prod γ ∂γ := by
        refine lintegral_mono fun x ↦ ?_
        refine (pow_le_pow_left (enorm_fderiv_ouPotential_le hf x) 2).trans
          ((sq_lintegral_le (f := fun p ↦ ENNReal.ofReal (exp (-p.1)))
            (g := fun p ↦ ENNReal.ofReal (exp (-p.1)) * G p x ^ 2) (by fun_prop) (by fun_prop)
            (.of_forall fun p ↦ (by ring : _ = _).le)).trans_eq ?_)
        rw [lintegral_prod _ (by fun_prop)]
        simp only [lintegral_const, measure_univ, mul_one, h1, one_mul]
        rfl
    _ = ∫⁻ p : ℝ × EuclideanSpace ℝ ι, ENNReal.ofReal (exp (-p.1)) * ∫⁻ x, G p x ^ 2 ∂γ
          ∂(volume.restrict (Ioi 0)).prod γ := by
        rw [lintegral_lintegral_swap (by fun_prop)]
        refine lintegral_congr fun p ↦ lintegral_const_mul _ (by fun_prop)
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-t)) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂γ := by
        rw [lintegral_prod _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        dsimp only
        rw [lintegral_const_mul _ (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
        refine congrArg _ ?_
        have hinv := (invariant_ouKernel (ι := ι) (le_of_lt ht)).def
        change _ = ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)
        conv_rhs => rw [← hinv, Measure.lintegral_bind (Kernel.aemeasurable _) (by fun_prop)]
        refine lintegral_congr fun x ↦ ?_
        rw [ouKernel_apply_eq_map, lintegral_map (by fun_prop) (by fun_prop)]
    _ = ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 ∂γ := by
        rw [lintegral_mul_const _ (by fun_prop), h1, one_mul]

end ProbabilityTheory
