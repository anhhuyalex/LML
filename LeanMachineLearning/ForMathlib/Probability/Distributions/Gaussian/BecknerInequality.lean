/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
import LeanMachineLearning.ForMathlib.Analysis.Calculus.LipschitzCutoffApproximation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianPoincare
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.Hypercontractivity
import LeanMachineLearning.ForMathlib.Probability.OrnsteinUhlenbeck.VarianceRepresentation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# Beckner's inequality for the Gaussian law

For the standard Gaussian law `γ` on a finite-dimensional inner product space, `1 ≤ r ≤ 2` and a
locally Lipschitz function `f`,
`∫ f² dγ - (∫ |f| ^ r dγ) ^ (2 / r) ≤ (2 - r) ∫ ‖f'‖² dγ`.
The left side is the `Φ`-entropy of `|f| ^ r` for `Φ z = z ^ (2 / r)`. The case `r = 1` contains the
Poincaré inequality, and the limit `r → 2` after a division by `2 - r` is the logarithmic Sobolev
inequality.

Let `P_t` be the Ornstein–Uhlenbeck semigroup with `e^(-2t) = r - 1`. The variance of `f` decreases
by at most `(1 - e^(-2t)) ∫ ‖f'‖² dγ = (2 - r) ∫ ‖f'‖² dγ` until the time `t`, and
hypercontractivity bounds `∫ (P_t f)² dγ` by `(∫ |f| ^ r dγ) ^ (2 / r)`.

## Main results

* `ProbabilityTheory.integral_sq_sub_rpow_integral_le_integral_norm_fderiv_sq_stdGaussian`:
  Beckner's inequality.
* `ProbabilityTheory.phiEntropy_rpow_le_integral_norm_fderiv_sq_stdGaussian`: the statement for the
  `Φ`-entropy.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 14.5.
-/

public section

open MeasureTheory Real Filter Set TauCeti.Probability
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ} {K : ℝ≥0}

/-- Beckner's inequality for a Lipschitz function on a coordinate space. -/
private theorem integral_sq_sub_le_of_lipschitzWith (hf : LipschitzWith K f) {r : ℝ} (h1 : 1 ≤ r)
    (h2 : r ≤ 2) : ∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) -
        (∫ x, |f x| ^ r ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (2 / r) ≤
      (2 - r) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hL : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    hf.comp_memLp_of_isFiniteMeasure IsGaussian.memLp_two_id
  have hi := hL.integrable one_le_two
  have hv := variance_eq_sub hL
  simp only [Pi.pow_apply] at hv
  rcases h1.eq_or_lt with rfl | h1
  · have h := (memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian hf.locallyLipschitz
      (.of_bound ((measurable_fderiv ℝ f).norm.pow_const 2).aestronglyMeasurable ((K : ℝ) ^ 2)
      (.of_forall fun x ↦ by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) 2))).2
    have h3 : (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 ≤
        (∫ x, |f x| ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 :=
      sq_le_sq.2 (abs_integral_le_integral_abs.trans (le_abs_self _))
    norm_num [rpow_one]
    linarith only [h, h3, hv]
  · set t := -log (r - 1) / 2 with ht
    have h0 : 0 < r - 1 := sub_pos.2 h1
    have ht0 : 0 ≤ t :=
      div_nonneg (neg_nonneg.2 (log_nonpos h0.le (by linarith only [h2]))) two_pos.le
    have he : exp (-2 * t) = r - 1 := by
      have h : -2 * t = log (r - 1) := by
        rw [ht]
        ring
      rw [h, exp_log h0]
    have h3 := variance_sub_variance_ouSemigroup_le hf ht0
    have h4 := integral_sq_ouSemigroup_le_sq_lpNorm hL ht0
    have hPL := memLp_ouSemigroup ht0 one_le_two hL
    have hv' := variance_eq_sub hPL
    simp only [Pi.pow_apply, integral_ouSemigroup ht0 hi] at hv'
    have h5 : lpNorm f (ENNReal.ofReal r) (stdGaussian (EuclideanSpace ℝ ι)) ^ 2 =
        (∫ x, |f x| ^ r ∂stdGaussian (EuclideanSpace ℝ ι)) ^ (2 / r) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 (by linarith only [h1])).ne'
        ENNReal.ofReal_ne_top hL.aestronglyMeasurable,
        ENNReal.toReal_ofReal (by linarith only [h1]), ← rpow_mul_natCast (by positivity)]
      simp only [norm_eq_abs, div_eq_inv_mul, Nat.cast_ofNat]
    rw [← neg_mul, he, add_sub_cancel, h5] at h4
    rw [he] at h3
    linarith only [h3, h4, hv, hv']


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}

/-- Beckner's inequality for a Lipschitz function. -/
private theorem integral_sq_sub_rpow_integral_le_of_lipschitzWith (hf : LipschitzWith K f) {r : ℝ}
    (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    ∫ x, f x ^ 2 ∂stdGaussian E - (∫ x, |f x| ^ r ∂stdGaussian E) ^ (2 / r) ≤
      (2 - r) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  have h := integral_sq_sub_le_of_lipschitzWith (hf.comp e.lipschitzWith) h1 h2
  have hd (x) : ‖fderiv ℝ (f ∘ e) x‖ = ‖fderiv ℝ f (e x)‖ := by
    rw [← LinearIsometryEquiv.coe_toContinuousLinearEquiv e,
      ContinuousLinearEquiv.comp_right_fderiv]
    exact (fderiv ℝ f (e x)).opNorm_comp_linearIsometryEquiv e
  have hi (g : E → ℝ) : ∫ x, g (e x) ∂stdGaussian (EuclideanSpace ℝ _) = ∫ x, g x ∂stdGaussian E :=
    MeasurePreserving.integral_comp ⟨e.continuous.measurable, stdGaussian_map e⟩
      e.toHomeomorph.measurableEmbedding g
  simp only [hd, Function.comp_apply] at h
  rwa [hi fun x ↦ f x ^ 2, hi fun x ↦ |f x| ^ r, hi fun x ↦ ‖fderiv ℝ f x‖ ^ 2] at h

/-- **Beckner's inequality for the standard Gaussian law.** Let `f` be locally Lipschitz with a
square integrable derivative, and let `1 ≤ r ≤ 2`. Then
`E f² - (E |f| ^ r) ^ (2 / r) ≤ (2 - r) E ‖f'‖²`. -/
theorem integral_sq_sub_rpow_integral_le_integral_norm_fderiv_sq_stdGaussian
    (hf : LocallyLipschitz f) (hi : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) (stdGaussian E)) {r : ℝ}
    (h1 : 1 ≤ r) (h2 : r ≤ 2) :
    ∫ x, f x ^ 2 ∂stdGaussian E - (∫ x, |f x| ^ r ∂stdGaussian E) ^ (2 / r) ≤
      (2 - r) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  have hL := (memLp_and_variance_le_integral_norm_fderiv_sq_stdGaussian hf hi).1
  have hr : 0 < r := zero_lt_one.trans_le h1
  have hLr : Integrable (fun x ↦ |f x| ^ r) (stdGaussian E) := by
    have h2' : ENNReal.ofReal r ≤ 2 := ENNReal.ofReal_le_ofNat.2 (by exact_mod_cast h2)
    have h := (hL.mono_exponent h2').integrable_norm_rpow (ENNReal.ofReal_pos.2 hr).ne'
        ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hr.le, norm_eq_abs] using h
  obtain ⟨g, hg, -, hgc, hge, hgd⟩ := hf.exists_seq_lipschitzWith_eventuallyEq volume
  have hgc' (n) : Continuous (g n) := (hg n).choose_spec.continuous
  have hle (n x) : |g n x| ≤ |f x| := by
    obtain ⟨c, hc, h⟩ := hgc n x
    rw [h, abs_mul, abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hc.2
  have hT1 : Tendsto (fun n ↦ ∫ x, g n x ^ 2 ∂stdGaussian E) atTop
      (𝓝 (∫ x, f x ^ 2 ∂stdGaussian E)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (fun n ↦ ((hgc' n).pow 2).aestronglyMeasurable) hL.integrable_sq
      (fun n ↦ .of_forall fun x ↦ by
        rw [norm_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.2 (hle n x))
      (.of_forall fun x ↦ tendsto_nhds_of_eventually_eq
        ((hge x).mono fun n h ↦ by rw [h.eq_of_nhds]))
  have hT2 : Tendsto (fun n ↦ ∫ x, |g n x| ^ r ∂stdGaussian E) atTop
      (𝓝 (∫ x, |f x| ^ r ∂stdGaussian E)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f x| ^ r)
      (fun n ↦ ((hgc' n).abs.rpow_const fun _ ↦ .inr hr.le).aestronglyMeasurable) hLr
      (fun n ↦ .of_forall fun x ↦ by
        rw [norm_of_nonneg (by positivity)]
        exact rpow_le_rpow (abs_nonneg _) (hle n x) hr.le)
      (.of_forall fun x ↦ tendsto_nhds_of_eventually_eq
        ((hge x).mono fun n h ↦ by rw [h.eq_of_nhds]))
  have hT3 : Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂stdGaussian E) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * (‖fderiv ℝ f x‖ ^ 2 + f x ^ 2))
      (fun n ↦ ((measurable_fderiv ℝ (g n)).norm.pow_const 2).aestronglyMeasurable)
      ((hi.add hL.integrable_sq).const_mul 2) (fun n ↦ ?_)
      (.of_forall fun x ↦ tendsto_nhds_of_eventually_eq
        ((hge x).mono fun n h ↦ by rw [h.fderiv_eq]))
    filter_upwards [stdGaussian_absolutelyContinuous_volume.ae_le hgd] with x hx
    rw [norm_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx n) 2).trans add_sq_le
  refine le_of_tendsto_of_tendsto'
    (hT1.sub (hT2.rpow_const (.inr (div_nonneg zero_le_two hr.le)))) (hT3.const_mul (2 - r))
    fun n ↦ integral_sq_sub_rpow_integral_le_of_lipschitzWith (hg n).choose_spec h1 h2

/-- **The `Φ`-Sobolev inequality for the standard Gaussian law** (Boucheron, Lugosi and Massart,
Exercise 14.5): for `Φ z = z ^ (2 / r)` with `1 ≤ r ≤ 2`, the `Φ`-entropy of `|f| ^ r` is at most
`(2 - r) E ‖f'‖²`. The book assumes that `f` is nonnegative and differentiable and that `r < 2`. -/
theorem phiEntropy_rpow_le_integral_norm_fderiv_sq_stdGaussian (hf : LocallyLipschitz f)
    (hi : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) (stdGaussian E)) {r : ℝ} (h1 : 1 ≤ r)
    (h2 : r ≤ 2) : phiEntropy (fun z ↦ z ^ (2 / r)) (stdGaussian E) (fun x ↦ |f x| ^ r) ≤
      (2 - r) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  have h (x) : (|f x| ^ r) ^ (2 / r) = f x ^ 2 := by
    rw [← rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (zero_lt_one.trans_le h1).ne', rpow_ofNat,
      sq_abs]
  simpa only [phiEntropy_def, h] using
    integral_sq_sub_rpow_integral_le_integral_norm_fderiv_sq_stdGaussian hf hi h1 h2

end ProbabilityTheory
