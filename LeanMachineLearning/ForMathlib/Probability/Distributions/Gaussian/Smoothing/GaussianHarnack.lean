/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting

/-!
# A Harnack inequality for exponential means over a Gaussian variable

The mean `𝔼 exp f(x + s G)` over a Gaussian variable `G` can be large at one point `x` and small at
a near point `y`, because `f` can be any measurable function. But the exponential mean at `y` with a
larger power controls the one at `x`. After a change of variables this reads, for `0 < p < q`,
`p⁻¹ log 𝔼 exp (p f(G + c)) ≤ q⁻¹ log 𝔼 exp (q f(G)) + ‖c‖² / (2 (q - p))`
for a standard Gaussian vector `G`. This is the dimension-free Harnack inequality of Wang for the
heat semigroup, in terms of logarithms. It needs no regularity of `f`, and no bound for `f` from
below.

The proof is Hölder's inequality for a change of density, which is stated for any measure.

## Main results

* `MeasureTheory.inv_mul_log_integral_exp_mul_add_le`: Hölder's inequality for exponential means
  under a change of density.
* `ProbabilityTheory.inv_mul_log_integral_exp_stdGaussian_add_const_le`: the Harnack inequality.
* `ProbabilityTheory.logMeanExp_comp_add_mul_gaussianReal_le`: the same inequality for the
  log-mean-exponential of `y ↦ f(x + δ y)` at two points.

## References

* F.-Y. Wang, *Logarithmic Sobolev inequalities on noncompact Riemannian manifolds*, Probability
  Theory and Related Fields 109 (1997), 417–424, introduces inequalities of this kind.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace MeasureTheory

/-- **Exponential means under a change of density.** Let `0 < p < q`, let `exp g` be a density, and
let `exp (q f)` and `exp (q / (q - p) g)` be integrable. Then `exp (p f + g)` is integrable, and
`p⁻¹ log ∫ exp (p f + g)` is at most `q⁻¹ log ∫ exp (q f)` plus
`(p⁻¹ - q⁻¹) log ∫ exp (q / (q - p) g)`. -/
theorem inv_mul_log_integral_exp_mul_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [NeZero μ] {f g : α → ℝ} {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hfi : Integrable (fun x => Real.exp (q * f x)) μ)
    (hgi : Integrable (fun x => Real.exp (q / (q - p) * g x)) μ) :
    Integrable (fun x => Real.exp (p * f x + g x)) μ ∧
      p⁻¹ * Real.log (∫ x, Real.exp (p * f x + g x) ∂μ) ≤
        q⁻¹ * Real.log (∫ x, Real.exp (q * f x) ∂μ) +
          (p⁻¹ - q⁻¹) * Real.log (∫ x, Real.exp (q / (q - p) * g x) ∂μ) := by
  have hq : 0 < q := hp.trans hpq
  have hd : 0 < q - p := sub_pos.2 hpq
  have hab : p / q + (q - p) / q = 1 := by field_simp; ring
  have e1 (x : α) : p / q * (q * f x) + (q - p) / q * (q / (q - p) * g x) = p * f x + g x := by
    field_simp
  have h1 := integrable_exp_add_of_integrable_exp (by positivity) (by positivity) hab hfi hgi
  have h2 := integral_exp_add_le_rpow_mul_rpow (by positivity) (by positivity) hab hfi hgi
  simp only [e1] at h1 h2
  have p2 := integral_exp_pos hfi
  have p3 := integral_exp_pos hgi
  refine ⟨h1, ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (integral_exp_pos h1) h2)
    (inv_nonneg.2 hp.le)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow p2, Real.log_rpow p3] at h3
  refine h3.trans_eq ?_
  field_simp

end MeasureTheory

namespace ProbabilityTheory

/-- **Harnack inequality for exponential means over a Gaussian vector.** Let `0 < p < q`, and let
`exp (q f(G))` be integrable for a standard Gaussian vector `G` of a finite-dimensional inner
product space. Then `exp (p f(G + c))` is integrable for every shift `c`, and the logarithms of the
exponential means satisfy the inequality with the error `‖c‖² / (2 (q - p))`. The error does not
depend on the dimension, and the function `f` need not be measurable. -/
theorem inv_mul_log_integral_exp_stdGaussian_add_const_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (c : E)
    (hi : Integrable (fun z => Real.exp (q * f z)) (stdGaussian E)) :
    Integrable (fun z => Real.exp (p * f (z + c))) (stdGaussian E) ∧
      p⁻¹ * Real.log (∫ z, Real.exp (p * f (z + c)) ∂stdGaussian E) ≤
        q⁻¹ * Real.log (∫ z, Real.exp (q * f z) ∂stdGaussian E) + ‖c‖ ^ 2 / (2 * (q - p)) := by
  have hq : 0 < q := hp.trans hpq
  have hd : 0 < q - p := sub_pos.2 hpq
  set r := q / (q - p) with hr
  have e1 (z : E) : Real.exp (r * (⟪z, c⟫ - ‖c‖ ^ 2 / 2)) =
      Real.exp (⟪z, r • c⟫ - ‖r • c‖ ^ 2 / 2) * Real.exp (r * (r - 1) * ‖c‖ ^ 2 / 2) := by
    simp only [← Real.exp_add, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring_nf
  have hone : ∫ z : E, Real.exp (⟪z, r • c⟫ - ‖r • c‖ ^ 2 / 2) ∂stdGaussian E = 1 := by
    simpa using
      (TauCeti.Probability.integral_comp_add_right_stdGaussian (fun _ : E => (1 : ℝ)) (r • c)).symm
  have hgi : Integrable (fun z => Real.exp (r * (⟪z, c⟫ - ‖c‖ ^ 2 / 2))) (stdGaussian E) := by
    simpa only [e1] using
      (TauCeti.Probability.integrable_exp_inner_sub_stdGaussian (r • c)).mul_const _
  obtain ⟨h1, h2⟩ := inv_mul_log_integral_exp_mul_add_le hp hpq hi hgi
  constructor
  · have h3 : Integrable (fun z => Real.exp (p * f z)) ((stdGaussian E).map (· + c)) ↔ _ :=
      (MeasurableEquiv.addRight c).measurableEmbedding.integrable_map_iff
    rw [TauCeti.Probability.map_add_right_stdGaussian_eq_withDensity,
      integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
    refine h3.1 ?_
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add] using h1
  · rw [TauCeti.Probability.integral_comp_add_right_stdGaussian (fun z => Real.exp (p * f z))]
    simp only [smul_eq_mul, ← Real.exp_add, add_comm (⟪_, c⟫ - ‖c‖ ^ 2 / 2)]
    refine h2.trans_eq ?_
    rw [← hr, integral_congr_ae (ae_of_all _ e1), integral_mul_const, hone, one_mul, Real.log_exp,
      hr]
    field_simp
    ring

/-- **Harnack inequality for the log-mean-exponential.** Let `0 < p < q`, and let
`exp (q f(x + a + δ G))` be integrable for a standard Gaussian variable `G`. Then
`exp (p f(x + δ G))` is integrable, and the smoothing of `f` with the weight `p` at the point `x` is
at most the smoothing with the larger weight `q` at the point `x + a`, plus
`a² / (2 δ² (q - p))`. If `δ = 0`, there is no smoothing, and the shift `a` has to be `0`. -/
theorem logMeanExp_comp_add_mul_gaussianReal_le {f : ℝ → ℝ} {p q δ a : ℝ} (hp : 0 < p) (hpq : p < q)
    (hδ : δ = 0 → a = 0) (x : ℝ)
    (hi : Integrable (fun y => Real.exp (q * f (x + a + δ * y))) (gaussianReal 0 1)) :
    Integrable (fun y => Real.exp (p * f (x + δ * y))) (gaussianReal 0 1) ∧
      logMeanExp (fun y => f (x + δ * y)) (gaussianReal 0 1) p ≤
        logMeanExp (fun y => f (x + a + δ * y)) (gaussianReal 0 1) q +
          a ^ 2 / (2 * δ ^ 2 * (q - p)) := by
  rcases eq_or_ne δ 0 with h0 | h0
  · simp [h0, hδ h0, logMeanExp_const]
  rw [← TauCeti.Probability.stdGaussian_real] at hi ⊢
  obtain ⟨h1, h2⟩ := inv_mul_log_integral_exp_stdGaussian_add_const_le
    (f := fun y => f (x + a + δ * y)) hp hpq (-a / δ) hi
  have e1 (z : ℝ) : x + a + δ * (z + -a / δ) = x + δ * z := by
    field_simp
    ring
  have hd := (sub_pos.2 hpq).ne'
  simp only [e1, Real.norm_eq_abs, sq_abs] at h1 h2
  rw [logMeanExp_of_ne_zero hp.ne', logMeanExp_of_ne_zero (hp.trans hpq).ne']
  refine ⟨h1, h2.trans_eq ?_⟩
  congr 1
  field_simp

end ProbabilityTheory
