/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables

/-!
# A Harnack inequality for exponential means over a Gaussian variable

The mean `𝔼 exp f(x + s G)` over a Gaussian variable `G` can be large at one point `x` and small at
a near point `y`, because `f` can be any measurable function. But the exponential mean at `y` with a
larger power controls the one at `x`. After a change of variables this reads, for `0 < p < q`, `p⁻¹
log 𝔼 exp (p f(G + c)) ≤ q⁻¹ log 𝔼 exp (q f(G)) + c² / (2 (q - p))`. This is the dimension-free
Harnack inequality of Wang for the heat semigroup on the line, in terms of logarithms. It needs no
regularity of `f`, and no bound for `f` from below.

The proof is Hölder's inequality for a change of density, which is stated for any measure.

## Main results

* `MeasureTheory.inv_mul_log_integral_exp_mul_add_le`: Hölder's inequality for exponential means
  under a change of density.
* `ProbabilityTheory.inv_mul_log_integral_exp_gaussianReal_add_const_le`: the Harnack inequality.
* `ProbabilityTheory.logMeanExp_comp_add_mul_gaussianReal_le`: the same inequality for the
  log-mean-exponential of `y ↦ f(x + δ y)` at two points.

## References

* F.-Y. Wang, *Logarithmic Sobolev inequalities on noncompact Riemannian manifolds*, Probability
  Theory and Related Fields 109 (1997), 417–424, introduces inequalities of this kind.
-/

public section

open MeasureTheory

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

/-- **Harnack inequality for exponential means over a Gaussian variable.** Let `0 < p < q`, and let
`exp (q f(G))` be integrable for a standard Gaussian variable `G`. Then `exp (p f(G + c))` is
integrable for every shift `c`, and the logarithms of the exponential means satisfy the inequality
with the error `c² / (2 (q - p))`. The function `f` need not be measurable. -/
theorem inv_mul_log_integral_exp_gaussianReal_add_const_le {f : ℝ → ℝ}
    {p q : ℝ} (hp : 0 < p) (hpq : p < q) (c : ℝ)
    (hi : Integrable (fun z => Real.exp (q * f z)) (gaussianReal 0 1)) :
    Integrable (fun z => Real.exp (p * f (z + c))) (gaussianReal 0 1) ∧
      p⁻¹ * Real.log (∫ z, Real.exp (p * f (z + c)) ∂gaussianReal 0 1) ≤
        q⁻¹ * Real.log (∫ z, Real.exp (q * f z) ∂gaussianReal 0 1) +
          c ^ 2 / (2 * (q - p)) := by
  have hq : 0 < q := hp.trans hpq
  have hd : 0 < q - p := sub_pos.2 hpq
  set r := q / (q - p) with hr
  have e1 (z : ℝ) : Real.exp (r * (c * z - c ^ 2 / 2)) =
      Real.exp (-(r * c ^ 2 / 2)) * Real.exp (r * c * z) := by
    rw [← Real.exp_add]
    ring_nf
  have hgi : Integrable (fun z => Real.exp (r * (c * z - c ^ 2 / 2))) (gaussianReal 0 1) := by
    simp only [e1]
    exact (integrable_exp_mul_gaussianReal (r * c)).const_mul _
  have e2 : ∫ z, Real.exp (r * (c * z - c ^ 2 / 2)) ∂gaussianReal 0 1 =
      Real.exp (r * (r - 1) * c ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (r * c)
    simp only [mgf, id, zero_mul, zero_add, NNReal.coe_one, one_mul] at h
    simp only [e1]
    rw [integral_const_mul, h, ← Real.exp_add]
    ring_nf
  obtain ⟨h1, h2⟩ := inv_mul_log_integral_exp_mul_add_le hp hpq hi hgi
  have e3 : ∫ z, Real.exp (p * f (z + c)) ∂gaussianReal 0 1 =
      ∫ z, Real.exp (p * f z + (c * z - c ^ 2 / 2)) ∂gaussianReal 0 1 := by
    simpa only [← Real.exp_add] using
      integral_gaussianReal_add_const_eq (fun z => Real.exp (p * f z)) c
  constructor
  · have h3 : Integrable (fun z => Real.exp (p * f z)) ((gaussianReal 0 1).map (· + c)) ↔ _ :=
      (measurableEmbedding_addRight c).integrable_map_iff
    rw [gaussianReal_map_add_const, zero_add, ← gaussianReal_withDensity_exp_mul_sub c,
      integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
    refine h3.1 ?_
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add] using h1
  · rw [e3]
    refine h2.trans_eq ?_
    rw [e2, Real.log_exp, hr]
    field_simp
    ring

/-- **Harnack inequality for the log-mean-exponential.** Let `0 < p < q` and `δ ≠ 0`, and let
`exp (q f(x + a + δ G))` be integrable for a standard Gaussian variable `G`. The smoothing of `f`
with the weight `p` at the point `x` is at most the smoothing with the larger weight `q` at the
point `x + a`, plus `a² / (2 δ² (q - p))`. -/
theorem logMeanExp_comp_add_mul_gaussianReal_le {f : ℝ → ℝ} {p q δ : ℝ} (hp : 0 < p) (hpq : p < q)
    (hδ : δ ≠ 0) (x a : ℝ)
    (hi : Integrable (fun y => Real.exp (q * f (x + a + δ * y))) (gaussianReal 0 1)) :
    logMeanExp (fun y => f (x + δ * y)) (gaussianReal 0 1) p ≤
      logMeanExp (fun y => f (x + a + δ * y)) (gaussianReal 0 1) q +
        a ^ 2 / (2 * δ ^ 2 * (q - p)) := by
  have h := (inv_mul_log_integral_exp_gaussianReal_add_const_le (f := fun y => f (x + a + δ * y))
    hp hpq (-a / δ) hi).2
  have e1 (z : ℝ) : x + a + δ * (z + -a / δ) = x + δ * z := by
    field_simp
    ring
  have hd := (sub_pos.2 hpq).ne'
  simp only [e1] at h
  rw [logMeanExp_of_ne_zero hp.ne', logMeanExp_of_ne_zero (hp.trans hpq).ne']
  refine h.trans_eq ?_
  congr 1
  field_simp

end ProbabilityTheory
