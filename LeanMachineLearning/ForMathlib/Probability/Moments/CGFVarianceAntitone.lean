/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LazarevicInequality
import LeanMachineLearning.ForMathlib.Topology.Order.MonotoneOnHalfLine
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Laws whose variance decreases in a positive field

Let `X` be a random variable with finite exponential moments. The second derivative of its cumulant
generating function at `x` is the variance of `X` for the law tilted by `exp (x X)`. For a symmetric
`X`, the inequality of Griffiths, Hurst and Sherman says that this variance decreases for `x ≥ 0`.
This file proves that the property passes to sums of independent variables and to nonnegative
multiples, and that the uniform laws on `[-1, 1]` and on `n` equally spaced points have it. The sums
include all weighted sums of independent random signs.

For the uniform law on `[-1, 1]` the second derivative is `1 / x ^ 2 - 1 / sinh x ^ 2`, and it
decreases by Lazarević's inequality. For the points `2 k + 1 - n`, `k < n`, it is `1 / sinh x ^ 2 -
n ^ 2 / sinh (n x) ^ 2`, and it decreases because `x ^ 3 cosh x / sinh x ^ 3` does.

## Main results

* `ProbabilityTheory.iIndepFun.antitoneOn_deriv_deriv_cgf_sum`: sums of independent variables.
* `ProbabilityTheory.antitoneOn_deriv_deriv_cgf_const_mul`: nonnegative multiples.
* `ProbabilityTheory.cgf_id_volume_restrict_Icc`: the cumulant generating function for `[-1, 1]`.
* `ProbabilityTheory.antitoneOn_deriv_deriv_cgf_id_volume_restrict_Icc`: the uniform law on
  `[-1, 1]`.
* `ProbabilityTheory.antitoneOn_deriv_deriv_cgf_count_equally_spaced`: equally spaced points.

## References

* R. S. Ellis, J. L. Monroe, C. M. Newman, *The GHS and other correlation inequalities for a class
  of even ferromagnets*, Communications in Mathematical Physics 46 (1976).
-/

public section

open MeasureTheory Set Filter

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private theorem analyticAt_cgf_of_forall (hX : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) μ)
    (t : ℝ) : AnalyticAt ℝ (cgf X μ) t := by
  have h : integrableExpSet X μ = univ := eq_univ_of_forall hX
  exact analyticAt_cgf (by simp [h])

/-- **Sums of independent variables.** Let the variables `X i` be independent, with finite
exponential moments. If the second derivative of each cumulant generating function decreases on
`[0, ∞)`, then so does the one of the sum. -/
theorem iIndepFun.antitoneOn_deriv_deriv_cgf_sum {X : ι → Ω → ℝ} (h : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ) {s : Finset ι}
    (hX : ∀ i ∈ s, ∀ t, Integrable (fun ω => Real.exp (t * X i ω)) μ)
    (hanti : ∀ i ∈ s, AntitoneOn (deriv (deriv (cgf (X i) μ))) (Ici 0)) :
    AntitoneOn (deriv (deriv (cgf (∑ i ∈ s, X i) μ))) (Ici 0) := by
  have e : cgf (∑ i ∈ s, X i) μ = fun t => ∑ i ∈ s, cgf (X i) μ t :=
    funext fun t => h.cgf_sum₀ hm fun i hi => hX i hi t
  have e1 : deriv (cgf (∑ i ∈ s, X i) μ) = fun t => ∑ i ∈ s, deriv (cgf (X i) μ) t := by
    rw [e]
    exact funext fun t => deriv_fun_sum fun i hi =>
      (analyticAt_cgf_of_forall (hX i hi) t).differentiableAt
  have e2 : deriv (deriv (cgf (∑ i ∈ s, X i) μ)) =
      fun t => ∑ i ∈ s, deriv (deriv (cgf (X i) μ)) t := by
    rw [e1]
    exact funext fun t => deriv_fun_sum fun i hi =>
      (analyticAt_cgf_of_forall (hX i hi) t).deriv.differentiableAt
  rw [e2]
  exact fun x hx y hy hxy => Finset.sum_le_sum fun i hi => hanti i hi hx hy hxy

/-- **Nonnegative multiples.** If the second derivative of the cumulant generating function of `X`
decreases on `[0, ∞)`, then so does the one of `c X` for `c ≥ 0`. -/
theorem antitoneOn_deriv_deriv_cgf_const_mul {c : ℝ} (hc : 0 ≤ c)
    (hanti : AntitoneOn (deriv (deriv (cgf X μ))) (Ici 0)) :
    AntitoneOn (deriv (deriv (cgf (fun ω => c * X ω) μ))) (Ici 0) := by
  have e : cgf (fun ω => c * X ω) μ = fun t => cgf X μ (c * t) := by
    funext t
    simp only [cgf, mgf, mul_left_comm t, mul_assoc]
  have e2 : deriv (deriv (cgf (fun ω => c * X ω) μ)) =
      fun t => c * (c * deriv (deriv (cgf X μ)) (c * t)) := by
    rw [e]
    funext t
    have h1 : (deriv fun t => cgf X μ (c * t)) = fun t => c * deriv (cgf X μ) (c * t) :=
      funext fun t => by simpa only [smul_eq_mul] using deriv_comp_mul_left c (cgf X μ) t
    rw [h1, deriv_const_mul_field]
    congr 1
    simpa only [smul_eq_mul] using deriv_comp_mul_left c (deriv (cgf X μ)) t
  rw [e2]
  exact fun x hx y hy hxy => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hanti (mul_nonneg hc hx) (mul_nonneg hc hy) (mul_le_mul_of_nonneg_left hxy hc)) hc) hc

/-! ### The uniform law on `[-1, 1]` -/

/-- **The cumulant generating function of Lebesgue measure on `[-1, 1]`** is
`log (2 sinh x / x)`. -/
theorem cgf_id_volume_restrict_Icc {x : ℝ} (hx : x ≠ 0) :
    cgf id (volume.restrict (Icc (-1 : ℝ) 1)) x = Real.log (2 * Real.sinh x / x) := by
  rw [cgf, mgf, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  simp only [id_eq]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hx, integral_exp, Real.sinh_eq]
  simp only [mul_neg, mul_one, smul_eq_mul]
  congr 1
  ring

private theorem analyticAt_cgf_volume_restrict_Icc (x : ℝ) :
    AnalyticAt ℝ (cgf id (volume.restrict (Icc (-1 : ℝ) 1))) x :=
  analyticAt_cgf_of_forall (fun _ => integrable_exp_mul_of_mem_Icc aemeasurable_id
    (ae_restrict_mem measurableSet_Icc)) x

/-- The second derivative of `log (2 sinh x / x)` for `x > 0`. -/
theorem deriv_deriv_cgf_id_volume_restrict_Icc {x : ℝ} (hx : 0 < x) :
    deriv (deriv (cgf id (volume.restrict (Icc (-1 : ℝ) 1)))) x =
      (x ^ 2)⁻¹ - (Real.sinh x ^ 2)⁻¹ := by
  have h1 {x : ℝ} (hx : 0 < x) : deriv (cgf id (volume.restrict (Icc (-1 : ℝ) 1))) x =
      Real.cosh x / Real.sinh x - x⁻¹ := by
    have e : cgf id (volume.restrict (Icc (-1 : ℝ) 1)) =ᶠ[nhds x]
        fun x => Real.log 2 + Real.log (Real.sinh x) - Real.log x := by
      filter_upwards [lt_mem_nhds hx] with y hy
      have hs := Real.sinh_pos_iff.2 hy
      rw [cgf_id_volume_restrict_Icc hy.ne', Real.log_div (by positivity) hy.ne',
        Real.log_mul two_ne_zero hs.ne']
    rw [e.deriv_eq]
    exact ((((Real.hasDerivAt_sinh x).log (Real.sinh_pos_iff.2 hx).ne').const_add _).sub
      (Real.hasDerivAt_log hx.ne')).deriv
  have e : deriv (cgf id (volume.restrict (Icc (-1 : ℝ) 1))) =ᶠ[nhds x]
      fun x => Real.cosh x / Real.sinh x - x⁻¹ := by
    filter_upwards [lt_mem_nhds hx] with y hy using h1 hy
  have hs := (Real.sinh_pos_iff.2 hx).ne'
  rw [e.deriv_eq, (((Real.hasDerivAt_cosh x).fun_div (Real.hasDerivAt_sinh x) hs).fun_sub
    (hasDerivAt_inv hx.ne')).deriv]
  field_simp
  linear_combination -x ^ 2 * Real.cosh_sq x

/-- **The uniform law on an interval.** The second derivative of the cumulant generating function of
Lebesgue measure on `[-1, 1]` decreases on `[0, ∞)`. -/
theorem antitoneOn_deriv_deriv_cgf_id_volume_restrict_Icc :
    AntitoneOn (deriv (deriv (cgf id (volume.restrict (Icc (-1 : ℝ) 1))))) (Ici 0) := by
  have hd : Differentiable ℝ (deriv (deriv (cgf id (volume.restrict (Icc (-1 : ℝ) 1))))) :=
    fun x => (analyticAt_cgf_volume_restrict_Icc x).deriv.deriv.differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
    hd.differentiableOn fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  have e : deriv (deriv (cgf id (volume.restrict (Icc (-1 : ℝ) 1)))) =ᶠ[nhds x]
      fun x => (x ^ 2)⁻¹ - (Real.sinh x ^ 2)⁻¹ := by
    filter_upwards [lt_mem_nhds hx] with y hy using deriv_deriv_cgf_id_volume_restrict_Icc hy
  have hs := Real.sinh_pos_iff.2 hx
  rw [e.deriv_eq, (((hasDerivAt_pow 2 x).fun_inv (by positivity)).fun_sub
    (((Real.hasDerivAt_sinh x).fun_pow 2).fun_inv (by positivity))).deriv]
  have h : Real.cosh x / Real.sinh x ^ 3 ≤ 1 / x ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact Real.pow_three_mul_cosh_le_sinh_pow_three hx.le
  calc _ = 2 * (Real.cosh x / Real.sinh x ^ 3 - 1 / x ^ 3) := by
        field_simp
        ring
    _ ≤ 0 := by linarith

/-! ### The uniform law on equally spaced points -/

/-- The points `2 k + 1 - n`, `k < n`. -/
local notation "𝔵[" n "]" => fun k : Fin n => (2 * (k : ℕ) + 1 - n : ℝ)

/-- **Equally spaced points.** The cumulant generating function of the counting measure on the
points `2 k + 1 - n`, `k < n`, is `log (sinh (n x) / sinh x)`. -/
theorem cgf_count_equally_spaced (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    cgf 𝔵[n] Measure.count x = Real.log (Real.sinh (n * x) / Real.sinh x) := by
  have h := Fin.sum_univ_eq_sum_range (fun k : ℕ => Real.exp (x * (2 * k + 1 - n))) n
  rw [← Real.sinh_mul_sum_exp_equally_spaced, mul_div_cancel_left₀ _ (Real.sinh_ne_zero.2 hx)]
  rw [cgf, mgf, integral_count, h]

/-- The second derivative of `log (sinh (n x) / sinh x)` for `x > 0`. -/
theorem deriv_deriv_cgf_count_equally_spaced (n : ℕ) [NeZero n] {x : ℝ} (hx : 0 < x) :
    deriv (deriv (cgf 𝔵[n] Measure.count)) x =
      (Real.sinh x ^ 2)⁻¹ - (n : ℝ) ^ 2 * (Real.sinh (n * x) ^ 2)⁻¹ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hl (x : ℝ) : HasDerivAt (fun x : ℝ => n * x) n x := by
    simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
  have h1 {x : ℝ} (hx : 0 < x) : deriv (cgf 𝔵[n] Measure.count) x =
      Real.cosh (n * x) * n / Real.sinh (n * x) - Real.cosh x / Real.sinh x := by
    have hs := Real.sinh_pos_iff.2 hx
    have hs' := Real.sinh_pos_iff.2 (mul_pos hn hx)
    have e : cgf 𝔵[n] Measure.count =ᶠ[nhds x]
        fun x => Real.log (Real.sinh (n * x)) - Real.log (Real.sinh x) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      rw [cgf_count_equally_spaced n hy.ne', Real.log_div
        (Real.sinh_pos_iff.2 (mul_pos hn hy)).ne' (Real.sinh_pos_iff.2 hy).ne']
    rw [e.deriv_eq]
    exact (((hl x).sinh.log hs'.ne').fun_sub ((Real.hasDerivAt_sinh x).log hs.ne')).deriv
  have e : deriv (cgf 𝔵[n] Measure.count) =ᶠ[nhds x]
      fun x => Real.cosh (n * x) * n / Real.sinh (n * x) - Real.cosh x / Real.sinh x := by
    filter_upwards [lt_mem_nhds hx] with y hy using h1 hy
  have hs := (Real.sinh_pos_iff.2 hx).ne'
  have hs' := (Real.sinh_pos_iff.2 (mul_pos hn hx)).ne'
  rw [e.deriv_eq, ((((hl x).cosh.mul_const (n : ℝ)).fun_div (hl x).sinh hs').fun_sub
    ((Real.hasDerivAt_cosh x).fun_div (Real.hasDerivAt_sinh x) hs)).deriv]
  field_simp
  linear_combination Real.sinh (n * x) ^ 2 * Real.cosh_sq x -
    n ^ 2 * Real.sinh x ^ 2 * Real.cosh_sq (n * x)

/-- **The uniform law on equally spaced points.** The second derivative of the cumulant generating
function of the counting measure on the points `2 k + 1 - n`, `k < n`, decreases on `[0, ∞)`. -/
theorem antitoneOn_deriv_deriv_cgf_count_equally_spaced (n : ℕ) [NeZero n] :
    AntitoneOn (deriv (deriv (cgf 𝔵[n] Measure.count))) (Ici 0) := by
  have h : AntitoneOn (deriv (deriv (cgf 𝔵[n] Measure.count))) (Ioi 0) :=
    (Real.antitoneOn_inv_sinh_sq_sub (c := n) (Nat.one_le_cast.2 (NeZero.pos n))).congr
      fun x hx => (deriv_deriv_cgf_count_equally_spaced n hx).symm
  exact h.Ici_of_Ioi (analyticAt_cgf_of_forall (fun _ => .of_finite)
    0).deriv.deriv.continuousAt.continuousWithinAt

end ProbabilityTheory
