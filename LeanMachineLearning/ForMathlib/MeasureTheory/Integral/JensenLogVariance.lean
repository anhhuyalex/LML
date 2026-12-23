/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Probability.Moments.Variance

/-!
# Jensen's inequality for the logarithm with a variance term

On `(0, K]` the second derivative of the logarithm is at most `-1 / K ^ 2`. So Jensen's inequality
improves by the variance: `𝔼 log f ≤ log 𝔼 f - Var f / (2 K ^ 2)` if `0 < f ≤ K`. The inequality
without the last term is `MeasureTheory.integral_log_le_log_integral`.

## Main results

* `Real.log_le_log_add_div_sub_sq`: the bound of the logarithm by a parabola.
* `MeasureTheory.integral_log_le_log_integral_sub_variance`: Jensen's inequality.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- **The logarithm is strongly concave on `(0, K]`:** its graph lies below the tangent at `m` by at
least `(u - m) ^ 2 / (2 K ^ 2)`. -/
theorem Real.log_le_log_add_div_sub_sq {u m K : ℝ} (hu : 0 < u) (huK : u ≤ K) (hm : 0 < m)
    (hmK : m ≤ K) :
    Real.log u ≤ Real.log m + (u - m) / m - (u - m) ^ 2 / (2 * K ^ 2) := by
  have hK : 0 < K := hu.trans_le huK
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => Real.log x + x ^ 2 / (2 * K ^ 2))
      (x⁻¹ + x / K ^ 2) x := by
    refine ((Real.hasDerivAt_log hx.ne').add ((hasDerivAt_pow 2 x).div_const _)).congr_deriv ?_
    field_simp
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hc : ConcaveOn ℝ (Set.Ioc 0 K) fun x => Real.log x + x ^ 2 / (2 * K ^ 2) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioc 0 K)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    have hx := interior_subset hx
    have hy := interior_subset hy
    rw [(hd x hx.1).deriv, (hd y hy.1).deriv, ← sub_nonneg]
    have e : x⁻¹ + x / K ^ 2 - (y⁻¹ + y / K ^ 2) =
        (y - x) * (K ^ 2 - x * y) / (x * y * K ^ 2) := by
      have := hx.1.ne'
      have := hy.1.ne'
      field_simp
      ring
    rw [e]
    have := mul_le_mul hx.2 hy.2 hy.1.le hK.le
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hxy) (by linarith))
      (mul_pos (mul_pos hx.1 hy.1) (pow_pos hK 2)).le
  have h := hc.le_add_mul_sub_of_hasDerivAt ⟨hm, hmK⟩ (hd m hm) ⟨hu, huK⟩
  have e : Real.log m + (u - m) / m - (u - m) ^ 2 / (2 * K ^ 2) =
      Real.log m + m ^ 2 / (2 * K ^ 2) + (m⁻¹ + m / K ^ 2) * (u - m) - u ^ 2 / (2 * K ^ 2) := by
    field_simp
    ring
  rw [e]
  linarith

namespace MeasureTheory

/-- **Jensen's inequality for the logarithm with a variance term:** for a function `f` with values
in `(0, K]` on a probability space, `𝔼 log f ≤ log 𝔼 f - Var f / (2 K ^ 2)`. -/
theorem integral_log_le_log_integral_sub_variance {Ω' : Type*} {m : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → ℝ} {K : ℝ} (hf : AEMeasurable f P)
    (hpos : ∀ ω, 0 < f ω) (hK : ∀ ω, f ω ≤ K) (hlog : Integrable (fun ω => Real.log (f ω)) P) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log (∫ ω, f ω ∂P) - Var[f; P] / (2 * K ^ 2) := by
  have hb (ω : Ω') : ‖f ω‖ ≤ K := by rw [Real.norm_of_nonneg (hpos ω).le]; exact hK ω
  have hi : Integrable f P := .of_bound hf.aestronglyMeasurable K (ae_of_all _ hb)
  have h2 : MemLp f 2 P := .of_bound hf.aestronglyMeasurable K (ae_of_all _ hb)
  set c := ∫ ω, f ω ∂P with hc
  have hc0 : 0 < c := (integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) hi).2 (by
    simp [Function.support_eq_univ fun ω => (hpos ω).ne'])
  have hcK : c ≤ K := by simpa using integral_mono hi (integrable_const K) hK
  have hs : Integrable (fun ω => (f ω - c) ^ 2) P := (h2.sub (memLp_const c)).integrable_sq
  have hl : Integrable (fun ω => (f ω - c) / c) P := (hi.sub (integrable_const c)).div_const c
  calc ∫ ω, Real.log (f ω) ∂P
      ≤ ∫ ω, (Real.log c + (f ω - c) / c - (f ω - c) ^ 2 / (2 * K ^ 2)) ∂P :=
        integral_mono hlog (((integrable_const _).add hl).sub (hs.div_const _)) fun ω =>
          Real.log_le_log_add_div_sub_sq (hpos ω) (hK ω) hc0 hcK
    _ = Real.log c - Var[f; P] / (2 * K ^ 2) := by
        have h1 : Integrable (fun ω => Real.log c + (f ω - c) / c) P := (integrable_const _).add hl
        rw [integral_sub h1 (hs.div_const _), integral_add (integrable_const _) hl, integral_div,
          integral_div, integral_sub hi (integrable_const _), variance_eq_integral hf]
        simp [← hc]

end MeasureTheory
