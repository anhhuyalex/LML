/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.MixedSecondDifference
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Mixed second differences of `log (2 cosh)` and of `log (1 + tanh a tanh b / t)`

The two functions of the Bethe free entropy of the Ising ferromagnet
(`SimpleGraph.sparseBetheFreeEntropy`): the site term `log 2 cosh (a + b)` has mixed second
differences at most `|Δa| |Δb|`, and the edge term `log (1 + tanh a tanh b / t)` has, on
`a, b ≥ 0`, mixed second differences at most `|Δa| |Δb| / t`.
-/

@[expose] public section

open Set

namespace Real

/-- **The mixed second difference of `log (2 cosh)`** is at most the product of the increments. -/
theorem abs_log_two_mul_cosh_second_difference_le (s a b : ℝ) :
    |Real.log (2 * Real.cosh (s + a + b)) - Real.log (2 * Real.cosh (s + a)) -
      Real.log (2 * Real.cosh (s + b)) + Real.log (2 * Real.cosh s)| ≤ 1 * |a| * |b| := by
  have h := abs_sub_sub_sub_add_le_of_hasDerivAt (s := univ) (t := univ) convex_univ
    (F := fun x y => Real.log (2 * Real.cosh (s + x + y))) (M := 1)
    (F₁ := fun x y => Real.tanh (s + x + y))
    (fun x _ y _ => by
      have h1 : HasDerivAt (fun x => s + x + y) 1 x := ((hasDerivAt_id x).const_add s).add_const y
      have := (Real.hasDerivAt_log_two_mul_cosh (s + x + y)).comp x h1
      simpa only [Function.comp_def, mul_one] using this)
    (fun x _ y _ y' _ => by
      simpa [add_assoc] using Real.abs_tanh_sub_tanh_le (s + x + y') (s + x + y))
    (x := 0) (x' := a) (y := 0) (y' := b) (mem_univ _) (mem_univ _) (mem_univ _) (mem_univ _)
  have e : Real.log (2 * Real.cosh (s + a + b)) - Real.log (2 * Real.cosh (s + a)) -
      Real.log (2 * Real.cosh (s + b)) + Real.log (2 * Real.cosh s) =
      Real.log (2 * Real.cosh (s + a + b)) - Real.log (2 * Real.cosh (s + b)) -
      Real.log (2 * Real.cosh (s + a)) + Real.log (2 * Real.cosh s) := by ring
  rw [e]
  simpa using h


/-- **The mixed second difference of `log (1 + x y / t)`** on `x, y ≥ 0` is at most
`|Δx| |Δy| / t`. -/
theorem abs_log_one_add_mul_div_second_difference_le {t : ℝ} (ht : 0 < t) {x x' y y' : ℝ}
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (hy : 0 ≤ y) (hy' : 0 ≤ y') :
    |Real.log (1 + x' * y' / t) - Real.log (1 + x * y' / t) - Real.log (1 + x' * y / t) +
      Real.log (1 + x * y / t)| ≤ t⁻¹ * |x' - x| * |y' - y| := by
  have h := abs_sub_sub_sub_add_le_of_hasDerivAt (s := Ici 0) (t := Ici 0) (convex_Ici 0)
    (F := fun x y => Real.log (1 + x * y / t)) (M := t⁻¹) (F₁ := fun x y => y / (t + x * y))
    (fun x hx y hy => by
      have hx : 0 ≤ x := hx
      have hy : 0 ≤ y := hy
      have h1 : HasDerivAt (fun x => 1 + x * y / t) (y / t) x := by
        simpa using (((hasDerivAt_id x).mul_const y).div_const t).const_add 1
      have h2 : (1 + x * y / t) ≠ 0 := by positivity
      have := h1.log h2
      convert this using 1
      field_simp)
    (fun x hx y hy y' hy' => by
      have hx : 0 ≤ x := hx
      have hy : 0 ≤ y := hy
      have hy' : 0 ≤ y' := hy'
      have h1 : 0 < t + x * y := by positivity
      have h2 : 0 < t + x * y' := by positivity
      have e : y' / (t + x * y') - y / (t + x * y) =
        t * (y' - y) / ((t + x * y') * (t + x * y)) := by
        field_simp
        ring
      rw [e, abs_div, abs_mul, abs_of_pos ht, abs_of_pos (mul_pos h2 h1),
      div_le_iff₀ (mul_pos h2 h1)]
      calc t * |y' - y| = t⁻¹ * |y' - y| * (t * t) := by field_simp
        _ ≤ t⁻¹ * |y' - y| * ((t + x * y') * (t + x * y)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul (by nlinarith [mul_nonneg hx hy']) (by nlinarith [mul_nonneg hx hy])
            ht.le (by positivity))
    hx hx' hy hy'
  exact h

/-- **The mixed second difference of the edge term** `log (1 + tanh a tanh b / t)` on `a, b ≥ 0`
is at most `|Δa| |Δb| / t`. -/
theorem abs_log_one_add_tanh_mul_tanh_second_difference_le {t : ℝ} (ht : 0 < t) {a a' b b' : ℝ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    |Real.log (1 + Real.tanh a' * Real.tanh b' / t) -
        Real.log (1 + Real.tanh a * Real.tanh b' / t) -
      Real.log (1 + Real.tanh a' * Real.tanh b / t) +
        Real.log (1 + Real.tanh a * Real.tanh b / t)| ≤
      t⁻¹ * |a' - a| * |b' - b| := by
  refine (abs_log_one_add_mul_div_second_difference_le ht (Real.tanh_nonneg_iff.2 ha)
    (Real.tanh_nonneg_iff.2 ha') (Real.tanh_nonneg_iff.2 hb) (Real.tanh_nonneg_iff.2 hb')).trans ?_
  have h1 := Real.abs_tanh_sub_tanh_le a' a
  have h2 := Real.abs_tanh_sub_tanh_le b' b
  have : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  calc t⁻¹ * |Real.tanh a' - Real.tanh a| * |Real.tanh b' - Real.tanh b|
      ≤ t⁻¹ * |a' - a| * |b' - b| :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 this) h2 (abs_nonneg _) (by positivity)

/-- For `a, b ≥ 0` and `t > 0`, `|log (1 + tanh a * tanh b / t)| ≤ log (1 + t⁻¹)`. -/
theorem abs_log_one_add_tanh_mul_tanh_div_le_log {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1 + Real.tanh a * Real.tanh b / t)| ≤ Real.log (1 + t⁻¹) := by
  have h1 : 0 ≤ Real.tanh a * Real.tanh b / t :=
    div_nonneg (mul_nonneg (Real.tanh_nonneg_iff.2 ha) (Real.tanh_nonneg_iff.2 hb)) ht.le
  have h2 : Real.tanh a * Real.tanh b / t ≤ t⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 ht.le) (by
      nlinarith [(abs_lt.1 (Real.abs_tanh_lt_one a)).2, (abs_lt.1 (Real.abs_tanh_lt_one b)).2,
        Real.tanh_nonneg_iff.2 ha, Real.tanh_nonneg_iff.2 hb])
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact Real.log_le_log (by linarith) (by linarith)

/-- For `a, b ≥ 0` and `t > 0`, `|log (1 + tanh a * tanh b / t)| ≤ t⁻¹`. -/
theorem abs_log_one_add_tanh_mul_tanh_div_le {t a b : ℝ} (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1 + Real.tanh a * Real.tanh b / t)| ≤ t⁻¹ :=
  (abs_log_one_add_tanh_mul_tanh_div_le_log ht ha hb).trans
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + t⁻¹)])

end Real
