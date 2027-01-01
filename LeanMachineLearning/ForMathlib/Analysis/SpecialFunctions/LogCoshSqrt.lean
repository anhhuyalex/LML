/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhRootEstimates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregman

/-!
# The function `x ↦ log cosh (β √x + h)`

Talagrand, Section 4.3, Lemma 4.3.5 and the scalar part of Lemma 4.3.7. Write
`φ x = log cosh (β √x + h)` and `y = β √x + h`.

* `Real.hasDerivAt_log_cosh_mul_sqrt_add`, `Real.hasDerivAt_deriv_log_cosh_mul_sqrt_add`: the first
  and second derivative of `φ` on `x > 0`.
* `Real.concaveOn_log_cosh_mul_sqrt_add`, `Real.strictConcaveOn_log_cosh_mul_sqrt_add`: `φ` is
  concave on `[0, ∞)` (4.72), and strictly concave for `β > 0`.
* `Real.log_cosh_le_add_tanh_div_mul`: the quadratic upper bound of `log cosh` that touches it at
  `±y`.
* `Real.second_deriv_log_cosh_mul_sqrt_add_le`: `φ'' ≤ -β / 256` on `(0, 2]` for `β ≥ 1` (4.73).
* `Real.log_cosh_mul_sqrt_add_le_of_root`: for a root `m = tanh (β m + h)`,
  `φ x ≤ b + β x / 2 - (β / 512) min 1 ((x - m ^ 2) ^ 2)` with
  `b = log cosh (β m + h) - β m ^ 2 / 2` (4.81)--(4.82).
-/

@[expose] public section

open Set

namespace Real

/-- `y (1 - tanh y ^ 2) + (2 / 3) tanh y ^ 3 ≤ tanh y` for `y ≥ 0`. -/
theorem mul_one_sub_tanh_sq_add_le_tanh {y : ℝ} (hy : 0 ≤ y) :
    y * (1 - Real.tanh y ^ 2) + 2 / 3 * Real.tanh y ^ 3 ≤ Real.tanh y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · have ht : 0 < Real.tanh y := by
      rw [← Real.tanh_zero]; exact tanh_strictMono hy
    have := two_thirds_mul_sq_le_one_sub_mul_one_sub_tanh_sq (β := y / Real.tanh y) hy
      (by rw [div_mul_cancel₀ _ ht.ne'])
    have h2 := mul_le_mul_of_nonneg_left this ht.le
    have h3 : Real.tanh y * (y / Real.tanh y) = y := by field_simp
    nlinarith

/-- First derivative of `x ↦ log cosh (β √x + h)` at `x > 0`. -/
theorem hasDerivAt_log_cosh_mul_sqrt_add {β h x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => Real.log (Real.cosh (β * Real.sqrt x + h)))
      (β * Real.tanh (β * Real.sqrt x + h) / (2 * Real.sqrt x)) x := by
  have h1 : HasDerivAt (fun x => β * Real.sqrt x + h) (β * (1 / (2 * Real.sqrt x))) x :=
    ((hasDerivAt_sqrt hx.ne').const_mul β).add_const h
  refine ((hasDerivAt_log_cosh (β * Real.sqrt x + h)).comp x h1).congr_deriv ?_
  ring

/-- Second derivative of `x ↦ log cosh (β √x + h)` at `x > 0`, in terms of `t = tanh y`. -/
theorem hasDerivAt_deriv_log_cosh_mul_sqrt_add {β h x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => β * Real.tanh (β * Real.sqrt x + h) / (2 * Real.sqrt x))
      (β * (β * Real.sqrt x * (1 - Real.tanh (β * Real.sqrt x + h) ^ 2) -
        Real.tanh (β * Real.sqrt x + h)) / (4 * Real.sqrt x ^ 3)) x := by
  have h1 : HasDerivAt (fun x => β * Real.sqrt x + h) (β * (1 / (2 * Real.sqrt x))) x :=
    ((hasDerivAt_sqrt hx.ne').const_mul β).add_const h
  have h2 := ((hasDerivAt_tanh_one_sub_sq (β * Real.sqrt x + h)).comp x h1).const_mul β
  have h3 := (hasDerivAt_sqrt hx.ne').const_mul 2
  refine (h2.div h3 (by positivity)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Sign of the second derivative of `φ` for `β, h ≥ 0`. -/
theorem mul_mul_sqrt_sub_tanh_le {β h x : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (hx : 0 < x) :
    β * Real.sqrt x * (1 - Real.tanh (β * Real.sqrt x + h) ^ 2) -
        Real.tanh (β * Real.sqrt x + h) ≤
      -(2 / 3 * Real.tanh (β * Real.sqrt x + h) ^ 3) := by
  have hy : 0 ≤ β * Real.sqrt x + h := by positivity
  have h1 := mul_one_sub_tanh_sq_add_le_tanh hy
  have h2 : 0 ≤ 1 - Real.tanh (β * Real.sqrt x + h) ^ 2 := by
    rw [Real.one_sub_tanh_sq]; positivity
  nlinarith [mul_le_mul_of_nonneg_right (show β * Real.sqrt x ≤ β * Real.sqrt x + h by linarith) h2]

/-- `s / 3 ≤ tanh s` for `0 ≤ s` with `s ^ 2 ≤ 2`. -/
theorem div_three_le_tanh {s : ℝ} (hs : 0 ≤ s) (hs2 : s ^ 2 ≤ 2) : s / 3 ≤ Real.tanh s := by
  have hc : Real.cosh s ≤ 3 := by
    refine (Real.cosh_le_exp_half_sq s).trans ?_
    have h1 : Real.exp (s ^ 2 / 2) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_one_lt_d9]
  rw [Real.tanh_eq_sinh_div_cosh]
  calc s / 3 ≤ s / Real.cosh s := div_le_div_of_nonneg_left hs (Real.cosh_pos s) hc
    _ ≤ Real.sinh s / Real.cosh s :=
        div_le_div_of_nonneg_right (Real.self_le_sinh_iff.2 hs) (Real.cosh_pos s).le

/-- `x ↦ log cosh (β √x + h)` is continuous on `ℝ`. -/
theorem continuous_log_cosh_mul_sqrt_add {β h : ℝ} :
    Continuous fun x : ℝ => Real.log (Real.cosh (β * Real.sqrt x + h)) :=
  by fun_prop

/-- **(4.72), strict form:** the function `x ↦ log cosh (β √x + h)` is strictly concave on `[0, ∞)`
for `β > 0` and `h ≥ 0`. -/
theorem strictConcaveOn_log_cosh_mul_sqrt_add {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    StrictConcaveOn ℝ (Ici 0) fun x => Real.log (Real.cosh (β * Real.sqrt x + h)) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0)
    continuous_log_cosh_mul_sqrt_add.continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have ht : 0 < Real.tanh (β * Real.sqrt x + h) := Real.tanh_pos_iff.2 (by positivity)
  have e := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
    (hasDerivAt_log_cosh_mul_sqrt_add (β := β) (h := h) hy).deriv)
  rw [Function.iterate_succ_apply, Function.iterate_one, e,
    (hasDerivAt_deriv_log_cosh_mul_sqrt_add hx).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ
    ((mul_mul_sqrt_sub_tanh_le hβ.le hh hx).trans_lt (neg_neg_of_pos (by positivity))))
    (by positivity)

/-- **(4.72)** The function `x ↦ log cosh (β √x + h)` is concave on `[0, ∞)` for `β, h ≥ 0`. -/
theorem concaveOn_log_cosh_mul_sqrt_add {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    ConcaveOn ℝ (Ici 0) fun x => Real.log (Real.cosh (β * Real.sqrt x + h)) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simpa using concaveOn_const _ (convex_Ici 0)
  · exact (strictConcaveOn_log_cosh_mul_sqrt_add hβ hh).concaveOn

/-- **(4.73)** For `β ≥ 1`, `h ≥ 0` and `0 < x ≤ 2`, the second derivative of
`x ↦ log cosh (β √x + h)` is at most `-β / 256`. -/
theorem second_deriv_log_cosh_mul_sqrt_add_le {β h x : ℝ} (hβ : 1 ≤ β) (hh : 0 ≤ h)
    (hx : 0 < x) (hx2 : x ≤ 2) :
    β * (β * Real.sqrt x * (1 - Real.tanh (β * Real.sqrt x + h) ^ 2) -
        Real.tanh (β * Real.sqrt x + h)) / (4 * Real.sqrt x ^ 3) ≤ -(β / 256) := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs2 : Real.sqrt x ^ 2 ≤ 2 := by rwa [Real.sq_sqrt hx.le]
  have hsy : Real.sqrt x ≤ β * Real.sqrt x + h := by nlinarith
  have ht : Real.sqrt x / 3 ≤ Real.tanh (β * Real.sqrt x + h) :=
    (div_three_le_tanh hs.le hs2).trans (tanh_strictMono.monotone hsy)
  have h3 : (Real.sqrt x / 3) ^ 3 ≤ Real.tanh (β * Real.sqrt x + h) ^ 3 :=
    pow_le_pow_left₀ (by positivity) ht 3
  have hN := mul_mul_sqrt_sub_tanh_le (by linarith : (0 : ℝ) ≤ β) hh hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ β) (pow_pos hs 3).le,
    mul_le_mul_of_nonneg_left (hN.trans (neg_le_neg (mul_le_mul_of_nonneg_left h3
      (by norm_num : (0 : ℝ) ≤ 2 / 3)))) (by linarith : (0 : ℝ) ≤ β)]

/-- `φ + (β / 256 / 2) x ^ 2` is concave on `[0, 2]` for `β ≥ 1`, `h ≥ 0`: this is (4.73). -/
theorem concaveOn_log_cosh_mul_sqrt_add_add_sq {β h : ℝ} (hβ : 1 ≤ β) (hh : 0 ≤ h) :
    ConcaveOn ℝ (Icc 0 2) fun x =>
      Real.log (Real.cosh (β * Real.sqrt x + h)) + β / 256 / 2 * x ^ 2 := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 2)
    (f' := fun x => β * Real.tanh (β * Real.sqrt x + h) / (2 * Real.sqrt x) + β / 256 * x)
    (f'' := fun x =>
      β * (β * Real.sqrt x * (1 - Real.tanh (β * Real.sqrt x + h) ^ 2) -
        Real.tanh (β * Real.sqrt x + h)) / (4 * Real.sqrt x ^ 3) + β / 256)
    (continuous_log_cosh_mul_sqrt_add.add (by fun_prop)).continuousOn ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    have := (hasDerivAt_log_cosh_mul_sqrt_add (β := β) (h := h) hx.1).add
      (((hasDerivAt_pow 2 x).const_mul (β / 256 / 2)))
    exact (this.congr_deriv (by simp; ring)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact ((hasDerivAt_deriv_log_cosh_mul_sqrt_add (β := β) (h := h) hx.1).add
      ((hasDerivAt_id x).const_mul (β / 256))).congr_deriv (by simp) |>.hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    linarith [second_deriv_log_cosh_mul_sqrt_add_le hβ hh hx.1 hx.2.le]

/-- **(4.81)--(4.82)** If `m > 0` solves `m = tanh (β m + h)`, `β ≥ 1`, `h ≥ 0`, then for all
`x ≥ 0`,
`log cosh (β √x + h) ≤ b + β x / 2 - (β / 512) min 1 ((x - m ^ 2) ^ 2)`,
where `b = log cosh (β m + h) - β m ^ 2 / 2`. -/
theorem log_cosh_mul_sqrt_add_le_of_root {β h m x : ℝ} (hβ : 1 ≤ β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (hx : 0 ≤ x) :
    Real.log (Real.cosh (β * Real.sqrt x + h)) ≤ Real.log (Real.cosh (β * m + h)) -
      β * m ^ 2 / 2 + β * x / 2 - β / 512 * min 1 ((x - m ^ 2) ^ 2) := by
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hm2 : 0 < m ^ 2 := by positivity
  have hsq : Real.sqrt (m ^ 2) = m := Real.sqrt_sq hm.le
  have hd := hasDerivAt_log_cosh_mul_sqrt_add (β := β) (h := h) hm2
  rw [hsq, hroot] at hd
  have hq := (concaveOn_log_cosh_mul_sqrt_add_add_sq hβ hh).subset
    (Icc_subset_Icc_right (by nlinarith : m ^ 2 + 1 ≤ 2)) (convex_Icc 0 (m ^ 2 + 1))
  have key := le_add_mul_sub_sub_min_of_concaveOn_add_sq (κ := β / 256) (by linarith) hm2
    (by nlinarith) (concaveOn_log_cosh_mul_sqrt_add (by linarith) hh) hq hd hx
  rw [hsq] at key
  have h2 : β * m / (2 * m) = β / 2 := by field_simp
  rw [h2] at key
  nlinarith

/-- For `β, h ≥ 0`, `log cosh (β p + h) ≤ log cosh (β √(p ^ 2) + h)`: the sign of `p` only
decreases the value (evenness and monotonicity of `cosh` on `[0, ∞)`). -/
theorem log_cosh_mul_add_le_log_cosh_mul_sqrt_sq_add {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (p : ℝ) :
    Real.log (Real.cosh (β * p + h)) ≤ Real.log (Real.cosh (β * Real.sqrt (p ^ 2) + h)) := by
  refine Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.2 ?_)
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ β * |p| + h)]
  calc |β * p + h| ≤ |β * p| + |h| := abs_add_le _ _
    _ = β * |p| + h := by rw [abs_mul, abs_of_nonneg hβ, abs_of_nonneg hh]

/-- `x ↦ log cosh (β √x + h)` is monotone on `[0, ∞)` for `β, h ≥ 0`. -/
theorem monotoneOn_log_cosh_mul_sqrt_add {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    MonotoneOn (fun x : ℝ => Real.log (Real.cosh (β * Real.sqrt x + h))) (Ici 0) :=
  fun _ _ _ _ hxy => Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith [Real.sqrt_le_sqrt hxy]))

/-- **Jensen step (4.74).** For `β, h ≥ 0` and finitely many reals `p i`,
`∑ i, log cosh (β p i + h) ≤ N log cosh (β √(N⁻¹ ∑ i, p i ^ 2) + h)`, `N = card ι` (for an
empty `ι` both sides are `0`). -/
theorem sum_log_cosh_mul_add_le_mul_log_cosh_mul_sqrt_add {ι : Type*} [Fintype ι] {β h : ℝ}
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (p : ι → ℝ) :
    ∑ i, Real.log (Real.cosh (β * p i + h)) ≤
      Fintype.card ι *
        Real.log (Real.cosh (β * Real.sqrt ((Fintype.card ι : ℝ)⁻¹ * ∑ i, p i ^ 2) + h)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hN
  · have := Fintype.card_eq_zero_iff.1 h0
    simp
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hJ := (concaveOn_log_cosh_mul_sqrt_add hβ hh).le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (p := fun i => p i ^ 2)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, hNr.ne'])
    (fun i _ => mem_Ici.2 (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have h1 : ∑ i, Real.log (Real.cosh (β * p i + h)) ≤
      ∑ i, Real.log (Real.cosh (β * Real.sqrt (p i ^ 2) + h)) :=
    Finset.sum_le_sum fun i _ => log_cosh_mul_add_le_log_cosh_mul_sqrt_sq_add hβ hh _
  calc _ ≤ _ := h1
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hJ hNr.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul] at this

/-- **The quadratic upper bound of `log cosh`**: the tangent line of the concave function
`s ↦ log cosh √s` at `s = y ^ 2`. -/
theorem log_cosh_le_add_tanh_div_mul {y : ℝ} (hy : 0 < y) (x : ℝ) :
    log (cosh x) ≤ log (cosh y) + tanh y / (2 * y) * (x ^ 2 - y ^ 2) := by
  have hd := hasDerivAt_log_cosh_mul_sqrt_add (β := 1) (h := 0) (sq_pos_of_pos hy)
  have h := (concaveOn_log_cosh_mul_sqrt_add (β := 1) (h := 0) zero_le_one le_rfl).neg
    |>.bregmanDiv_nonneg (u := x ^ 2) (v := y ^ 2) (sq_nonneg x) (sq_nonneg y)
      hd.neg.differentiableAt
  have h' := hd.neg.bregmanDiv_eq (x ^ 2)
  simp only [Pi.neg_def, one_mul, add_zero, sqrt_sq_eq_abs, cosh_abs, abs_of_pos hy] at h h'
  linarith

end Real
