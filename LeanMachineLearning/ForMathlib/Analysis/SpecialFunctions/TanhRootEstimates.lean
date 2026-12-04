/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhFixedPoint

/-!
# Estimates for the positive root of `m = tanh (β m + h)`

Talagrand, Section 4.2, Lemma 4.2.5. Only the scalar equation `m = tanh (β m + h)` and the order
properties of `tanh` are used.

* `Real.one_sub_tanh_sq_le_four_mul_exp_neg`: `1 - tanh y ^ 2 ≤ 4 exp (-2 y)`.
* `Real.le_of_tanh_root_of_le`: positive roots increase with `β` and `h` (4.39).
* `Real.mul_one_sub_sq_le_four_mul_mul_exp_neg_of_root` and
  `Real.mul_one_sub_sq_le_of_root`: `β (1 - m ^ 2)` is exponentially small in `β` (4.37).
* `Real.one_sub_tanh_sq_le_of_abs_lt`: `1 - tanh (β (m + x) + h) ^ 2 ≤ 1 - m ^ 2 + 2 β c m ^ 2`
  for `|x| < c m` (4.46).
* `Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_tanh_sq` and
  `Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root`: the lower bound of (4.38).
-/

@[expose] public section

open Set

namespace Real

/-- `1 - tanh² y = cosh⁻² y ≤ 4 exp (-2 y)`, for every real `y`. -/
theorem one_sub_tanh_sq_le_four_mul_exp_neg (y : ℝ) :
    1 - Real.tanh y ^ 2 ≤ 4 * Real.exp (-(2 * y)) := by
  rw [one_sub_tanh_sq_eq_inv_cosh_sq]
  have hc : Real.exp y / 2 ≤ Real.cosh y := by
    rw [Real.cosh_eq]
    have := (Real.exp_pos (-y)).le
    linarith
  have hpos : 0 < Real.exp y / 2 := by positivity
  have h1 : (Real.cosh y)⁻¹ ≤ (Real.exp y / 2)⁻¹ := inv_anti₀ hpos hc
  have h2 : (Real.exp y / 2)⁻¹ = 2 * Real.exp (-y) := by
    rw [Real.exp_neg]; field_simp
  calc ((Real.cosh y)⁻¹) ^ 2 ≤ (2 * Real.exp (-y)) ^ 2 := by
        rw [← h2]; exact pow_le_pow_left₀ (inv_nonneg.2 (Real.cosh_pos y).le) h1 2
    _ = 4 * Real.exp (-(2 * y)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; norm_num

/-- **Monotonicity of the positive root in `(β, h)` (4.39).** If `m` and `m'` are positive roots
of `m = tanh (β m + h)` and `m' = tanh (β' m' + h')` with `0 < β ≤ β'` and `0 ≤ h ≤ h'`, then
`m ≤ m'`. -/
theorem le_of_tanh_root_of_le {β β' h h' m m' : ℝ} (hβ : 0 < β) (hββ' : β ≤ β') (hh : 0 ≤ h)
    (hhh' : h ≤ h') (hm : 0 < m) (hm' : 0 < m') (hroot : Real.tanh (β * m + h) = m)
    (hroot' : Real.tanh (β' * m' + h') = m') : m ≤ m' := by
  by_contra hlt
  rw [not_le] at hlt
  have hneg := tanh_mul_add_sub_self_neg_of_root_lt (hβ.trans_le hββ') (hh.trans hhh') hm' hroot'
    hlt
  have hmono : Real.tanh (β * m + h) ≤ Real.tanh (β' * m + h') :=
    Real.monotone_tanh (by nlinarith)
  linarith

/-- **(4.37), first form.** For `β ≥ 2`, `h ≥ 0`, and a positive root `m₂` of `m = tanh (2 m)`,
every positive root `m` of `m = tanh (β m + h)` satisfies
`β (1 - m²) ≤ 4 β exp (-2 β m₂)`. -/
theorem mul_one_sub_sq_le_four_mul_mul_exp_neg_of_root {β h m m₂ : ℝ} (hβ : 2 ≤ β) (hh : 0 ≤ h)
    (hm₂ : 0 < m₂) (hroot₂ : Real.tanh (2 * m₂ + 0) = m₂) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) :
    β * (1 - m ^ 2) ≤ 4 * β * Real.exp (-(2 * β * m₂)) := by
  have hβ0 : 0 < β := by linarith
  have hge : m₂ ≤ m := le_of_tanh_root_of_le (by norm_num) hβ le_rfl hh hm₂ hm hroot₂ hroot
  have hb := one_sub_tanh_sq_le_four_mul_exp_neg (β * m + h)
  rw [hroot] at hb
  have hexp : Real.exp (-(2 * (β * m + h))) ≤ Real.exp (-(2 * β * m₂)) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc β * (1 - m ^ 2) ≤ β * (4 * Real.exp (-(2 * (β * m + h)))) :=
        mul_le_mul_of_nonneg_left hb hβ0.le
    _ ≤ β * (4 * Real.exp (-(2 * β * m₂))) := by gcongr
    _ = 4 * β * Real.exp (-(2 * β * m₂)) := by ring

/-- **(4.37), absorbed form.** The polynomial factor `β` is absorbed by the exponential:
`β (1 - m²) ≤ 4 / (e m₂) * exp (-β m₂)` with the same hypotheses. -/
theorem mul_one_sub_sq_le_of_root {β h m m₂ : ℝ} (hβ : 2 ≤ β) (hh : 0 ≤ h) (hm₂ : 0 < m₂)
    (hroot₂ : Real.tanh (2 * m₂ + 0) = m₂) (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) :
    β * (1 - m ^ 2) ≤ 4 / (Real.exp 1 * m₂) * Real.exp (-(β * m₂)) := by
  refine (mul_one_sub_sq_le_four_mul_mul_exp_neg_of_root hβ hh hm₂ hroot₂ hm hroot).trans ?_
  set x := β * m₂ with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : x * Real.exp (-x) ≤ Real.exp (-1) := by
    have := Real.add_one_le_exp (x - 1)
    have h2 : x * Real.exp (-x) = x / Real.exp x := by rw [Real.exp_neg]; ring
    rw [h2, Real.exp_neg, div_le_iff₀ (Real.exp_pos x)]
    have h3 : Real.exp (x - 1) = Real.exp x * (Real.exp 1)⁻¹ := by
      rw [Real.exp_sub, div_eq_mul_inv]
    rw [h3] at this
    nlinarith [Real.exp_pos 1, Real.exp_pos x, inv_mul_cancel₀ (Real.exp_pos 1).ne']
  have e2 : Real.exp (-(2 * β * m₂)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; rw [hx]; ring
  have hβ' : 4 * β * Real.exp (-(2 * β * m₂)) =
      4 / m₂ * (x * Real.exp (-x)) * Real.exp (-x) := by
    rw [e2, hx]; field_simp
  rw [hβ']
  calc 4 / m₂ * (x * Real.exp (-x)) * Real.exp (-x)
      ≤ 4 / m₂ * Real.exp (-1) * Real.exp (-x) := by gcongr
    _ = 4 / (Real.exp 1 * m₂) * Real.exp (-x) := by
        rw [Real.exp_neg]; field_simp

/-- The function `tanh y - (2/3) tanh³ y - y (1 - tanh² y)` has derivative
`2 tanh y (1 - tanh² y) (y - tanh y)`. -/
private theorem hasDerivAt_tanh_sub_cube_sub_mul (y : ℝ) :
    HasDerivAt (fun y => Real.tanh y - 2 / 3 * Real.tanh y ^ 3 - y * (1 - Real.tanh y ^ 2))
      (2 * Real.tanh y * (1 - Real.tanh y ^ 2) * (y - Real.tanh y)) y := by
  have h1 := hasDerivAt_tanh y
  have h3 := h1.pow 3
  have h2 := hasDerivAt_tanh_sq y
  have h4 := (hasDerivAt_id y).mul ((hasDerivAt_const y (1 : ℝ)).sub h2)
  convert (h1.sub (h3.const_mul (2 / 3))).sub h4 using 1
  · funext t
    simp [Pi.pow_apply]
  · simp
    ring

/-- **Lower bound of (4.38).** If `y > 0` and `β tanh y ≤ y` (for instance `y = β m + h` with
`m = tanh y` and `h ≥ 0`), then `(2/3) tanh² y ≤ 1 - β (1 - tanh² y)`. -/
theorem two_thirds_mul_sq_le_one_sub_mul_one_sub_tanh_sq {β y : ℝ} (hy : 0 < y)
    (hβ : β * Real.tanh y ≤ y) :
    2 / 3 * Real.tanh y ^ 2 ≤ 1 - β * (1 - Real.tanh y ^ 2) := by
  have hmono : MonotoneOn
      (fun y => Real.tanh y - 2 / 3 * Real.tanh y ^ 3 - y * (1 - Real.tanh y ^ 2)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t =>
        (hasDerivAt_tanh_sub_cube_sub_mul t).continuousAt).continuousOn
      (fun t _ => (hasDerivAt_tanh_sub_cube_sub_mul t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have hT : 0 < Real.tanh t := by simpa using strictMono_tanh ht
    have hq : 0 ≤ 1 - Real.tanh t ^ 2 := by linarith [Real.tanh_sq_lt_one t]
    have := (abs_le.1 (abs_tanh_le_abs t)).2
    rw [abs_of_pos (mem_Ioi.1 ht)] at this
    exact mul_nonneg (by positivity) (by linarith)
  have hk := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy.le) hy.le
  simp only [Real.tanh_zero] at hk
  have hT : 0 < Real.tanh y := by simpa using strictMono_tanh hy
  have hq : 0 ≤ 1 - Real.tanh y ^ 2 := by linarith [Real.tanh_sq_lt_one y]
  have key : y * (1 - Real.tanh y ^ 2) ≤ Real.tanh y - 2 / 3 * Real.tanh y ^ 3 := by
    linarith
  have : Real.tanh y * (β * (1 - Real.tanh y ^ 2)) ≤
      Real.tanh y * (1 - 2 / 3 * Real.tanh y ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hβ hq]
  have := le_of_mul_le_mul_left this hT
  linarith

/-- **(4.38) for a root.** For `β > 0`, `h ≥ 0` and a positive root `m = tanh (β m + h)`,
`(2/3) m² ≤ 1 - β (1 - m²)`. The upper bound `1 - β (1 - m²) ≤ m²` for `β ≥ 1` is the linear
estimate `β (1 - m²) ≥ 1 - m²` and needs no lemma. -/
theorem two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) :
    2 / 3 * m ^ 2 ≤ 1 - β * (1 - m ^ 2) := by
  have := two_thirds_mul_sq_le_one_sub_mul_one_sub_tanh_sq (β := β) (y := β * m + h)
    (by positivity) (by rw [hroot]; linarith)
  rwa [hroot] at this

/-- **(4.37) with a universal constant.** There is `L > 0` such that every positive root `m` of
`m = tanh (β m + h)` with `β ≥ 2` and `h ≥ 0` satisfies `β (1 - m²) ≤ L exp (-β / L)`. -/
theorem exists_mul_one_sub_sq_le_mul_exp_neg :
    ∃ L : ℝ, 0 < L ∧ ∀ β h m : ℝ, 2 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      β * (1 - m ^ 2) ≤ L * Real.exp (-(β / L)) := by
  obtain ⟨m₂, hm₂, -, hroot₂⟩ := exists_pos_tanh_mul_add_eq_self (β := 2) (h := 0)
    (Or.inr ⟨rfl, by norm_num⟩)
  have hroot₂' : Real.tanh (2 * m₂ + 0) = m₂ := hroot₂
  have hc : 0 < 4 / (Real.exp 1 * m₂) := by positivity
  have hL : 0 < max (4 / (Real.exp 1 * m₂)) (1 / m₂) := lt_max_of_lt_left hc
  refine ⟨max (4 / (Real.exp 1 * m₂)) (1 / m₂), hL, fun β h m hβ hh hm hroot => ?_⟩
  refine (mul_one_sub_sq_le_of_root hβ hh hm₂ hroot₂' hm hroot).trans ?_
  gcongr
  · exact le_max_left _ _
  · rw [div_le_iff₀ hL]
    have := le_max_right (4 / (Real.exp 1 * m₂)) (1 / m₂)
    have h2 : 1 ≤ m₂ * max (4 / (Real.exp 1 * m₂)) (1 / m₂) := by
      calc (1 : ℝ) = m₂ * (1 / m₂) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith

/-- **(4.46) near the root.** If `m = tanh (β m + h)`, `m > 0`, `β > 0`, `h ≥ 0`, `0 ≤ c ≤ 1` and
`|x| < c m`, then `1 - tanh (β (m + x) + h) ^ 2 ≤ 1 - m ^ 2 + 2 β c m ^ 2`. -/
theorem one_sub_tanh_sq_le_of_abs_lt {β h m x c : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (hc : c ≤ 1) (hx : |x| < c * m) :
    1 - Real.tanh (β * (m + x) + h) ^ 2 ≤ 1 - m ^ 2 + 2 * β * c * m ^ 2 := by
  have hcm : 0 < c * m := lt_of_le_of_lt (abs_nonneg x) hx
  have hc0 : 0 < c := by
    by_contra hneg
    exact hcm.not_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hm.le)
  have hδ : 0 ≤ 2 * β * c * m ^ 2 := by positivity
  rcases le_or_gt 0 x with hx0 | hx0
  · have h1 : m ≤ Real.tanh (β * (m + x) + h) := by
      rw [← hroot]
      exact monotone_tanh (by nlinarith)
    nlinarith
  · have hxm : -x < c * m := by rwa [abs_of_neg hx0] at hx
    have hy1 : 0 ≤ β * (m + x) + h := by nlinarith [mul_pos hβ hcm, mul_nonneg hβ.le hm.le]
    have ht0 : 0 ≤ Real.tanh (β * (m + x) + h) := by
      rw [← Real.tanh_zero]; exact monotone_tanh hy1
    have ht1 : Real.tanh (β * (m + x) + h) ≤ m := by
      rw [← hroot]; exact monotone_tanh (by nlinarith)
    have h2 := abs_tanh_sub_tanh_le (β * m + h) (β * (m + x) + h)
    rw [hroot, abs_of_nonneg (by linarith)] at h2
    have h3 : β * m + h - (β * (m + x) + h) = β * -x := by ring
    rw [h3, abs_of_nonneg (by nlinarith)] at h2
    have h4 : m - Real.tanh (β * (m + x) + h) ≤ β * c * m := by
      nlinarith [mul_lt_mul_of_pos_left hxm hβ]
    nlinarith [mul_nonneg hm.le ht0]

end Real
