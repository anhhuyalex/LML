/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh

/-!
# The residual `tanh (β t + h) - t` and its positive root

For `β > 0` and `h ≥ 0` the residual `g t = tanh (β t + h) - t` is strictly concave on `[0, ∞)`
with `g 0 ≥ 0`; for `β ≤ 0` it is strictly decreasing on `ℝ`. Hence, for `h ≥ 0` and any `β`, a
positive root `m` of `g` (a solution of `m = tanh (β m + h)`) is the only positive root, `g > 0`
on `(0, m)`, `g < 0` on `(m, ∞)` and `g' m < 0`.
This is the scalar calculus behind the Curie--Weiss fixed point equation
(Talagrand, Section 4.1, (4.9), (4.16), (4.26)).
-/

@[expose] public section

open Set

namespace Real

/-- The residual `t ↦ tanh (β t + h) - t` has derivative `β (1 - tanh² (β t + h)) - 1`. -/
theorem hasDerivAt_tanh_mul_add_sub_self (β h t : ℝ) :
    HasDerivAt (fun t => Real.tanh (β * t + h) - t)
      (β * (1 - Real.tanh (β * t + h) ^ 2) - 1) t := by
  have h1 : HasDerivAt (fun t => β * t + h) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).add_const h
  have h2 := (Real.hasDerivAt_tanh (β * t + h)).comp t h1
  exact (h2.sub (hasDerivAt_id t)).congr_deriv (by ring)

/-- The derivative of the residual is strictly decreasing on `[0, ∞)` when `β > 0`, `h ≥ 0`. -/
theorem strictAntiOn_deriv_tanh_mul_add_sub_self {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    StrictAntiOn (fun t => β * (1 - Real.tanh (β * t + h) ^ 2) - 1) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ β * x + h := by have : (0:ℝ) ≤ x := hx; positivity
  have h1 : Real.tanh (β * x + h) < Real.tanh (β * y + h) :=
    strictMono_tanh (by nlinarith)
  have h0 : 0 ≤ Real.tanh (β * x + h) := by
    simpa using strictMono_tanh.monotone hx0
  have h2 : Real.tanh (β * x + h) ^ 2 < Real.tanh (β * y + h) ^ 2 := by nlinarith
  change β * (1 - Real.tanh (β * y + h) ^ 2) - 1 < β * (1 - Real.tanh (β * x + h) ^ 2) - 1
  nlinarith [mul_pos hβ (sub_pos.2 h2)]

/-- The residual `t ↦ tanh (β t + h) - t` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_tanh_mul_add_sub_self {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    StrictConcaveOn ℝ (Ici 0) (fun t => Real.tanh (β * t + h) - t) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · exact (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_tanh_mul_add_sub_self β h t).continuousAt).continuousOn
  · rw [interior_Ici]
    refine (strictAntiOn_deriv_tanh_mul_add_sub_self hβ hh).mono Ioi_subset_Ici_self |>.congr ?_
    intro x _
    exact ((hasDerivAt_tanh_mul_add_sub_self β h x).deriv).symm


/-- For `β ≤ 0` the residual `t ↦ tanh (β t + h) - t` is strictly decreasing on all of `ℝ`. -/
theorem strictAnti_tanh_mul_add_sub_self_of_nonpos {β : ℝ} (hβ : β ≤ 0) (h : ℝ) :
    StrictAnti (fun t => Real.tanh (β * t + h) - t) := fun a b hab => by
  have : Real.tanh (β * b + h) ≤ Real.tanh (β * a + h) :=
    strictMono_tanh.monotone (by nlinarith)
  dsimp only
  linarith

section Root

variable {β h m : ℝ}

/-- The residual is positive strictly between `0` and a positive root (`h ≥ 0`, any `β`: for
`β ≤ 0` the residual is strictly decreasing). -/
theorem tanh_mul_add_sub_self_pos_of_lt_of_root (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) {z : ℝ} (hz : 0 < z) (hzm : z < m) :
    0 < Real.tanh (β * z + h) - z := by
  rcases le_or_gt β 0 with hβ | hβ
  · simpa [hroot] using strictAnti_tanh_mul_add_sub_self_of_nonpos hβ h hzm
  have hc := strictConcaveOn_tanh_mul_add_sub_self hβ hh
  have hg0 : 0 ≤ Real.tanh h - 0 := by
    simpa using strictMono_tanh.monotone hh
  have key := hc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hm.le) hm.ne
    (show 0 < 1 - z / m by rw [sub_pos, div_lt_one hm]; exact hzm)
    (div_pos hz hm) (show 1 - z / m + z / m = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, hroot, sub_self, mul_zero, add_zero] at key
  rw [show z / m * m = z by field_simp] at key
  have : 0 ≤ (1 - z / m) * (Real.tanh h - 0) :=
    mul_nonneg (by rw [sub_nonneg, div_le_one hm]; exact hzm.le) hg0
  linarith

/-- The residual is negative to the right of a positive root (`h ≥ 0`, any `β`). -/
theorem tanh_mul_add_sub_self_neg_of_root_lt (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) {z : ℝ} (hmz : m < z) :
    Real.tanh (β * z + h) - z < 0 := by
  rcases le_or_gt β 0 with hβ | hβ
  · simpa [hroot] using strictAnti_tanh_mul_add_sub_self_of_nonpos hβ h hmz
  by_contra hcon
  rw [not_lt] at hcon
  have hz : 0 < z := hm.trans hmz
  have hc := strictConcaveOn_tanh_mul_add_sub_self hβ hh
  have hg0 : 0 ≤ Real.tanh h - 0 := by
    simpa using strictMono_tanh.monotone hh
  have key := hc.2 (mem_Ici.2 le_rfl) (mem_Ici.2 hz.le) hz.ne
    (show 0 < 1 - m / z by rw [sub_pos, div_lt_one hz]; exact hmz)
    (div_pos hm hz) (show 1 - m / z + m / z = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at key
  rw [show m / z * z = m by field_simp, hroot, sub_self] at key
  have h1 : 0 ≤ (1 - m / z) * (Real.tanh h - 0) :=
    mul_nonneg (by rw [sub_nonneg, div_le_one hz]; exact hmz.le) hg0
  have h2 : 0 ≤ m / z * (Real.tanh (β * z + h) - z) := mul_nonneg (div_pos hm hz).le hcon
  linarith

/-- The derivative of the residual is negative at a positive root, i.e. `β (1 - m²) < 1`
(`h ≥ 0`, any `β`: for `β ≤ 0` the left side is at most `-1`). -/
theorem mul_one_sub_tanh_sq_sub_one_neg_of_root (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) :
    β * (1 - Real.tanh (β * m + h) ^ 2) - 1 < 0 := by
  rcases le_or_gt β 0 with hβ | hβ
  · have h1 : 0 ≤ 1 - Real.tanh (β * m + h) ^ 2 := by
      nlinarith [Real.tanh_lt_one (β * m + h), Real.neg_one_lt_tanh (β * m + h)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hβ h1]
  have hg0 : 0 ≤ Real.tanh h - 0 := by
    simpa using strictMono_tanh.monotone hh
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => Real.tanh (β * t + h) - t)
    (fun t => β * (1 - Real.tanh (β * t + h) ^ 2) - 1) hm
    (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_tanh_mul_add_sub_self β h t).continuousAt).continuousOn
    fun t _ => hasDerivAt_tanh_mul_add_sub_self β h t
  have hle : β * (1 - Real.tanh (β * c + h) ^ 2) - 1 ≤ 0 := by
    rw [hcd, hroot, mul_zero, zero_add, sub_self, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have := strictAntiOn_deriv_tanh_mul_add_sub_self hβ hh (mem_Ici.2 hc.1.le)
    (mem_Ici.2 hm.le) hc.2
  exact lt_of_lt_of_le this hle

/-- With `h = 0`, a positive root of `m = tanh (β m)` forces `β > 1` (no sign assumption on
`β`): since `0 < m < 1`, `β m = artanh m > m`. Simplified using TauCeti's `Real.self_lt_artanh`. -/
theorem one_lt_of_root_of_eq_zero (hm : 0 < m)
    (hroot : Real.tanh (β * m) = m) : 1 < β := by
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one (β * m)
  have hinv : Real.artanh m = β * m :=
    (congrArg Real.artanh hroot.symm).trans (Real.artanh_tanh _)
  have hlt := Real.self_lt_artanh hm hm1
  exact (mul_lt_mul_iff_right₀ hm).1 (by linarith [hlt, hinv])

/-- With `h = 0`, the positive root of `m = tanh (β m)` is unique via strict monotonicity of
`x ↦ artanh x / x` on `(0, 1)`. Adapted from TauCeti's Curie--Weiss mean-field argument. -/
theorem eq_of_tanh_mul_eq_self_of_pos {m m' : ℝ} (hm : 0 < m)
    (hroot : Real.tanh (β * m) = m) (hm' : 0 < m')
    (hroot' : Real.tanh (β * m') = m') : m' = m := by
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one (β * m)
  have hm'1 : m' < 1 := hroot' ▸ Real.tanh_lt_one (β * m')
  have hdiv : Real.artanh m / m = β := by
    rw [div_eq_iff hm.ne', (congrArg Real.artanh hroot.symm).trans (Real.artanh_tanh _)]
  have hdiv' : Real.artanh m' / m' = β := by
    rw [div_eq_iff hm'.ne', (congrArg Real.artanh hroot'.symm).trans (Real.artanh_tanh _)]
  exact Real.strictMonoOn_artanh_div.injOn ⟨hm', hm'1⟩ ⟨hm, hm1⟩ (hdiv'.trans hdiv.symm)

/-- Existence of a positive root of `m = tanh (β m + h)` when `h > 0`, or `h = 0` and `β > 1`. -/
theorem exists_pos_tanh_mul_add_eq_self (hcase : 0 < h ∨ (h = 0 ∧ 1 < β)) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ Real.tanh (β * m + h) = m := by
  have hcont : Continuous fun t : ℝ => Real.tanh (β * t + h) - t :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh_mul_add_sub_self β h t).continuousAt
  have h1 : Real.tanh (β * 1 + h) - 1 < 0 := by linarith [Real.tanh_lt_one (β * 1 + h)]
  -- a point `a ∈ [0, 1)` with positive residual
  obtain ⟨a, ha0, ha1, hapos⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 < Real.tanh (β * a + h) - a := by
    rcases hcase with hpos | ⟨rfl, hβ1⟩
    · exact ⟨0, le_rfl, one_pos, by simpa using strictMono_tanh hpos⟩
    · have hd := hasDerivAt_tanh_mul_add_sub_self β 0 0
      simp only [mul_zero, add_zero, Real.tanh_zero] at hd
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsGT_le_nhdsNE 0)
      obtain ⟨t, ht, ht1⟩ := (((hslope.eventually (lt_mem_nhds (show (0 : ℝ) < β * (1 - 0 ^ 2) - 1
        by nlinarith)))).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
      rw [slope_def_field] at ht
      refine ⟨t, ht1.1.le, ht1.2, ?_⟩
      have := (div_pos_iff_of_pos_right (sub_pos.2 ht1.1)).1 ht
      simpa using this
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc' (ha1.le) hcont.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h1.le, hapos.le⟩)
  refine ⟨m, ?_, ?_, by linarith [hm0]⟩
  · rcases hm.1.eq_or_lt with h | h
    · subst h; simp at hm0; linarith
    · linarith
  · rcases hm.2.eq_or_lt with h | h
    · subst h; linarith
    · exact h

/-- For every `β` and `h` the equation `m = tanh (β m + h)` has a solution in `[-1, 1]`. -/
theorem exists_tanh_mul_add_eq_self (β h : ℝ) : ∃ m : ℝ, Real.tanh (β * m + h) = m := by
  have hcont : Continuous fun t : ℝ => Real.tanh (β * t + h) - t :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_tanh_mul_add_sub_self β h t).continuousAt
  have h1 : Real.tanh (β * 1 + h) - 1 ≤ 0 := by linarith [Real.tanh_lt_one (β * 1 + h)]
  have h2 : 0 ≤ Real.tanh (β * (-1) + h) - (-1) := by
    linarith [Real.neg_one_lt_tanh (β * (-1) + h)]
  obtain ⟨m, -, hm⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨h1, h2⟩)
  exact ⟨m, by linarith [hm]⟩

/-- A positive root of `m = tanh (β m + h)` is the only positive root (`h ≥ 0`, any `β`). -/
theorem eq_of_tanh_mul_add_eq_self_of_pos {m m' : ℝ} (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (hm' : 0 < m')
    (hroot' : Real.tanh (β * m' + h) = m') : m' = m := by
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · have := tanh_mul_add_sub_self_pos_of_lt_of_root hh hm hroot hm' hlt
    linarith
  · exact heq
  · have := tanh_mul_add_sub_self_neg_of_root_lt hh hm hroot hgt
    linarith

/-- **Subcritical roots without field** (Talagrand, Section 4.1, after (4.9)): for `β ≤ 1` the
only solution of `t = tanh (β t)` is `0`. The positive-root obstruction uses TauCeti's
`Real.self_lt_artanh` through `one_lt_of_root_of_eq_zero`. -/
theorem eq_zero_of_tanh_mul_eq_self_of_le_one (hβ : β ≤ 1) {t : ℝ}
    (hroot : Real.tanh (β * t) = t) : t = 0 := by
  have pos : ∀ {s : ℝ}, 0 < s → Real.tanh (β * s) = s → False := fun {s} hs hs' => by
    linarith [one_lt_of_root_of_eq_zero hs hs']
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact (pos (s := -t) (by linarith) (by
      rw [show β * -t = -(β * t) by ring, Real.tanh_neg, hroot])).elim
  · exact ht
  · exact (pos ht hroot).elim

/-- **Roots without field** (Talagrand, Section 4.1, (4.9)): if `m > 0` solves `m = tanh (β m)`
(which forces `β > 1`), the solutions of `t = tanh (β t)` are exactly `-m`, `0` and `m`. -/
theorem eq_neg_or_eq_zero_or_eq_of_tanh_mul_eq_self {m : ℝ} (hm : 0 < m)
    (hroot : Real.tanh (β * m) = m) {t : ℝ} (ht : Real.tanh (β * t) = t) :
    t = -m ∨ t = 0 ∨ t = m := by
  rcases lt_trichotomy t 0 with h0 | h0 | h0
  · refine Or.inl ?_
    have h1 : Real.tanh (β * (-t) + 0) = -t := by
      rw [add_zero, show β * -t = -(β * t) by ring, Real.tanh_neg, ht]
    have := eq_of_tanh_mul_add_eq_self_of_pos (h := 0) le_rfl (by simpa using hm)
      (by simpa using hroot) (by linarith) h1
    linarith
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr (eq_of_tanh_mul_add_eq_self_of_pos (h := 0) le_rfl
      (by simpa using hm) (by simpa using hroot) h0 (by simpa using ht)))

end Root

section Spinodal

/-- **Spinodal points** (Krzakala--Zdeborová, Appendix 1.B; see the errata remark for the printed
formula, which has a wrong first term): for `β > 0` (the book states `β > 1`; for `0 < β < 1`
both sides are impossible, and at `β = 1` the only solution is `x = h = 0`), the fixed-point
equation `x = tanh (β (x + h))` has a double root `x` (the root and the slope condition
`β (1 - x²) = 1`, that is `d/dx tanh (β (x + h)) = 1`) exactly when `x² = 1 - 1/β` and
`h = artanh x / β - x`. -/
theorem tanh_mul_add_eq_and_mul_one_sub_sq_eq_one_iff {β h x : ℝ} (hβ : 0 < β) :
    (Real.tanh (β * (x + h)) = x ∧ β * (1 - x ^ 2) = 1) ↔
      x ^ 2 = 1 - β⁻¹ ∧ h = Real.artanh x / β - x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by field_simp; linarith, ?_⟩
    have h3 : β * (x + h) = Real.artanh x := by
      simpa [Real.artanh_tanh] using congrArg Real.artanh h1
    rw [eq_sub_iff_add_eq, eq_div_iff hβ.ne']
    linarith
  · rintro ⟨h1, h2⟩
    have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := by
      have : x ^ 2 < 1 := by rw [h1]; have : 0 < β⁻¹ := inv_pos.2 hβ; linarith
      exact abs_lt.1 (abs_lt_of_sq_lt_sq (by simpa using this) zero_le_one)
    refine ⟨?_, by rw [h1]; field_simp; ring⟩
    have : β * (x + h) = Real.artanh x := by rw [h2]; field_simp; ring
    rw [this, Real.tanh_artanh hx]

end Spinodal

end Real
