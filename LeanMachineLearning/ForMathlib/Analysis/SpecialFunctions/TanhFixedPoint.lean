/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import LeanMachineLearning.ForMathlib.Analysis.Convex.StrictConcaveSign
public import Mathlib.Analysis.Calculus.MeanValue
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Dynamics.FixedPoints.Topology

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
open scoped Topology

namespace Real

/-- The residual `t ↦ tanh (β t + h) - t` has derivative `β (1 - tanh² (β t + h)) - 1`. -/
theorem hasDerivAt_tanh_mul_add_sub_self (β h t : ℝ) :
    HasDerivAt (fun t => Real.tanh (β * t + h) - t)
      (β * (1 - Real.tanh (β * t + h) ^ 2) - 1) t := by
  have h1 : HasDerivAt (fun t => β * t + h) β t := by
    simpa using ((hasDerivAt_id t).const_mul β).add_const h
  have h2 := (Real.hasDerivAt_tanh_one_sub_sq (β * t + h)).comp t h1
  exact (h2.sub (hasDerivAt_id t)).congr_deriv (by ring)

/-- The derivative of the residual is strictly decreasing on `[0, ∞)` when `β > 0`, `h ≥ 0`. -/
theorem strictAntiOn_deriv_tanh_mul_add_sub_self {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) :
    StrictAntiOn (fun t => β * (1 - Real.tanh (β * t + h) ^ 2) - 1) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ β * x + h := by have : (0:ℝ) ≤ x := hx; positivity
  have h1 : Real.tanh (β * x + h) < Real.tanh (β * y + h) :=
    tanh_strictMono (by nlinarith)
  have h0 : 0 ≤ Real.tanh (β * x + h) := by
    simpa using tanh_strictMono.monotone hx0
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
    tanh_strictMono.monotone (by nlinarith)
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
  have hg0 : 0 ≤ Real.tanh (β * 0 + h) - 0 := by simpa using Real.tanh_nonneg_iff.2 hh
  exact (le_min hg0 (by rw [hroot, sub_self])).trans_lt
    ((strictConcaveOn_tanh_mul_add_sub_self hβ hh).lt_on_openSegment self_mem_Ici
      (mem_Ici.2 hm.le) hm.ne (by rw [openSegment_eq_Ioo hm]; exact ⟨hz, hzm⟩))

/-- The residual is negative to the right of a positive root (`h ≥ 0`, any `β`). -/
theorem tanh_mul_add_sub_self_neg_of_root_lt (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) {z : ℝ} (hmz : m < z) :
    Real.tanh (β * z + h) - z < 0 := by
  rcases le_or_gt β 0 with hβ | hβ
  · simpa [hroot] using strictAnti_tanh_mul_add_sub_self_of_nonpos hβ h hmz
  have hz := hm.trans hmz
  exact (strictConcaveOn_tanh_mul_add_sub_self hβ hh).neg_of_mem_openSegment self_mem_Ici
    (mem_Ici.2 hz.le) hz.ne (by rw [openSegment_eq_Ioo hz]; exact ⟨hm, hmz⟩)
    (by simpa using Real.tanh_nonneg_iff.2 hh) (by rw [hroot, sub_self])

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
    simpa using tanh_strictMono.monotone hh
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
    · exact ⟨0, le_rfl, one_pos, by simpa using Real.tanh_pos_iff.2 hpos⟩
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

section Tree

/-- A positive solution of `tanh (n artanh (m a)) = m` forces `1 < n a`, because
`artanh x / x` is strictly increasing on `(0, 1)`. -/
private theorem one_lt_mul_of_tanh_mul_artanh_eq {n a m : ℝ} (hn : 0 ≤ n) (ha : |a| < 1)
    (hpos : 0 < m) (hm : tanh (n * artanh (m * a)) = m) : 1 < n * a := by
  have ha1 := (abs_lt.1 ha).2
  have hm1 : m < 1 := hm ▸ tanh_lt_one _
  have hart : artanh m = n * artanh (m * a) := by
    conv_lhs => rw [← hm, artanh_tanh]
  have hmart : 0 < artanh m := artanh_pos ⟨hpos, hm1⟩
  have ha0 : 0 < a := by
    by_contra h
    have hma : m * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 h)
    have : artanh (m * a) ≤ 0 := by
      have h1 : 0 ≤ -(m * a) := neg_nonneg.2 hma
      have h2 : -(m * a) < 1 := by
        have := mul_lt_mul'' hm1 (by linarith [(abs_lt.1 ha).1] : -a < 1) hpos.le
          (neg_nonneg.2 (not_lt.1 h))
        linarith
      have h3 : 0 ≤ artanh (-(m * a)) := by
        rcases h1.eq_or_lt with h4 | h4
        · rw [← h4, artanh_zero]
        · exact (artanh_pos ⟨h4, h2⟩).le
      rw [artanh_neg_eq_neg_artanh] at h3
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos hn this]
  have hma : m * a ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hpos ha0, (mul_le_of_le_one_left ha0.le hm1.le).trans_lt ha1⟩
  have hslope := strictMonoOn_artanh_div hma ⟨hpos, hm1⟩
    (by simpa using mul_lt_mul_of_pos_left ha1 hpos)
  have hkey : artanh m / m = n * a * (artanh (m * a) / (m * a)) := by
    rw [hart]
    field_simp
  have hR : 0 < artanh (m * a) / (m * a) := div_pos (artanh_pos hma) hma.1
  by_contra h
  have : artanh m / m ≤ artanh (m * a) / (m * a) :=
    hkey ▸ mul_le_of_le_one_left hR.le (not_lt.1 h)
  exact absurd hslope (not_lt.2 this)

/-- For `1 < n a` the equation `tanh (n artanh (m a)) = m` has a solution in `(0, 1]`: the
residual is positive to the right of `0` and negative at `1`. -/
private theorem exists_ne_zero_tanh_mul_artanh_eq {n a : ℝ} (hn : 0 ≤ n) (ha : |a| < 1)
    (h : 1 < n * a) : ∃ m ≠ 0, tanh (n * artanh (m * a)) = m := by
  have ha1 := (abs_lt.1 ha).2
  have ha0 : 0 < a := pos_of_mul_pos_right (one_pos.trans h) hn
  set f := fun m => tanh (n * artanh (m * a)) - m with hf
  have hmem : ∀ m ∈ Icc (0 : ℝ) 1, m * a ∈ Ioo (-1 : ℝ) 1 := fun m hm =>
    ⟨by linarith [mul_nonneg hm.1 ha0.le], (mul_le_of_le_one_left ha0.le hm.2).trans_lt ha1⟩
  have hderiv : ∀ m ∈ Icc (0 : ℝ) 1, HasDerivAt f
      ((1 - tanh (n * artanh (m * a)) ^ 2) * (n * ((1 - (m * a) ^ 2)⁻¹ * a)) - 1) m :=
    fun m hm => by
      have h1 := ((hasDerivAt_artanh (hmem m hm)).comp m
        (by simpa using (hasDerivAt_id m).mul_const a)).const_mul n
      exact ((hasDerivAt_tanh_one_sub_sq _).comp m h1).sub (hasDerivAt_id m)
  have hf0 : f 0 = 0 := by simp [hf]
  have hd0 : HasDerivAt f (n * a - 1) 0 := by
    simpa using hderiv 0 ⟨le_rfl, zero_le_one⟩
  -- the residual is positive just to the right of `0` and negative at `1`
  obtain ⟨m, hm, hfm⟩ : ∃ m ∈ Ioo (0 : ℝ) 1, 0 < f m := by
    have hslope : ∀ᶠ m in 𝓝[>] (0 : ℝ), 0 < slope f 0 m :=
      ((hasDerivAt_iff_tendsto_slope.1 hd0).mono_left
        (nhdsGT_le_nhdsNE 0)).eventually_const_lt (by linarith)
    obtain ⟨m, hm, hmI⟩ := (hslope.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    rw [slope_def_field, hf0, sub_zero, sub_zero] at hm
    exact ⟨m, hmI, (div_pos_iff_of_pos_right hmI.1).1 hm⟩
  have hf1 : f 1 < 0 := sub_neg.2 (tanh_lt_one _)
  have hcont : ContinuousOn f (Icc m 1) := fun x hx =>
    (hderiv x ⟨hm.1.le.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hm.2.le hcont ⟨hf1.le, hfm.le⟩
  exact ⟨x, (hm.1.trans_le hx.1).ne', sub_eq_zero.1 hfx⟩

/-- **The zero-field fixed point on a regular tree** (Krzakala--Zdeborová, Section 4.2): for
`|a| < 1` (where `a = tanh (β J)`) and `n ≥ 0` (one less than the degree), the equation
`m = tanh (n artanh (m a))` has a nonzero solution exactly when `1 < n a`. -/
theorem exists_ne_zero_tanh_mul_artanh_iff {n a : ℝ} (hn : 0 ≤ n) (ha : |a| < 1) :
    (∃ m ≠ 0, tanh (n * artanh (m * a)) = m) ↔ 1 < n * a := by
  refine ⟨?_, exists_ne_zero_tanh_mul_artanh_eq hn ha⟩
  rintro ⟨m, hm0, hm⟩
  rcases hm0.lt_or_gt with hneg | hpos
  · refine one_lt_mul_of_tanh_mul_artanh_eq hn ha (neg_pos.2 hneg) ?_
    rw [neg_mul, artanh_neg_eq_neg_artanh, mul_neg, tanh_neg, hm]
  · exact one_lt_mul_of_tanh_mul_artanh_eq hn ha hpos hm

/-- **The belief propagation critical temperature**: for `n > 1`, `1 < n tanh β` exactly when
`β > ½ log ((n + 1) / (n - 1))`. For the degree `2 d` of the hypercubic lattice, `n = 2 d - 1`,
the threshold is `½ log (d / (d - 1))`. -/
theorem one_lt_mul_tanh_iff {n β : ℝ} (hn : 1 < n) :
    1 < n * tanh β ↔ log ((n + 1) / (n - 1)) / 2 < β := by
  have hn0 : 0 < n := one_pos.trans hn
  have hmem : n⁻¹ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [inv_pos.2 hn0], inv_lt_one_of_one_lt₀ hn⟩
  have h : artanh n⁻¹ = log ((n + 1) / (n - 1)) / 2 := by
    rw [artanh_eq_half_log (Ioo_subset_Icc_self hmem), one_div_mul_eq_div]
    have : (1 + n⁻¹) / (1 - n⁻¹) = (n + 1) / (n - 1) := by
      have := (sub_pos.2 hn).ne'
      field_simp
    rw [this]
  rw [← h, mul_comm, ← div_lt_iff₀ hn0, one_div]
  conv_lhs => rw [← tanh_artanh hmem]
  exact tanh_strictMono.lt_iff_lt

end Tree

/-- **Below the critical coupling the cavity recursion at zero field contracts to `0`**: if
`d a ≤ 1`, the iterates of `M ↦ tanh (d artanh (a M))` started from `1` stay in `[0, 1]` and tend to
`0`. -/
theorem tendsto_iterate_tanh_mul_artanh {a d : ℝ} (ha0 : 0 ≤ a) (ha1 : |a| < 1) (hd0 : 0 ≤ d)
    (hd : d * a ≤ 1) :
    (∀ n, (fun M => tanh (d * artanh (a * M)))^[n] 1 ∈ Icc (0 : ℝ) 1) ∧
      Filter.Tendsto (fun n => (fun M => tanh (d * artanh (a * M)))^[n] 1) Filter.atTop
        (nhds 0) := by
  set g : ℝ → ℝ := fun M => tanh (d * artanh (a * M)) with hg
  have hmem : ∀ M ∈ Icc (0 : ℝ) 1, a * M ∈ Ioo (-1 : ℝ) 1 := fun M hM =>
    ⟨by linarith [mul_nonneg ha0 hM.1],
      (mul_le_of_le_one_right ha0 hM.2).trans_lt (abs_lt.1 ha1).2⟩
  have hgmono : MonotoneOn g (Icc 0 1) := fun x hx y hy hxy => tanh_strictMono.monotone <|
    mul_le_mul_of_nonneg_left (artanh_le_artanh (hmem x hx).1 (hmem y hy).2
      (mul_le_mul_of_nonneg_left hxy ha0)) hd0
  have hgmaps : MapsTo g (Icc 0 1) (Icc 0 1) := fun M hM => by
    refine ⟨?_, (tanh_lt_one _).le⟩
    simpa [hg] using hgmono (left_mem_Icc.2 zero_le_one) hM hM.1
  set u : ℕ → ℝ := fun n => g^[n] 1 with hu
  have humem : ∀ n, u n ∈ Icc (0 : ℝ) 1 := fun n => hgmaps.iterate n (by simp)
  have husucc : ∀ n, u (n + 1) = g (u n) := fun n => Function.iterate_succ_apply' g n 1
  have huanti : Antitone u := by
    refine antitone_nat_of_succ_le fun n => ?_
    induction n with
    | zero => exact (humem 1).2
    | succ n ih =>
      rw [husucc (n + 1), husucc n]
      exact hgmono (husucc n ▸ humem (n + 1)) (humem n) (husucc n ▸ ih)
  have hlim := tendsto_atTop_ciInf huanti ⟨0, forall_mem_range.2 fun n => (humem n).1⟩
  have hlmem : ⨅ n, u n ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hlim (.of_forall humem)
  -- the limit is a fixed point, and `0` is the only one
  have hgl : g (⨅ n, u n) = ⨅ n, u n := by
    refine isFixedPt_of_tendsto_iterate hlim (continuous_tanh.continuousAt.comp ?_)
    exact continuousAt_const.mul ((continuousOn_artanh.continuousAt
      (isOpen_Ioo.mem_nhds (hmem _ hlmem))).comp (continuousAt_const.mul continuousAt_id))
  have hl0 : ⨅ n, u n = 0 := by
    by_contra h
    refine (not_lt.2 hd) ((exists_ne_zero_tanh_mul_artanh_iff hd0 ha1).1 ⟨_, h, ?_⟩)
    rw [mul_comm _ a]
    exact hgl
  exact ⟨humem, hl0 ▸ hlim⟩

end Real
