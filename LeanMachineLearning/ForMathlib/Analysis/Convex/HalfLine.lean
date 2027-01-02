/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Convex.Deriv

/-!
# Convex and concave functions on half-lines

## Main results

* `ConcaveOn.monotoneOn_of_frequently_ge`: a concave function on a set of an ordered field is
  nondecreasing if it is at least a constant `b` at points of the set which tend to `+∞`.
* `ConcaveOn.exists_forall_le_add_mul_sub`: such a function on an open half-line has at every point
  a supporting line with nonnegative slope.
* `ConvexOn.sub_mul_le_of_sub_mul_log`: if `f - b log` is convex on `[s₀, ∞)` with `b ≥ 0`, then
  beyond a far point `S` the function `f` falls below a lower bound of `f S` at most with a small
  slope.
* `convexOn_comp_sub_inv_of_hasDerivAt_div_sq`: a function on `[0, ρ)` with derivative
  `g q / (2 (ρ - q)²)`, `g` nondecreasing, is convex in the variable `1 / (ρ - q)`.
* `Convex.exists_forall_snd_le_add_mul`: a line above a convex set in the plane.
* `ConcaveOn.mem_and_le_of_forall_exists_sub_mul`: a lower bound for a concave function from lower
  bounds for its concave conjugate `k ↦ sup (W r - k r)` on a compact interval of slopes.
-/

public section

open Set Filter

/-- **A concave function which is frequently bounded below at `+∞` is nondecreasing.** -/
theorem ConcaveOn.monotoneOn_of_frequently_ge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {s : Set 𝕜} {f : 𝕜 → 𝕜} (hf : ConcaveOn 𝕜 s f) {b : 𝕜}
    (hb : ∃ᶠ y in atTop, y ∈ s ∧ b ≤ f y) : MonotoneOn f s := by
  intro x hx y hy hxy
  by_contra! h
  have hlt : x < y := hxy.lt_of_ne fun e => h.ne' (congrArg f e)
  have hyx : 0 < y - x := sub_pos.2 hlt
  obtain ⟨z, ⟨hz, hbz⟩, hyz, hz'⟩ := (hb.and_eventually ((eventually_gt_atTop y).and
    (eventually_gt_atTop (y + (f y - b) * (y - x) / (f x - f y))))).exists
  have h1 := (div_le_div_iff₀ (sub_pos.2 hyz) hyx).1 (hf.slope_anti_adjacent hx hz hlt hyz)
  have h2 := (div_lt_iff₀ (sub_pos.2 h)).1 (lt_sub_iff_add_lt'.2 hz')
  have h3 := mul_le_mul_of_nonneg_right hbz hyx.le
  linarith only [h1, h2, h3]

/-- A concave function on `(a, ∞)` which is frequently bounded below at `+∞` has at every point a
supporting line with nonnegative slope. -/
theorem ConcaveOn.exists_forall_le_add_mul_sub {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Ioi a) f) (hb : ∃ᶠ y in atTop, b ≤ f y) (hx : a < x) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ y, a < y → f y ≤ f x + m * (y - x) := by
  have hmono := hf.monotoneOn_of_frequently_ge
    ((hb.and_eventually (eventually_gt_atTop a)).mono fun _ h => ⟨h.2, h.1⟩)
  have h (y : ℝ) (hy : a < y) := hf.neg.add_rightDeriv_mul_sub_le (x := x)
    (by rwa [interior_Ioi]) (mem_Ioi.2 hy)
  simp only [Pi.neg_apply] at h
  refine ⟨-derivWithin (-f) (Ioi x) x, ?_, fun y hy => by linarith only [h y hy]⟩
  have hx1 : a < x + 1 := hx.trans (lt_add_one x)
  linarith only [h (x + 1) hx1, hmono hx hx1 (lt_add_one x).le]

/-- **A convex function plus a logarithm falls slowly beyond a far point.** Let `f - b log` be
convex on `[s₀, ∞)` with `b ≥ 0`, and let `m ≤ f S` for some `S > s₀ > 0`. If `S` is so far out that
`f s₀ + b log (S / s₀) ≤ m + δ (S - s₀)`, then `f` falls below `m` at most with slope `δ` on
`[S, ∞)`. No continuity is assumed. -/
theorem ConvexOn.sub_mul_le_of_sub_mul_log {f : ℝ → ℝ} {b s₀ S s m δ : ℝ} (hb : 0 ≤ b)
    (hs₀ : 0 < s₀) (hS : s₀ < S) (hf : ConvexOn ℝ (Ici s₀) fun s => f s - b * Real.log s)
    (h : f s₀ + b * Real.log (S / s₀) ≤ m + δ * (S - s₀)) (hm : m ≤ f S) (hs : S ≤ s) :
    m - δ * (s - S) ≤ f s := by
  rcases hs.eq_or_lt with rfl | hSs
  · simpa using hm
  have hS0 : 0 < S := hs₀.trans hS
  have h1 := hf.slope_mono_adjacent self_mem_Ici (mem_Ici.2 (hS.le.trans hs)) hS hSs
  have h2 : -δ ≤ (f S - b * Real.log S - (f s₀ - b * Real.log s₀)) / (S - s₀) := by
    rw [le_div_iff₀ (sub_pos.2 hS)]
    rw [Real.log_div hS0.ne' hs₀.ne'] at h
    linarith only [h, hm]
  have h3 := (le_div_iff₀ (sub_pos.2 hSs)).1 (h2.trans h1)
  have h4 := mul_le_mul_of_nonneg_left (Real.log_le_log hS0 hs) hb
  linarith only [h3, h4, hm]

/-- **A supporting line of a convex set in the plane, from above.** Let `C` have points on both
sides of the vertical line over `ρ`, and let `w` be an upper bound of `C` on this line. Then `C`
lies below a line through `(ρ, w)`. For the hypograph of a concave function this is a supporting
line, and no value of the function has to be finite. -/
theorem Convex.exists_forall_snd_le_add_mul {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {ρ w : ℝ}
    (hw : ∀ y, (ρ, y) ∈ C → y ≤ w) (hl : ∃ p ∈ C, p.1 < ρ) (hr : ∃ p ∈ C, ρ < p.1) :
    ∃ m : ℝ, ∀ p ∈ C, p.2 ≤ w + m * (p.1 - ρ) := by
  obtain ⟨m, hm₁, hm₂⟩ := exists_between_of_forall_le
    (s := (fun p : ℝ × ℝ => (p.2 - w) / (p.1 - ρ)) '' {p | p ∈ C ∧ ρ < p.1})
    (t := (fun p : ℝ × ℝ => (w - p.2) / (ρ - p.1)) '' {p | p ∈ C ∧ p.1 < ρ})
    (hr.elim fun p hp => ⟨_, mem_image_of_mem _ hp⟩)
    (hl.elim fun p hp => ⟨_, mem_image_of_mem _ hp⟩) (by
      rintro _ ⟨⟨r, y⟩, ⟨hy, hry⟩, rfl⟩ _ ⟨⟨l, z⟩, ⟨hz, hlz⟩, rfl⟩
      dsimp only at hry hlz ⊢
      have h1 : 0 < r - ρ := sub_pos.2 hry
      have h2 : 0 < ρ - l := sub_pos.2 hlz
      have h3 : 0 < r - l := by linarith only [h1, h2]
      have h4 := hC hy hz (div_nonneg h2.le h3.le) (div_nonneg h1.le h3.le) (by field_simp; ring)
      have e : (ρ - l) / (r - l) * r + (r - ρ) / (r - l) * l = ρ := by field_simp; ring
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, e] at h4
      have h5 := hw _ h4
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ h3] at h5
      rw [div_le_div_iff₀ h1 h2]
      linarith only [h5])
  refine ⟨m, fun p hp => ?_⟩
  rcases lt_trichotomy p.1 ρ with h | h | h
  · have h1 := hm₂ (mem_image_of_mem _ ⟨hp, h⟩)
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith only [h1]
  · rw [h, sub_self, mul_zero, add_zero]
    exact hw _ (h ▸ hp)
  · have h1 := hm₁ (mem_image_of_mem _ ⟨hp, h⟩)
    rw [div_le_iff₀ (sub_pos.2 h)] at h1
    linarith only [h1]

/-- **A lower bound for a concave function from its conjugate.** Let `W` be concave and
nondecreasing on an upper set `I ⊆ [0, ∞)`, which is the set where `W` is finite, and let
`W r - k₁ r ≤ B - k₁ ρ` for `r ≥ ρ`. Suppose that the conjugate `k ↦ sup_{r ∈ I} (W r - k r)` is
larger than `B` at `k₀ ≥ 0` and larger than `B - k₁ ρ` at `k₁`. Then `ρ ∈ I`, the slope of `W` at
`ρ` lies in `[k₀, k₁]`, and lower bounds `v - k ρ` for the conjugate at all `k ∈ [k₀, k₁]` give
`v ≤ W ρ`. -/
theorem ConcaveOn.mem_and_le_of_forall_exists_sub_mul {I : Set ℝ} {W : ℝ → ℝ} {B k₀ k₁ ρ : ℝ}
    (hW : ConcaveOn ℝ I W) (hmono : MonotoneOn W I) (hI : IsUpperSet I) (hI0 : I ⊆ Ici 0)
    (hk₀ : 0 ≤ k₀) (hB : ∀ r ∈ I, ρ ≤ r → W r - k₁ * r ≤ B - k₁ * ρ)
    (h0 : ∃ r ∈ I, B < W r - k₀ * r) (h1 : ∃ r ∈ I, B - k₁ * ρ < W r - k₁ * r) :
    ρ ∈ I ∧ ∀ v : ℝ, (∀ k ∈ Icc k₀ k₁, ∃ r ∈ I, v - k * ρ ≤ W r - k * r) → v ≤ W ρ := by
  obtain ⟨r₁, hr₁, hlt₁⟩ := h1
  have hr₁ρ : r₁ < ρ := lt_of_not_ge fun h => (hB r₁ hr₁ h).not_gt hlt₁
  have hρ : ρ ∈ I := hI hr₁ρ.le hr₁
  have hρi : ρ ∈ interior I :=
    mem_interior_iff_mem_nhds.2 (mem_of_superset (Ioi_mem_nhds hr₁ρ) fun _ h => hI (le_of_lt h) hr₁)
  -- a supporting line at `ρ`
  obtain ⟨m, hm⟩ : ∃ m, ∀ r ∈ I, W r ≤ W ρ + m * (r - ρ) :=
    ⟨-derivWithin (-W) (Ioi ρ) ρ, fun r hr => by
      have := hW.neg.add_rightDeriv_mul_sub_le hρi hr
      simp only [Pi.neg_apply] at this
      linarith only [this]⟩
  have hWB : W ρ ≤ B := by linarith only [hB ρ hρ le_rfl]
  have hm0 : k₀ ≤ m := by
    by_contra! h
    obtain ⟨r, hr, hlt⟩ := h0
    rcases le_total ρ r with hle | hle
    · linarith only [hm r hr, hlt, hWB, mul_le_mul_of_nonneg_right h.le (sub_nonneg.2 hle),
        mul_nonneg hk₀ (hI0 hρ)]
    · linarith only [hmono hr hρ hle, hlt, hWB, mul_nonneg hk₀ (hI0 hr)]
  have hm1 : m ≤ k₁ := by
    by_contra! h
    linarith only [hm r₁ hr₁, hlt₁, hWB, mul_le_mul_of_nonneg_right h.le (sub_nonneg.2 hr₁ρ.le)]
  refine ⟨hρ, fun v hv => ?_⟩
  obtain ⟨r, hr, hle⟩ := hv m ⟨hm0, hm1⟩
  linarith only [hle, hm r hr]

/-- If `Φ' q = g q / (2 (ρ - q)²)` on `(0, ρ)` with a nondecreasing function `g`, then `Φ` is convex
in the variable `s = 1 / (ρ - q)`. -/
theorem convexOn_comp_sub_inv_of_hasDerivAt_div_sq {Φ g : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : ContinuousOn Φ (Ico 0 ρ))
    (hd : ∀ q ∈ Ioo 0 ρ, HasDerivAt Φ (g q / (2 * (ρ - q) ^ 2)) q) (hg : MonotoneOn g (Ico 0 ρ)) :
    ConvexOn ℝ (Ici ρ⁻¹) fun s => Φ (ρ - s⁻¹) := by
  have hmem {s : ℝ} (hs : s ∈ Ici ρ⁻¹) : 0 < s ∧ ρ - s⁻¹ ∈ Ico 0 ρ := by
    have h0 : 0 < s := (inv_pos.2 hρ).trans_le hs
    exact ⟨h0, sub_nonneg.2 (inv_le_of_inv_le₀ hρ hs), sub_lt_self _ (inv_pos.2 h0)⟩
  have hder (s : ℝ) (hs : s ∈ Ioi ρ⁻¹) :
      HasDerivAt (fun s => Φ (ρ - s⁻¹)) (g (ρ - s⁻¹) / 2) s := by
    obtain ⟨h0, h1⟩ := hmem (Ioi_subset_Ici_self hs)
    refine ((hd (ρ - s⁻¹) ⟨sub_pos.2 (inv_lt_of_inv_lt₀ hρ hs), h1.2⟩).comp s
      ((hasDerivAt_inv h0.ne').const_sub ρ)).congr_deriv ?_
    rw [sub_sub_cancel]
    field_simp
  refine MonotoneOn.convexOn_of_deriv (convex_Ici _) (hΦ.comp (continuousOn_const.sub
    (continuousOn_inv₀.mono fun s hs => (hmem hs).1.ne')) fun s hs => (hmem hs).2) ?_ ?_
  · rw [interior_Ici]
    exact fun s hs => (hder s hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro s hs s' hs' hss
    rw [(hder s hs).deriv, (hder s' hs').deriv]
    have h1 := hmem (Ioi_subset_Ici_self hs)
    exact div_le_div_of_nonneg_right (hg h1.2 (hmem (Ioi_subset_Ici_self hs')).2
      (sub_le_sub_left (inv_anti₀ h1.1 hss) ρ)) two_pos.le
