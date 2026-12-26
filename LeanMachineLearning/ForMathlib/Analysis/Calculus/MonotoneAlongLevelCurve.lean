/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Monotonicity along a level curve

Let `S θ` be strictly increasing functions on `ℝ`, and let `S θ (X θ) = m` for all `θ`. This file
shows that `B θ (X θ)` does not decrease in `θ` if

* `B θ` is a convex function of `S θ`, with the supporting slope `a θ x` at `x`, and
* `a ∂_θ S ≤ ∂_θ B` at every point.

If all functions are smooth, then `a = ∂_x B / ∂_x S`, and `∂_θ B - a ∂_θ S` is the derivative along
the curve. The proof here does not differentiate `X`. It compares `B θ (X θ)` near `θ₀` with the
supporting line at the fixed point `X θ₀`. So it needs no derivative in `x` and no joint continuity.

## Main results

* `le_of_forall_exists_hasDerivAt_le`: a function does not decrease on an interval if it has lower
  comparison functions with nonnegative derivatives.
* `le_of_level_curve`: the comparison along a level curve.
-/

@[expose] public section

open Set Filter Topology

/-- **Monotonicity from lower comparison functions.** Let `f` be continuous on `[u, v]`. If for
every `x ∈ (u, v)` there is a function `g ≤ f` on `(x, v]` with `g x = f x` and with a nonnegative
derivative at `x`, then `f u ≤ f v`. -/
theorem le_of_forall_exists_hasDerivAt_le {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v))
    (h : ∀ x ∈ Ioo u v, ∃ (g : ℝ → ℝ) (g' : ℝ), g x = f x ∧ (∀ z ∈ Ioc x v, g z ≤ f z) ∧
      HasDerivAt g g' x ∧ 0 ≤ g') : f u ≤ f v := by
  rcases huv.eq_or_lt with rfl | huv
  · exact le_rfl
  -- by continuity it is enough to start at an interior point
  have hu : Tendsto f (𝓝[>] u) (𝓝 (f u)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT huv]
    exact (hf u (left_mem_Icc.2 huv.le)).mono Ioo_subset_Icc_self
  refine le_of_tendsto hu ?_
  filter_upwards [Ioo_mem_nhdsGT huv] with w hw
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun x => -f x) (a := w)
    (b := v) (hf.neg.mono (Icc_subset_Icc_left hw.1.le)) (B := fun _ => -f w) (B' := fun _ => 0)
    le_rfl continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) (fun x hx r hr => ?_)
    (right_mem_Icc.2 hw.2.le)
  · exact neg_le_neg_iff.1 key
  obtain ⟨g, g', hg, hgf, hd, hg'⟩ := h x ⟨hw.1.trans_le hx.1, hx.2⟩
  have h1 : Tendsto (slope g x) (𝓝[>] x) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
  refine Eventually.frequently ?_
  filter_upwards [h1.eventually (lt_mem_nhds (show -r < g' by linarith)), Ioo_mem_nhdsGT hx.2]
    with z hz hxz
  have hxz' : 0 < z - x := sub_pos.2 hxz.1
  rw [slope_def_field, lt_div_iff₀ hxz'] at hz
  rw [slope_def_field, div_lt_iff₀ hxz']
  linarith [hgf z ⟨hxz.1, hxz.2.le⟩]

/-- **Monotonicity from lower comparison functions** on the whole line. -/
theorem monotone_of_forall_exists_hasDerivAt_le {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, ∃ (g : ℝ → ℝ) (g' : ℝ), g x = f x ∧ (∀ z, x < z → g z ≤ f z) ∧ HasDerivAt g g' x ∧
      0 ≤ g') : Monotone f := fun _ _ huv =>
  le_of_forall_exists_hasDerivAt_le huv hf.continuousOn fun x _ =>
    let ⟨g, g', h1, h2, h3⟩ := h x
    ⟨g, g', h1, fun z hz => h2 z hz.1, h3⟩

/-- If `g x = 0`, then the product `f g` has the derivative `f x g'` at `x` as soon as `f` is
continuous at `x`. -/
theorem HasDerivAt.mul_of_continuousAt_of_eq_zero {f g : ℝ → ℝ} {g' x : ℝ} (hf : ContinuousAt f x)
    (hg : HasDerivAt g g' x) (h0 : g x = 0) : HasDerivAt (fun z => f z * g z) (f x * g') x := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  refine ((hf.tendsto.mono_left nhdsWithin_le_nhds).mul hg).congr fun z => ?_
  simp only [slope_def_field, h0]
  ring

section LevelCurve

variable {S B S' B' a : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {u v m : ℝ}

/-- A level curve of strictly increasing functions that are continuous in the parameter is
continuous. -/
theorem continuousOn_level_curve {J : Set ℝ} (hX : ∀ θ ∈ J, S θ (X θ) = m)
    (hS : ∀ θ ∈ J, StrictMono (S θ)) (hSc : ∀ x, ContinuousOn (fun θ => S θ x) J) :
    ContinuousOn X J := by
  intro θ hθ
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have h1 : S θ y < m := hX θ hθ ▸ hS θ hθ hy
    filter_upwards [(hSc y θ hθ).eventually (gt_mem_nhds h1), self_mem_nhdsWithin] with η h2 hη
    exact (hS η hη).lt_iff_lt.1 (h2.trans_eq (hX η hη).symm)
  · have h1 : m < S θ y := hX θ hθ ▸ hS θ hθ hy
    filter_upwards [(hSc y θ hθ).eventually (lt_mem_nhds h1), self_mem_nhdsWithin] with η h2 hη
    exact (hS η hη).lt_iff_lt.1 ((hX η hη).trans_lt h2)

/-- **Monotonicity along a level curve.** Let `S θ` be strictly increasing and `S θ (X θ) = m`. In
the interior of `[u, v]` let `B θ` have at `x` the supporting slope `a θ x` as a function of `S θ`,
and let `a ∂_θ S ≤ ∂_θ B`. Then `B θ (X θ)` does not decrease from `u` to `v`. -/
theorem le_of_level_curve (huv : u ≤ v) (hX : ∀ θ ∈ Icc u v, S θ (X θ) = m)
    (hS : ∀ θ ∈ Icc u v, StrictMono (S θ)) (hSc : ∀ x, ContinuousOn (fun θ => S θ x) (Icc u v))
    (hB : ContinuousOn (fun z : ℝ × ℝ => B z.1 z.2) (Icc u v ×ˢ univ))
    (hSd : ∀ θ ∈ Ioo u v, ∀ x, HasDerivAt (fun θ => S θ x) (S' θ x) θ)
    (hBd : ∀ θ ∈ Ioo u v, ∀ x, HasDerivAt (fun θ => B θ x) (B' θ x) θ)
    (hac : ∀ θ ∈ Ioo u v, ∀ x, ContinuousAt (fun θ => a θ x) θ)
    (ha : ∀ θ ∈ Ioo u v, ∀ x y, a θ x * (S θ y - S θ x) ≤ B θ y - B θ x)
    (hle : ∀ θ ∈ Ioo u v, ∀ x, a θ x * S' θ x ≤ B' θ x) : B u (X u) ≤ B v (X v) := by
  have hc : ContinuousOn (fun θ => B θ (X θ)) (Icc u v) :=
    hB.comp (continuousOn_id.prodMk (continuousOn_level_curve hX hS hSc)) fun θ hθ => ⟨hθ, trivial⟩
  rcases huv.eq_or_lt with rfl | huv'
  · exact le_rfl
  have hv : Tendsto (fun θ => B θ (X θ)) (𝓝[<] v) (𝓝 (B v (X v))) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT huv']
    exact (hc v (right_mem_Icc.2 huv)).mono Ioo_subset_Icc_self
  refine ge_of_tendsto hv ?_
  filter_upwards [Ioo_mem_nhdsLT huv'] with w hw
  refine le_of_forall_exists_hasDerivAt_le (f := fun θ => B θ (X θ)) hw.1.le
    (hc.mono (Icc_subset_Icc_right hw.2.le)) fun θ hθ => ?_
  have hθ' : θ ∈ Ioo u v := ⟨hθ.1, hθ.2.trans hw.2⟩
  have hm := hX θ (Ioo_subset_Icc_self hθ')
  have hd := (hBd θ hθ' (X θ)).add (HasDerivAt.mul_of_continuousAt_of_eq_zero (hac θ hθ' (X θ))
    ((hSd θ hθ' (X θ)).const_sub m) (sub_eq_zero.2 hm.symm))
  refine ⟨_, _, ?_, fun η hη => ?_, hd, ?_⟩
  · simp [hm]
  · have hη' : η ∈ Ioo u v := ⟨hθ.1.trans hη.1, hη.2.trans_lt hw.2⟩
    have := ha η hη' (X θ) (X η)
    rw [hX η (Ioo_subset_Icc_self hη')] at this
    simp only [Pi.add_apply]
    linarith
  · linarith [hle θ hθ' (X θ)]

end LevelCurve
