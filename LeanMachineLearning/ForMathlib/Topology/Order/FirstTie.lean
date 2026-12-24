/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The first parameter at which a second minimizer appears

Let `F t` be a family of functions on a compact set `K`, with a parameter `t` in an interval
`[a, b]`. Suppose that the point `x₀` minimizes `F a`, and that it does not minimize `F b`. Then
there is a first parameter `t` at which another point is as good as `x₀`: the point `x₀` still
minimizes `F t`, and `F t x = F t x₀` for some `x ≠ x₀`. One needs that `F` is lower semicontinuous
in both variables and continuous in the parameter, and that `x₀` stays a local minimizer uniformly
in the parameter. In physics this is a first-order transition.

## Main results

* `IsCompact.exists_first_tie`
-/

public section

open Filter Function Set Topology

variable {T X β : Type*} [ConditionallyCompleteLinearOrder T] [DenselyOrdered T]
  [TopologicalSpace T] [OrderTopology T] [TopologicalSpace X] [LinearOrder β]

/-- If `f` is lower semicontinuous and `g` is upper semicontinuous within `s` at `a`, and
`g a < f a`, then `g < f` near `a` within `s`. -/
theorem eventually_lt_of_lowerSemicontinuousWithinAt {f g : X → β} {s : Set X} {a : X}
    (hf : LowerSemicontinuousWithinAt f s a) (hg : UpperSemicontinuousWithinAt g s a)
    (h : g a < f a) : ∀ᶠ x in 𝓝[s] a, g x < f x := by
  by_cases hb : ∃ y, g a < y ∧ y < f a
  · obtain ⟨y, h1, h2⟩ := hb
    filter_upwards [hf y h2, hg y h1] with x h3 h4 using h4.trans h3
  · filter_upwards [hf _ h, hg _ h] with x h3 h4
    exact (le_of_not_gt fun h5 => hb ⟨_, h5, h4⟩).trans_lt h3

/-- **The first tie.** Let `K` be compact, let `F : T → X → β` be lower semicontinuous on
`[a, b] × K` and continuous in the parameter `t ∈ [a, b]` at every point of `K`. Suppose that
`x₀ ∈ K` minimizes `F a` on `K`, that it does not minimize `F b`, and that it minimizes `F t` on one
neighbourhood of `x₀` in `K` for all `t`. Then there is `t ∈ [a, b]` such that `x₀` minimizes `F t`
on `K`, and another point of `K` has the same value. -/
theorem IsCompact.exists_first_tie [TopologicalSpace β] [OrderTopology β] {K : Set X}
    (hK : IsCompact K) {F : T → X → β} {x₀ : X} (hx₀ : x₀ ∈ K) {a b : T} (hab : a ≤ b)
    (hF : LowerSemicontinuousOn (uncurry F) (Icc a b ×ˢ K))
    (hFt : ∀ x ∈ K, ContinuousOn (fun t => F t x) (Icc a b)) (ha : ∀ x ∈ K, F a x₀ ≤ F a x)
    (hb : ∃ x ∈ K, F b x < F b x₀)
    (hloc : ∀ᶠ x in 𝓝[K] x₀, ∀ t ∈ Icc a b, F t x₀ ≤ F t x) :
    ∃ t ∈ Icc a b, (∀ x ∈ K, F t x₀ ≤ F t x) ∧ ∃ x ∈ K, x ≠ x₀ ∧ F t x = F t x₀ := by
  obtain ⟨U, hU, hxU, hloc⟩ := mem_nhdsWithin.1 hloc
  -- the pairs of a parameter and a point outside of `U` that is at least as good as `x₀`
  have hW : IsCompact {p ∈ Icc a b ×ˢ (K \ U) | F p.1 p.2 ≤ F p.1 x₀} := by
    have hS := isCompact_Icc (a := a) (b := b) |>.prod (hK.diff hU)
    refine isCompact_iff_ultrafilter_le_nhds.2 fun l hl => ?_
    obtain ⟨p, hp, hlp⟩ := isCompact_iff_ultrafilter_le_nhds.1 hS l
      (hl.trans (principal_mono.2 (sep_subset _ _)))
    refine ⟨p, ⟨hp, not_lt.1 fun h => ?_⟩, hlp⟩
    have hlS : (l : Filter (T × X)) ≤ 𝓝[Icc a b ×ˢ K] p := le_inf hlp
      (hl.trans (principal_mono.2 fun q hq => ⟨hq.1.1, hq.1.2.1⟩))
    have hg : ContinuousWithinAt (fun q : T × X => F q.1 x₀) (Icc a b ×ˢ K) p :=
      (hFt x₀ hx₀ p.1 hp.1).comp continuousWithinAt_fst fun q hq => hq.1
    have h1 := eventually_lt_of_lowerSemicontinuousWithinAt (hF p ⟨hp.1, hp.2.1⟩)
      hg.upperSemicontinuousWithinAt h
    obtain ⟨q, hq1, hq2⟩ := ((h1.filter_mono hlS).and (hl (mem_principal_self _))).exists
    exact hq2.2.not_gt hq1
  set B : Set T := {t ∈ Icc a b | ∃ x ∈ K, F t x < F t x₀}
  have hBn : B.Nonempty := ⟨b, right_mem_Icc.2 hab, hb⟩
  have hBb : BddBelow B := ⟨a, fun t ht => ht.1.1⟩
  have hBsub : B ⊆ Prod.fst '' {p ∈ Icc a b ×ˢ (K \ U) | F p.1 p.2 ≤ F p.1 x₀} := by
    rintro t ⟨ht, x, hx, h⟩
    exact ⟨(t, x), ⟨⟨ht, hx, fun hxU => (hloc ⟨hxU, hx⟩ t ht).not_gt h⟩, h.le⟩, rfl⟩
  obtain ⟨⟨t, x⟩, ⟨⟨ht, hx⟩, htx⟩, hteq⟩ :=
    closure_minimal hBsub (hW.image continuous_fst).isClosed (csInf_mem_closure hBn hBb)
  have hmin : ∀ y ∈ K, F t x₀ ≤ F t y := fun y hy => not_lt.1 fun h => by
    have hat : a < t := ht.1.lt_of_ne fun hat => (ha y hy).not_gt (hat ▸ h)
    have h1 := eventually_lt_of_lowerSemicontinuousWithinAt
      (hFt x₀ hx₀ t ht).lowerSemicontinuousWithinAt (hFt y hy t ht).upperSemicontinuousWithinAt h
    have h2 : 𝓝[Ico a t] t ≤ 𝓝[Icc a b] t :=
      nhdsWithin_mono _ fun s hs => ⟨hs.1, hs.2.le.trans ht.2⟩
    have : (𝓝[Ico a t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]
      exact right_mem_Icc.2 hat.le
    obtain ⟨s, hs1, hs2⟩ := ((h1.filter_mono h2).and self_mem_nhdsWithin).exists
    exact (csInf_le hBb ⟨⟨hs2.1, hs2.2.le.trans ht.2⟩, y, hy, hs1⟩).not_gt (hteq ▸ hs2.2)
  exact ⟨t, ht, hmin, x, hx.1, fun h => hx.2 (h ▸ hxU), htx.antisymm (hmin x hx.1)⟩
