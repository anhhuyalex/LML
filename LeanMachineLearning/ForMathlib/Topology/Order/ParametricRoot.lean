/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Order.IntermediateValue

/-!
# The root of a monotone function depends continuously on a parameter

Let `f x` be continuous and strictly decreasing on `[a, b]` for every parameter `x ∈ K`, and
continuous in `x` for every fixed argument. If `c` is between the end values of every `f x`, then
the equation `f x y = c` has one solution `y = g x`, and `g` is continuous on `K`. No joint
continuity, no derivative and no compactness of `K` is needed.

## Main results

* `exists_continuousOn_apply_eq_of_strictAntiOn`: this statement.
-/

@[expose] public section

open Set Filter Topology

/-- **Continuous dependence of a root on a parameter.** For every `x ∈ K` let `f x` be continuous
and strictly decreasing on `[a, b]`, with `f x b ≤ c ≤ f x a`. For every `y ∈ [a, b]` let `f · y` be
continuous on `K`. Then there is a function `g`, continuous on `K` with values in `[a, b]`, such
that `f x (g x) = c` for `x ∈ K`. -/
theorem exists_continuousOn_apply_eq_of_strictAntiOn {X α δ : Type*} [TopologicalSpace X]
    [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α]
    [LinearOrder δ] [TopologicalSpace δ] [OrderClosedTopology δ] {K : Set X} {f : X → α → δ}
    {a b : α} {c : δ} (hab : a ≤ b) (hf : ∀ x ∈ K, ContinuousOn (f x) (Icc a b))
    (hanti : ∀ x ∈ K, StrictAntiOn (f x) (Icc a b))
    (hcont : ∀ y ∈ Icc a b, ContinuousOn (fun x => f x y) K) (ha : ∀ x ∈ K, c ≤ f x a)
    (hb : ∀ x ∈ K, f x b ≤ c) :
    ∃ g : X → α, ContinuousOn g K ∧ ∀ x ∈ K, g x ∈ Icc a b ∧ f x (g x) = c := by
  have h (x : X) : ∃ y, x ∈ K → y ∈ Icc a b ∧ f x y = c := by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hyc⟩ := intermediate_value_Icc' hab (hf x hx) ⟨hb x hx, ha x hx⟩
      exact ⟨y, fun _ => ⟨hy, hyc⟩⟩
    · exact ⟨a, fun h => (hx h).elim⟩
  choose g hg using h
  refine ⟨g, fun x hx => ?_, hg⟩
  obtain ⟨hgx, hgc⟩ := hg x hx
  refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases lt_or_ge y a with hya | hya
    · filter_upwards [self_mem_nhdsWithin] with z hz using hya.trans_le (hg z hz).1.1
    have hyI : y ∈ Icc a b := ⟨hya, hy.le.trans hgx.2⟩
    have h1 : c < f x y := hgc ▸ hanti x hx hyI hgx hy
    filter_upwards [self_mem_nhdsWithin, (hcont y hyI x hx).eventually_const_lt h1] with z hz hz'
    exact (hanti z hz).lt_iff_gt (hg z hz).1 hyI |>.1 ((hg z hz).2.trans_lt hz')
  · rcases lt_or_ge b y with hyb | hyb
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hg z hz).1.2.trans_lt hyb
    have hyI : y ∈ Icc a b := ⟨hgx.1.trans hy.le, hyb⟩
    have h1 : f x y < c := hgc ▸ hanti x hx hgx hyI hy
    filter_upwards [self_mem_nhdsWithin, (hcont y hyI x hx).eventually_lt_const h1] with z hz hz'
    exact (hanti z hz).lt_iff_gt hyI (hg z hz).1 |>.1 (hz'.trans_eq (hg z hz).2.symm)
