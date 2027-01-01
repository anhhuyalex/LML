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
* `AntitoneOn.tendsto_of_tendsto_comp`: if `f (g i) → f c` for a decreasing `f` which takes the
  value `f c` only at `c`, then `g i → c`, with no continuity of `f`.
* `continuousOn_of_strictAntiOn_apply_eq`: a root which has already been chosen in an open set of
  strict decrease depends continuously on the parameter.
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

/-- **A chosen root depends continuously on the parameter.** Let `t` be open, let `f x` be strictly
decreasing on `t` for every `x ∈ s`, and let `f · y` be continuous on `s` for every `y ∈ t`. If
`r x ∈ t` solves `f x (r x) = c` for every `x ∈ s`, then `r` is continuous on `s`. -/
theorem continuousOn_of_strictAntiOn_apply_eq {X α δ : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    [LinearOrder δ] [TopologicalSpace δ] [OrderClosedTopology δ] {s : Set X} {t : Set α}
    (ht : IsOpen t) {f : X → α → δ} {r : X → α} {c : δ} (hanti : ∀ x ∈ s, StrictAntiOn (f x) t)
    (hcont : ∀ y ∈ t, ContinuousOn (fun x => f x y) s) (hr : ∀ x ∈ s, r x ∈ t ∧ f x (r x) = c) :
    ContinuousOn r s := by
  intro x hx
  obtain ⟨hxt, hxc⟩ := hr x hx
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (ht.mem_nhds hxt) (exists_lt _)
    obtain ⟨y, hy, hyr⟩ := exists_between (max_lt ha hl)
    have hyt : y ∈ t := hsub ⟨(le_max_right _ _).trans_lt hy, hyr.le⟩
    have h1 : c < f x y := hxc ▸ hanti x hx hyt hxt hyr
    filter_upwards [self_mem_nhdsWithin, (hcont y hyt x hx).eventually_const_lt h1] with z hz hz'
    exact (le_max_left _ _).trans_lt hy |>.trans
      (((hanti z hz).lt_iff_gt (hr z hz).1 hyt).1 ((hr z hz).2.trans_lt hz'))
  · obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (ht.mem_nhds hxt) (exists_gt _)
    obtain ⟨y, hry, hy⟩ := exists_between (lt_min ha hu)
    have hyt : y ∈ t := hsub ⟨hry.le, hy.trans_le (min_le_right _ _)⟩
    have h1 : f x y < c := hxc ▸ hanti x hx hxt hyt hry
    filter_upwards [self_mem_nhdsWithin, (hcont y hyt x hx).eventually_lt_const h1] with z hz hz'
    exact (((hanti z hz).lt_iff_gt hyt (hr z hz).1).1
      (hz'.trans_eq (hr z hz).2.symm)).trans_le (hy.le.trans (min_le_left _ _))

/-- **A decreasing function reflects limits.** Let `f` be decreasing on an order-connected set `s`,
take the value `f c` only at `c ∈ s`, and let `g i ∈ s` eventually. If `f (g i) → f c`, then
`g i → c`. No continuity of `f` is needed. This is how a solution of `f x = y_i`, `y_i → f c`, is
trapped. -/
theorem AntitoneOn.tendsto_of_tendsto_comp {ι α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [LinearOrder β] [TopologicalSpace β] [OrderTopology β] {f : α → β}
    {s : Set α} (hf : AntitoneOn f s) (hs : s.OrdConnected) {g : ι → α} {l : Filter ι} {c : α}
    (hc : c ∈ s) (huniq : ∀ b ∈ s, f b = f c → b = c) (hg : ∀ᶠ i in l, g i ∈ s)
    (h : Tendsto (fun i => f (g i)) l (𝓝 (f c))) : Tendsto g l (𝓝 c) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · by_cases hbs : b ∈ s
    · have hlt : f c < f b := (hf hbs hc hb.le).lt_of_ne fun e => hb.ne (huniq b hbs e.symm)
      filter_upwards [hg, h.eventually_lt_const hlt] with i hi hib
      exact lt_of_not_ge fun hle => hib.not_ge (hf hi hbs hle)
    · filter_upwards [hg] with i hi
      exact lt_of_not_ge fun hle => hbs (hs.out hi hc ⟨hle, hb.le⟩)
  · by_cases hbs : b ∈ s
    · have hlt : f b < f c := (hf hc hbs hb.le).lt_of_ne fun e => hb.ne' (huniq b hbs e)
      filter_upwards [hg, h.eventually_const_lt hlt] with i hi hib
      exact lt_of_not_ge fun hle => hib.not_ge (hf hbs hi hle)
    · filter_upwards [hg] with i hi
      exact lt_of_not_ge fun hle => hbs (hs.out hc hi ⟨hb.le, hle⟩)
