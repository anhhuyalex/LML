/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# The upper and lower limits in an iterated limit

If `F e d` is close to `x`, first for `d` far along `m` and then for `e` far along `l`, that is if
`F → x` along the curried filter `l.curry m`, then the upper limits `limsup (F e) m` and the lower
limits `liminf (F e) m` tend to `x`.
The limits of `F e` along `m` need not exist.
-/

public section

open scoped Topology

namespace Filter

/-- **The upper limits in an iterated limit.** If `F → x` along `l.curry m`, then
`limsup (F e) m → x` along `l`. -/
theorem Tendsto.limsup_curry {E D X : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [NoMaxOrder X] [NoMinOrder X]
    {l : Filter E} {m : Filter D} [m.NeBot] {F : E → D → X} {x : X}
    (h : Tendsto (fun p : E × D => F p.1 p.2) (l.curry m) (𝓝 x)) :
    Tendsto (fun e => limsup (F e) m) l (𝓝 x) := by
  have hlt {a : X} (ha : a < x) : ∀ᶠ e in l, ∀ᶠ d in m, a ≤ F e d :=
    (eventually_curry_iff.1 (h.eventually (lt_mem_nhds ha))).mono fun _ h =>
      h.mono fun _ => le_of_lt
  have hgt {a : X} (ha : x < a) : ∀ᶠ e in l, ∀ᶠ d in m, F e d ≤ a :=
    (eventually_curry_iff.1 (h.eventually (gt_mem_nhds ha))).mono fun _ h =>
      h.mono fun _ => le_of_lt
  obtain ⟨a₀, ha₀⟩ := exists_lt x
  obtain ⟨b₀, hb₀⟩ := exists_gt x
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hac, hcx⟩ := exists_between ha
    filter_upwards [hlt hcx, hgt hb₀] with e h1 h2
    exact hac.trans_le (le_limsup_of_frequently_le h1.frequently
      (isBoundedUnder_of_eventually_le h2))
  · obtain ⟨c, hxc, hcb⟩ := exists_between hb
    filter_upwards [hgt hxc, hlt ha₀] with e h1 h2
    exact (limsup_le_of_le (IsCoboundedUnder.of_frequently_ge h2.frequently) h1).trans_lt hcb

/-- **The lower limits in an iterated limit.** If `F → x` along `l.curry m`, then
`liminf (F e) m → x` along `l`. -/
theorem Tendsto.liminf_curry {E D X : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [NoMaxOrder X] [NoMinOrder X]
    {l : Filter E} {m : Filter D} [m.NeBot] {F : E → D → X} {x : X}
    (h : Tendsto (fun p : E × D => F p.1 p.2) (l.curry m) (𝓝 x)) :
    Tendsto (fun e => liminf (F e) m) l (𝓝 x) :=
  Tendsto.limsup_curry (X := Xᵒᵈ) h

end Filter
