/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Order.OrderClosed

/-!
# Limits of maximizers

Let a function depend on a parameter, and let it be continuous in the parameter and the variable
together. If maximizers on a set `S` converge to a point of `S` while the parameters converge, then
the limit is a maximizer for the limit of the parameters. The set `S` need not be compact, and the
function need only be continuous on `T ×ˢ S` for a set `T` of parameters.

In contrast to Berge's maximum theorem in Tau Ceti (`TauCeti.berge_maximum_theorem`), the limit is
along any filter, and nothing is assumed for parameters outside `T`.

## Main results

* `IsMaxOn.of_tendsto`: a limit of maximizers is a maximizer.
-/

public section

open Filter Set
open scoped Topology

/-- **A limit of maximizers is a maximizer.** Let `F` be continuous on `T ×ˢ S`, let `x i ∈ S` be a
maximizer of `F (p i)` on `S` for a parameter `p i ∈ T`, and let `p i → p₀ ∈ T` and
`x i → x₀ ∈ S`. Then `x₀` is a maximizer of `F p₀` on `S`. -/
theorem IsMaxOn.of_tendsto {P X γ ι : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace γ] [Preorder γ] [OrderClosedTopology γ] {F : P → X → γ} {T : Set P}
    {S : Set X} {l : Filter ι} [l.NeBot] {p : ι → P} {x : ι → X} {p₀ : P} {x₀ : X}
    (hm : ∀ᶠ i in l, IsMaxOn (F (p i)) S (x i)) (hF : ContinuousOn (Function.uncurry F) (T ×ˢ S))
    (hp : Tendsto p l (𝓝 p₀)) (hpT : ∀ᶠ i in l, p i ∈ T) (hp₀ : p₀ ∈ T)
    (hx : Tendsto x l (𝓝 x₀)) (hxS : ∀ᶠ i in l, x i ∈ S) (hx₀ : x₀ ∈ S) :
    IsMaxOn (F p₀) S x₀ := by
  have key {u : ι → X} {y : X} (hy : y ∈ S) (hu : Tendsto u l (𝓝 y)) (huS : ∀ᶠ i in l, u i ∈ S) :
      Tendsto (fun i => F (p i) (u i)) l (𝓝 (F p₀ y)) :=
    (hF (p₀, y) ⟨hp₀, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hp.prodMk_nhds hu, hpT.and huS⟩)
  exact fun y hy => le_of_tendsto_of_tendsto (key hy tendsto_const_nhds (.of_forall fun _ => hy))
    (key hx₀ hx hxS) (hm.mono fun _ h => h hy)
