/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Convergence to a point with a unique value

* `IsCompact.tendsto_nhds_of_unique_preimage`: on a compact set, `f (u i) → f x₀` implies `u i → x₀`
  if `x₀` is the only point with the value `f x₀`.
-/

@[expose] public section

open Filter Set Topology

/-- **A value that is taken only once determines the limit.** Let `f` be continuous on a compact set
`K`, and let `x₀` be the only point of `K` with the value `f x₀`. If `u i ∈ K` and
`f (u i) → f x₀`, then `u i → x₀`. For the maximum of a real function this says that approximate
maximizers converge to the unique maximizer. -/
theorem IsCompact.tendsto_nhds_of_unique_preimage {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} {f : X → Y} {x₀ : X} {l : Filter ι} {u : ι → X}
    (hK : IsCompact K) (hf : ContinuousOn f K) (huniq : ∀ x ∈ K, f x = f x₀ → x = x₀)
    (hu : ∀ᶠ i in l, u i ∈ K) (h : Tendsto (fun i => f (u i)) l (𝓝 (f x₀))) :
    Tendsto u l (𝓝 x₀) := by
  refine hK.tendsto_nhds_of_unique_mapClusterPt hu fun x hx hcl => huniq x hx ?_
  obtain ⟨F, hFl, hF⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hFK : Tendsto u F (𝓝[K] x) := tendsto_nhdsWithin_iff.2 ⟨hF, hFl hu⟩
  exact tendsto_nhds_unique ((hf x hx).tendsto.comp hFK) (h.mono_left hFl)
