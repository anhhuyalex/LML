/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniform dependence on compact sets

If a continuous map `f` determines a second continuous map `g` on a compact set (`f a = f b`
implies `g a = g b`), then it does so uniformly. The typical use is a compact set of
(parameter, solution) pairs on which the solution is unique: the solution is then uniformly
continuous in the parameter.
-/

@[expose] public section

open Set Filter
open scoped Topology Uniformity

theorem IsCompact.exists_mem_uniformity_of_factors {Z X Y : Type*} [TopologicalSpace Z]
    [UniformSpace X] [T2Space X] [UniformSpace Y] {S : Set Z} (hS : IsCompact S) {f : Z → X}
    {g : Z → Y} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfg : ∀ a ∈ S, ∀ b ∈ S, f a = f b → g a = g b) {V : Set (Y × Y)} (hV : V ∈ 𝓤 Y) :
    ∃ U ∈ 𝓤 X, ∀ a ∈ S, ∀ b ∈ S, (f a, f b) ∈ U → (g a, g b) ∈ V := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have : CompactSpace (f '' S) := isCompact_iff_compactSpace.1 (hS.image_of_continuousOn hf)
  let f' : S → f '' S := (mapsTo_image f S).restrict f S (f '' S)
  have hf' : Continuous f' := hf.mapsToRestrict _
  have hsurj : Function.Surjective f' := fun ⟨_, a, ha, h⟩ => ⟨⟨a, ha⟩, Subtype.ext h⟩
  have hq : Topology.IsQuotientMap f' := hf'.isClosedMap.isQuotientMap hf' hsurj
  let g' : f '' S → Y := fun x => g (Function.surjInv hsurj x).val
  have hcomp (a : S) : g' (f' a) = g a :=
    hfg _ (Function.surjInv hsurj (f' a)).property _ a.property
      (congrArg Subtype.val (Function.surjInv_eq hsurj (f' a)))
  have hg' : Continuous g' := hq.continuous_iff.2 <| by
    rw [show g' ∘ f' = S.domRestrict g from funext hcomp]
    exact hg.domRestrict
  obtain ⟨U, hU, hsub⟩ := mem_comap.1 (CompactSpace.uniformContinuous_of_continuous hg' hV)
  refine ⟨U, hU, fun a ha b hb hab => ?_⟩
  have h := @hsub (f' ⟨a, ha⟩, f' ⟨b, hb⟩) hab
  simpa only [mem_preimage, hcomp] using h

/-- The metric product form used for the hard critical point. -/
theorem IsCompact.exists_forall_dist_snd_le_of_dist_fst_le {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {S : Set (X × Y)} (hS : IsCompact S)
    (huniq : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a.2 = b.2) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ S, ∀ b ∈ S, dist a.1 b.1 ≤ δ → dist a.2 b.2 ≤ ε := by
  obtain ⟨U, hU, h⟩ := hS.exists_mem_uniformity_of_factors continuous_fst.continuousOn
    continuous_snd.continuousOn (fun a ha b hb hab => huniq a ha b hb hab)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.1 hU
  exact ⟨δ / 2, half_pos hδ, fun a ha b hb hab =>
    (h a ha b hb (hsub (hab.trans_lt (half_lt_self hδ)))).le⟩
