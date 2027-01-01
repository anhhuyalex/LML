/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import TauCeti.Analysis.InnerProductSpace.Projection.MetricProj

/-!
# Covering numbers of compositions of Lipschitz maps

Let `U` be a subset of a complete convex set `K` in an inner product space, and let `F` be a set of
maps which are `s`-Lipschitz on `K`. If `U` is covered by `N` balls of radius `r`, and if for each
fixed point `x` of `K` the values `g x`, `g ∈ F`, are covered by `M` balls of radius `δ`, then the
values `g u`, `g ∈ F`, `u ∈ U`, are covered by `N * M` balls of radius `s * r + δ`. The centers of
the cover of `U` are projected to `K`, so they can be any points of the space. Induction gives a
bound for compositions of several maps.

## Main results

* `TauCeti.externalCoveringNumber_image2_le`: one step.
* `TauCeti.externalCoveringNumber_le_partialProd`: a chain of steps.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 16.2.
-/

public section

open Finset Metric Set
open scoped NNReal

namespace TauCeti

/-- **One step.** Let `U` be in a complete convex set `K`, with a cover by `N` balls of radius `r`.
Let the maps of the set `F` be `s`-Lipschitz on `K`, and for each `x ∈ K` let the values at `x` of
the maps of `F` have a cover by `M` balls of radius `δ`. Then the values of the maps of `F` on `U`
have a cover by `N * M` balls of radius `s * r + δ`. -/
theorem externalCoveringNumber_image2_le {E Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [PseudoMetricSpace Y] {K U : Set E} (hK : IsComplete K)
    (hKc : Convex ℝ K) (hU : U ⊆ K) {F : Set (E → Y)} {s r δ : ℝ≥0} {N M : ℕ}
    (hF : ∀ g ∈ F, LipschitzOnWith s g K) (hN : externalCoveringNumber r U ≤ N)
    (hM : ∀ x ∈ K, externalCoveringNumber δ ((fun g ↦ g x) '' F) ≤ M) :
    externalCoveringNumber (s * r + δ) (image2 (fun g x ↦ g x) F U) ≤ ((N * M : ℕ) : ℕ∞) := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have hKne : K.Nonempty := hne.mono hU
  obtain ⟨C, hCcard, hC⟩ := externalCoveringNumber_le_natCast_iff.1 hN
  have hp (v : E) : metricProj K v ∈ K := metricProj_mem hKne hK hKc v
  choose D hDcard hD using fun v : E ↦ externalCoveringNumber_le_natCast_iff.1 (hM _ (hp v))
  refine externalCoveringNumber_le_natCast_iff.2 ⟨C.biUnion D, ?_, ?_⟩
  · exact (card_biUnion_le_card_mul C D M fun v _ ↦ hDcard v).trans (Nat.mul_le_mul_right M hCcard)
  rintro _ ⟨g, hg, u, hu, rfl⟩
  obtain ⟨v, hv, huv⟩ := hC hu
  obtain ⟨w, hw, hgw⟩ := hD v (mem_image_of_mem (fun g ↦ g (metricProj K v)) hg)
  refine ⟨w, by simpa using ⟨v, hv, hw⟩, ?_⟩
  have huv' : edist u v ≤ r := huv
  have hgw' : edist (g (metricProj K v)) w ≤ δ := hgw
  have hproj : edist u (metricProj K v) ≤ r := by
    refine le_trans ?_ huv'
    rw [edist_comm, edist_comm u v, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (norm_metricProj_sub_le hK hKc v (hU hu))
  calc edist (g u) w ≤ edist (g u) (g (metricProj K v)) + edist (g (metricProj K v)) w :=
        edist_triangle _ _ _
    _ ≤ s * r + δ := add_le_add ((hF g hg (hU hu) (hp v)).trans (by gcongr)) hgw'
    _ = ((s * r + δ : ℝ≥0) : ENNReal) := by push_cast; rfl

/-- **A chain of steps.** For `i ≤ L` let `U i` be a subset of a complete convex set `K i` of an
inner product space, such that every point of `U (i + 1)` is the value of a map of `F i` at a point
of `U i`. Let the maps of `F i` be `s i`-Lipschitz on `K i`, and for each `x ∈ K i` let their values
at `x` have a cover by `M i` balls of radius `δ i`. If `U 0` has at most one point, then `U i` has a
cover by `∏ j < i, M j` balls of radius `r i`, where `r 0 = 0` and `r (i + 1) = s i * r i + δ i`. -/
theorem externalCoveringNumber_le_partialProd {L : ℕ} {E : Fin (L + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] {K U : ∀ i, Set (E i)}
    (hK : ∀ i, IsComplete (K i)) (hKc : ∀ i, Convex ℝ (K i)) (hU : ∀ i, U i ⊆ K i)
    (h0 : (U 0).Subsingleton) {F : ∀ i : Fin L, Set (E i.castSucc → E i.succ)}
    (hUF : ∀ i : Fin L, U i.succ ⊆ image2 (fun g x ↦ g x) (F i) (U i.castSucc))
    {s δ : Fin L → ℝ≥0} {r : Fin (L + 1) → ℝ≥0} {M : Fin L → ℕ}
    (hr : ∀ i : Fin L, r i.succ = s i * r i.castSucc + δ i)
    (hF : ∀ i : Fin L, ∀ g ∈ F i, LipschitzOnWith (s i) g (K i.castSucc))
    (hM : ∀ i : Fin L, ∀ x ∈ K i.castSucc,
      externalCoveringNumber (δ i) ((fun g ↦ g x) '' F i) ≤ M i)
    (i : Fin (L + 1)) : externalCoveringNumber (r i) (U i) ≤ (Fin.partialProd M i : ℕ) := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.partialProd_zero, Nat.cast_one]
    exact (externalCoveringNumber_le_encard_self _).trans (encard_le_one_iff_subsingleton.2 h0)
  | succ i ih =>
    rw [Fin.partialProd_succ, hr]
    exact (externalCoveringNumber_mono_set (hUF i)).trans
      (externalCoveringNumber_image2_le (hK _) (hKc _) (hU _) (hF i) ih (hM i))

end TauCeti
