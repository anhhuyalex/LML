/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The slope at a maximizer of a perturbed function

Let `φ + e ρ_e` be a family of functions on a compact set, for small `e > 0`. If the supremum of
`φ + e ρ_e` is at least `m + e b(e)`, where `m` is an upper bound of `φ` and `b(e)` tends to `A`,
then `φ` has a maximizer with the value `m` at which the slopes are asymptotically at least `A`: a
number that bounds the slopes near this point for small `e` is at least `A`. This is the part of
Danskin's envelope theorem that gives a maximizer with a large slope. The envelope theorem itself is
derived from it in `Analysis/Calculus/UniqueMaximizerEnvelope`.

## Main results

* `IsCompact.exists_eq_forall_le_of_eventually_le`
-/

@[expose] public section

open Filter Topology Set

/-- **A maximizer with an asymptotically large slope.** Let `K` be compact and let `φ ≤ m` be upper
semicontinuous on `K`. Let the slopes `ρ e` be bounded from above near each point of `K`, for `e`
along a filter `l` that tends to `0` from the right. If along `l` there is a point `p` of `K` with
`m + e b(e) ≤ φ p + e ρ e p`, and `b(e)` tends to `A`, then there is a point `p` of `K` with
`φ p = m` such that each local upper bound of the slopes at `p` is at least `A`. -/
theorem IsCompact.exists_eq_forall_le_of_eventually_le {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) {φ : X → ℝ} {ρ : ℝ → X → ℝ}
    {b : ℝ → ℝ} {m A : ℝ} (hφ : UpperSemicontinuousOn φ K) (hφm : ∀ p ∈ K, φ p ≤ m)
    (hρ : ∀ p ∈ K, ∃ B, ∀ᶠ q in l ×ˢ 𝓝[K] p, ρ q.1 q.2 ≤ B) (hb : Tendsto b l (𝓝 A))
    (h : ∀ᶠ e in l, ∃ p ∈ K, m + e * b e ≤ φ p + e * ρ e p) :
    ∃ p ∈ K, φ p = m ∧ ∀ B, (∀ᶠ q in l ×ˢ 𝓝[K] p, ρ q.1 q.2 ≤ B) → A ≤ B := by
  have : Nonempty X := h.exists.elim fun _ hp => ⟨hp.choose⟩
  obtain ⟨p, hp⟩ := h.choice
  -- a limit point of the points `p e`
  have hU := Ultrafilter.of_le l
  set U := Ultrafilter.of l
  obtain ⟨x, hx, hle⟩ := hK.ultrafilter_le_nhds (U.map p)
    (le_principal_iff.2 (hU (hp.mono fun _ h => h.1)))
  have hpx : Tendsto p U (𝓝[K] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hle, hU (hp.mono fun _ h => h.1)⟩
  have hq : Tendsto (fun e => (e, p e)) U (l ×ˢ 𝓝[K] x) := (tendsto_id'.2 hU).prodMk hpx
  have hpos : ∀ᶠ e in (U : Filter ℝ), 0 < e := hU (hl self_mem_nhdsWithin)
  refine ⟨x, hx, (hφm x hx).antisymm (le_of_forall_lt fun m' hm' => ?_), fun B hB => ?_⟩
  · obtain ⟨m₁, hm₁, hm₁m⟩ := exists_between hm'
    obtain ⟨B, hB⟩ := hρ x hx
    refine hm₁.trans_le (le_of_not_gt fun hlt => ?_)
    have h1 : Tendsto (fun e => m + e * (b e - B)) l (𝓝 m) := by
      simpa using ((tendsto_id'.2 (hl.trans nhdsWithin_le_nhds)).mul (hb.sub_const B)).const_add m
    have h2 : ∀ᶠ e in (U : Filter ℝ), _ ∧ _ := hU ((h1.eventually_const_lt hm₁m).and hp)
    obtain ⟨e, h3, h4, ⟨h5, -, h6⟩, h7⟩ := ((hpx.eventually (hφ x hx m₁ hlt)).and
      ((hq.eventually hB).and (h2.and hpos))).exists
    linarith [mul_le_mul_of_nonneg_left h4 h7.le, mul_sub e (b e) B]
  · refine le_of_tendsto (hb.mono_left hU) ?_
    filter_upwards [hq.eventually hB, hU hp, hpos] with e h1 h2 h3
    exact (le_of_mul_le_mul_left (by linarith [h2.2, hφm _ h2.1]) h3).trans h1
