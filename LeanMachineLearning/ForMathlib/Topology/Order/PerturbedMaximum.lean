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

Let `φ + e ρ_e` be a family of functions on a compact set, for small `e > 0`, with slopes `ρ_e` that
are nondecreasing in `e`. If the supremum of `φ + e ρ_e` is at least `m + e b(e)`, where `m` is an
upper bound of `φ` and `b(e)` tends to `A`, then `φ` has a maximizer with the value `m` at which all
the slopes are at least `A`. This is the part of the envelope theorem of Danskin that gives a
maximizer with a large slope. The slopes only have to be upper semicontinuous for each fixed `e`.
Joint continuity in `e` and the point is replaced by the monotonicity in `e`.

## Main results

* `IsCompact.exists_eq_forall_le_of_eventually_exists_add_mul_le`
-/

@[expose] public section

open Filter Topology Set

/-- **A maximizer with a large slope.** Let `K` be compact and let `φ ≤ m` on `K`. Let the slopes
`ρ e` be upper semicontinuous on `K` and nondecreasing in `e ∈ (0, 1]`. If for all small `e > 0`
there is a point `p` of `K` with `m + e b(e) ≤ φ p + e ρ e p`, and `b(e)` tends to `A` as `e` tends
to `0`, then there is a point `p` of `K` with `φ p = m` and `A ≤ ρ e p` for all `e ∈ (0, 1]`. -/
theorem IsCompact.exists_eq_forall_le_of_eventually_exists_add_mul_le {X : Type*}
    [TopologicalSpace X] {K : Set X} (hK : IsCompact K) {φ : X → ℝ} {ρ : ℝ → X → ℝ} {b : ℝ → ℝ}
    {m A : ℝ} (hφ : UpperSemicontinuousOn φ K) (hφm : ∀ p ∈ K, φ p ≤ m)
    (hρ : ∀ e ∈ Ioc (0 : ℝ) 1, UpperSemicontinuousOn (ρ e) K)
    (hmono : ∀ p ∈ K, MonotoneOn (ρ · p) (Ioc 0 1)) (hb : Tendsto b (𝓝[>] 0) (𝓝 A))
    (h : ∀ᶠ e in 𝓝[>] 0, ∃ p ∈ K, m + e * b e ≤ φ p + e * ρ e p) :
    ∃ p ∈ K, φ p = m ∧ ∀ e ∈ Ioc (0 : ℝ) 1, A ≤ ρ e p := by
  have : Nonempty X := h.exists.elim fun _ hp => ⟨hp.choose⟩
  obtain ⟨p, hp⟩ := h.choice
  -- a limit point of the points `p e`
  have hU := Ultrafilter.of_le (𝓝[>] (0 : ℝ))
  set U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  obtain ⟨x, hx, hle⟩ := hK.ultrafilter_le_nhds (U.map p)
    (le_principal_iff.2 (hU (hp.mono fun _ h => h.1)))
  have hpx : Tendsto p U (𝓝[K] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hle, hU (hp.mono fun _ h => h.1)⟩
  have hb' (e : ℝ) (he : e ∈ Ioc (0 : ℝ) 1) : A ≤ ρ e x := by
    refine le_of_forall_lt fun B hB => ?_
    obtain ⟨B', hB', hBA⟩ := exists_between hB
    refine hB'.trans_le (le_of_not_gt fun hlt => ?_)
    have h1 := hpx.eventually (hρ e he x hx B' hlt)
    have h2 := hU (hp.and ((hb.eventually_const_lt hBA).and (Ioo_mem_nhdsGT he.1)))
    obtain ⟨e', h3, ⟨h4, h5⟩, h6, h7⟩ := (h1.and h2).exists
    have h8 := hmono _ h4 ⟨h7.1, h7.2.le.trans he.2⟩ he h7.2.le
    have h9 : e' * b e' ≤ e' * ρ e' (p e') := by linarith [hφm _ h4]
    have h10 := le_of_mul_le_mul_left h9 h7.1
    dsimp only at h8
    linarith
  refine ⟨x, hx, (hφm x hx).antisymm (le_of_forall_lt fun m' hm' => ?_), hb'⟩
  obtain ⟨m₁, hm₁, hm₁m⟩ := exists_between hm'
  refine hm₁.trans_le (le_of_not_gt fun hlt => ?_)
  have h1 := hpx.eventually (hφ x hx m₁ hlt)
  have h2 := hpx.eventually (hρ 1 ⟨one_pos, le_rfl⟩ x hx (ρ 1 x + 1) (lt_add_one _))
  have h3 : Tendsto (fun e => m + e * (b e - (ρ 1 x + 1))) (𝓝[>] 0) (𝓝 m) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
      (hb.sub_const (ρ 1 x + 1))).const_add m
  have h4 := hU (hp.and ((h3.eventually_const_lt hm₁m).and (Ioo_mem_nhdsGT one_pos)))
  obtain ⟨e, ⟨h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩ := ((h1.and h2).and h4).exists
  have h11 := hmono _ h7 ⟨h10.1, h10.2.le⟩ ⟨one_pos, le_rfl⟩ h10.2.le
  dsimp only at h11
  have := mul_le_mul_of_nonneg_left (h11.trans h6.le) h10.1.le
  linarith [mul_sub e (b e) (ρ 1 x + 1)]
