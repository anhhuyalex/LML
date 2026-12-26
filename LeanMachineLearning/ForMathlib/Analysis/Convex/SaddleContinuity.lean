/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Minimizers and saddle points depend continuously on a parameter

Let `f a` be quasiconvex functions that converge, locally uniformly near `x₀`, to a function with a
strict minimum at `x₀`. Then `f a` is eventually larger than the limit minimum outside any
neighborhood of `x₀`, also far away from `x₀`, where no convergence is assumed. For a function of
two variables, applying this in each variable confines the saddle points.

## Main statements

* `eventually_forall_le_of_quasiconvexOn`: the lower bounds near and away from `x₀`.
* `tendsto_and_tendsto_of_saddle`: saddle points converge to a strict saddle point of the limit.
-/

public section

open Filter Metric Set
open scoped Topology

/-- **Quasiconvex functions near a strict minimum.** Let the functions `f a` be quasiconvex on
a neighborhood `S` of `x₀`, and suppose `f a x' → g x` as `a` runs along `l` and `x' → x`, for each
`x ∈ S`. If `g` has a strict minimum over `S` at `x₀`, then for each `ε > 0` there is `δ > 0` such
that eventually `f a ≥ g x₀ + δ` on the points of `S` at distance at least `ε` from `x₀`, and
`f a ≥ g x₀ - η` on all of `S`, for every `η > 0`. -/
theorem eventually_forall_le_of_quasiconvexOn {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {l : Filter ι} {f : ι → E → ℝ} {g : E → ℝ} {S : Set E}
    {x₀ : E} (hS : S ∈ 𝓝 x₀) (hq : ∀ᶠ a in l, QuasiconvexOn ℝ S (f a)) (hg : ContinuousOn g S)
    (hlim : ∀ x ∈ S, Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)))
    (hmin : ∀ x ∈ S, x ≠ x₀ → g x₀ < g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ η > 0, ∀ᶠ a in l, ∀ x ∈ S,
      g x₀ - η ≤ f a x ∧ (ε ≤ dist x x₀ → g x₀ + δ ≤ f a x) := by
  obtain ⟨r₀, hr₀, hrS⟩ := nhds_basis_closedBall.mem_iff.1 hS
  obtain ⟨r, hr, hrr, hrε⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ ε := ⟨_, lt_min hr₀ hε, min_le_left _ _,
    min_le_right _ _⟩
  replace hrS := (closedBall_subset_closedBall hrr).trans hrS
  have hx₀ : x₀ ∈ S := mem_of_mem_nhds hS
  -- a lower bound for `g` on a compact set `K` passes to `f a`
  have hcomp (K : Set E) (hK : IsCompact K) (hKS : K ⊆ S) (c : ℝ) (hc : ∀ x ∈ K, c < g x) :
      ∀ᶠ a in l, ∀ x ∈ K, c < f a x := by
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (hK.mem_prod_nhdsSet_of_forall
      fun x hx => (hlim x (hKS hx)).eventually_const_lt (hc x hx))
    exact hp.mono fun a ha x hx => hpq ha (subset_of_mem_nhdsSet hq hx)
  obtain ⟨δ, hδ, hsph⟩ : ∃ δ > 0, ∀ x ∈ sphere x₀ r, g x₀ + δ < g x := by
    rcases (sphere x₀ r).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨y, hy, hymin⟩ := (isCompact_sphere x₀ r).exists_isMinOn h
      (hg.mono (sphere_subset_closedBall.trans hrS))
    have hlt := hmin y (hrS (sphere_subset_closedBall hy)) (ne_of_mem_sphere hy hr.ne')
    exact ⟨(g y - g x₀) / 2, by linarith, fun x hx => by linarith [isMinOn_iff.1 hymin x hx]⟩
  refine ⟨δ, hδ, fun η hη => ?_⟩
  have hat : Tendsto (fun a => f a x₀) l (𝓝 (g x₀)) :=
    (hlim x₀ hx₀).comp (tendsto_id.prodMk tendsto_const_nhds)
  filter_upwards [hq, hat.eventually_lt_const (lt_add_of_pos_right _ hδ),
    hcomp _ (isCompact_sphere x₀ r) (sphere_subset_closedBall.trans hrS) _ hsph,
    hcomp _ (isCompact_closedBall x₀ r) hrS (g x₀ - η) fun x hx => by
      rcases eq_or_ne x x₀ with rfl | hne
      · linarith
      · linarith [hmin x (hrS hx) hne]] with a hqa ha₀ hs hb
  -- the segment from `x₀` to a point outside the ball meets the sphere
  have hout : ∀ x ∈ S, r ≤ dist x x₀ → g x₀ + δ < f a x := fun x hx hrx => by
    have hd : 0 < dist x x₀ := hr.trans_le hrx
    have hy : AffineMap.lineMap x₀ x (r / dist x x₀) ∈ sphere x₀ r := by
      rw [mem_sphere, dist_lineMap_left, dist_comm x₀ x, Real.norm_of_nonneg (by positivity)]
      exact div_mul_cancel₀ _ hd.ne'
    have hseg : AffineMap.lineMap x₀ x (r / dist x x₀) ∈ segment ℝ x₀ x := by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨by positivity, (div_le_one hd).2 hrx⟩
    by_contra! hle
    exact (hs _ hy).not_ge ((hqa _).segment_subset ⟨hx₀, ha₀.le⟩ ⟨hx, hle⟩ hseg).2
  intro x hx
  refine ⟨?_, fun hεx => (hout x hx (hrε.trans hεx)).le⟩
  rcases le_total r (dist x x₀) with h | h
  · linarith [hout x hx h]
  · exact (hb x (mem_closedBall.2 h)).le

/-- **Saddle points depend continuously on a parameter.** Suppose `(x a, y a) ∈ S × T` is a
saddle point of `G a` (minimum in the first variable, maximum in the second), compared only with
the points of the lines through `(x₀, y₀)`. Suppose that `G a (·, y₀)` is quasiconvex on `S`,
`G a (x₀, ·)` is quasiconcave on `T`, and that these two functions converge, locally uniformly, to
those of a function `H` with a strict saddle point at `(x₀, y₀)`. Then `x a → x₀` and
`y a → y₀`. -/
theorem tendsto_and_tendsto_of_saddle {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] {l : Filter ι}
    {G : ι → E → F → ℝ} {H : E → F → ℝ} {S : Set E} {T : Set F} {x : ι → E} {y : ι → F}
    {x₀ : E} {y₀ : F} (hS : S ∈ 𝓝 x₀) (hT : T ∈ 𝓝 y₀) (hmem : ∀ᶠ a in l, x a ∈ S ∧ y a ∈ T)
    (hsaddle : ∀ᶠ a in l, G a (x a) y₀ ≤ G a (x a) (y a) ∧ G a (x a) (y a) ≤ G a x₀ (y a))
    (hqS : ∀ᶠ a in l, QuasiconvexOn ℝ S fun u => G a u y₀)
    (hqT : ∀ᶠ a in l, QuasiconcaveOn ℝ T (G a x₀))
    (hHS : ContinuousOn (fun u => H u y₀) S) (hHT : ContinuousOn (H x₀) T)
    (hlimS : ∀ u ∈ S, Tendsto (fun p : ι × E => G p.1 p.2 y₀) (l ×ˢ 𝓝 u) (𝓝 (H u y₀)))
    (hlimT : ∀ v ∈ T, Tendsto (fun p : ι × F => G p.1 x₀ p.2) (l ×ˢ 𝓝 v) (𝓝 (H x₀ v)))
    (hmin : ∀ u ∈ S, u ≠ x₀ → H x₀ y₀ < H u y₀) (hmax : ∀ v ∈ T, v ≠ y₀ → H x₀ v < H x₀ y₀) :
    Tendsto x l (𝓝 x₀) ∧ Tendsto y l (𝓝 y₀) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds, ← forall₂_and]
  intro ε hε
  obtain ⟨δ, hδ, h₁⟩ := eventually_forall_le_of_quasiconvexOn hS hqS hHS hlimS hmin hε
  obtain ⟨δ', hδ', h₂⟩ := eventually_forall_le_of_quasiconvexOn (f := fun a v => -G a x₀ v)
    (g := fun v => -H x₀ v) hT (hqT.mono fun a ha r => by simpa only [neg_le] using ha (-r)) hHT.neg
    (fun v hv => (hlimT v hv).neg) (fun v hv hne => neg_lt_neg (hmax v hv hne)) hε
  rw [← eventually_and]
  filter_upwards [hmem, hsaddle, h₁ (δ' / 2) (half_pos hδ'), h₂ (δ / 2) (half_pos hδ)]
    with a ha hs h₁ h₂
  obtain ⟨h₁, h₁'⟩ := h₁ _ ha.1
  obtain ⟨h₂, h₂'⟩ := h₂ _ ha.2
  exact ⟨lt_of_not_ge fun h => by linarith [h₁' h], lt_of_not_ge fun h => by linarith [h₂' h]⟩
