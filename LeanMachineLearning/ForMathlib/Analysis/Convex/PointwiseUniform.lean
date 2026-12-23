/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Pointwise convergence of convex functions of one variable is uniform

## Main results

* `ConvexOn.tendstoUniformlyOn_Icc`: if convex functions on `[u, v]` converge pointwise to a
  function that is continuous on `[u, v]`, then the convergence is uniform.
* `ConcaveOn.tendstoUniformlyOn_Icc`: the same for concave functions.

The index can run through an arbitrary filter.
-/

public section

open Filter Set Topology

/-- Three points control a convex function on an interval: if its values at `a`, at the midpoint `m`
and at `b` differ from `A` by at most `e`, then its values on `[a, b]` differ from `A` by at most
`3 e`. -/
private theorem ConvexOn.abs_sub_le_of_three_points {g : ℝ → ℝ} {a b A e : ℝ}
    (hg : ConvexOn ℝ (Icc a b) g) (ha : |g a - A| ≤ e) (hb : |g b - A| ≤ e)
    (hm : |g ((a + b) / 2) - A| ≤ e) {x : ℝ} (hx : x ∈ Icc a b) : |g x - A| ≤ 3 * e := by
  have hab : a ≤ b := hx.1.trans hx.2
  have he : 0 ≤ e := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb hm ⊢
  have hup : g x ≤ A + e := (hg.le_max_of_mem_segment (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab) (segment_eq_Icc hab ▸ hx)).trans
    (max_le (by linarith only [ha.2]) (by linarith only [hb.2]))
  refine ⟨?_, by linarith only [hup, he]⟩
  -- the midpoint is between `x` and the endpoint `c` on the other side, closer to `x`
  have key (c : ℝ) (hc : c ∈ Icc a b) (hgc : g c ≤ A + e) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
      (h : (1 - t) * x + t * c = (a + b) / 2) : -(3 * e) ≤ g x - A := by
    have h1 := hg.2 hx hc (by linarith only [ht]) ht0 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, h] at h1
    have h2 := mul_le_mul_of_nonneg_left hgc ht0
    by_contra! h3
    have h4 := mul_lt_mul_of_pos_left h3 (by linarith only [ht] : 0 < 1 - t)
    nlinarith only [h1, h2, h4, hm.1, mul_nonneg he (sub_nonneg.2 ht)]
  rcases lt_trichotomy x ((a + b) / 2) with h | h | h
  · have hbx : 0 < b - x := by linarith only [h, hab]
    refine key b (right_mem_Icc.2 hab) (by linarith only [hb.2]) (((a + b) / 2 - x) / (b - x))
      (div_nonneg (sub_nonneg.2 h.le) hbx.le) ?_ (by field_simp; ring)
    rw [div_le_iff₀ hbx]
    linarith only [hx.1]
  · rw [h]
    linarith only [hm.1, he]
  · have hbx : 0 < x - a := by linarith only [h, hab]
    refine key a (left_mem_Icc.2 hab) (by linarith only [ha.2]) ((x - (a + b) / 2) / (x - a))
      (div_nonneg (sub_nonneg.2 h.le) hbx.le) ?_ (by field_simp; ring)
    rw [div_le_iff₀ hbx]
    linarith only [hx.2]

/-- **Convex functions that converge pointwise on `[u, v]` to a continuous function converge
uniformly.** The limit is convex on `[u, v]`, but it need not be continuous at `u` and at `v`, so
this is an assumption. -/
theorem ConvexOn.tendstoUniformlyOn_Icc {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    {u v : ℝ} (hF : ∀ᶠ i in l, ConvexOn ℝ (Icc u v) (F i)) (hf : ContinuousOn f (Icc u v))
    (h : ∀ x ∈ Icc u v, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l (Icc u v) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousOn_iff.1 hf x hx (ε / 8) (by positivity)
  -- the endpoints of the intersection of `[u, v]` with an interval around `x`
  set a := max u (x - δ / 2)
  set b := min v (x + δ / 2)
  have hax : a ≤ x := max_le hx.1 (by linarith only [hδ])
  have hxb : x ≤ b := le_min hx.2 (by linarith only [hδ])
  have hsub : Icc a b ⊆ Icc u v := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hfab (y : ℝ) (hy : y ∈ Icc a b) : |f y - f x| < ε / 8 := by
    refine hfδ y (hsub hy) (abs_lt.2 ⟨?_, ?_⟩)
    · linarith only [(le_max_right u (x - δ / 2)).trans hy.1, hδ]
    · linarith only [hy.2.trans (min_le_right v (x + δ / 2)), hδ]
  have hab : a ≤ b := hax.trans hxb
  have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith only [hab], by linarith only [hab]⟩
  have hclose (y : ℝ) (hy : y ∈ Icc a b) : ∀ᶠ i in l, |F i y - f x| ≤ ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.1 (h y (hsub hy)) (ε / 8) (by positivity)] with i hi
    rw [Real.dist_eq] at hi
    exact (abs_sub_le _ (f y) _).trans (by linarith only [hi, hfab y hy])
  refine ⟨Icc a b, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (sub_lt_self x (half_pos hδ)) (lt_add_of_pos_right x (half_pos hδ)))]
      with y hy hy'
    exact ⟨max_le hy.1 hy'.1, le_min hy.2 hy'.2⟩
  filter_upwards [hF, hclose a (left_mem_Icc.2 hab), hclose b (right_mem_Icc.2 hab),
    hclose ((a + b) / 2) hmid] with i hi h1 h2 h3 y hy
  have h4 := (hi.subset hsub (convex_Icc a b)).abs_sub_le_of_three_points h1 h2 h3 hy
  rw [Real.dist_eq, abs_sub_comm]
  have h5 : |F i y - f y| ≤ |F i y - f x| + |f y - f x| :=
    (abs_sub_le _ (f x) _).trans_eq (by rw [abs_sub_comm (f x)])
  linarith only [h4, h5, hfab y hy, hε]

/-- **Concave functions that converge pointwise on `[u, v]` to a continuous function converge
uniformly.** -/
theorem ConcaveOn.tendstoUniformlyOn_Icc {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    {u v : ℝ} (hF : ∀ᶠ i in l, ConcaveOn ℝ (Icc u v) (F i)) (hf : ContinuousOn f (Icc u v))
    (h : ∀ x ∈ Icc u v, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l (Icc u v) := by
  have h1 := ConvexOn.tendstoUniformlyOn_Icc (F := fun i => -F i) (hF.mono fun _ hi => hi.neg)
    hf.neg fun x hx => (h x hx).neg
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  simpa only [Pi.neg_apply, Real.dist_eq, neg_sub_neg, abs_sub_comm] using h1
