/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
import LeanMachineLearning.ForMathlib.Order.Filter.Extr

/-!
# The envelope theorem for a supremum of affine functions of the parameter

Let `K` be a compact set and `G, ℓ` be continuous on `K`. The value function
`Ψ h = sup_{t ∈ K} (G t + h ℓ t)` is a supremum of affine functions of `h`, hence convex. Its right
(left) derivative at `h₀` is the largest (smallest) slope `ℓ t` among the maximizers `t` at `h₀`;
it is differentiable there when all maximizers have the same slope. The proof replaces `K` by its
compact image in the plane under `t ↦ (G t + h₀ ℓ t, ℓ t)`, so no separation axiom is needed.

The last theorem is the envelope theorem of Danskin for functions `F h t` that are differentiable in
the parameter `h`, at a unique maximizer. The value function does not have to be convex.

## Main results

* `hasDerivWithinAt_Ioi_sSup_image_add_mul`, `hasDerivWithinAt_Iio_sSup_image_add_mul`:
  one-sided derivatives.
* `hasDerivAt_sSup_image_add_mul`: differentiability when the maximal slope is unique.
* `HasDerivAt.eq_of_isMaxOn_sSup_image_add_mul`: the converse direction.
* `hasDerivAt_sSup_image_of_unique_isMaxOn`: the supremum of differentiable functions.

## References

* J. M. Danskin, *The theory of max-min and its applications*, 1967.
-/

@[expose] public section

open Set Filter Topology Metric Function

/-- On a compact set of pairs (value `a`-bounded, slope), the affine functions `p.1 + s p.2` with
small `s > 0` are at most `a + s (b + ε)`, where `b` bounds the slopes of the maximal values. -/
private theorem eventually_add_mul_le_of_isCompact {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    {a b h₀ ε : ℝ} (ha : ∀ p ∈ C, p.1 ≤ a) (hb : ∀ p ∈ C, p.1 = a → p.2 ≤ b) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] h₀, ∀ p ∈ C, p.1 + (h - h₀) * p.2 ≤ a + (h - h₀) * (b + ε) := by
  set U := C ∩ {p | b + ε ≤ p.2} with hU
  have hUc : IsCompact U := hC.inter_right (isClosed_le continuous_const continuous_snd)
  -- the values of the steep points stay a definite amount below `a`
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ p ∈ U, p.1 ≤ a - g := by
    rcases U.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q, hq, hqmax⟩ := hUc.exists_isMaxOn h continuous_fst.continuousOn
      have hlt : q.1 < a := (ha q hq.1).lt_of_ne fun he => by
        have h1 := hb q hq.1 he
        have h2 : b + ε ≤ q.2 := hq.2
        linarith
      exact ⟨a - q.1, sub_pos.2 hlt, fun p hp => by
        have : p.1 ≤ q.1 := hqmax hp
        linarith⟩
  have hsmall : ∀ᶠ h in 𝓝 h₀, ∀ p ∈ C, (h - h₀) * (p.2 - (b + ε)) < g := by
    refine hC.eventually_forall_of_forall_eventually fun p _ => ?_
    have hc : Continuous fun q : ℝ × ℝ × ℝ => (q.1 - h₀) * (q.2.2 - (b + ε)) := by fun_prop
    exact hc.tendsto (h₀, p) |>.eventually_lt_const (by simpa using hg)
  filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with h hh (hlt : h₀ < h) p hp
  have hs : 0 ≤ h - h₀ := (sub_pos.2 hlt).le
  by_cases hsteep : b + ε ≤ p.2
  · have h1 := hgap p ⟨hp, hsteep⟩
    have h2 := hh p hp
    have h3 : 0 ≤ (h - h₀) * (b + ε) + ((h - h₀) * (p.2 - (b + ε)) - (h - h₀) * p.2) := by
      ring_nf; rfl
    linarith
  · exact add_le_add (ha p hp) (mul_le_mul_of_nonneg_left (not_le.1 hsteep).le hs)

variable {T : Type*} [TopologicalSpace T] {K : Set T} {G ℓ : T → ℝ} {h₀ : ℝ} {t₀ : T}

/-- **One-sided envelope theorem** (Danskin), from the right. Let `G, ℓ` be continuous on the
compact set `K`, and let `t₀` have the largest slope `ℓ t₀` among the maximizers of `G + h₀ ℓ`.
Then `h ↦ sup_{t ∈ K} (G t + h ℓ t)` has right derivative `ℓ t₀` at `h₀`. -/
theorem hasDerivWithinAt_Ioi_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t ≤ ℓ t₀) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) (Ioi h₀) h₀ := by
  -- only the pairs (value at `h₀`, slope) matter; they form a compact set in the plane
  set C : Set (ℝ × ℝ) := (fun t => (G t + h₀ * ℓ t, ℓ t)) '' K with hC
  have hCc : IsCompact C := hK.image_of_continuousOn ((hG.add (hℓ.const_mul h₀)).prodMk hℓ)
  set a := G t₀ + h₀ * ℓ t₀ with ha
  have hCa : ∀ p ∈ C, p.1 ≤ a := by rintro p ⟨t, ht, rfl⟩; exact hmax ht
  have hCb : ∀ p ∈ C, p.1 = a → p.2 ≤ ℓ t₀ := by
    rintro p ⟨t, ht, rfl⟩ he
    exact hslope t ht fun u hu => (hmax hu).trans_eq he.symm
  have hsplit : ∀ h : ℝ, ∀ t, G t + h * ℓ t = (G t + h₀ * ℓ t) + (h - h₀) * ℓ t := by
    intro h t; ring
  have hlow : ∀ h : ℝ, a + (h - h₀) * ℓ t₀ ≤ sSup ((fun t => G t + h * ℓ t) '' K) := fun h => by
    rw [ha, ← hsplit]
    exact le_csSup (hK.image_of_continuousOn (hG.add (hℓ.const_mul h))).bddAbove ⟨t₀, ht₀, rfl⟩
  have hval : sSup ((fun t => G t + h₀ * ℓ t) '' K) = a :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, forall_mem_image.2 hmax⟩
  have hup : ∀ ε > 0, ∀ᶠ h in 𝓝[>] h₀,
      sSup ((fun t => G t + h * ℓ t) '' K) ≤ a + (h - h₀) * (ℓ t₀ + ε) := fun ε hε => by
    filter_upwards [eventually_add_mul_le_of_isCompact hCc hCa hCb hε] with h hh
    refine csSup_le ⟨_, t₀, ht₀, rfl⟩ (forall_mem_image.2 fun t ht => ?_)
    rw [hsplit]
    exact hh _ ⟨t, ht, rfl⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hup (ε / 2) (half_pos hε), self_mem_nhdsWithin] with h hh (hlt : h₀ < h)
  have hd : 0 < h - h₀ := sub_pos.2 hlt
  have h1 : ℓ t₀ ≤ slope (fun h => sSup ((fun t => G t + h * ℓ t) '' K)) h₀ h := by
    rw [slope_def_field, le_div_iff₀ hd, hval]; linarith [hlow h]
  have h2 : slope (fun h => sSup ((fun t => G t + h * ℓ t) '' K)) h₀ h ≤ ℓ t₀ + ε / 2 := by
    rw [slope_def_field, div_le_iff₀ hd, hval]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **One-sided envelope theorem** (Danskin), from the left: the left derivative is the smallest
slope among the maximizers. -/
theorem hasDerivWithinAt_Iio_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t₀ ≤ ℓ t) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) (Iio h₀) h₀ := by
  have hr := hasDerivWithinAt_Ioi_sSup_image_add_mul (h₀ := -h₀) (ℓ := fun t => -ℓ t) hK hG
    hℓ.neg ht₀ (by simpa only [neg_mul_neg] using hmax)
    (by simpa only [neg_mul_neg, neg_le_neg_iff] using hslope)
  simp only [mul_neg, ← neg_mul] at hr
  have h := HasDerivWithinAt.comp h₀ hr (hasDerivAt_neg h₀).hasDerivWithinAt
    fun x hx => mem_Ioi.2 (neg_lt_neg (mem_Iio.1 hx))
  simpa only [Function.comp_def, neg_neg, mul_neg_one] using h

/-- **Envelope theorem for a supremum of affine functions.** If all maximizers of `G + h₀ ℓ` on
the compact set `K` have the same slope `ℓ t₀` (for instance if the maximizer is unique), then
`h ↦ sup_{t ∈ K} (G t + h ℓ t)` has derivative `ℓ t₀` at `h₀`. -/
theorem hasDerivAt_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t = ℓ t₀) :
    HasDerivAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) h₀ := by
  have hr := hasDerivWithinAt_Ioi_sSup_image_add_mul hK hG hℓ ht₀ hmax
    fun t ht h => (hslope t ht h).le
  have hl := hasDerivWithinAt_Iio_sSup_image_add_mul hK hG hℓ ht₀ hmax
    fun t ht h => (hslope t ht h).ge
  exact (hasDerivWithinAt_Iio_iff_Iic.1 hl).union (hasDerivWithinAt_Ioi_iff_Ici.1 hr)
    |>.hasDerivAt (by simp)

/-- At a differentiability point of a supremum of affine functions, every maximizer has slope
equal to the derivative. Only boundedness of the affine family near that point is needed.
In particular, two maximizing slopes that differ force nondifferentiability. -/
theorem HasDerivAt.eq_of_isMaxOn_sSup_image_add_mul {T : Type*} {K : Set T}
    {G ℓ : T → ℝ} {h₀ d : ℝ} {t : T}
    (hd : HasDerivAt (fun h : ℝ => sSup ((fun u => G u + h * ℓ u) '' K)) d h₀)
    (hbdd : ∀ᶠ h in 𝓝 h₀, BddAbove ((fun u => G u + h * ℓ u) '' K))
    (ht : t ∈ K) (hmax : IsMaxOn (fun u => G u + h₀ * ℓ u) K t) :
    d = ℓ t := by
  let Φ (h : ℝ) := sSup ((fun u => G u + h * ℓ u) '' K)
  have hΦ : Φ h₀ = G t + h₀ * ℓ t := IsGreatest.csSup_eq
    ⟨⟨t, ht, rfl⟩, fun _ ⟨u, hu, he⟩ => he ▸ hmax hu⟩
  have hmin : IsLocalMin (fun h => Φ h - (G t + h * ℓ t)) h₀ := by
    filter_upwards [hbdd] with h hh
    rw [hΦ, sub_self, sub_nonneg]
    exact le_csSup hh ⟨t, ht, rfl⟩
  have hlin : HasDerivAt (fun h : ℝ => G t + h * ℓ t) (ℓ t) h₀ := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id h₀).mul_const (ℓ t)).const_add (G t)
  exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero (hd.sub hlin))

/-- **Envelope theorem for a supremum of differentiable functions** (Danskin). Let `K` be compact
and let `F h t` and its derivative `F' h t` in the parameter `h` be jointly continuous for `t ∈ K`.
If `t₀ ∈ K` is the unique maximizer of `F h₀` on `K`, then `h ↦ sup_{t ∈ K} F h t` has the
derivative `F' h₀ t₀` at `h₀`. -/
theorem hasDerivAt_sSup_image_of_unique_isMaxOn {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsCompact K) {F F' : ℝ → T → ℝ} (hF : ContinuousOn (uncurry F) (univ ×ˢ K))
    (hF' : ContinuousOn (uncurry F') (univ ×ˢ K))
    (hd : ∀ h, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) {h₀ : ℝ} {t₀ : T} (ht₀ : t₀ ∈ K)
    (huniq : ∀ t ∈ K, IsMaxOn (F h₀) K t → t = t₀) :
    HasDerivAt (fun h => sSup (F h '' K)) (F' h₀ t₀) h₀ := by
  have hFc : ∀ h, ContinuousOn (F h) K := fun h =>
    hF.comp (by fun_prop : Continuous fun t : T => (h, t)).continuousOn fun t ht => ⟨trivial, ht⟩
  choose t htK htm using fun h => hK.exists_isMaxOn ⟨t₀, ht₀⟩ (hFc h)
  have hsup : ∀ h, sSup (F h '' K) = F h (t h) := fun h =>
    ((htm h).isGreatest_image (htK h)).csSup_eq
  have hlim : Tendsto t (𝓝 h₀) (𝓝[K] t₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall htK)
      fun y hy hcl => huniq y hy fun x hx => ?_, .of_forall htK⟩
    by_contra hlt
    have h1 : ∀ᶠ p in 𝓝 h₀ ×ˢ 𝓝[K] y, F p.1 p.2 < F p.1 x := by
      have hy' := hF (h₀, y) ⟨trivial, hy⟩
      have hx' := hF (h₀, x) ⟨trivial, hx⟩
      rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] at hy' hx'
      exact hy'.eventually_lt (hx'.comp (tendsto_fst.prodMk
        (tendsto_const_pure.mono_right (pure_le_nhdsWithin hx)))) (not_le.1 hlt)
    obtain ⟨U, hU, W, hW, h⟩ := mem_prod_iff.1 h1
    obtain ⟨W', hW', hW''⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hW
    obtain ⟨h', ht', hhU⟩ := ((mapClusterPt_iff_frequently.1 hcl W' hW').and_eventually hU).exists
    exact not_le.2 (h (mk_mem_prod hhU (hW'' ⟨ht', htK h'⟩))) (htm h' hx)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : ∀ᶠ p in 𝓝 h₀ ×ˢ 𝓝[K] t₀, |F' p.1 p.2 - F' h₀ t₀| ≤ ε := by
    have h := hF' (h₀, t₀) ⟨trivial, ht₀⟩
    rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] at h
    exact (Metric.tendsto_nhds.1 h ε hε).mono fun p hp => hp.le
  obtain ⟨U, hU, W, hW, h⟩ := mem_prod_iff.1 hev
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  -- the mean value inequality for `F · z`, uniformly in `z`
  have hmv : ∀ z ∈ W ∩ K, ∀ h ∈ Metric.ball h₀ δ,
      |F h z - F h₀ z - (h - h₀) * F' h₀ t₀| ≤ ε * |h - h₀| := fun z hz h' hh' => by
    have key := (convex_ball h₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun h => F h z - h * F' h₀ t₀) (f' := fun h => F' h z - 1 * F' h₀ t₀) (C := ε)
      (fun x _ => ((hd x z hz.2).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt)
      (fun x hx => by simpa using h (mk_mem_prod (hδU hx) hz.1)) (Metric.mem_ball_self hδ) hh'
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    convert key using 2
    ring
  filter_upwards [hlim hW, Metric.ball_mem_nhds h₀ hδ] with h' hW' hb
  have h1 := abs_le.1 (hmv (t h') ⟨hW', htK h'⟩ h' hb)
  have h2 := abs_le.1 (hmv t₀ ⟨mem_of_mem_nhdsWithin ht₀ hW, ht₀⟩ h' hb)
  have h3 : F h₀ (t h') ≤ F h₀ (t h₀) := htm h₀ (htK h')
  have h4 : F h' t₀ ≤ F h' (t h') := htm h' ht₀
  rw [hsup, hsup, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, huniq _ (htK h₀) (htm h₀)] at *
  exact abs_le.2 ⟨by linarith, by linarith⟩
