/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact

/-!
# The envelope theorem for a supremum over a compact set

Let `K` be compact and let `F h t` and `F' h t = ∂F/∂h` be jointly continuous for `t ∈ K`. The
value function `Ψ h = sup_{t ∈ K} F h t` has at `h₀` a right (left) derivative equal to the largest
(smallest) value of `F' h₀ t` over the maximizers `t` at `h₀`; it is differentiable there when
`F' h₀` takes one value on the maximizers. No separation axiom or convexity is needed: the proof
replaces `K` by its compact image in the plane under `t ↦ (F h₀ t, F' h₀ t)`.

## Main results

* `hasDerivWithinAt_Ioi_sSup_image`, `hasDerivWithinAt_Iio_sSup_image`, `hasDerivAt_sSup_image`:
  differentiable families.
* `hasDerivWithinAt_Ioi_sSup_image_add_mul`, `hasDerivWithinAt_Iio_sSup_image_add_mul`,
  `hasDerivAt_sSup_image_add_mul`: families affine in the parameter.
* `HasDerivAt.eq_of_isMaxOn_sSup_image_add_mul`: the converse direction.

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

/-- A function that is jointly continuous for `t ∈ K`, with `K` compact, stays below its value at
the parameter `h₀` plus `ε`, uniformly on `K`, for parameters near `h₀`. -/
private theorem eventually_forall_le_add_of_isCompact {T : Type*} [TopologicalSpace T] {K : Set T}
    (hK : IsCompact K) {F : ℝ → T → ℝ} (hF : ContinuousOn (uncurry F) (univ ×ˢ K)) (h₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ h in 𝓝 h₀, ∀ t ∈ K, F h t ≤ F h₀ t + ε := by
  have hF₀ : ContinuousOn (F h₀) K :=
    hF.comp (by fun_prop : Continuous fun t : T => (h₀, t)).continuousOn fun t ht => ⟨trivial, ht⟩
  have h := hK.eventually_forall_of_forall_eventually (x₀ := h₀)
    (P := fun h t => t ∈ K → F h t ≤ F h₀ t + ε) fun t ht => by
      have h1 : Tendsto (fun q : ℝ × T => F q.1 q.2 - F h₀ q.2) (𝓝[univ ×ˢ K] (h₀, t))
          (𝓝 (F h₀ t - F h₀ t)) :=
        (hF (h₀, t) ⟨trivial, ht⟩).sub ((hF₀.comp (continuousOn_snd (s := univ ×ˢ K))
          fun q (hq : q ∈ univ ×ˢ K) => hq.2) (h₀, t) ⟨trivial, ht⟩)
      rw [sub_self] at h1
      filter_upwards [eventually_nhdsWithin_iff.1 (h1.eventually_lt_const hε)] with q hq hqK
      linarith [hq ⟨trivial, hqK⟩]
  exact h.mono fun h hh t ht => hh t ht ht

variable {T : Type*} [TopologicalSpace T] {K : Set T}

section Differentiable

variable {F F' : ℝ → T → ℝ} {h₀ : ℝ} {t₀ : T}

/-- **One-sided envelope theorem** (Danskin), from the right. Let `K` be compact and let `F h t`
and `F' h t = ∂F/∂h` be jointly continuous for `t ∈ K`. If `t₀` has the largest `F' h₀ t` among
the maximizers of `F h₀`, then `h ↦ sup_{t ∈ K} F h t` has right derivative `F' h₀ t₀` at `h₀`. -/
theorem hasDerivWithinAt_Ioi_sSup_image (hK : IsCompact K)
    (hF : ContinuousOn (uncurry F) (univ ×ˢ K)) (hF' : ContinuousOn (uncurry F') (univ ×ˢ K))
    (hd : ∀ h, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (F h₀) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t ≤ F' h₀ t₀) :
    HasDerivWithinAt (fun h => sSup (F h '' K)) (F' h₀ t₀) (Ioi h₀) h₀ := by
  have hslice : ∀ {G : ℝ → T → ℝ}, ContinuousOn (uncurry G) (univ ×ˢ K) → ∀ h,
      ContinuousOn (G h) K := fun hG h =>
    hG.comp (by fun_prop : Continuous fun t : T => (h, t)).continuousOn fun t ht => ⟨trivial, ht⟩
  -- only the pairs (value, slope) at `h₀` matter; they form a compact set in the plane
  set C : Set (ℝ × ℝ) := (fun t => (F h₀ t, F' h₀ t)) '' K with hC
  have hCc : IsCompact C := hK.image_of_continuousOn ((hslice hF h₀).prodMk (hslice hF' h₀))
  have hCa : ∀ p ∈ C, p.1 ≤ F h₀ t₀ := by rintro p ⟨t, ht, rfl⟩; exact hmax ht
  have hCb : ∀ p ∈ C, p.1 = F h₀ t₀ → p.2 ≤ F' h₀ t₀ := by
    rintro p ⟨t, ht, rfl⟩ he
    exact hslope t ht fun u hu => (hmax hu).trans_eq he.symm
  have hle : ∀ h, ∀ t ∈ K, F h t ≤ sSup (F h '' K) := fun h t ht =>
    le_csSup (hK.image_of_continuousOn (hslice hF h)).bddAbove ⟨t, ht, rfl⟩
  have hval : sSup (F h₀ '' K) = F h₀ t₀ :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, forall_mem_image.2 hmax⟩
  have hup : ∀ ε > 0, ∀ᶠ h in 𝓝[>] h₀,
      sSup (F h '' K) ≤ F h₀ t₀ + (h - h₀) * (F' h₀ t₀ + ε + ε) := fun ε hε => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (eventually_forall_le_add_of_isCompact hK hF' h₀ hε)
    filter_upwards [eventually_add_mul_le_of_isCompact hCc hCa hCb hε,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds h₀ hδ), self_mem_nhdsWithin]
      with h hh hhδ (hlt : h₀ < h)
    refine csSup_le ⟨_, t₀, ht₀, rfl⟩ (forall_mem_image.2 fun t ht => ?_)
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope (fun h => F h t) (fun h => F' h t) hlt
      (fun x _ => (hd x t ht).continuousAt.continuousWithinAt) fun x _ => hd x t ht
    have hξδ : dist ξ h₀ < δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hlt)] at hhδ
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hξ.1)]
      linarith [hξ.2]
    have h1 := hball hξδ t ht
    rw [he, div_le_iff₀ (sub_pos.2 hlt)] at h1
    have h2 := hh _ ⟨t, ht, rfl⟩
    linarith
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlow : ∀ᶠ h in 𝓝[>] h₀, F' h₀ t₀ - ε / 2 < slope (fun h => F h t₀) h₀ h :=
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hd h₀ t₀ ht₀).hasDerivWithinAt).eventually_const_lt (by linarith)
  filter_upwards [hup (ε / 3) (by positivity), hlow, self_mem_nhdsWithin]
    with h hh hl (hlt : h₀ < h)
  have hpos : 0 < h - h₀ := sub_pos.2 hlt
  have h1 : slope (fun h => F h t₀) h₀ h ≤ slope (fun h => sSup (F h '' K)) h₀ h := by
    rw [slope_def_field, slope_def_field, hval]
    gcongr
    exact hle h t₀ ht₀
  have h2 : slope (fun h => sSup (F h '' K)) h₀ h ≤ F' h₀ t₀ + ε / 3 + ε / 3 := by
    rw [slope_def_field, div_le_iff₀ hpos, hval]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **One-sided envelope theorem** (Danskin), from the left: the left derivative is the smallest
`F' h₀ t` among the maximizers. -/
theorem hasDerivWithinAt_Iio_sSup_image (hK : IsCompact K)
    (hF : ContinuousOn (uncurry F) (univ ×ˢ K)) (hF' : ContinuousOn (uncurry F') (univ ×ˢ K))
    (hd : ∀ h, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (F h₀) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t₀ ≤ F' h₀ t) :
    HasDerivWithinAt (fun h => sSup (F h '' K)) (F' h₀ t₀) (Iio h₀) h₀ := by
  have hneg : MapsTo (fun p : ℝ × T => (-p.1, p.2)) (univ ×ˢ K) (univ ×ˢ K) :=
    fun p hp => ⟨trivial, hp.2⟩
  have hc : Continuous fun p : ℝ × T => (-p.1, p.2) := by fun_prop
  have hr := hasDerivWithinAt_Ioi_sSup_image (F := fun h => F (-h))
    (F' := fun h t => -F' (-h) t) (h₀ := -h₀) (t₀ := t₀) hK (hF.comp hc.continuousOn hneg)
    (hF'.comp hc.continuousOn hneg).neg
    (fun h t ht => by
      simpa only [Function.comp_def, mul_neg_one] using
        (hd (-h) t ht).comp h (hasDerivAt_neg h))
    ht₀ (by simpa only [neg_neg] using hmax)
    (by simpa only [neg_neg, neg_le_neg_iff] using hslope)
  simp only [neg_neg] at hr
  have h := HasDerivWithinAt.comp h₀ hr (hasDerivAt_neg h₀).hasDerivWithinAt
    fun x hx => mem_Ioi.2 (neg_lt_neg (mem_Iio.1 hx))
  simpa only [Function.comp_def, neg_neg, mul_neg_one] using h

/-- **Envelope theorem** (Danskin): if `F' h₀ t` takes the single value `F' h₀ t₀` on the
maximizers of `F h₀` (for instance if the maximizer is unique), then `h ↦ sup_{t ∈ K} F h t` has
derivative `F' h₀ t₀` at `h₀`. -/
theorem hasDerivAt_sSup_image (hK : IsCompact K)
    (hF : ContinuousOn (uncurry F) (univ ×ˢ K)) (hF' : ContinuousOn (uncurry F') (univ ×ˢ K))
    (hd : ∀ h, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (F h₀) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t = F' h₀ t₀) :
    HasDerivAt (fun h => sSup (F h '' K)) (F' h₀ t₀) h₀ := by
  have hr := hasDerivWithinAt_Ioi_sSup_image hK hF hF' hd ht₀ hmax
    fun t ht h => (hslope t ht h).le
  have hl := hasDerivWithinAt_Iio_sSup_image hK hF hF' hd ht₀ hmax
    fun t ht h => (hslope t ht h).ge
  exact (hasDerivWithinAt_Iio_iff_Iic.1 hl).union (hasDerivWithinAt_Ioi_iff_Ici.1 hr)
    |>.hasDerivAt (by simp)

end Differentiable

section Affine

variable {G ℓ : T → ℝ} {h₀ : ℝ} {t₀ : T}

private theorem continuousOn_comp_snd {f : T → ℝ} (hf : ContinuousOn f K) :
    ContinuousOn (fun p : ℝ × T => f p.2) (univ ×ˢ K) :=
  hf.comp (continuousOn_snd (s := univ ×ˢ K)) fun _ (hp : _ ∈ univ ×ˢ K) => hp.2

private theorem continuousOn_affine (hG : ContinuousOn G K) (hℓ : ContinuousOn ℓ K) :
    ContinuousOn (uncurry fun h t => G t + h * ℓ t) (univ ×ˢ K) :=
  (continuousOn_comp_snd hG).add (continuousOn_fst.mul (continuousOn_comp_snd hℓ))

private theorem hasDerivAt_affine (a b h : ℝ) : HasDerivAt (fun h => a + h * b) b h := by
  simpa only [id_eq, one_mul] using ((hasDerivAt_id h).mul_const b).const_add a

/-- The right derivative of a supremum of affine functions `h ↦ G t + h ℓ t` over a compact set is
the largest slope among the maximizers. -/
theorem hasDerivWithinAt_Ioi_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t ≤ ℓ t₀) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) (Ioi h₀) h₀ :=
  hasDerivWithinAt_Ioi_sSup_image (F' := fun _ => ℓ) hK (continuousOn_affine hG hℓ)
    (continuousOn_comp_snd hℓ) (fun h _ _ => hasDerivAt_affine _ _ h) ht₀ hmax
    hslope

/-- The left derivative of a supremum of affine functions is the smallest slope among the
maximizers. -/
theorem hasDerivWithinAt_Iio_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t₀ ≤ ℓ t) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) (Iio h₀) h₀ :=
  hasDerivWithinAt_Iio_sSup_image (F' := fun _ => ℓ) hK (continuousOn_affine hG hℓ)
    (continuousOn_comp_snd hℓ) (fun h _ _ => hasDerivAt_affine _ _ h) ht₀ hmax
    hslope

/-- A supremum of affine functions is differentiable where all maximizers have the same slope. -/
theorem hasDerivAt_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t = ℓ t₀) :
    HasDerivAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) h₀ :=
  hasDerivAt_sSup_image (F' := fun _ => ℓ) hK (continuousOn_affine hG hℓ)
    (continuousOn_comp_snd hℓ) (fun h _ _ => hasDerivAt_affine _ _ h) ht₀ hmax
    hslope

end Affine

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

