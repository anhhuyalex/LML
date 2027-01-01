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
import LeanMachineLearning.ForMathlib.Topology.Order.PerturbedMaximum

/-!
# The envelope theorem for a supremum over a compact set

Let `K` be compact, let `F h₀` be upper semicontinuous on `K` and let `F' h t = ∂F/∂h` be continuous
at the points `(h₀, t)` with `t ∈ K`. The value function `Ψ h = sup_{t ∈ K} F h t` has at `h₀` a
right (left) derivative equal to the largest (smallest) value of `F' h₀ t` over the maximizers `t`
at `h₀`. It is differentiable there when `F' h₀` takes one value on the maximizers. The right
derivative needs only upper semicontinuity of `F'`, the left derivative only lower semicontinuity.
The functions `F · t` have to be differentiable only near `h₀`.
No separation axiom or convexity is needed: the upper bound is the statement about slopes at
maximizers of perturbed functions, `IsCompact.exists_eq_forall_le_of_eventually_le`.

## Main results

* `hasDerivWithinAt_Ioi_sSup_image`, `hasDerivWithinAt_Iio_sSup_image`, `hasDerivAt_sSup_image`:
  differentiable families.
* `hasDerivWithinAt_Ioi_sSup_image_add_mul`, `hasDerivWithinAt_Iio_sSup_image_add_mul`,
  `hasDerivAt_sSup_image_add_mul`: families affine in the parameter.
* `HasDerivAt.eq_of_isMaxOn_sSup_image`, `HasDerivAt.eq_of_isMaxOn_sSup_image_add_mul`: the
  converse direction.

## References

* J. M. Danskin, *The theory of max-min and its applications*, 1967.
-/

@[expose] public section

open Set Filter Topology Metric Function

variable {T : Type*} [TopologicalSpace T] {K : Set T}

section Differentiable

variable {F F' : ℝ → T → ℝ} {h₀ : ℝ} {t₀ : T}

/-- If `a` is larger than the derivatives `F' h₀ t` at the maximizers of `F h₀`, then, for `h` near
`h₀` on the right, `F h` is at most `max F h₀ + (h - h₀) a` on the whole compact set. -/
private theorem eventually_forall_le_add_mul (hK : IsCompact K)
    (hF : UpperSemicontinuousOn (F h₀) K)
    (hF' : ∀ t ∈ K, UpperSemicontinuousWithinAt (uncurry F') (univ ×ˢ K) (h₀, t))
    (hd : ∀ᶠ h in 𝓝 h₀, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h)
    (hmax : IsMaxOn (F h₀) K t₀) {a : ℝ}
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t < a) :
    ∀ᶠ e in 𝓝[>] 0, ∀ t ∈ K, F (h₀ + e) t ≤ F h₀ t₀ + e * a := by
  -- the difference quotients at `(h₀, t)` are locally at most any number larger than `F' h₀ t`
  have hρ {t : T} (ht : t ∈ K) {B : ℝ} (hB : F' h₀ t < B) :
      ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[K] t, (F (h₀ + q.1) q.2 - F h₀ q.2) / q.1 ≤ B := by
    have h1 := hF' t ht B hB
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h1
    obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 h1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hP.and hd)
    filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hδ) (inter_mem hQ self_mem_nhdsWithin)]
      with ⟨e, s⟩ ⟨he, hs, hsK⟩
    have hb {x : ℝ} (hx : x ∈ Icc h₀ (h₀ + e)) := hball (y := x) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith [hx.2, he.2])
    obtain ⟨ξ, hξ, h3⟩ := exists_hasDerivAt_eq_slope (fun h => F h s) (fun h => F' h s)
      (lt_add_of_pos_right h₀ he.1)
      (fun x hx => ((hb hx).2 s hsK).continuousAt.continuousWithinAt)
      fun x hx => (hb (Ioo_subset_Icc_self hx)).2 s hsK
    rw [add_sub_cancel_left] at h3
    exact h3.symm.trans_le (h2 (hb (Ioo_subset_Icc_self hξ)).1 hs).le
  by_contra hne
  rw [not_eventually, frequently_iff_neBot] at hne
  obtain ⟨t, ht, h1, h2⟩ := hK.exists_eq_forall_le_of_eventually_le (φ := F h₀) (b := fun _ => a)
    (ρ := fun e t => (F (h₀ + e) t - F h₀ t) / e) (m := F h₀ t₀) inf_le_left hF (fun t => (hmax ·))
    (fun t ht => ⟨_, (hρ ht (lt_add_one _)).filter_mono (prod_mono_left _ inf_le_left)⟩)
    tendsto_const_nhds (by
      filter_upwards [mem_inf_of_right (mem_principal_self {e | ¬ ∀ t ∈ K, F (h₀ + e) t ≤
        F h₀ t₀ + e * a}), mem_inf_of_left self_mem_nhdsWithin] with e he (h0 : 0 < e)
      simp only [not_forall, not_le] at he
      obtain ⟨t, ht, h⟩ := he
      exact ⟨t, ht, by rw [mul_div_cancel₀ _ h0.ne']; linarith⟩)
  obtain ⟨B, hB, hBa⟩ := exists_between (hslope t ht fun s hs => (hmax hs).trans_eq h1.symm)
  exact hBa.not_ge (h2 B ((hρ ht hB).filter_mono (prod_mono_left _ inf_le_left)))

/-- **One-sided envelope theorem** (Danskin), from the right. Let `K` be compact, let `F h₀` be
upper semicontinuous on `K`, and let `F' h t = ∂F/∂h` exist for `h` near `h₀` and be upper
semicontinuous at the points `(h₀, t)` with `t ∈ K`. If `t₀` has the largest `F' h₀ t` among the
maximizers of `F h₀`, then `h ↦ sup_{t ∈ K} F h t` has right derivative `F' h₀ t₀` at `h₀`. -/
theorem hasDerivWithinAt_Ioi_sSup_image (hK : IsCompact K) (hF : UpperSemicontinuousOn (F h₀) K)
    (hF' : ∀ t ∈ K, UpperSemicontinuousWithinAt (uncurry F') (univ ×ˢ K) (h₀, t))
    (hd : ∀ᶠ h in 𝓝 h₀, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (F h₀) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t ≤ F' h₀ t₀) :
    HasDerivWithinAt (fun h => sSup (F h '' K)) (F' h₀ t₀) (Ioi h₀) h₀ := by
  have hval : sSup (F h₀ '' K) = F h₀ t₀ :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, forall_mem_image.2 hmax⟩
  have hup {a : ℝ} (ha : F' h₀ t₀ < a) :
      ∀ᶠ h in 𝓝[>] h₀, ∀ t ∈ K, F h t ≤ F h₀ t₀ + (h - h₀) * a := by
    have h1 : Tendsto (fun h => h - h₀) (𝓝[>] h₀) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((by fun_prop :
        Continuous fun h : ℝ => h - h₀).tendsto' h₀ 0 (sub_self _)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ h => sub_pos.2 h⟩
    simpa only [add_sub_cancel] using h1.eventually (eventually_forall_le_add_mul hK hF hF' hd
      hmax fun t ht h => (hslope t ht h).trans_lt ha)
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (hd.self_of_nhds t₀ ht₀).hasDerivWithinAt).eventually_const_lt ha, hup (lt_add_one _),
      self_mem_nhdsWithin] with h h1 h2 (h3 : h₀ < h)
    refine h1.trans_le ?_
    rw [slope_def_field, slope_def_field, hval]
    have := sub_pos.2 h3
    gcongr
    exact le_csSup ⟨_, forall_mem_image.2 h2⟩ ⟨t₀, ht₀, rfl⟩
  · obtain ⟨a', ha', haa⟩ := exists_between ha
    filter_upwards [hup ha', self_mem_nhdsWithin] with h h1 (h2 : h₀ < h)
    refine lt_of_le_of_lt ?_ haa
    rw [slope_def_field, hval, div_le_iff₀ (sub_pos.2 h2), sub_le_iff_le_add', mul_comm]
    exact csSup_le ⟨_, t₀, ht₀, rfl⟩ (forall_mem_image.2 h1)

/-- **One-sided envelope theorem** (Danskin), from the left: the left derivative is the smallest
`F' h₀ t` among the maximizers. Here `F'` only has to be lower semicontinuous at the points
`(h₀, t)`. -/
theorem hasDerivWithinAt_Iio_sSup_image (hK : IsCompact K) (hF : UpperSemicontinuousOn (F h₀) K)
    (hF' : ∀ t ∈ K, LowerSemicontinuousWithinAt (uncurry F') (univ ×ˢ K) (h₀, t))
    (hd : ∀ᶠ h in 𝓝 h₀, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (F h₀) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t₀ ≤ F' h₀ t) :
    HasDerivWithinAt (fun h => sSup (F h '' K)) (F' h₀ t₀) (Iio h₀) h₀ := by
  have hc (t : T) : Tendsto (fun p : ℝ × T => (-p.1, p.2)) (𝓝[univ ×ˢ K] (-h₀, t))
      (𝓝[univ ×ˢ K] (h₀, t)) := by
    have h : Continuous fun p : ℝ × T => (-p.1, p.2) := by fun_prop
    have hm : MapsTo (fun p : ℝ × T => (-p.1, p.2)) (univ ×ˢ K) (univ ×ˢ K) :=
      fun p hp => ⟨trivial, hp.2⟩
    simpa only [neg_neg] using (h.continuousWithinAt (x := (-h₀, t))).tendsto_nhdsWithin hm
  have hr := hasDerivWithinAt_Ioi_sSup_image (F := fun h => F (-h))
    (F' := fun h t => -F' (-h) t) (h₀ := -h₀) (t₀ := t₀) hK (by simpa only [neg_neg] using hF)
    (fun t ht y hy => (hc t).eventually ((hF' t ht (-y) (by
      simpa only [uncurry_apply_pair, neg_neg] using neg_lt_neg hy)).mono fun _ h => neg_lt.1 h))
    ((continuous_neg.tendsto' (-h₀) h₀ (neg_neg h₀)).eventually hd |>.mono fun h hd t ht => by
      simpa only [Function.comp_def, mul_neg_one] using (hd t ht).comp h (hasDerivAt_neg h))
    ht₀ (by simpa only [neg_neg] using hmax)
    (by simpa only [neg_neg, neg_le_neg_iff] using hslope)
  simp only [neg_neg] at hr
  have h := HasDerivWithinAt.comp h₀ hr (hasDerivAt_neg h₀).hasDerivWithinAt
    fun x hx => mem_Ioi.2 (neg_lt_neg (mem_Iio.1 hx))
  simpa only [Function.comp_def, neg_neg, mul_neg_one] using h

/-- **Envelope theorem** (Danskin): if `F' h₀ t` takes the single value `F' h₀ t₀` on the
maximizers of `F h₀` (for instance if the maximizer is unique), then `h ↦ sup_{t ∈ K} F h t` has
derivative `F' h₀ t₀` at `h₀`. -/
theorem hasDerivAt_sSup_image (hK : IsCompact K) (hF : UpperSemicontinuousOn (F h₀) K)
    (hF' : ∀ t ∈ K, ContinuousWithinAt (uncurry F') (univ ×ˢ K) (h₀, t))
    (hd : ∀ᶠ h in 𝓝 h₀, ∀ t ∈ K, HasDerivAt (fun h => F h t) (F' h t) h) (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (F h₀) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (F h₀) K t → F' h₀ t = F' h₀ t₀) :
    HasDerivAt (fun h => sSup (F h '' K)) (F' h₀ t₀) h₀ := by
  have hr := hasDerivWithinAt_Ioi_sSup_image hK hF
    (fun t ht => (hF' t ht).upperSemicontinuousWithinAt) hd ht₀ hmax
    fun t ht h => (hslope t ht h).le
  have hl := hasDerivWithinAt_Iio_sSup_image hK hF
    (fun t ht => (hF' t ht).lowerSemicontinuousWithinAt) hd ht₀ hmax
    fun t ht h => (hslope t ht h).ge
  exact (hasDerivWithinAt_Iio_iff_Iic.1 hl).union (hasDerivWithinAt_Ioi_iff_Ici.1 hr)
    |>.hasDerivAt (by simp)

end Differentiable

section Affine

variable {G ℓ : T → ℝ} {h₀ : ℝ} {t₀ : T}

private theorem continuousWithinAt_comp_snd {f : T → ℝ} (hf : ContinuousOn f K) :
    ∀ t ∈ K, ContinuousWithinAt (uncurry fun _ : ℝ => f) (univ ×ˢ K) (h₀, t) :=
  fun t ht => (hf t ht).comp continuousWithinAt_snd fun _ hp => hp.2

private theorem upperSemicontinuousOn_affine (hG : ContinuousOn G K) (hℓ : ContinuousOn ℓ K) :
    UpperSemicontinuousOn (fun t => G t + h₀ * ℓ t) K :=
  (hG.add (continuousOn_const.mul hℓ)).upperSemicontinuousOn

private theorem hasDerivAt_affine (a b h : ℝ) : HasDerivAt (fun h => a + h * b) b h := by
  simpa only [id_eq, one_mul] using ((hasDerivAt_id h).mul_const b).const_add a

/-- The right derivative of a supremum of affine functions `h ↦ G t + h ℓ t` over a compact set is
the largest slope among the maximizers. -/
theorem hasDerivWithinAt_Ioi_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t ≤ ℓ t₀) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) (Ioi h₀) h₀ :=
  hasDerivWithinAt_Ioi_sSup_image (F' := fun _ => ℓ) hK (upperSemicontinuousOn_affine hG hℓ)
    (fun t ht => (continuousWithinAt_comp_snd hℓ t ht).upperSemicontinuousWithinAt)
    (.of_forall fun h _ _ => hasDerivAt_affine _ _ h) ht₀ hmax hslope

/-- The left derivative of a supremum of affine functions is the smallest slope among the
maximizers. -/
theorem hasDerivWithinAt_Iio_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t₀ ≤ ℓ t) :
    HasDerivWithinAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) (Iio h₀) h₀ :=
  hasDerivWithinAt_Iio_sSup_image (F' := fun _ => ℓ) hK (upperSemicontinuousOn_affine hG hℓ)
    (fun t ht => (continuousWithinAt_comp_snd hℓ t ht).lowerSemicontinuousWithinAt)
    (.of_forall fun h _ _ => hasDerivAt_affine _ _ h) ht₀ hmax hslope

/-- A supremum of affine functions is differentiable where all maximizers have the same slope. -/
theorem hasDerivAt_sSup_image_add_mul (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) (ht₀ : t₀ ∈ K) (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (hslope : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → ℓ t = ℓ t₀) :
    HasDerivAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) h₀ :=
  hasDerivAt_sSup_image (F' := fun _ => ℓ) hK (upperSemicontinuousOn_affine hG hℓ)
    (continuousWithinAt_comp_snd hℓ) (.of_forall fun h _ _ => hasDerivAt_affine _ _ h) ht₀ hmax
    hslope

end Affine

/-- **At a differentiability point of a supremum, every maximizer has the same slope.** If
`h ↦ sSup (F h '' K)` has the derivative `d` at `h₀`, and `t` is a maximizer of `F h₀` at which
`h ↦ F h t` has the derivative `d'`, then `d = d'`. No compactness of `K` and no continuity in `t`
is needed. -/
theorem HasDerivAt.eq_of_isMaxOn_sSup_image {T : Type*} {K : Set T} {F : ℝ → T → ℝ}
    {h₀ d d' : ℝ} {t : T} (hd : HasDerivAt (fun h => sSup (F h '' K)) d h₀)
    (hbdd : ∀ᶠ h in 𝓝 h₀, BddAbove (F h '' K)) (ht : t ∈ K) (hmax : IsMaxOn (F h₀) K t)
    (hF : HasDerivAt (fun h => F h t) d' h₀) : d = d' := by
  have h0 : sSup (F h₀ '' K) = F h₀ t := IsGreatest.csSup_eq
    ⟨⟨t, ht, rfl⟩, fun _ ⟨u, hu, he⟩ => he ▸ hmax hu⟩
  have hmin : IsLocalMin (fun h => sSup (F h '' K) - F h t) h₀ := by
    filter_upwards [hbdd] with h hh
    rw [h0, sub_self, sub_nonneg]
    exact le_csSup hh ⟨t, ht, rfl⟩
  exact sub_eq_zero.1 (hmin.hasDerivAt_eq_zero (hd.sub hF))

/-- At a differentiability point of a supremum of affine functions, every maximizer has slope
equal to the derivative. Only boundedness of the affine family near that point is needed.
In particular, two maximizing slopes that differ force nondifferentiability. -/
theorem HasDerivAt.eq_of_isMaxOn_sSup_image_add_mul {T : Type*} {K : Set T}
    {G ℓ : T → ℝ} {h₀ d : ℝ} {t : T}
    (hd : HasDerivAt (fun h : ℝ => sSup ((fun u => G u + h * ℓ u) '' K)) d h₀)
    (hbdd : ∀ᶠ h in 𝓝 h₀, BddAbove ((fun u => G u + h * ℓ u) '' K))
    (ht : t ∈ K) (hmax : IsMaxOn (fun u => G u + h₀ * ℓ u) K t) :
    d = ℓ t :=
  hd.eq_of_isMaxOn_sSup_image (F := fun h u => G u + h * ℓ u) hbdd ht hmax
    (by simpa only [id_eq, one_mul] using ((hasDerivAt_id h₀).mul_const (ℓ t)).const_add (G t))
