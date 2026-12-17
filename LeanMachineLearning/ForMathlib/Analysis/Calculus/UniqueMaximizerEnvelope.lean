/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.Compact
import LeanMachineLearning.ForMathlib.Order.Filter.Extr

/-!
# The envelope theorem for a supremum of affine functions of the parameter

Let `K` be a compact set in a Hausdorff space and `G, ℓ` be continuous on `K`. The value function
`Ψ h = sup_{t ∈ K} (G t + h ℓ t)` is a supremum of affine functions of `h`, hence convex. If the
maximizer at `h₀` is unique, `Ψ` is differentiable at `h₀` and `Ψ' h₀ = ℓ t₀`, where `t₀` is that
maximizer. The proof squeezes the difference quotient between `ℓ t₀` and `ℓ t_h` for a maximizer
`t_h` at `h`, and shows `ℓ t_h → ℓ t₀` uniformly in the choice of `t_h` by a compactness argument.

The last theorem is the envelope theorem of Danskin for functions `F h t` that are differentiable in
the parameter `h`. The space does not have to be Hausdorff, and the value function does not have to
be convex.

## Main declarations

* `hasDerivAt_sSup_image_add_mul_of_unique_isMaxOn`: the supremum of affine functions.
* `hasDerivAt_sSup_image_of_unique_isMaxOn`: the supremum of differentiable functions.
-/

@[expose] public section

open Set Filter Topology Metric Function

namespace UniqueMaximizerEnvelope

variable {T : Type*} [TopologicalSpace T] [T2Space T] {K : Set T} {G ℓ : T → ℝ}

/-- If `t₀` is the unique maximizer of `G + h₀ ℓ` on a compact set `K` and `G, ℓ` are continuous
on `K`, then for every `ε > 0` there is `δ > 0` such that every maximizer `t` of `G + h ℓ` on `K`
with `|h - h₀| < δ` satisfies `|ℓ t - ℓ t₀| < ε`. -/
theorem exists_forall_isMaxOn_abs_sub_lt (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) {h₀ : ℝ} {t₀ : T} (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (huniq : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → t = t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, |h - h₀| < δ → ∀ t ∈ K, IsMaxOn (fun t => G t + h * ℓ t) K t →
      |ℓ t - ℓ t₀| < ε := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hℓ
  set U : Set T := K ∩ (fun t => |ℓ t - ℓ t₀|) ⁻¹' Ici ε with hU
  have hUc : IsCompact U := by
    refine hK.of_isClosed_subset ?_ inter_subset_left
    exact (((hℓ.sub continuousOn_const).abs).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_Ici)
  by_cases hUne : U.Nonempty
  · have hF : ContinuousOn (fun t => G t + h₀ * ℓ t) U :=
      ((hG.add (continuousOn_const.mul hℓ)).mono inter_subset_left)
    obtain ⟨u, hu, humax⟩ := hUc.exists_isMaxOn hUne hF
    have hu_ne : u ≠ t₀ := by
      rintro rfl
      have := hu.2
      simp only [mem_preimage, mem_Ici, sub_self, abs_zero] at this
      linarith
    have hlt : G u + h₀ * ℓ u < G t₀ + h₀ * ℓ t₀ := by
      refine lt_of_le_of_ne (hmax hu.1) fun heq => hu_ne (huniq u hu.1 fun t ht => ?_)
      exact (hmax ht).trans_eq heq.symm
    set g : ℝ := (G t₀ + h₀ * ℓ t₀) - (G u + h₀ * ℓ u) with hg
    have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB t₀ ht₀)
    refine ⟨g / (2 * B + 2), by positivity, fun h hh t htK htmax => ?_⟩
    by_contra hcon
    have htU : t ∈ U := ⟨htK, by simpa [mem_Ici] using not_lt.1 hcon⟩
    have h1 : G t + h₀ * ℓ t ≤ G u + h₀ * ℓ u := humax htU
    have h2 : G t₀ + h * ℓ t₀ ≤ G t + h * ℓ t := htmax ht₀
    have hlt1 : |ℓ t| ≤ B := by simpa [Real.norm_eq_abs] using hB t htK
    have hlt2 : |ℓ t₀| ≤ B := by simpa [Real.norm_eq_abs] using hB t₀ ht₀
    have h3 : (h - h₀) * ℓ t ≤ |h - h₀| * B :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlt1 (abs_nonneg _))
    have h4 : -((h - h₀) * ℓ t₀) ≤ |h - h₀| * B :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlt2 (abs_nonneg _))
    have h5 : |h - h₀| * (2 * B + 2) < g := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * B + 2)).1 hh
      exact this
    nlinarith [abs_nonneg (h - h₀)]
  · refine ⟨1, one_pos, fun h _ t htK _ => ?_⟩
    by_contra hcon
    exact hUne ⟨t, htK, by simpa [mem_Ici] using not_lt.1 hcon⟩

end UniqueMaximizerEnvelope

open UniqueMaximizerEnvelope in
/-- **Envelope theorem for a supremum of affine functions.** Let `K` be compact in a Hausdorff
space, `G, ℓ` continuous on `K`, and suppose `t₀ ∈ K` is the unique maximizer of
`t ↦ G t + h₀ ℓ t` on `K`. Then `h ↦ sSup ((fun t => G t + h ℓ t) '' K)` has derivative `ℓ t₀`
at `h₀`. -/
theorem hasDerivAt_sSup_image_add_mul_of_unique_isMaxOn {T : Type*} [TopologicalSpace T]
    [T2Space T] {K : Set T} {G ℓ : T → ℝ} (hK : IsCompact K) (hG : ContinuousOn G K)
    (hℓ : ContinuousOn ℓ K) {h₀ : ℝ} {t₀ : T} (ht₀ : t₀ ∈ K)
    (hmax : IsMaxOn (fun t => G t + h₀ * ℓ t) K t₀)
    (huniq : ∀ t ∈ K, IsMaxOn (fun t => G t + h₀ * ℓ t) K t → t = t₀) :
    HasDerivAt (fun h : ℝ => sSup ((fun t => G t + h * ℓ t) '' K)) (ℓ t₀) h₀ := by
  have hFc : ∀ h : ℝ, ContinuousOn (fun t => G t + h * ℓ t) K := fun h =>
    hG.add (continuousOn_const.mul hℓ)
  have hbdd : ∀ h : ℝ, BddAbove ((fun t => G t + h * ℓ t) '' K) := fun h =>
    (hK.image_of_continuousOn (hFc h)).bddAbove
  have hsup : ∀ h : ℝ, ∀ t ∈ K, IsMaxOn (fun t => G t + h * ℓ t) K t →
      sSup ((fun t => G t + h * ℓ t) '' K) = G t + h * ℓ t := fun _ _ htK htm =>
    (htm.isGreatest_image htK).csSup_eq
  have hle : ∀ h : ℝ, ∀ t ∈ K, G t + h * ℓ t ≤ sSup ((fun t => G t + h * ℓ t) '' K) :=
    fun h t ht => le_csSup (hbdd h) ⟨t, ht, rfl⟩
  have hΨ₀ : sSup ((fun t => G t + h₀ * ℓ t) '' K) = G t₀ + h₀ * ℓ t₀ := hsup h₀ t₀ ht₀ hmax
  rw [hasDerivAt_iff_tendsto_slope]
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδt⟩ := exists_forall_isMaxOn_abs_sub_lt hK hG hℓ ht₀ hmax huniq hε
  refine ⟨δ, hδ, fun h hne hdist => ?_⟩
  have hne' : h ≠ h₀ := hne
  obtain ⟨t, htK, htm⟩ := hK.exists_isMaxOn ⟨t₀, ht₀⟩ (hFc h)
  have hclose := hδt h (by simpa [Real.dist_eq] using hdist) t htK htm
  have hlow : (h - h₀) * ℓ t₀ ≤ sSup ((fun t => G t + h * ℓ t) '' K) -
      sSup ((fun t => G t + h₀ * ℓ t) '' K) := by
    have := hle h t₀ ht₀
    rw [hΨ₀]; linarith
  have hupp : sSup ((fun t => G t + h * ℓ t) '' K) -
      sSup ((fun t => G t + h₀ * ℓ t) '' K) ≤ (h - h₀) * ℓ t := by
    have h1 := hle h₀ t htK
    rw [hsup h t htK htm]; linarith
  rw [Real.dist_eq, slope_def_field]
  set D := sSup ((fun t => G t + h * ℓ t) '' K) - sSup ((fun t => G t + h₀ * ℓ t) '' K)
  rcases lt_or_gt_of_ne (sub_ne_zero.2 hne') with hd | hd
  · have h1 : D / (h - h₀) ≤ ℓ t₀ := by rw [div_le_iff_of_neg hd]; linarith
    have h2 : ℓ t ≤ D / (h - h₀) := by rw [le_div_iff_of_neg hd]; linarith
    rw [abs_lt] at hclose ⊢
    constructor <;> linarith [hclose.1, hclose.2]
  · have h1 : ℓ t₀ ≤ D / (h - h₀) := by rw [le_div_iff₀ hd]; linarith
    have h2 : D / (h - h₀) ≤ ℓ t := by rw [div_le_iff₀ hd]; linarith
    rw [abs_lt] at hclose ⊢
    constructor <;> linarith [hclose.1, hclose.2]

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
