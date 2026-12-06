/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Negative quadratic upper bounds

Two lemmas on negative quadratic upper bounds for a real function `ψ`:

* `exists_pos_forall_abs_sub_lt_le_neg_mul_sq`: near a critical point with negative second
  derivative, `ψ z ≤ ψ a - c (z - a)²`.
* `exists_pos_forall_exists_mem_le_neg_mul_sq`: on any proper normed space, a strict gap off a
  finite set `S`, local quadratic bounds at the points of `S` and a quadratic tail bound combine
  into the single bound `∀ z, ∃ a ∈ S, ψ z ≤ -c ‖z - a‖²`.

They give the uniform bound (4.30) in Talagrand's proof of Lemma 4.1.2, where `S` is the set of
maximizers (one or two points).
-/

@[expose] public section

open Set Filter Topology

/-- **Local quadratic upper bound.** If `ψ` has derivative `ψ'` near `a`, `ψ' a = 0`, and `ψ'`
has negative derivative `ψ''` at `a`, then `ψ z ≤ ψ a - c (z - a)²` near `a`. -/
theorem exists_pos_forall_abs_sub_lt_le_neg_mul_sq {ψ ψ' : ℝ → ℝ} {a ψ'' : ℝ}
    (hψ : ∀ᶠ t in 𝓝 a, HasDerivAt ψ (ψ' t) t) (ha : ψ' a = 0) (hψ'' : HasDerivAt ψ' ψ'' a)
    (hneg : ψ'' < 0) :
    ∃ c > 0, ∃ δ > 0, ∀ z, |z - a| < δ → ψ z ≤ ψ a - c * (z - a) ^ 2 := by
  set κ : ℝ := -ψ'' / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hev : ∀ᶠ z in 𝓝 a,
      HasDerivAt ψ (ψ' z) z ∧ |ψ' z - ψ' a - (z - a) * ψ''| ≤ κ * |z - a| := by
    have := (hasDerivAt_iff_isLittleO.1 hψ'').def hκ0
    filter_upwards [hψ, this] with z hd hz
    exact ⟨hd, by simpa [smul_eq_mul, Real.norm_eq_abs] using hz⟩
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  have hbound : ∀ z, |z - a| < δ → (a < z → ψ' z + κ * (z - a) ≤ 0) ∧
      (z < a → 0 ≤ ψ' z + κ * (z - a)) := by
    intro z hz
    have h := (hδ (by simpa [Real.dist_eq] using hz)).2
    rw [ha, sub_zero] at h
    have h' := abs_le.1 h
    constructor
    · intro hza
      rw [abs_of_pos (sub_pos.2 hza)] at h'
      nlinarith [h'.2]
    · intro hza
      rw [abs_of_neg (sub_neg.2 hza)] at h'
      nlinarith [h'.1]
  refine ⟨κ / 2, by positivity, δ, hδ0, fun z hz => ?_⟩
  let u : ℝ → ℝ := fun t => ψ t + κ / 2 * (t - a) ^ 2
  have hud : ∀ t, |t - a| < δ → HasDerivAt u (ψ' t + κ * (t - a)) t := fun t ht => by
    have h0 := (((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).sub_const a)).const_mul
      (κ / 2)
    have h1 : HasDerivAt (fun t => κ / 2 * (t - a) ^ 2) (κ * (t - a)) t := by
      convert h0 using 1
      · ext s; simp [pow_two]
      · simp; ring
    exact (hδ (by simpa [Real.dist_eq] using ht)).1.add h1
  have hua : u a = ψ a := by simp [u]
  have hz' := abs_lt.1 hz
  rcases lt_trichotomy z a with hza | rfl | hza
  · have hI : ∀ t ∈ Icc z a, |t - a| < δ := fun t ht =>
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmono : MonotoneOn u (Icc z a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc z a)
        (fun t ht => (hud t (hI t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hud t (hI t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [(hud t (hI t (interior_subset ht))).deriv]
      rw [interior_Icc] at ht
      exact (hbound t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).2 ht.2
    have := hmono (mem_Icc.2 ⟨le_rfl, hza.le⟩) (mem_Icc.2 ⟨hza.le, le_rfl⟩) hza.le
    simp only [u] at this hua
    nlinarith [this]
  · simp
  · have hI : ∀ t ∈ Icc a z, |t - a| < δ := fun t ht =>
      abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hanti : AntitoneOn u (Icc a z) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a z)
        (fun t ht => (hud t (hI t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hud t (hI t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [(hud t (hI t (interior_subset ht))).deriv]
      rw [interior_Icc] at ht
      exact (hbound t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)).1 ht.1
    have := hanti (mem_Icc.2 ⟨le_rfl, hza.le⟩) (mem_Icc.2 ⟨hza.le, le_rfl⟩) hza.le
    simp only [u] at this hua
    nlinarith [this]

/-- Combine a strict gap off a finite set `S`, local quadratic bounds at the points of `S` and a
quadratic tail bound into one bound by the squared distance to some point of `S`. -/
theorem exists_pos_forall_exists_mem_le_neg_mul_sq {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {ψ : E → ℝ} (S : Finset E) (hS : S.Nonempty)
    (hψ : Continuous ψ) (hgap : ∀ z, z ∉ S → ψ z < 0)
    (hloc : ∀ a ∈ S, ∃ c > 0, ∃ δ > 0, ∀ z, ‖z - a‖ < δ → ψ z ≤ -c * ‖z - a‖ ^ 2)
    (htail : ∃ c > 0, ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → ψ z ≤ -c * ‖z‖ ^ 2) :
    ∃ c > 0, ∀ z, ∃ a ∈ S, ψ z ≤ -c * ‖z - a‖ ^ 2 := by
  obtain ⟨c0, hc0, R0, hR0⟩ := htail
  choose! c hc δ hδ hloc using hloc
  obtain ⟨a0, ha0⟩ := hS
  have hne : S.Nonempty := ⟨a0, ha0⟩
  have hc1 : 0 < S.inf' hne c := by
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf' hne c
    rw [h]; exact (hc a ha)
  have hδ1 : 0 < S.inf' hne δ := by
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf' hne δ
    rw [h]; exact (hδ a ha)
  set c1 := S.inf' hne c
  set δ1 := S.inf' hne δ
  set R : ℝ := max R0 0 + ∑ a ∈ S, ‖a‖ + 1 with hR
  have hsum : 0 ≤ ∑ a ∈ S, ‖a‖ := Finset.sum_nonneg fun a _ => norm_nonneg a
  have hRpos : 0 < R := by have := le_max_right R0 0; positivity
  have hRR0 : R0 ≤ R := by linarith [le_max_left R0 0]
  have hRa : ∀ a ∈ S, ‖a‖ ≤ R := fun a ha => by
    have := Finset.single_le_sum (f := fun a => ‖a‖) (fun a _ => norm_nonneg a) ha
    linarith [le_max_right R0 0]
  have hKc : IsCompact (Metric.closedBall (0 : E) R ∩ {z : E | ∀ a ∈ S, δ1 ≤ ‖z - a‖}) := by
    refine (isCompact_closedBall (0 : E) R).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  obtain ⟨η, hη0, hη⟩ : ∃ η < 0, ∀ z ∈ Metric.closedBall (0 : E) R ∩
      {z : E | ∀ a ∈ S, δ1 ≤ ‖z - a‖}, ψ z ≤ η := by
    by_cases hK : (Metric.closedBall (0 : E) R ∩ {z : E | ∀ a ∈ S, δ1 ≤ ‖z - a‖}).Nonempty
    · obtain ⟨z0, hz0, hmax⟩ := hKc.exists_isMaxOn hK hψ.continuousOn
      refine ⟨ψ z0, hgap z0 fun hz => ?_, fun z hz => hmax hz⟩
      have := hz0.2 z0 hz
      simp at this; linarith
    · exact ⟨-1, by norm_num, fun z hz => absurd ⟨z, hz⟩ hK⟩
  refine ⟨min (min c1 (c0 / 4)) (-η / (4 * R ^ 2)), ?_, fun z => ?_⟩
  · have : 0 < -η / (4 * R ^ 2) := by have := hRpos; apply div_pos <;> nlinarith
    exact lt_min (lt_min hc1 (by positivity)) this
  set c' := min (min c1 (c0 / 4)) (-η / (4 * R ^ 2)) with hc'
  have hc'1 : c' ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc'2 : c' ≤ c0 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hc'3 : c' ≤ -η / (4 * R ^ 2) := min_le_right _ _
  by_cases hz : R ≤ ‖z‖
  · refine ⟨a0, ha0, ?_⟩
    have h1 := hR0 z (hRR0.trans hz)
    have h2 : ‖z - a0‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
      have h3 : ‖z - a0‖ ≤ 2 * ‖z‖ := by linarith [norm_sub_le z a0, hRa a0 ha0]
      nlinarith [norm_nonneg (z - a0), norm_nonneg z]
    have h4 : c' * ‖z - a0‖ ^ 2 ≤ c0 / 4 * (4 * ‖z‖ ^ 2) :=
      mul_le_mul hc'2 h2 (sq_nonneg _) (by positivity)
    nlinarith
  · have hz := not_le.1 hz
    by_cases hnear : ∃ a ∈ S, ‖z - a‖ < δ1
    · obtain ⟨a, ha, hlt⟩ := hnear
      refine ⟨a, ha, ?_⟩
      have h1 := hloc a ha z (hlt.trans_le (Finset.inf'_le δ ha))
      have h2 : c' * ‖z - a‖ ^ 2 ≤ c a * ‖z - a‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hc'1.trans (Finset.inf'_le c ha)) (sq_nonneg _)
      linarith
    · have hnear : ∀ a ∈ S, δ1 ≤ ‖z - a‖ := fun a ha =>
        not_lt.1 fun h => hnear ⟨a, ha, h⟩
      refine ⟨a0, ha0, ?_⟩
      have h1 := hη z ⟨by simpa using hz.le, hnear⟩
      have h2 : ‖z - a0‖ ^ 2 ≤ 4 * R ^ 2 := by
        have h3 : ‖z - a0‖ ≤ 2 * R := by linarith [norm_sub_le z a0, hRa a0 ha0]
        nlinarith [norm_nonneg (z - a0)]
      have h4 : c' * ‖z - a0‖ ^ 2 ≤ -η / (4 * R ^ 2) * (4 * R ^ 2) :=
        mul_le_mul hc'3 h2 (sq_nonneg _) (div_nonneg (by linarith) (by positivity))
      rw [div_mul_cancel₀ _ (by positivity)] at h4
      linarith
