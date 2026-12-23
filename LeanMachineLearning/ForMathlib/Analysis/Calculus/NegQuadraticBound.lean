/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Algebra.Order.Group
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-!
# Negative quadratic upper bounds

Lemmas on negative quadratic upper bounds for a real function `ψ`:

* `le_sub_mul_sq_norm_of_hasFDerivAt`: on a normed space, `ψ' x (x - m) ≤ -κ ‖x - m‖²` on the
  segment from `m` to `z` implies `ψ z ≤ ψ m - κ / 2 * ‖z - m‖²`. No sign of `κ` is assumed. The
  version on the line is `le_sub_mul_sq_of_hasDerivAt`.
* `add_mul_sub_add_mul_sq_le_of_le_deriv_deriv`: the lower bound of `f` by the tangent plus
  `a / 2 * (x - y)²`, if `a ≤ f''`.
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

/-- **Quadratic upper bound from the radial derivative.** If `f' x (x - m) ≤ -κ ‖x - m‖²` at every
point `x` of the segment from `m` to `z`, then `f z ≤ f m - κ / 2 * ‖z - m‖²`. -/
theorem le_sub_mul_sq_norm_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {m z : E} {κ : ℝ}
    (hf : ∀ x ∈ segment ℝ m z, HasFDerivAt f (f' x) x)
    (h : ∀ x ∈ segment ℝ m z, f' x (x - m) ≤ -κ * ‖x - m‖ ^ 2) :
    f z ≤ f m - κ / 2 * ‖z - m‖ ^ 2 := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, m + s • (z - m) ∈ segment ℝ m z := fun s hs => by
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => f (m + s • (z - m)) + κ / 2 * ‖z - m‖ ^ 2 * s ^ 2)
      (f' (m + s • (z - m)) (z - m) + κ * ‖z - m‖ ^ 2 * s) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => m + s • (z - m)) (z - m) s := by
      simpa using ((hasDerivAt_id s).smul_const (z - m)).const_add m
    refine (((hf _ (hmem s hs)).comp_hasDerivAt s h1).add
      ((hasDerivAt_pow 2 s).const_mul (κ / 2 * ‖z - m‖ ^ 2))).congr_deriv ?_
    push_cast
    ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hd s (interior_subset hs)).deriv]
      rw [interior_Icc] at hs
      have h2 := h _ (hmem s (Ioo_subset_Icc_self hs))
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs.1.le] at h2
      refine nonpos_of_mul_nonpos_right (a := s) ?_ hs.1
      linear_combination h2)
  have h3 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at h3
  linarith

/-- **Quadratic upper bound from the derivative on the line.** If `f' t (t - m) ≤ -κ (t - m)²` for
every `t` between `m` and `z`, then `f z ≤ f m - κ / 2 * (z - m)²`. -/
theorem le_sub_mul_sq_of_hasDerivAt {f f' : ℝ → ℝ} {m z κ : ℝ}
    (hf : ∀ t ∈ uIcc m z, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ uIcc m z, f' t * (t - m) ≤ -κ * (t - m) ^ 2) :
    f z ≤ f m - κ / 2 * (z - m) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    le_sub_mul_sq_norm_of_hasFDerivAt (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (f' t))
      (fun t ht => (hf t (segment_eq_uIcc m z ▸ ht)).hasFDerivAt)
      (fun t ht => by simpa [mul_comm] using h t (segment_eq_uIcc m z ▸ ht))

/-- **A lower bound by the tangent plus a quadratic function.** If `a ≤ f''` between `y` and `x`,
then `f y + f' y (x - y) + a / 2 * (x - y)² ≤ f x`. -/
theorem add_mul_sub_add_mul_sq_le_of_le_deriv_deriv {f f' f'' : ℝ → ℝ} {a x y : ℝ}
    (hf : ∀ t ∈ uIcc y x, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ uIcc y x, HasDerivAt f' (f'' t) t)
    (ha : ∀ t ∈ uIcc y x, a ≤ f'' t) : f y + f' y * (x - y) + a / 2 * (x - y) ^ 2 ≤ f x := by
  have hmv := (convex_uIcc y x).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hf' t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (C := a) fun t ht => by
      rw [(hf' t (interior_subset ht)).deriv]
      exact ha t (interior_subset ht)
  have h := le_sub_mul_sq_of_hasDerivAt (f := fun t => f' y * t - f t) (f' := fun t => f' y - f' t)
    (κ := a) (fun t ht => (((hasDerivAt_id t).const_mul (f' y)).sub (hf t ht)).congr_deriv
      (by rw [mul_one])) fun t ht => by
      rcases le_total y t with hyt | hyt
      · linarith [mul_le_mul_of_nonneg_right (hmv y left_mem_uIcc t ht hyt) (sub_nonneg.2 hyt)]
      · linarith [mul_le_mul_of_nonneg_right (hmv t ht y left_mem_uIcc hyt) (sub_nonneg.2 hyt)]
  linarith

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
  have hI : ∀ t ∈ uIcc a z, |t - a| < δ := fun t ht => (abs_sub_left_of_mem_uIcc ht).trans_lt hz
  refine le_sub_mul_sq_of_hasDerivAt
    (fun t ht => (hδ (by simpa [Real.dist_eq] using hI t ht)).1) fun t ht => ?_
  rcases lt_trichotomy t a with h | rfl | h
  · nlinarith [(hbound t (hI t ht)).2 h]
  · simp
  · nlinarith [(hbound t (hI t ht)).1 h]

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
