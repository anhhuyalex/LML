/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.QuadraticFormBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LogWeightUpperBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.ScaledMassBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.TruncatedPenaltyAwayFromAxes
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.TruncatedPenaltyLowerTail

/-!
# The integral estimate for the smoothed Hopfield Gibbs measure

Talagrand, Section 4.3, Proposition 4.3.13, (4.108). Write `ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h) -
β N ‖z‖² / 2` and `Q z = ∑ i, ⟪η i, z⟫² - N ‖z‖²`.

* `SpinGlasses.exists_const_measureReal_smoothedGibbs_le_of_penalty`: for fixed rows, if the
  truncated penalty `∑ i, min d ((⟪η i, z⟫² - m²)²)` is at least `T` on a measurable set `A`, then
  `Ḡ A ≤ (β N L a / 2 π) ^ (d / 2) exp (-β T / 512) ∫_A exp (β Q z / 2)`, combining the pointwise
  bound (4.80), the density formula (4.58) and the partition lower bound (4.71).
* `SpinGlasses.measureReal_le_of_forall_exists_penalty_lt`: the probability of the two exceptional
  events (a large Gram operator norm, a small truncated penalty on `A`) for the sign patterns.
* `SpinGlasses.exists_const_measureReal_smoothedGibbs_gt_le`: **Proposition 4.3.13** for the
  Hopfield sign patterns, from Proposition 4.3.8 and Lemma 4.3.11.
* `SpinGlasses.exists_const_measureReal_scaledRows_le_of_opNorm_le`: the Gaussian step of
  (4.108)--(4.115), for rows with the coupling `β` along the pivot pattern and `β s²` along the
  other patterns, `0 ≤ s ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open scoped InnerProductSpace RealInnerProductSpace

universe u v w

namespace SpinGlasses

/-- **The deterministic part of Proposition 4.3.13, (4.108).** There is a universal `L > 0` such
that the following holds. Let `η` be rows in a finite-dimensional inner product space `E` with a
unit vector `e` with `⟪η i, e⟫ = 1` and the row-norm conditions of (4.71), let `β ≥ 1`, `h ≥ 0`,
`m = tanh (β m + h) > 0` with `dim E ≤ N m⁴` (`N = card ι`), `0 ≤ d ≤ 1`, and let `A` be a
measurable set on which `T ≤ ∑ i, min d ((⟪η i, z⟫² - m²)²)`. If `exp (β Q / 2)` is integrable on
`A`, `Q z = ∑ i, ⟪η i, z⟫² - N ‖z‖²`, then, with `a = 1 - β (1 - m²)`,
`Ḡ A ≤ (β N / 2π * (L a)) ^ (dim E / 2) exp (-β T / 512) ∫_A exp (β Q z / 2)`. -/
theorem exists_const_measureReal_smoothedGibbs_le_of_penalty :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 →
      ∀ {T : ℝ}, ∀ {A : Set E}, MeasurableSet A →
      IntegrableOn (fun z => Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - Fintype.card ι * ‖z‖ ^ 2))) A →
      (∀ z ∈ A, T ≤ ∑ i, min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) η).real A ≤
        (β * Fintype.card ι / (2 * Real.pi) * (L * (1 - β * (1 - m ^ 2)))) ^
            ((finrank ℝ E : ℝ) / 2) * Real.exp (-(β * T / 512)) *
          ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - Fintype.card ι * ‖z‖ ^ 2)) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_rpow_mul_exp_le_inv_two_pow_mul_sum_exp.{u, v}
  refine ⟨L, hL0, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα T A hA hint
    hT
  have hβ0 : 0 < β := by linarith
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  set b : ℝ := Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 with hb
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)
  set d₀ : ℝ := (finrank ℝ E : ℝ) with hd₀
  have hint0 := (integrable_exp_and_sum_exp_eq_integral η hβ0 hN (fun _ => h)).1
  set I : ℝ := ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
    β * N * ‖z‖ ^ 2 / 2) with hI
  have hIpos : 0 < I := integral_exp_pos hint0
  -- the numerator, by the pointwise bound (4.80)
  have hpt : ∀ z ∈ A, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
      β * N * ‖z‖ ^ 2 / 2) ≤ Real.exp (N * b) * Real.exp (-(β * T / 512)) *
        Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) := fun z hz => by
    have h1 := sum_log_cosh_sub_le_of_root η hβ hh hm hroot z
    have h2 := hT z hz
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ β / 512)]
  have hnum : ∫ z in A, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h)) -
      β * N * ‖z‖ ^ 2 / 2) ≤ Real.exp (N * b) * Real.exp (-(β * T / 512)) *
        ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint0.integrableOn (hint.const_mul _) hA hpt
  -- the denominator, by (4.71)
  have hden := hL η hβ0 hN hh hm he hηe hroot le_rfl (a := a) (by
    have h1 := mul_le_mul_of_nonneg_left hrow2 (mul_nonneg hβ0.le (sub_nonneg.2
      (pow_le_one₀ hm.le (hroot ▸ (Real.tanh_lt_one _).le) : m ^ 2 ≤ 1)))
    rw [ha]
    linarith) hrow4 hα
  rw [inv_two_pow_mul_sum_exp_eq η hβ0 hN (fun _ => h)] at hden
  have hpow : Real.exp (N * b) ≤ ((β * N / (2 * Real.pi)) * (L * a)) ^ (d₀ / 2) * I := by
    have hq : 0 ≤ β * N / (2 * Real.pi) := by positivity
    have hc : 0 < (L * a) ^ (d₀ / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity), inv_mul_le_iff₀ hc] at hden
    rw [Real.mul_rpow hq (by positivity)]
    exact hden.trans_eq (by ring)
  rw [measureReal_hopfield_gibbs_map_conv_gaussian η hβ0 hN (fun _ => h) hA,
    div_le_iff₀ hIpos]
  calc _ ≤ _ := hnum
    _ ≤ (((β * N / (2 * Real.pi)) * (L * a)) ^ (d₀ / 2) * I) * Real.exp (-(β * T / 512)) *
          ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
          (integral_nonneg fun z => (Real.exp_pos _).le)
    _ = _ := by ring

/-- **The truncated penalty is uniformly large on `A` (Proposition 4.3.8 with Lemma 4.3.11).**
Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀` identically one and the other entries
independent uniform signs, with rows `η i ω = (ζ (i, k))ₖ`. Let `0 < m ≤ 1`, `0 < ξ ≤ 1`, and `A`
a set inside a ball `closedBall z₀ ρ` of points of norm at most `2 m`, all of whose points are at
distance at least `ξ m` from every `± m eₖ`. Then, with probability at most
`exp (-N ξ² m⁴ / 3317760)`, the row Gram bound `∑ i, ⟪η i, w⟫² ≤ 2 N ‖w‖²` holds and some
`z ∈ A` has
`∑ i, min 1 ((⟪η i, z⟫² - m²)²) < N ξ² m⁴ / 3317760 - M log (1 + 3317760 ρ / (ξ m))`. -/
theorem measureReal_gram_and_exists_penalty_lt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {m ξ ρ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hρ : 0 ≤ ρ)
    (z₀ : EuclideanSpace ℝ κ) (hr : ∀ z ∈ Metric.closedBall z₀ ρ, ‖z‖ ≤ 2 * m)
    {A : Set (EuclideanSpace ℝ κ)} (hAB : A ⊆ Metric.closedBall z₀ ρ)
    (hAz : ∀ z ∈ A, ∀ k, ξ * m ≤ ‖z - m • EuclideanSpace.single k (1 : ℝ)‖ ∧
      ξ * m ≤ ‖z + m • EuclideanSpace.single k (1 : ℝ)‖) :
    P.real {ω | (∀ w : EuclideanSpace ℝ κ, ∑ i, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
          EuclideanSpace ℝ κ), w⟫ ^ 2 ≤ 2 * Fintype.card ι * ‖w‖ ^ 2) ∧
        ∃ z ∈ A, ∑ i, min 1 ((⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ ^ 2 - m ^ 2) ^ 2) <
          Fintype.card ι * (ξ ^ 2 * m ^ 4) / 3317760 -
            Fintype.card κ * Real.log (1 + 3317760 * ρ / (ξ * m))} ≤
      Real.exp (-(Fintype.card ι * (ξ ^ 2 * m ^ 4) / 3317760)) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set M : ℝ := (Fintype.card κ : ℝ) with hMdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hd0 : 0 ≤ ξ ^ 2 * m ^ 4 := by positivity
  have hd1 : ξ ^ 2 * m ^ 4 ≤ 1 := by
    have : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1
    nlinarith [pow_le_one₀ hξ0.le hξ1 (n := 2), pow_nonneg hm.le 4]
  set ε : ℝ := ξ * m / 3317760 with hε
  have hε0 : 0 < ε := by positivity
  set U : ℝ := N * (ξ ^ 2 * m ^ 4) with hU
  have hU0 : 0 ≤ U := by positivity
  have hB := measureReal_exists_ball_sum_min_sq_lt_le_exp_of_pivot k₀ hpiv hind hlaw
    (d := ξ ^ 2 * m ^ 4) (Λ := 2 * N) (r := 2 * m) (ρ := ρ) (ε := ε) (c := m ^ 2)
    (t := U / 82944) z₀ hd0 hd1 (by positivity) hρ hε0 hr
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hB.trans (Real.exp_le_exp.2 (neg_le_neg (by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith))))
  rintro ω ⟨hgram, z, hz, hlt⟩
  set rows : ι → EuclideanSpace ℝ κ := fun i =>
    WithLp.toLp 2 fun k => (((ζ (i, k) ω : ℤˣ) : ℤ) : ℝ) with hrows
  refine ⟨hgram, z, hAB hz, ?_⟩
  have hsqrt : Real.sqrt (ξ ^ 2 * m ^ 4) = ξ * m ^ 2 := by
    rw [show ξ ^ 2 * m ^ 4 = (ξ * m ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hR := sq_mul_pow_four_div_le_integral_min_inner_sq_sub_sq hm.le hξ0.le hξ1 (hAz z hz)
  have hlog : Real.log (1 + ρ / ε) = Real.log (1 + 3317760 * ρ / (ξ * m)) := by
    congr 2
    rw [hε]
    field_simp
  rw [hsqrt, hlog]
  have herr : 8 * (ξ * m ^ 2) * ε * (2 * m) * (2 * N) + 4 * (ξ * m ^ 2) * ε * (2 * m) * N =
      U / 82944 := by rw [hε, hU]; field_simp; ring
  have hmid := mul_le_mul_of_nonneg_left hR hN0
  have hsum : ∑ i, min (ξ ^ 2 * m ^ 4) ((⟪rows i, z⟫ ^ 2 - m ^ 2) ^ 2) ≤
      ∑ i, min 1 ((⟪rows i, z⟫ ^ 2 - m ^ 2) ^ 2) :=
    Finset.sum_le_sum fun i _ => min_le_min_right _ hd1
  linarith

/-- **The two exceptional events of Section 4.3.** In the setting of
`measureReal_gram_and_exists_penalty_lt_le`, let `0 < a ≤ 1 / 1280` and `M ≤ N a²`. Let `S` be an
event such that, whenever `S` holds and `‖∑ i, (η i ⊗ η i - id)‖ ≤ 1280 N a`, the truncated penalty
is below the threshold of that theorem at some point of `A`. Then
`ℙ S ≤ 4 exp (-6 N a²) + exp (-N ξ² m⁴ / 3317760)`. -/
theorem measureReal_le_of_forall_exists_penalty_lt {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {m ξ ρ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hρ : 0 ≤ ρ)
    (z₀ : EuclideanSpace ℝ κ) (hr : ∀ z ∈ Metric.closedBall z₀ ρ, ‖z‖ ≤ 2 * m)
    {A : Set (EuclideanSpace ℝ κ)} (hAB : A ⊆ Metric.closedBall z₀ ρ)
    (hAz : ∀ z ∈ A, ∀ k, ξ * m ≤ ‖z - m • EuclideanSpace.single k (1 : ℝ)‖ ∧
      ξ * m ≤ ‖z + m • EuclideanSpace.single k (1 : ℝ)‖)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 1280)
    (hload : (Fintype.card κ : ℝ) ≤ Fintype.card ι * a ^ 2) {S : Set Ω}
    (hS : ∀ ω ∈ S, ‖∑ i, ((innerSL ℝ (patternRows[ζ, ω] i)).smulRight (patternRows[ζ, ω] i) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖ ≤ 1280 * (Fintype.card ι * a) →
      ∃ z ∈ A, ∑ i, min 1 ((⟪patternRows[ζ, ω] i, z⟫ ^ 2 - m ^ 2) ^ 2) <
        Fintype.card ι * (ξ ^ 2 * m ^ 4) / 3317760 -
          Fintype.card κ * Real.log (1 + 3317760 * ρ / (ξ * m))) :
    P.real S ≤ 4 * Real.exp (-(6 * (Fintype.card ι * a ^ 2))) +
      Real.exp (-(Fintype.card ι * (ξ ^ 2 * m ^ 4) / 3317760)) := by
  refine le_trans (measureReal_mono fun ω hω => ?_) ((measureReal_union_le _ _).trans (add_le_add
    (measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hpiv hind hlaw ha0 (by linarith) hload)
    (measureReal_gram_and_exists_penalty_lt_le k₀ hpiv hind hlaw hm hm1 hξ0 hξ1 hρ z₀ hr hAB hAz)))
  refine or_iff_not_imp_left.2 fun (hop : ¬_ < _) => ?_
  rw [not_lt] at hop
  refine ⟨sum_sq_inner_le_two_mul_card_of_norm_sum_rankOne_sub_id_le _ (hop.trans ?_), hS ω hω hop⟩
  linarith [mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

/-- **Proposition 4.3.13, (4.108).** There is a universal `L ≥ 1` such that the following holds. Let
`ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀` identically one and the other entries independent
uniform signs, with rows `η i ω = (ζ (i, k))ₖ`, `N = |ι|`, `M = |κ|`. Let `β ≥ 1`, `h ≥ 0`,
`m = tanh (β m + h) > 0`, `a = 1 - β (1 - m²)` and `M ≤ N m⁴ / L`. Let `0 < ξ ≤ 1`, let `A` be a
measurable subset of a ball `closedBall z₀ ρ` contained in `{‖z‖ ≤ 2 m}`, all of whose points are at
distance at least `ξ m` from every `± m eₖ`. Then, outside an event of probability at most
`4 exp (-6 N / 1280²) + exp (-N ξ² m⁴ / L)`,
`Ḡ A ≤ (β N / 2π * (L a)) ^ (M / 2) exp (-β (N ξ² m⁴ / L - M log (1 + L ρ / (ξ m))) / 512) ·
  ∫_A exp (β / 2 * (∑ i, ⟪η i, z⟫² - N ‖z‖²))`. -/
theorem exists_const_measureReal_smoothedGibbs_gt_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      ∀ {β h m : ℝ}, 1 ≤ β → 0 ≤ h → 0 < m → Real.tanh (β * m + h) = m →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      ∀ {ξ ρ : ℝ} (z₀ : EuclideanSpace ℝ κ), 0 < ξ → ξ ≤ 1 → 0 ≤ ρ →
      (∀ z ∈ Metric.closedBall z₀ ρ, ‖z‖ ≤ 2 * m) →
      ∀ {A : Set (EuclideanSpace ℝ κ)}, MeasurableSet A → A ⊆ Metric.closedBall z₀ ρ →
      (∀ z ∈ A, ∀ k, ξ * m ≤ ‖z - m • EuclideanSpace.single k (1 : ℝ)‖ ∧
        ξ * m ≤ ‖z + m • EuclideanSpace.single k (1 : ℝ)‖) →
      P.real {ω |
        (β * Fintype.card ι / (2 * Real.pi) * (L * (1 - β * (1 - m ^ 2)))) ^
            ((Fintype.card κ : ℝ) / 2) *
          Real.exp (-(β * (Fintype.card ι * (ξ ^ 2 * m ^ 4) / L -
            Fintype.card κ * Real.log (1 + L * ρ / (ξ * m))) / 512)) *
          (∫ z in A, Real.exp (β / 2 * (∑ i, ⟪(WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
            EuclideanSpace ℝ κ), z⟫ ^ 2 - Fintype.card ι * ‖z‖ ^ 2))) <
          (hopfieldSmoothedGibbs β (fun _ => h)
            (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
              EuclideanSpace ℝ κ))).real A} ≤
        4 * Real.exp (-(6 * (Fintype.card ι * (1 / 1280 : ℝ) ^ 2))) +
          Real.exp (-(Fintype.card ι * (ξ ^ 2 * m ^ 4) / L)) := by
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_const_measureReal_smoothedGibbs_le_of_penalty.{u, v}
  refine ⟨max L₁ 3317760, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw β h m hβ hh hm hroot hN hload ξ ρ z₀ hξ0 hξ1 hρ hr A
    hA hAB hAz
  classical
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set M : ℝ := (Fintype.card κ : ℝ) with hMdef
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  set L : ℝ := max L₁ 3317760 with hL
  have hL1 : (3317760 : ℝ) ≤ L := le_max_right _ _
  have hLpos : 0 < L := by linarith
  have ha0 : 0 < 1 - β * (1 - m ^ 2) := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)
  have hload' : M ≤ N * m ^ 4 := hload.trans (div_le_self (by positivity) (by linarith))
  have hload2 : M ≤ N * (1 / 1280 : ℝ) ^ 2 := by
    refine hload.trans ?_
    rw [div_le_iff₀ hLpos]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hm.le hm1.le : m ^ 4 ≤ 1) hNr.le]
  set U : ℝ := N * (ξ ^ 2 * m ^ 4) with hU
  have hU0 : 0 ≤ U := by positivity
  refine (measureReal_le_of_forall_exists_penalty_lt k₀ hpiv hind hlaw hm hm1.le hξ0 hξ1 hρ z₀ hr
    hAB hAz (a := 1 / 1280) (by norm_num) le_rfl hload2 fun ω hω _ => ?_).trans (add_le_add_right
      (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left hU0 (by norm_num) hL1))) _)
  by_contra! hlow
  set rows : ι → EuclideanSpace ℝ κ := patternRows[ζ, ω] with hrows
  set T : ℝ := N * (ξ ^ 2 * m ^ 4) / L - M * Real.log (1 + L * ρ / (ξ * m)) with hT
  have hTT : T ≤ N * (ξ ^ 2 * m ^ 4) / 3317760 -
      M * Real.log (1 + 3317760 * ρ / (ξ * m)) :=
    sub_le_sub (div_le_div_of_nonneg_left hU0 (by norm_num) hL1)
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) hM0)
  -- the rows satisfy the hypotheses of (4.71)
  obtain ⟨-, hrow2, hrow4, hηe⟩ := sign_rows_conditions (fun i k => ζ (i, k) ω) (fun i => hpiv i ω)
    rows fun i => rfl
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ κ =>
      Real.exp (β / 2 * (∑ i, ⟪rows i, z⟫ ^ 2 - N * ‖z‖ ^ 2))) A :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_compact
      (isCompact_closedBall z₀ ρ)).mono_set hAB
  have hmain := hL₁ rows hβ hN hh hm (e := EuclideanSpace.single k₀ (1 : ℝ)) (by simp) hηe hroot
    hrow2 hrow4 (by rwa [finrank_euclideanSpace]) hA hint fun z hz => hTT.trans (hlow z hz)
  rw [finrank_euclideanSpace] at hmain
  have hbase : (β * N / (2 * Real.pi) * (L₁ * (1 - β * (1 - m ^ 2)))) ^ (M / 2) ≤
      (β * N / (2 * Real.pi) * (L * (1 - β * (1 - m ^ 2)))) ^ (M / 2) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le)
        (by positivity)) (by positivity)
  exact absurd hω (not_lt.2 (hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hbase (Real.exp_pos _).le) (integral_nonneg fun z => (Real.exp_pos _).le))))

/-- **The Gaussian step of (4.108)--(4.115), fixed rows.** There is a universal `L > 0` such that
the following holds. Let the rows `η` satisfy the hypotheses of
`exists_const_measureReal_smoothedGibbs_le_of_penalty`, let `c` be a centre with
`∑ i, ⟪η i, c⟫² ≤ N ‖c‖²` (for `c = τ m eₖ` this is an equality, since every `⟪η i, eₖ⟫² = 1`), and
suppose `‖∑ i, (η i ⊗ η i - id)‖ ≤ θ`. Let `0 ≤ s ≤ 1`, `S = (ℝ ∙ e).orthogonalScaling s`, and let
`A` be a measurable set such that every `w = S z`, `z ∈ A`, is in `closedBall c ρ` and has
`∑ i, min 1 ((⟪η i, w⟫² - m²)²) ≥ T > 0`. If `θ (2 ‖c‖ ρ + ρ²) ≤ T / 512` and `T ≤ 1024 a N ρ²`,
with `a = 1 - β (1 - m²)`, then the smoothed Gibbs measure for the rows `S (η i)` satisfies
`Ḡ A ≤ √(s² + (1 - s²) / a) (L a N ρ² / T) ^ (d / 2) exp (-β T / 2048)`. -/
theorem exists_const_measureReal_scaledRows_le_of_opNorm_le :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 → ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {c : E} {ρ θ T : ℝ} {A : Set E}, MeasurableSet A →
      T ≤ 1024 * (1 - β * (1 - m ^ 2)) * Fintype.card ι * ρ ^ 2 →
      (∀ z ∈ A, (ℝ ∙ e).orthogonalScaling s z ∈ Metric.closedBall c ρ) → 0 < ρ →
      0 < T → ∑ i, ⟪η i, c⟫ ^ 2 ≤ Fintype.card ι * ‖c‖ ^ 2 →
      ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤ θ →
      θ * (2 * ‖c‖ * ρ + ρ ^ 2) ≤ T / 512 →
      (∀ z ∈ A, T ≤ ∑ i, min 1 ((⟪η i, (ℝ ∙ e).orthogonalScaling s z⟫ ^ 2 - m ^ 2) ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) fun i => (ℝ ∙ e).orthogonalScaling s (η i)).real A ≤
        √(s ^ 2 + (1 - s ^ 2) / (1 - β * (1 - m ^ 2))) *
          (L * (1 - β * (1 - m ^ 2)) * Fintype.card ι * ρ ^ 2 / T) ^
            ((finrank ℝ E : ℝ) / 2) * Real.exp (-(β * T / 2048)) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_measureReal_scaledRows_smoothedGibbs_le.{u, v}
  refine ⟨2048 * L, by positivity, ?_⟩
  intro ι E _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα s hs0 hs1 c ρ θ T A hA
    hTa hAB hρ hT hc hop hθ hTz
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have ha0 : 0 < 1 - β * (1 - m ^ 2) := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)
  have hs2 : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 (pow_le_one₀ hs0 hs1)
  obtain ⟨a, ha⟩ : ∃ a, a = 1 - β * (1 - m ^ 2) := ⟨_, rfl⟩
  have hmain := hL η hβ0 hN hh hm he hηe hroot hrow2 hrow4 hα hs0 hs1 (c := c)
    (D := 2048 * a * Fintype.card ι * ρ ^ 2 / T) (X := β * T / 2048) hA
    (by rw [ha]; positivity) fun z hz => ?_
  · rw [← ha] at hmain ⊢
    exact hmain.trans_eq (by ring_nf)
  rw [← ha] at ha0 hTa ⊢
  -- the pointwise bound (4.80), with the quadratic form bounded on the ball
  set w : E := (ℝ ∙ e).orthogonalScaling s z with hw
  have hv : ‖w - c‖ ≤ ρ := mem_closedBall_iff_norm.1 (hAB z hz)
  have h1 := sum_log_cosh_sub_le_of_root η hβ hh hm hroot w
  have hQ := sum_sq_inner_sub_le_of_opNorm_le η hop hc hv
  have h2 := mul_le_mul_of_nonneg_left (hTz z hz) (by positivity : (0 : ℝ) ≤ β / 512)
  have h3 := mul_le_mul_of_nonneg_left (hQ.trans hθ) (by positivity : 0 ≤ β / 2)
  have h4 : β * Fintype.card ι * a / (2048 * a * Fintype.card ι * ρ ^ 2 / T) * ‖w - c‖ ^ 2 ≤
      β * T / 2048 := by
    have h5 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    calc _ = β * T / 2048 * (‖w - c‖ ^ 2 / ρ ^ 2) := by field_simp
      _ ≤ β * T / 2048 := mul_le_of_le_one_right (by positivity)
          ((div_le_one (by positivity)).2 h5)
  have hq : 0 ≤ ‖z‖ ^ 2 - ⟪e, z⟫ ^ 2 := sub_nonneg.2 (sq_inner_le_norm_sq_of_norm_eq_one he z)
  have h6 : 0 ≤ β * Fintype.card ι * (1 / 2 - 1 / (2048 * a * Fintype.card ι * ρ ^ 2 / T)) *
      (1 - s ^ 2) * (‖z‖ ^ 2 - ⟪e, z⟫ ^ 2) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) hs2) hq
    have h7 : 2 ≤ 2048 * a * Fintype.card ι * ρ ^ 2 / T := (le_div_iff₀ hT).2 (by linarith)
    exact sub_nonneg.2 (one_div_le_one_div_of_le two_pos h7)
  linarith

end SpinGlasses
