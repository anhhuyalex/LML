/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LogWeightUpperBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PartitionLowerBounds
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
* `SpinGlasses.exists_const_measureReal_smoothedGibbs_gt_le`: **Proposition 4.3.13** for the
  Hopfield sign patterns, from Proposition 4.3.8 and Lemma 4.3.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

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
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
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
  have hden := hL η hβ0 hN hh hm he hηe hroot hrow2 hrow4 hα
  rw [inv_two_pow_mul_sum_exp_eq η hβ0 hN (fun _ => h)] at hden
  have hpow : Real.exp (N * b) ≤ ((β * N / (2 * Real.pi)) * (L * a)) ^ (d₀ / 2) * I := by
    have hq : 0 ≤ β * N / (2 * Real.pi) := by positivity
    have hc : 0 < (L * a) ^ (d₀ / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.rpow_neg (by positivity), inv_mul_le_iff₀ hc] at hden
    rw [Real.mul_rpow hq (by positivity)]
    calc Real.exp (N * b) ≤ _ := hden
      _ = _ := by ring
  rw [measureReal_hopfield_gibbs_map_conv_gaussian η hβ0 hN (fun _ => h) hA,
    div_le_iff₀ hIpos]
  set K : ℝ := ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) with hK
  have hK0 : 0 ≤ K := integral_nonneg fun z => (Real.exp_pos _).le
  have hE0 : 0 ≤ Real.exp (-(β * T / 512)) := (Real.exp_pos _).le
  calc _ ≤ Real.exp (N * b) * Real.exp (-(β * T / 512)) * K := hnum
    _ ≤ (((β * N / (2 * Real.pi)) * (L * a)) ^ (d₀ / 2) * I) * Real.exp (-(β * T / 512)) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hE0) hK0
    _ = _ := by ring

/-- **The truncated penalty is uniformly large on `A` (Proposition 4.3.8 with Lemma 4.3.11).**
Let `ζ : ι × κ → Ω → ℤˣ` have the first pattern `k₀` identically one and the other entries
independent uniform signs, with rows `η i ω = (ζ (i, k))ₖ`. Let `0 < m ≤ 1`, `0 < ξ ≤ 1`, and `A` a set
inside a ball `closedBall z₀ ρ` of points of norm at most `2 m`, all of whose points are at distance
at least `ξ m` from every `± m eₖ`. Then, with probability at most `exp (-N ξ² m⁴ / 3317760)`, the row
Gram bound `∑ i, ⟪η i, w⟫² ≤ 2 N ‖w‖²` holds and some `z ∈ A` has
`∑ i, min 1 ((⟪η i, z⟫² - m²)²) < N ξ² m⁴ / 3317760 - M log (1 + 3317760 ρ / (ξ m))`. -/
theorem measureReal_gram_and_exists_penalty_lt_le {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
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
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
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
  have e1 : N * (ξ ^ 2 * m ^ 4 / 10368) = U / 10368 := by rw [hU]; ring
  have hU1 : U / 3317760 ≤ U / 41472 := div_le_div_of_nonneg_left hU0 (by norm_num) (by norm_num)
  have hmid := mul_le_mul_of_nonneg_left hR hN0
  have hsum : ∑ i, min (ξ ^ 2 * m ^ 4) ((⟪rows i, z⟫ ^ 2 - m ^ 2) ^ 2) ≤
      ∑ i, min 1 ((⟪rows i, z⟫ ^ 2 - m ^ 2) ^ 2) :=
    Finset.sum_le_sum fun i _ => min_le_min_right _ hd1
  have hmean : N * (∫ u : κ → ℤˣ, min (ξ ^ 2 * m ^ 4) ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), z⟫ ^ 2 - m ^ 2) ^ 2) ∂(Measure.pi fun _ : κ =>
        uniformOn (Set.univ : Set ℤˣ))) ≥ U / 10368 := by linarith
  simp only [Finset.card_univ, finrank_euclideanSpace] at *
  linarith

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
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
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
  have hLL : L₁ ≤ L := le_max_left _ _
  have hLpos : 0 < L := by linarith
  have ha0 : 0 < 1 - β * (1 - m ^ 2) := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)
  have hm4 : m ^ 4 ≤ 1 := pow_le_one₀ hm.le hm1.le
  have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0.le hξ1
  have hd0 : 0 ≤ ξ ^ 2 * m ^ 4 := by positivity
  have hd1 : ξ ^ 2 * m ^ 4 ≤ 1 := by nlinarith [pow_nonneg hm.le 4]
  have hload' : M ≤ N * m ^ 4 := hload.trans (div_le_self (by positivity) (by linarith))
  have hload2 : M ≤ N * (1 / 1280 : ℝ) ^ 2 := by
    refine hload.trans ?_
    rw [div_le_iff₀ hLpos]
    nlinarith [mul_le_mul_of_nonneg_left hm4 hNr.le]
  set ε : ℝ := ξ * m / 3317760 with hε
  have hε0 : 0 < ε := by positivity
  set U : ℝ := N * (ξ ^ 2 * m ^ 4) with hU
  have hU0 : 0 ≤ U := by positivity
  have hB := measureReal_exists_ball_sum_min_sq_lt_le_exp_of_pivot k₀ hpiv hind hlaw
    (d := ξ ^ 2 * m ^ 4) (Λ := 2 * N) (r := 2 * m) (ρ := ρ) (ε := ε) (c := m ^ 2)
    (t := U / 82944) z₀ hd0 hd1 (by positivity) hρ hε0 hr
  have hG := measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_load k₀ hpiv hind hlaw
    (a := 1 / 1280) (by norm_num) (by norm_num) hload2
  have hB' := hB.trans (Real.exp_le_exp.2 (neg_le_neg (by
    rw [div_le_div_iff₀ hLpos (by norm_num)]
    nlinarith)))
  refine le_trans ?_ (add_le_add hG hB')
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (measureReal_union_le _ _)
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_and, not_exists] at hnot hω
  obtain ⟨hop, hlow⟩ := hnot
  set rows : ι → EuclideanSpace ℝ κ := fun i =>
    WithLp.toLp 2 fun k => (((ζ (i, k) ω : ℤˣ) : ℤ) : ℝ) with hrows
  have hgram : ∀ w : EuclideanSpace ℝ κ, ∑ i, ⟪rows i, w⟫ ^ 2 ≤ 2 * N * ‖w‖ ^ 2 := fun w => by
    have h1 := ProbabilityTheory.sum_sq_inner_le_of_norm_sum_rankOne_sub_id_le rows Finset.univ
      (t := N) (by convert hop using 1; ring) w
    rw [Finset.card_univ] at h1
    refine h1.trans (le_of_eq ?_)
    ring
  have hlow' := hlow hgram
  set T : ℝ := N * (ξ ^ 2 * m ^ 4) / L - M * Real.log (1 + L * ρ / (ξ * m)) with hT
  have hsqrt : Real.sqrt (ξ ^ 2 * m ^ 4) = ξ * m ^ 2 := by
    rw [show ξ ^ 2 * m ^ 4 = (ξ * m ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hTz' : ∀ z ∈ A, T ≤ ∑ i, min 1 ((⟪rows i, z⟫ ^ 2 - m ^ 2) ^ 2) := fun z hz => by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => min_le_min_right _ hd1)
    have h1 := hlow' z (hAB hz)
    have hR := sq_mul_pow_four_div_le_integral_min_inner_sq_sub_sq hm.le hξ0.le hξ1 (hAz z hz)
    have hlog : Real.log (1 + ρ / ε) ≤ Real.log (1 + L * ρ / (ξ * m)) := by
      refine Real.log_le_log (by positivity) ?_
      have : ρ / ε = 3317760 * ρ / (ξ * m) := by rw [hε]; field_simp
      rw [this]
      gcongr
    have hU1 : U / L ≤ U / 41472 := div_le_div_of_nonneg_left hU0 (by norm_num) (by linarith)
    rw [hsqrt] at h1
    have herr : 8 * (ξ * m ^ 2) * ε * (2 * m) * (2 * N) + 4 * (ξ * m ^ 2) * ε * (2 * m) * N =
        U / 82944 := by rw [hε, hU]; field_simp; ring
    have e1 : N * (ξ ^ 2 * m ^ 4 / 10368) = U / 10368 := by rw [hU]; ring
    linarith [mul_le_mul_of_nonneg_left hR hNr.le, mul_le_mul_of_nonneg_left hlog hM0]
  -- the rows satisfy the hypotheses of (4.71)
  have hnorm : ∀ i, ‖rows i‖ ^ 2 = M := fun i => norm_sq_sign_row _
  have hrow2 : N * (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) ≤ ∑ i, ‖rows i‖ ^ 2 := by
    simp only [finrank_euclideanSpace, hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_rfl
  have hrow4 : ∑ i, ‖rows i‖ ^ 4 ≤ N * (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) ^ 2 := by
    have : ∀ i, ‖rows i‖ ^ 4 = M ^ 2 := fun i => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hnorm i]
    simp only [finrank_euclideanSpace, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_rfl
  have hηe : ∀ i, ⟪rows i, EuclideanSpace.single k₀ (1 : ℝ)⟫ = 1 := fun i => by
    simp [hrows, EuclideanSpace.inner_single_right, hpiv]
  have hcont : Continuous fun z : EuclideanSpace ℝ κ =>
      Real.exp (β / 2 * (∑ i, ⟪rows i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) := by fun_prop
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ κ =>
      Real.exp (β / 2 * (∑ i, ⟪rows i, z⟫ ^ 2 - N * ‖z‖ ^ 2))) A :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall z₀ ρ)).mono_set hAB
  have hmain := hL₁ rows hβ hN hh hm (e := EuclideanSpace.single k₀ (1 : ℝ)) (by simp) hηe hroot
    hrow2 hrow4 (by rwa [finrank_euclideanSpace]) hA hint hTz'
  rw [finrank_euclideanSpace] at hmain
  have hK0 : 0 ≤ ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪rows i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) :=
    integral_nonneg fun z => (Real.exp_pos _).le
  have hbase : (β * N / (2 * Real.pi) * (L₁ * (1 - β * (1 - m ^ 2)))) ^ (M / 2) ≤
      (β * N / (2 * Real.pi) * (L * (1 - β * (1 - m ^ 2)))) ^ (M / 2) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLL ha0.le) (by positivity))
      (by positivity)
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbase (Real.exp_pos
    (-(β * T / 512))).le) hK0
  exact absurd hω (not_lt.2 (hmain.trans this))

/-- **The Gaussian step of (4.108)--(4.115), fixed rows.** There is a universal `L > 0` such that for
rows `η` satisfying the hypotheses of `exists_const_measureReal_smoothedGibbs_le_of_penalty`, a
centre `c` with `∑ i, ⟪η i, c⟫² ≤ N ‖c‖²` (for `c = τ m eₖ` this is an equality, since every
`⟪η i, eₖ⟫² = 1`), the operator bound `‖∑ i, (η i ⊗ η i - id)‖ ≤ θ`, a measurable set `A` inside
`closedBall c ρ` on which `∑ i, min 1 ((⟪η i, z⟫² - m²)²) ≥ T > 0`, and
`θ (2 ‖c‖ ρ + ρ²) ≤ T / 512`, we have
`Ḡ A ≤ (1024 L a N ρ² / T) ^ (d / 2) exp (-β T / 2048)`, `a = 1 - β (1 - m²)`. -/
theorem exists_const_measureReal_smoothedGibbs_le_of_opNorm_le :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type u} {E : Type v} [Fintype ι] [DecidableEq ι]
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (η : ι → E) {β : ℝ}, 1 ≤ β → 0 < Fintype.card ι →
      ∀ {h m : ℝ}, 0 ≤ h → 0 < m → ∀ {e : E}, ‖e‖ = 1 → (∀ i, ⟪η i, e⟫ = 1) →
      Real.tanh (β * m + h) = m →
      Fintype.card ι * (finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 →
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ E : ℝ) ^ 2 →
      (finrank ℝ E : ℝ) ≤ Fintype.card ι * m ^ 4 →
      ∀ {c : E} {ρ θ T : ℝ} {A : Set E}, MeasurableSet A → A ⊆ Metric.closedBall c ρ → 0 < ρ →
      0 < T → ∑ i, ⟪η i, c⟫ ^ 2 ≤ Fintype.card ι * ‖c‖ ^ 2 →
      ‖∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)‖ ≤ θ →
      θ * (2 * ‖c‖ * ρ + ρ ^ 2) ≤ T / 512 →
      (∀ z ∈ A, T ≤ ∑ i, min 1 ((⟪η i, z⟫ ^ 2 - m ^ 2) ^ 2)) →
      (hopfieldSmoothedGibbs β (fun _ => h) η).real A ≤
        (1024 * L * (1 - β * (1 - m ^ 2)) * Fintype.card ι * ρ ^ 2 / T) ^
            ((finrank ℝ E : ℝ) / 2) * Real.exp (-(β * T / 2048)) := by
  obtain ⟨L, hL0, hL⟩ := exists_const_measureReal_smoothedGibbs_le_of_penalty.{u, v}
  refine ⟨L, hL0, ?_⟩
  intro ι E _ _ _ _ _ _ _ η β hβ hN h m hh hm e he hηe hroot hrow2 hrow4 hα c ρ θ T A hA hAB hρ hT
    hc hop hθ hTz
  classical
  have hβ0 : 0 < β := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  set N : ℝ := (Fintype.card ι : ℝ) with hNdef
  set d₀ : ℝ := (finrank ℝ E : ℝ) with hd₀
  set a : ℝ := 1 - β * (1 - m ^ 2) with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity)
    (Real.two_thirds_mul_sq_le_one_sub_mul_one_sub_sq_of_root hβ0 hh hm hroot)
  set Tm : E →L[ℝ] E := ∑ i, ((innerSL ℝ (η i)).smulRight (η i) - ContinuousLinearMap.id ℝ E)
    with hTm
  have hq : ∀ x : E, ⟪x, Tm x⟫ = ∑ i, ⟪η i, x⟫ ^ 2 - N * ‖x‖ ^ 2 := fun x => by
    have := inner_apply_sum_rankOne_sub η (fun _ => ContinuousLinearMap.id ℝ E) Finset.univ x
    simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at this
    rw [hTm]
    simpa [Finset.sum_sub_distrib, hNdef] using this
  have hcT : ⟪c, Tm c⟫ ≤ 0 := by rw [hq]; linarith
  -- the quadratic form on the ball
  have hQ : ∀ z ∈ A, β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2) ≤ β * T / 1024 := fun z hz => by
    have hv : ‖z - c‖ ≤ ρ := by simpa [dist_eq_norm] using hAB hz
    have hv0 := norm_nonneg (z - c)
    have hc0 := norm_nonneg c
    have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hop
    have hzc : z = c + (z - c) := by abel
    have hexp : ⟪z, Tm z⟫ = ⟪c, Tm c⟫ + ⟪c, Tm (z - c)⟫ + ⟪z - c, Tm c⟫ + ⟪z - c, Tm (z - c)⟫ := by
      conv_lhs => rw [hzc]
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have hb : ∀ x y : E, ⟪x, Tm y⟫ ≤ θ * ‖x‖ * ‖y‖ := fun x y =>
      (real_inner_le_norm _ _).trans (by
        calc ‖x‖ * ‖Tm y‖ ≤ ‖x‖ * (θ * ‖y‖) :=
              mul_le_mul_of_nonneg_left ((Tm.le_opNorm y).trans
                (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
          _ = θ * ‖x‖ * ‖y‖ := by ring)
    have h1 := hb c (z - c)
    have h2 := hb (z - c) c
    have h3 := hb (z - c) (z - c)
    have hQz : ⟪z, Tm z⟫ ≤ θ * (2 * ‖c‖ * ρ + ρ ^ 2) := by
      rw [hexp]
      nlinarith [mul_le_mul_of_nonneg_left hv hθ0, mul_nonneg hθ0 hv0, mul_nonneg hθ0 hc0,
        mul_le_mul_of_nonneg_left (mul_le_mul hv hv hv0 hρ.le) hθ0,
        mul_le_mul_of_nonneg_left hv (mul_nonneg hθ0 hc0)]
    rw [hq] at hQz
    nlinarith [mul_le_mul_of_nonneg_left (hQz.trans hθ) hβ0.le]
  have hcont : Continuous fun z : E => Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) := by
    fun_prop
  have hint : IntegrableOn (fun z : E => Real.exp (β / 2 *
      (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2))) A :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set hAB
  have h1 := hL η hβ hN hh hm he hηe hroot hrow2 hrow4 hα hA hint hTz
  rw [← hd₀, ← ha] at h1
  refine h1.trans ?_
  -- the Gaussian bound on the integral
  set s : ℝ := β * T / (2048 * ρ ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hI : ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) ≤
      Real.exp (β * T / 512) * Real.exp (-(β * T / 2048)) * (Real.pi / s) ^ (d₀ / 2) := by
    have hgint : Integrable (fun z : E => Real.exp (-s * ‖z - c‖ ^ 2)) := by
      have := (integrable_exp_neg_mul_sq_norm_add_inner (E := E) hs0 0).comp_sub_right c
      simpa using this
    have hpt : ∀ z ∈ A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2)) ≤
        Real.exp (β * T / 512) * Real.exp (-(β * T / 2048)) * Real.exp (-s * ‖z - c‖ ^ 2) :=
      fun z hz => by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hv : ‖z - c‖ ≤ ρ := by simpa [dist_eq_norm] using hAB hz
      have hv2 : s * ‖z - c‖ ^ 2 ≤ s * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hs0.le
      have hsρ : s * ρ ^ 2 = β * T / 2048 := by rw [hs]; field_simp
      nlinarith [hQ z hz]
    calc _ ≤ ∫ z in A, Real.exp (β * T / 512) * Real.exp (-(β * T / 2048)) *
          Real.exp (-s * ‖z - c‖ ^ 2) :=
          setIntegral_mono_on hint ((hgint.const_mul _).integrableOn) hA hpt
      _ ≤ ∫ z, Real.exp (β * T / 512) * Real.exp (-(β * T / 2048)) *
          Real.exp (-s * ‖z - c‖ ^ 2) :=
          setIntegral_le_integral (hgint.const_mul _) (ae_of_all _ fun z => by positivity)
      _ = _ := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun z => Real.exp (-s * ‖z‖ ^ 2)) c,
            GaussianFourier.integral_rexp_neg_mul_sq_norm hs0]
  have hpref : 0 ≤ β * N / (2 * Real.pi) * (L * a) := by positivity
  calc (β * N / (2 * Real.pi) * (L * a)) ^ (d₀ / 2) * Real.exp (-(β * T / 512)) *
        ∫ z in A, Real.exp (β / 2 * (∑ i, ⟪η i, z⟫ ^ 2 - N * ‖z‖ ^ 2))
      ≤ (β * N / (2 * Real.pi) * (L * a)) ^ (d₀ / 2) * Real.exp (-(β * T / 512)) *
          (Real.exp (β * T / 512) * Real.exp (-(β * T / 2048)) * (Real.pi / s) ^ (d₀ / 2)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = ((β * N / (2 * Real.pi) * (L * a)) * (Real.pi / s)) ^ (d₀ / 2) *
          Real.exp (-(β * T / 2048)) := by
        have hE : Real.exp (-(β * T / 512)) * (Real.exp (β * T / 512) *
            Real.exp (-(β * T / 2048))) = Real.exp (-(β * T / 2048)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [Real.mul_rpow hpref (by positivity)]
        calc _ = (β * N / (2 * Real.pi) * (L * a)) ^ (d₀ / 2) * (Real.pi / s) ^ (d₀ / 2) *
              (Real.exp (-(β * T / 512)) * (Real.exp (β * T / 512) *
                Real.exp (-(β * T / 2048)))) := by ring
          _ = _ := by rw [hE]
    _ = _ := by
        congr 2
        rw [hs]
        field_simp
        ring

end SpinGlasses
