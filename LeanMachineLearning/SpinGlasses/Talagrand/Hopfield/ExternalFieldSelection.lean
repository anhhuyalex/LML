/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.DyadicCover
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizationTheorem
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressureLaw

/-!
# Selecting a state with an external field

Talagrand, Section 4.4, Theorems 4.4.3 and 4.4.4. For `h > 0` the Gibbs measure is essentially
supported by the ball around `m e_{k₀}` alone, the ball around the first pattern. The statements
are for the rows `S (η i)`, where `S` fixes `e_{k₀}` and multiplies the other coordinates by
`s ∈ [0, 1]`, with constants that do not depend on `s`. The book has `s = 1`.

* `SpinGlasses.measureReal_magnetizationGibbs_notNear_le_of_selection`: the deterministic step. If
  every restricted sum is at most `exp (N h m / 4)` times the one of `(k₀, 1)`, the mass of the
  points `x` with `S x` outside the ball of radius `ρ₀` around `m e_{k₀}` is at most the mass of the
  points with `S x` away from every `± m eₖ` at radius `ρ₀ / 4`, plus `2 M exp (-N h m / 4)`.
* `SpinGlasses.sum_coordinateSet_le_of_abs_pressure_sub_lt`: the recentering of the pressures around
  a common center.
* `SpinGlasses.exists_const_measureReal_not_selection_le`: the selection event holds with
  overwhelming probability (Lemma 4.4.5 with `u = min 1 (h m / 8)` and a union over `2 M` centers).
* `SpinGlasses.exists_const_integral_measureReal_magnetizationGibbs_notNear_le` (Theorem 4.4.4 for
  `G'`), its form for the spins (`..._spin_notNear_le`) and Theorem 4.4.3
  (`..._spin_notNear_quarter_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The deterministic step of Theorems 4.4.3 and 4.4.4.** Let the first pattern be one, let `0 ≤ s
≤ 1`, and let `S_k` fix `e_k` and multiply the other coordinates by `s`. If `∑_{C_{k,τ}} exp (β N
‖S_k (m σ)‖² / 2) ≤ exp (N h m / 4) ∑_{C_{k₀,1}} exp (β N ‖S_{k₀} (m σ)‖² / 2)` for every `(k, τ)`
(the two concentration bounds of Lemma 4.4.5 with `u = h m / 8`), then for `0 < ρ₀ ≤ m` the
magnetization law of the rows `S_{k₀} (η i)` gives to the points `x` with `S_{k₀} x` at distance `≥
ρ₀` from `m e_{k₀}` at most the mass of those with `S_{k₀} x` at distance `> ρ₀ / 4` from every `± m
eₖ`, plus `2 M exp (-N h m / 4)`. -/
theorem measureReal_magnetizationGibbs_notNear_le_of_selection [DecidableEq κ] {β h m ρ₀ s : ℝ}
    (hβ : 0 ≤ β) (hh : 0 ≤ h) (hρ₀ : 0 < ρ₀) (hρm : ρ₀ ≤ m) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (η : ι → κ → ℤˣ) (k₀ : κ) (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι)
    (hS : ∀ q : κ × ℤˣ, ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) q.1 q.2,
        Real.exp (β * Fintype.card ι / 2 *
          ‖axisScaling (EuclideanSpace.single q.1 (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1, Real.exp (β * Fintype.card ι / 2 *
          ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2)) :
    (hopfieldMagnetizationGibbs β (fun _ => h) fun i =>
        axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real
        {x | ρ₀ ≤ dist (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x)
          (m • EuclideanSpace.single k₀ (1 : ℝ))} ≤
      (hopfieldMagnetizationGibbs β (fun _ => h) fun i =>
        axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real
        {x | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x)
          ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} +
      2 * Fintype.card κ * Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) := by
  set G := hopfieldMagnetizationGibbs β (fun _ => h) fun i =>
    axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) with hG
  set Q : Finset (κ × ℤˣ) := Finset.univ.filter fun q => q ≠ (k₀, 1) with hQ
  have hball : ∀ q ∈ Q, G.real {x | ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x -
      (((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ)‖ ≤ m / 4} ≤
      Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) := fun q hq =>
    measureReal_magnetizationGibbs_ball_le_exp_neg hβ hh (hρ₀.trans_le hρm) hs0 hs1 η k₀ hη hN
      q.1 q.2 (Finset.mem_filter.1 hq).2 (hS q)
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ (⋃ q ∈ Q, _)).trans (add_le_add le_rfl
      ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hball).trans ?_))))
  · by_cases hU : ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x)
        ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))
    · exact Or.inl hU
    · right
      push Not at hU
      obtain ⟨q, hq⟩ := hU
      have hqne : q ≠ (k₀, 1) := by
        rintro rfl
        simp only [Units.val_one, Int.cast_one, one_mul] at hq
        linarith [show ρ₀ ≤ dist (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x)
          (m • EuclideanSpace.single k₀ (1 : ℝ)) from hx]
      simp only [Set.mem_iUnion]
      refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hqne⟩, ?_⟩
      rw [Set.mem_ofPred_eq, ← dist_eq_norm]
      linarith
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h1 : Q.card ≤ Fintype.card (κ × ℤˣ) := Finset.card_le_univ _
    rw [Fintype.card_prod, Fintype.card_units_int, mul_comm] at h1
    exact_mod_cast h1

omit [Fintype κ] in
/-- **The restricted set `C_{k,τ}` is never empty for `t ≤ 1`.** The spins `σ i = τ η i k` have
`τ m_k σ = 1`. -/
theorem hopfieldCoordinateSet_nonempty (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι) (k : κ)
    (τ : ℤˣ) {t : ℝ} (ht : t ≤ 1) : (hopfieldCoordinateSet η t k τ).Nonempty := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨fun i => τ * η i k, ?_⟩
  rw [mem_hopfieldCoordinateSet, hopfieldMagnetization_apply]
  have h1 : ∀ i, (((η i k : ℤˣ) : ℤ) : ℝ) * (((τ * η i k : ℤˣ) : ℤ) : ℝ) = ((τ : ℤ) : ℝ) := by
    intro i
    have := Int.cast_units_mul_self (R := ℝ) (η i k)
    simp only [Units.val_mul, Int.cast_mul]
    linear_combination ((τ : ℤ) : ℝ) * this
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := Int.cast_units_mul_self (R := ℝ) τ
  have e : ((τ : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * ((τ : ℤ) : ℝ))) = 1 := by
    field_simp
    rw [sq]
    exact this
  linarith

/-- **Recentering the restricted pressures.** If the pressures of all `(k, τ)` are within `u` of a
common center `a`, with `2 u ≤ h m / 4`, then every restricted partition sum of `(k, τ)` is at most
`exp (N h m / 4)` times the one of `(k₀, 1)`. -/
theorem sum_coordinateSet_le_of_abs_pressure_sub_lt [DecidableEq κ] (β s h m u a : ℝ)
    (η : ι → κ → ℤˣ) (k₀ : κ) (hN : 0 < Fintype.card ι) (hm : m ≤ 4 / 3) (hu : 2 * u ≤ h * m / 4)
    (hp : ∀ q : κ × ℤˣ, |hopfieldRestrictedPressure β s (3 * m / 4) η q.1 q.2 - a| < u) :
    ∀ q : κ × ℤˣ, ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) q.1 q.2,
        Real.exp (β * Fintype.card ι / 2 *
          ‖axisScaling (EuclideanSpace.single q.1 (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1, Real.exp (β * Fintype.card ι / 2 *
          ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2) := by
  intro q
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hpos : 0 < ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
      Real.exp (β * Fintype.card ι / 2 *
        ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s (hopfieldMagnetization η σ)‖ ^ 2) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _)
      (hopfieldCoordinateSet_nonempty η hN k₀ 1 (by linarith))
  refine (Real.le_exp_mul_of_abs_inv_mul_log_sub_le hNr hpos (hp q).le (hp (k₀, 1)).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hpos.le)
  linarith [mul_le_mul_of_nonneg_left hu hNr.le]

/-- **The selection event holds with overwhelming probability** (Lemma 4.4.5 with
`u = min 1 (h m / 8)`, unioned over the `2 M` centers). For `β > 0`, `h, m > 0`, `m ≤ 1` there
is `K` such that, with the pivot array and `M ≤ N`, for every `s ∈ [0, 1]` the probability that some
restricted sum of `(k, τ)` exceeds `exp (N h m / 4)` times the one of `(k₀, 1)` is at most
`2 N K exp (-N u² / K)`. -/
theorem exists_const_measureReal_not_selection_le {β : ℝ} (hβ : 0 < β) {h m : ℝ} (hh : 0 < h)
    (hm : 0 < m) (hm1 : m ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
      (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      Fintype.card κ ≤ Fintype.card ι → 0 < Fintype.card ι → ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      P.real {ω | ¬ ∀ q : κ × ℤˣ,
        ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) q.1 q.2,
          Real.exp (β * Fintype.card ι / 2 * ‖axisScaling (EuclideanSpace.single q.1 (1 : ℝ)) s
            (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)‖ ^ 2) ≤
        Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) k₀ 1,
            Real.exp (β * Fintype.card ι / 2 * ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
              (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)‖ ^ 2)} ≤
        2 * Fintype.card ι * K *
          Real.exp (-(Fintype.card ι * (min 1 (h * m / 8)) ^ 2 / K)) := by
  obtain ⟨K, hK, H⟩ := exists_const_measureReal_abs_hopfieldRestrictedPressure_sub_ge_le hβ
  refine ⟨K, hK, fun {Ω _ P _ ι κ _ _ _} k₀ {ζ} hpiv hind hlaw hload hι {s} hs0 hs1 => ?_⟩
  obtain ⟨a, ha⟩ := H k₀ hpiv hind hlaw hload hι hs0 hs1 (3 * m / 4)
  set u : ℝ := min 1 (h * m / 8) with hu
  have hu0 : 0 ≤ u := le_min zero_le_one (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : 2 * u ≤ h * m / 4 := by linarith [min_le_right 1 (h * m / 8)]
  set D : κ × ℤˣ → Set Ω := fun q => {ω | u ≤
    |hopfieldRestrictedPressure β s (3 * m / 4) (fun i j => ζ (i, j) ω) q.1 q.2 - a|} with hD
  have hsub : {ω | ¬ ∀ q : κ × ℤˣ,
        ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) q.1 q.2,
          Real.exp (β * Fintype.card ι / 2 * ‖axisScaling (EuclideanSpace.single q.1 (1 : ℝ)) s
            (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)‖ ^ 2) ≤
        Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) k₀ 1,
            Real.exp (β * Fintype.card ι / 2 * ‖axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
              (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)‖ ^ 2)} ⊆
      ⋃ q, D q := by
    intro ω hω
    by_contra hU
    simp only [Set.mem_iUnion, not_exists] at hU
    exact hω (sum_coordinateSet_le_of_abs_pressure_sub_lt β s h m u a _ k₀ hι (by linarith) hu2
      fun q => lt_of_not_ge (hU q))
  calc _ ≤ P.real (⋃ q, D q) := measureReal_mono hsub
    _ ≤ ∑ q, P.real (D q) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _q : κ × ℤˣ, K * Real.exp (-(Fintype.card ι * u ^ 2 / K)) :=
        Finset.sum_le_sum fun q _ => ha q.1 q.2 u hu0 hu1
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_units_int]
        have : ((Fintype.card κ * 2 : ℕ) : ℝ) ≤ 2 * Fintype.card ι := by
          push_cast
          have : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by exact_mod_cast hload
          linarith
        calc _ ≤ 2 * (Fintype.card ι : ℝ) * (K * Real.exp (-(Fintype.card ι * u ^ 2 / K))) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := by ring

/-- **Theorem 4.4.4 (Talagrand) for the magnetization Gibbs measure `G'`.** There is a universal `L
≥ 1` such that for `0 < ρ₀ ≤ m`, `β ≥ 1`, `h > 0` and `m = tanh (β m + h)` there is `K > 0` with the
following property. With the first pattern identically one, the others independent uniform signs,
and the load `M ≤ N ρ₀² m² / L`, let `S` fix `e_{k₀}` and multiply the other coordinates by `s ∈ [0,
1]`. The magnetization law of the rows `S (η i)` gives to the set of the points `x` with `S x` at
distance `≥ ρ₀` from `m e_{k₀}` an expected mass at most `K exp (-N / K)`, with `K` independent of
`s`. (The book has `s = 1` and assumes `ρ₀ ≤ m / 2` and `β > 1`.) -/
theorem exists_const_integral_measureReal_magnetizationGibbs_notNear_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∫ ω, (hopfieldMagnetizationGibbs β (fun _ => h) scaledPatternRows[k₀, s; ζ, ω]).real
          {x | ρ₀ ≤ dist (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x)
            (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_const_integral_measureReal_magnetizationGibbs_away_le.{u, v, w}
  refine ⟨16 * L₀, by linarith, ?_⟩
  intro m ρ₀ hm hρ₀ hρm β h hβ hh hroot
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have hβ0 : 0 < β := by linarith
  obtain ⟨K₁, hK₁0, hK₁⟩ := hL₀ hm (by linarith) (by linarith : ρ₀ / 4 ≤ m)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_const_measureReal_not_selection_le hβ0 hh hm hm1
  set u : ℝ := min 1 (h * m / 8) with hu
  have hu0 : 0 < u := lt_min one_pos (by positivity)
  obtain ⟨K, hK0, hK⟩ := Real.exists_add_le_mul_exp_neg_div
    (Real.exists_add_le_mul_exp_neg_div ⟨K₁, hK₁0, fun _ _ => le_rfl⟩
      (Real.exists_add_mul_mul_exp_neg_le (by positivity : 0 < h * m / 4) le_rfl zero_le_two))
    (Real.exists_add_mul_mul_exp_neg_le (by positivity : 0 < u ^ 2 / K₂) le_rfl
      (by positivity : 0 ≤ 2 * K₂))
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload s hs0 hs1
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hload' : (Fintype.card κ : ℝ) ≤ Fintype.card ι * (ρ₀ / 4) ^ 2 * m ^ 2 / L₀ :=
    hload.trans_eq (by field_simp; ring)
  have hMN : Fintype.card κ ≤ Fintype.card ι := by
    exact_mod_cast le_of_le_mul_div hNr.le (by linarith) (pow_le_one₀ hρ₀.le (hρm.trans hm1))
      (sq_nonneg m) (pow_le_one₀ hm.le hm1) hload
  have hfar := hK₁ k₀ hpiv hind hlaw hβ hh.le hroot hN hload' hs0 hs1
  have hsel := hK₂ k₀ hpiv hind hlaw hMN hN hs0 hs1
  have hint_far := integrable_comp_pivot_array k₀ hpiv (fun q => (hlaw q).aemeasurable)
    (fun a : ι × κ → ℤˣ => (hopfieldMagnetizationGibbs β (fun _ => h) fun i =>
        axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s
          (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).real
          {x | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (axisScaling (EuclideanSpace.single k₀ (1 : ℝ)) s x)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})
  have hMNr : 2 * (Fintype.card κ : ℝ) ≤ 2 * Fintype.card ι := by
    linarith [(Nat.cast_le (α := ℝ)).2 hMN]
  refine le_trans ?_ (((add_le_add (add_le_add hfar (mul_le_mul_of_nonneg_right hMNr
    (Real.exp_pos (-(1 / 4 * (Fintype.card ι * h * m)))).le)) ((one_mul _).trans_le hsel)).trans_eq
      ?_).trans (hK (Fintype.card ι) (Nat.cast_nonneg _)))
  · exact integral_le_integral_add_mul_measureReal hint_far (fun ω => measureReal_nonneg)
      (fun ω hω => measureReal_magnetizationGibbs_notNear_le_of_selection hβ0.le hh.le hρ₀ hρm
        hs0 hs1 (fun i k => ζ (i, k) ω) k₀ (fun i => hpiv i ω) hN (not_not.1 hω))
      (fun ω _ => measureReal_le_one) (fun ω _ => add_nonneg measureReal_nonneg (by positivity))
  · ring_nf

/-- **Theorem 4.4.4 (Talagrand), spin-event form.** The same bound, for `s = 1`, for the Gibbs mass
of the spins whose magnetization is at distance `≥ ρ₀` from `m e_{k₀}`. -/
theorem exists_const_integral_measureReal_spin_notNear_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∫ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L, hL1, hL⟩ :=
    exists_const_integral_measureReal_magnetizationGibbs_notNear_le.{u, v, w}
  refine ⟨L, hL1, fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hL hm hρ₀ hρm hβ hh hroot
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ κ |
      ρ₀ ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  have h1 := hK k₀ hpiv hind hlaw hN hload zero_le_one le_rfl
  simp only [axisScaling_one, ContinuousLinearMap.id_apply] at h1
  refine le_of_eq_of_le ?_ h1
  congr 1
  funext ω
  exact (measureReal_hopfieldMagnetizationGibbs_eq_spin β (fun _ => h) (fun i k => ζ (i, k) ω) hN
    hmeas).symm

/-- **Theorem 4.4.3 (Talagrand), spin form.** For `β ≥ 1`, `h > 0`, the positive root
`m = tanh (β m + h)` and the load `M ≤ N m⁴ / L`, the set
`A = {σ | ‖m(σ) - m e_{k₀}‖ ≥ m / 4}` has `E G(A) ≤ K exp (-N / K)`. -/
theorem exists_const_integral_measureReal_spin_notNear_quarter_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / L →
      ∫ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | m / 4 ≤ dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_integral_measureReal_spin_notNear_le.{u, v, w}
  refine ⟨16 * L, by linarith, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hL hm (by linarith : 0 < m / 4) (by linarith) hβ hh hroot
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hpiv hind hlaw hN hload
  refine hK k₀ hpiv hind hlaw hN (hload.trans (le_of_eq ?_))
  have : (0 : ℝ) < L := by linarith
  field_simp
  ring

end SpinGlasses
