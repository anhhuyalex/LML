/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSumBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizationCover
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizationTheorem
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressureLaw

/-!
# Selecting a state with an external field

Talagrand, Section 4.4, Theorems 4.4.3 and 4.4.4. For `h > 0` the Gibbs measure is essentially
supported by the ball around `m e_{k₀}` alone, the ball around the first pattern.

* `SpinGlasses.measureReal_spin_notNear_le_of_selection`: the deterministic step. If every
  restricted sum `S (k, τ)` is at most `exp (N h m / 4) S (k₀, 1)`, the Gibbs mass of the
  complement of the radius-`ρ₀` ball around `m e_{k₀}` is at most the mass away from every
  `± m eₖ` at radius `ρ₀ / 4`, plus `2 M exp (-N h m / 4)`.
* `SpinGlasses.sum_coordinateSet_exp_pos`,
  `SpinGlasses.sum_coordinateSet_le_of_abs_pressure_sub_lt`:
  positivity of `S (k, τ)` and the recentering of the pressures around a common center.
* `SpinGlasses.exists_const_measureReal_not_selection_le`: the selection event holds with
  overwhelming probability (Lemma 4.4.5 with `u = min 1 (h m / 8)` and a union over `2 M` centers).
* `SpinGlasses.exists_const_integral_measureReal_spin_notNear_le` (Theorem 4.4.4), its form for
  `G'` (`..._magnetizationGibbs_notNear_le`) and Theorem 4.4.3
  (`..._spin_notNear_quarter_le`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The deterministic step of Theorems 4.4.3 and 4.4.4.** Let the first pattern be one. If
`S (k, τ) ≤ exp (N h m / 4) S (k₀, 1)` for every `(k, τ)` (the two concentration bounds of
Lemma 4.4.5 with `u = h m / 8`), then for `0 < ρ₀ ≤ m` the Gibbs mass of the spins whose
magnetization is at distance `≥ ρ₀` from `m e_{k₀}` is at most the mass of those at distance
`> ρ₀ / 4` from every `± m eₖ`, plus `2 M exp (-N h m / 4)`. -/
theorem measureReal_spin_notNear_le_of_selection [DecidableEq κ] (β h m ρ₀ : ℝ)
    (η : ι → κ → ℤˣ) (k₀ : κ)
    (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι) (hh : 0 ≤ h) (hρ₀ : 0 < ρ₀) (hρm : ρ₀ ≤ m)
    (hS : ∀ q : κ × ℤˣ, ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) q.1 q.2,
        Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ)) :
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β (fun _ => h) η σ).real
        {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ) (m • EuclideanSpace.single k₀ (1 : ℝ))} ≤
      (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β (fun _ => h) η σ).real
        {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization η σ)
          ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} +
      2 * Fintype.card κ * Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) := by
  set G := Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β (fun _ => h) η σ
  set Q : Finset (κ × ℤˣ) := Finset.univ.filter fun q => q ≠ (k₀, 1) with hQ
  have hm : 0 ≤ m := hρ₀.le.trans hρm
  have hsub : {σ | ρ₀ ≤ dist (hopfieldMagnetization η σ) (m • EuclideanSpace.single k₀ (1 : ℝ))} ⊆
      {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization η σ)
          ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∪
        ⋃ q ∈ Q, (hopfieldBallSet η m (m / 4) q.1 q.2 : Set (ι → ℤˣ)) := by
    intro σ hσ
    by_cases hU : ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization η σ)
        ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))
    · exact Or.inl hU
    · right
      push Not at hU
      obtain ⟨q, hq⟩ := hU
      have hqne : q ≠ (k₀, 1) := by
        rintro rfl
        simp only [Units.val_one, Int.cast_one, one_mul] at hq
        have : ρ₀ ≤ dist (hopfieldMagnetization η σ) (m • EuclideanSpace.single k₀ (1 : ℝ)) := hσ
        linarith
      simp only [Set.mem_iUnion]
      refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hqne⟩, ?_⟩
      rw [Finset.mem_coe, mem_hopfieldBallSet, ← dist_eq_norm]
      linarith
  have hball : ∀ q ∈ Q, G.real (hopfieldBallSet η m (m / 4) q.1 q.2 : Set (ι → ℤˣ)) ≤
      Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) := fun q hq =>
    measureReal_ballSet_le_exp_neg β h m η k₀ hη hN hh hm q.1 q.2
      (Finset.mem_filter.1 hq).2 (hS q)
  calc _ ≤ G.real ({σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization η σ)
          ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∪
        ⋃ q ∈ Q, (hopfieldBallSet η m (m / 4) q.1 q.2 : Set (ι → ℤˣ))) :=
        measureReal_mono hsub
    _ ≤ _ + ∑ q ∈ Q, G.real (hopfieldBallSet η m (m / 4) q.1 q.2 : Set (ι → ℤˣ)) :=
        (measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _))
    _ ≤ _ + ∑ q ∈ Q, Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) :=
        add_le_add le_rfl (Finset.sum_le_sum hball)
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        have : Q.card ≤ Fintype.card (κ × ℤˣ) := Finset.card_le_univ _
        have h2 : Fintype.card (κ × ℤˣ) = 2 * Fintype.card κ := by
          rw [Fintype.card_prod, Fintype.card_units_int]; ring
        have : (Q.card : ℝ) ≤ 2 * Fintype.card κ := by exact_mod_cast this.trans_eq h2
        exact this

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
    have := intCast_units_mul_self (η i k)
    simp only [Units.val_mul, Int.cast_mul]
    linear_combination ((τ : ℤ) : ℝ) * this
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := intCast_units_mul_self τ
  have e : ((τ : ℤ) : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * ((τ : ℤ) : ℝ))) = 1 := by
    field_simp
    rw [sq]
    exact this
  linarith

/-- The restricted partition sum `S (k, τ)` is positive for `t ≤ 1`. -/
theorem sum_coordinateSet_exp_pos (β : ℝ) (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι) (k : κ)
    (τ : ℤˣ) {t : ℝ} (ht : t ≤ 1) :
    0 < ∑ σ ∈ hopfieldCoordinateSet η t k τ,
      Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (hopfieldCoordinateSet_nonempty η hN k τ ht)

/-- **Recentering the restricted pressures.** If the pressures of all `(k, τ)` are within `u` of a
common center `a`, with `2 u ≤ h m / 4`, then every `S (k, τ) ≤ exp (N h m / 4) S (k₀, 1)`. -/
theorem sum_coordinateSet_le_of_abs_pressure_sub_lt (β h m u a : ℝ) (η : ι → κ → ℤˣ) (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hm : m ≤ 4 / 3) (hu : 2 * u ≤ h * m / 4)
    (hp : ∀ q : κ × ℤˣ, |hopfieldRestrictedPressure β (3 * m / 4) η q.1 q.2 - a| < u) :
    ∀ q : κ × ℤˣ, ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) q.1 q.2,
        Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) := by
  intro q
  have ht : 3 * m / 4 ≤ 1 := by linarith
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have h := Real.le_exp_mul_of_abs_inv_mul_log_sub_lt hNr
    (sum_coordinateSet_exp_pos β η hN q.1 q.2 ht) (sum_coordinateSet_exp_pos β η hN k₀ 1 ht)
    (hp q) (hp (k₀, 1))
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (sum_coordinateSet_exp_pos β η hN k₀ 1 ht).le)
  nlinarith

/-- **The selection event holds with overwhelming probability** (Lemma 4.4.5 with
`u = min 1 (h m / 8)`, unioned over the `2 M` centers). For `β > 0`, `h, m > 0`, `m ≤ 1` there
is `K` such that, with the pivot array and `M ≤ N`, the probability that some restricted sum
`S (k, τ)` exceeds `exp (N h m / 4) S (k₀, 1)` is at most `2 N K exp (-N u² / K)`. -/
theorem exists_const_measureReal_not_selection_le {β : ℝ} (hβ : 0 < β) {h m : ℝ} (hh : 0 < h)
    (hm : 0 < m) (hm1 : m ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
      [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      Fintype.card κ ≤ Fintype.card ι → 0 < Fintype.card ι →
      P.real {ω | ¬ ∀ q : κ × ℤˣ,
        ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) q.1 q.2,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => ζ (i, k) ω) σ) ≤
        Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) k₀ 1,
            Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => ζ (i, k) ω) σ)} ≤
        2 * Fintype.card ι * K *
          Real.exp (-(Fintype.card ι * (min 1 (h * m / 8)) ^ 2 / K)) := by
  obtain ⟨K, hK, H⟩ := exists_const_measureReal_abs_hopfieldRestrictedPressure_sub_ge_le hβ
  refine ⟨K, hK, fun {Ω _ P _ ι κ _ _} k₀ {ζ} hpiv hind hlaw hload hι => ?_⟩
  obtain ⟨a, ha⟩ := H k₀ hpiv hind hlaw hload hι (3 * m / 4)
  set u : ℝ := min 1 (h * m / 8) with hu
  have hu0 : 0 ≤ u := le_min zero_le_one (by positivity)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : 2 * u ≤ h * m / 4 := by linarith [min_le_right 1 (h * m / 8)]
  set D : κ × ℤˣ → Set Ω := fun q => {ω | u ≤
    |hopfieldRestrictedPressure β (3 * m / 4) (fun i j => ζ (i, j) ω) q.1 q.2 - a|} with hD
  have hsub : {ω | ¬ ∀ q : κ × ℤˣ,
        ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) q.1 q.2,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => ζ (i, k) ω) σ) ≤
        Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) k₀ 1,
            Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => ζ (i, k) ω) σ)} ⊆
      ⋃ q, D q := by
    intro ω hω
    by_contra hU
    simp only [Set.mem_iUnion, not_exists] at hU
    exact hω (sum_coordinateSet_le_of_abs_pressure_sub_lt β h m u a _ k₀ hι (by linarith) hu2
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

/-- **Theorem 4.4.4 (Talagrand), spin-event form.** There is a universal `L ≥ 1` such that for
`0 < ρ₀ ≤ m`, `β ≥ 1`, `h > 0` and `m = tanh (β m + h)` there is `K > 0` with the following
property. With the first pattern identically one, the others independent uniform signs, and the
load `M ≤ N ρ₀² m² / L`, the expected Gibbs mass of the spins whose magnetization is at distance
`≥ ρ₀` from `m e_{k₀}` is at most `K exp (-N / K)`. (The book assumes `ρ₀ ≤ m / 2` and `β > 1`.) -/
theorem exists_const_integral_measureReal_spin_notNear_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∫ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L₀, hL₀1, hL₀⟩ := exists_const_integral_measureReal_spin_away_le.{u, v, w}
  refine ⟨16 * L₀, by linarith, ?_⟩
  intro m ρ₀ hm hρ₀ hρm β h hβ hh hroot
  have hm1 : m ≤ 1 := (hroot ▸ Real.tanh_lt_one _).le
  have hβ0 : 0 < β := by linarith
  obtain ⟨K₁, hK₁0, hK₁⟩ := hL₀ hm (by linarith) (by linarith : ρ₀ / 4 ≤ m)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_const_measureReal_not_selection_le hβ0 hh hm hm1
  set u : ℝ := min 1 (h * m / 8) with hu
  have hu0 : 0 < u := lt_min one_pos (by positivity)
  set c : ℝ := min (min (1 / K₁) (h * m / 4)) (u ^ 2 / K₂) with hc
  have hc0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨K, hK0, hK⟩ := exists_mul_exp_neg_le hc0 hK₁0.le (by positivity : 0 ≤ 2 + 2 * K₂)
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hpiv hind hlaw hN hload
  classical
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hload' : (Fintype.card κ : ℝ) ≤ Fintype.card ι * (ρ₀ / 4) ^ 2 * m ^ 2 / L₀ :=
    hload.trans_eq (by field_simp; ring)
  have hMN : Fintype.card κ ≤ Fintype.card ι := by
    have h1 : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by
      refine hload.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : ρ₀ ^ 2 * m ^ 2 ≤ 1 := by
        have h2 : ρ₀ ^ 2 ≤ 1 := by nlinarith
        have h3 : m ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ρ₀, sq_nonneg m]
      nlinarith [mul_le_mul_of_nonneg_left this hNr.le]
    exact_mod_cast h1
  have hfar := hK₁ k₀ hζ hpiv hind hlaw hβ hh.le hroot hN hload'
  have hsel := hK₂ k₀ hpiv hind hlaw hMN hN
  set E : Real := Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) with hE
  set Bad : Set Ω := {ω | ¬ ∀ q : κ × ℤˣ,
        ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) q.1 q.2,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => ζ (i, k) ω) σ) ≤
        Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldCoordinateSet (fun i k => ζ (i, k) ω) (3 * m / 4) k₀ 1,
            Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => ζ (i, k) ω) σ)} with hBad
  have hBadm : MeasurableSet Bad :=
    (measurable_pi_iff.2 hζ : Measurable fun ω (p : ι × κ) => ζ p ω)
      (MeasurableSet.of_discrete (s := {a : ι × κ → ℤˣ | ¬ ∀ q : κ × ℤˣ,
        ∑ σ ∈ hopfieldCoordinateSet (fun i k => a (i, k)) (3 * m / 4) q.1 q.2,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => a (i, k)) σ) ≤
        Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldCoordinateSet (fun i k => a (i, k)) (3 * m / 4) k₀ 1,
            Real.exp (-hopfieldHamiltonian β (fun _ => 0) (fun i k => a (i, k)) σ)}))
  have hint_far := integrable_comp_of_finite_discrete (P := P)
    (ζ := fun ω (p : ι × κ) => ζ p ω) (measurable_pi_iff.2 hζ)
    (fun a : ι × κ → ℤˣ => (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => a (i, k)) σ).real
          {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization (fun i k => a (i, k)) σ)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})
  have hint_bad : Integrable (Bad.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hBadm
  have hpt : ∀ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))} ≤
      (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} +
        2 * Fintype.card κ * E + Bad.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    have hE0 : 0 ≤ 2 * (Fintype.card κ : ℝ) * E := by positivity
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem hω]
      have := measureReal_le_one (μ := Measure.count.tilted fun σ : ι → ℤˣ =>
        -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ)
        (s := {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
          (m • EuclideanSpace.single k₀ (1 : ℝ))})
      have h0 := measureReal_nonneg (μ := Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ)
          (s := {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))})
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact measureReal_spin_notNear_le_of_selection β h m ρ₀ (fun i k => ζ (i, k) ω) k₀
        (fun i => hpiv i ω) hN hh.le hρ₀ hρm (not_not.1 hω)
  have hcalc : ∫ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ρ₀ ≤ dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
      K₁ * Real.exp (-(Fintype.card ι / K₁)) + 2 * Fintype.card κ * E +
        P.real Bad := by
    calc _ ≤ ∫ ω, ((Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} +
        2 * Fintype.card κ * E + Bad.indicator (fun _ => (1 : ℝ)) ω) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => measureReal_nonneg)
          ((hint_far.add (integrable_const _)).add hint_bad) (Filter.Eventually.of_forall hpt)
      _ = (∫ ω, (Measure.count.tilted fun σ : ι → ℤˣ =>
          -hopfieldHamiltonian β (fun _ => h) (fun i k => ζ (i, k) ω) σ).real
          {σ | ∀ q : κ × ℤˣ, ρ₀ / 4 < dist (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ)
            ((((q.2 : ℤ) : ℝ) * m) • EuclideanSpace.single q.1 (1 : ℝ))} ∂P) +
          2 * Fintype.card κ * E + P.real Bad := by
        have hc : Integrable (fun _ : Ω => 2 * (Fintype.card κ : ℝ) * E) P := integrable_const _
        have e1 := integral_add (hint_far.add hc) hint_bad
        have e2 := integral_add hint_far hc
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, integral_const, integral_indicator_const (1 : ℝ) hBadm]
        simp
      _ ≤ _ := by gcongr; exact hfar
  refine hcalc.trans ?_
  have hn : (Fintype.card ι : ℝ) = ((Fintype.card ι : ℕ) : ℝ) := rfl
  have hbd := hK (Fintype.card ι)
  have e1 : K₁ * Real.exp (-(Fintype.card ι / K₁)) ≤ K₁ * Real.exp (-(c * Fintype.card ι)) := by
    gcongr
    have : c ≤ 1 / K₁ := (min_le_left _ _).trans (min_le_left _ _)
    calc c * (Fintype.card ι : ℝ) ≤ 1 / K₁ * Fintype.card ι := by gcongr
      _ = _ := by ring
  have e2 : 2 * (Fintype.card κ : ℝ) * E ≤
      2 * Fintype.card ι * Real.exp (-(c * Fintype.card ι)) := by
    have hMNr : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by exact_mod_cast hMN
    have : E ≤ Real.exp (-(c * Fintype.card ι)) := by
      rw [hE]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have hc2 : c ≤ h * m / 4 := (min_le_left _ _).trans (min_le_right _ _)
      calc c * (Fintype.card ι : ℝ) ≤ h * m / 4 * Fintype.card ι := by gcongr
        _ = _ := by ring
    calc 2 * (Fintype.card κ : ℝ) * E ≤ 2 * (Fintype.card ι : ℝ) * E := by gcongr
      _ ≤ _ := by gcongr
  have e3 : P.real Bad ≤ 2 * Fintype.card ι * K₂ * Real.exp (-(c * Fintype.card ι)) := by
    refine hsel.trans ?_
    have : Real.exp (-(Fintype.card ι * u ^ 2 / K₂)) ≤ Real.exp (-(c * Fintype.card ι)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have hc3 : c ≤ u ^ 2 / K₂ := min_le_right _ _
      calc c * (Fintype.card ι : ℝ) ≤ u ^ 2 / K₂ * Fintype.card ι := by gcongr
        _ = _ := by ring
    calc 2 * (Fintype.card ι : ℝ) * K₂ * Real.exp (-(Fintype.card ι * u ^ 2 / K₂))
        ≤ 2 * (Fintype.card ι : ℝ) * K₂ * Real.exp (-(c * Fintype.card ι)) := by gcongr
      _ = _ := rfl
  calc _ ≤ (K₁ + (2 + 2 * K₂) * (Fintype.card ι : ℝ)) * Real.exp (-(c * Fintype.card ι)) := by
        nlinarith [e1, e2, e3]
    _ ≤ _ := hbd

/-- **Theorem 4.4.4 (Talagrand) for the magnetization Gibbs measure `G'`.** The same bound for the
mass, under `hopfieldMagnetizationGibbs`, of the complement of the closed ball of radius `ρ₀`
around `m e_{k₀}` in `ℝ^κ`. -/
theorem exists_const_integral_measureReal_magnetizationGibbs_notNear_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {m ρ₀ : ℝ}, 0 < m → 0 < ρ₀ → ρ₀ ≤ m → ∀ {β h : ℝ}, 1 ≤ β → 0 < h →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * ρ₀ ^ 2 * m ^ 2 / L →
      ∫ ω, (hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real
          {z | ρ₀ ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} ∂P ≤
        K * Real.exp (-(Fintype.card ι / K)) := by
  obtain ⟨L, hL1, hL⟩ := exists_const_integral_measureReal_spin_notNear_le.{u, v, w}
  refine ⟨L, hL1, fun {m ρ₀} hm hρ₀ hρm {β h} hβ hh hroot => ?_⟩
  obtain ⟨K, hK0, hK⟩ := hL hm hρ₀ hρm hβ hh hroot
  refine ⟨K, hK0, ?_⟩
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hpiv hind hlaw hN hload
  classical
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ κ |
      ρ₀ ≤ dist z (m • EuclideanSpace.single k₀ (1 : ℝ))} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  refine le_of_eq_of_le ?_ (hK k₀ hζ hpiv hind hlaw hN hload)
  congr 1
  funext ω
  exact measureReal_hopfieldMagnetizationGibbs_eq_spin β (fun _ => h) (fun i k => ζ (i, k) ω) hN
    hmeas

/-- **Theorem 4.4.3 (Talagrand), spin form.** For `β ≥ 1`, `h > 0`, the positive root
`m = tanh (β m + h)` and the load `M ≤ N m⁴ / L`, the set
`A = {σ | ‖m(σ) - m e_{k₀}‖ ≥ m / 4}` has `E G(A) ≤ K exp (-N / K)`. -/
theorem exists_const_integral_measureReal_spin_notNear_quarter_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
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
  intro Ω ι κ mΩ P _ _ _ _ k₀ ζ hζ hpiv hind hlaw hN hload
  refine hK k₀ hζ hpiv hind hlaw hN (hload.trans (le_of_eq ?_))
  have : (0 : ℝ) < L := by linarith
  field_simp
  ring

end SpinGlasses
