/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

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
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The deterministic step of Theorems 4.4.3 and 4.4.4.** Let the first pattern be one. If
`S (k, τ) ≤ exp (N h m / 4) S (k₀, 1)` for every `(k, τ)` (the two concentration bounds of
Lemma 4.4.5 with `u = h m / 8`), then for `0 < ρ₀ ≤ m` the Gibbs mass of the spins whose
magnetization is at distance `≥ ρ₀` from `m e_{k₀}` is at most the mass of those at distance
`> ρ₀ / 4` from every `± m eₖ`, plus `2 M exp (-N h m / 4)`. -/
theorem measureReal_spin_notNear_le_of_selection (β h m ρ₀ : ℝ) (η : ι → κ → ℤˣ) (k₀ : κ)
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

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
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

omit [DecidableEq ι] [DecidableEq κ] in
/-- The restricted partition sum `S (k, τ)` is positive for `t ≤ 1`. -/
theorem sum_coordinateSet_exp_pos (β : ℝ) (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι) (k : κ)
    (τ : ℤˣ) {t : ℝ} (ht : t ≤ 1) :
    0 < ∑ σ ∈ hopfieldCoordinateSet η t k τ,
      Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (hopfieldCoordinateSet_nonempty η hN k τ ht)

omit [DecidableEq ι] [DecidableEq κ] in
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
  have hq := hp q
  have h0 := hp (k₀, 1)
  rw [hopfieldRestrictedPressure_def] at hq h0
  set Sq := ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) q.1 q.2,
    Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ)
  set S₀ := ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
    Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ)
  have hSq : 0 < Sq := sum_coordinateSet_exp_pos β η hN q.1 q.2 ht
  have hS₀ : 0 < S₀ := sum_coordinateSet_exp_pos β η hN k₀ 1 ht
  have h1 : Real.log Sq < Fintype.card ι * (a + u) := by
    have := (abs_lt.1 hq).2
    have h2 : (Fintype.card ι : ℝ)⁻¹ * Real.log Sq < a + u := by linarith
    calc Real.log Sq = Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * Real.log Sq) := by
          field_simp
      _ < _ := by gcongr
  have h2 : Fintype.card ι * (a - u) < Real.log S₀ := by
    have := (abs_lt.1 h0).1
    have h3 : a - u < (Fintype.card ι : ℝ)⁻¹ * Real.log S₀ := by linarith
    calc (Fintype.card ι : ℝ) * (a - u) < Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ *
          Real.log S₀) := by gcongr
      _ = Real.log S₀ := by field_simp
  have h4 : Real.log Sq ≤ Real.log S₀ + 1 / 4 * (Fintype.card ι * h * m) := by
    have : (Fintype.card ι : ℝ) * (2 * u) ≤ Fintype.card ι * (h * m / 4) := by gcongr
    nlinarith
  calc Sq = Real.exp (Real.log Sq) := (Real.exp_log hSq).symm
    _ ≤ Real.exp (Real.log S₀ + 1 / 4 * (Fintype.card ι * h * m)) := Real.exp_le_exp.2 h4
    _ = _ := by rw [Real.exp_add, Real.exp_log hS₀, mul_comm]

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

end SpinGlasses
