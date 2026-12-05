/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution

/-!
# Restricted partition sums and the field comparison (Talagrand, Section 4.4, (4.119)--(4.124))

Fix finite sets of sites `ι` and patterns `κ`, a sign array `η : ι → κ → ℤˣ` and a pivot pattern
`k₀` with `η i k₀ = 1` for all `i`. Write `m σ = N⁻¹ ∑ i, σ i • η i ∈ ℝ^κ` for the magnetization
vector (`hopfieldMagnetization`) and `Z = ∑ σ, exp (-H σ)`.

* `SpinGlasses.hopfieldBallSet`, `SpinGlasses.hopfieldCoordinateSet`: the spin sets `B_{k,τ}`
  (4.119) and `C_{k,τ}` (4.120).
* `SpinGlasses.neg_hopfieldHamiltonian_const_field_eq`: for the pivot pattern, the field term is
  `N h m_{k₀} σ`.
* `SpinGlasses.exp_mul_sum_coordinateSet_le_sum_exp_neg_hopfieldHamiltonian`: (4.123), in the form
  `exp (3 N h m / 4) S (k₀, 1) ≤ Z`.
* `SpinGlasses.sum_ballSet_exp_neg_hopfieldHamiltonian_le`: (4.124), in the form
  `∑_{B_{k,τ}} exp (-H) ≤ exp (N h m / 4) S (k, τ)` for `(k, τ) ≠ (k₀, 1)`.
* `SpinGlasses.measureReal_ballSet_le_of_sum_le`: the selection step
  `S (k, τ) ≤ exp (N h m / 4) S (k₀, 1)` implies `G B_{k,τ} ≤ exp (-N h m / 4)`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The magnetization vector `m σ = N⁻¹ ∑ i, σ i • η i` of a spin configuration, for the rows
`η i = (η i k)ₖ` of a sign array (Talagrand (4.32)). -/
noncomputable def hopfieldMagnetization (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) : EuclideanSpace ℝ κ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
    (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)

omit [Fintype κ] in
/-- The defining formula of `hopfieldMagnetization`, for rewriting. -/
theorem hopfieldMagnetization_def (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    hopfieldMagnetization η σ = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
      (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := rfl

omit [Fintype κ] in
/-- The `k`-th coordinate of the magnetization is `N⁻¹ ∑ i, η i k σ i`. -/
theorem hopfieldMagnetization_apply (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) (k : κ) :
    hopfieldMagnetization η σ k =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := by
  simp only [hopfieldMagnetization_def, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open Classical in
/-- **The spin set `B_{k,τ}` of (4.119):** the magnetization is within `r` of `τ m eₖ`. -/
noncomputable def hopfieldBallSet [DecidableEq κ] (η : ι → κ → ℤˣ) (m r : ℝ) (k : κ) (τ : ℤˣ) :
    Finset (ι → ℤˣ) :=
  Finset.univ.filter fun σ =>
    ‖hopfieldMagnetization η σ - (((τ : ℤ) : ℝ) * m) • EuclideanSpace.single k (1 : ℝ)‖ ≤ r

open Classical in
/-- **The spin set `C_{k,τ}` of (4.120):** the signed `k`-th coordinate of the magnetization is
at least `t`. -/
noncomputable def hopfieldCoordinateSet (η : ι → κ → ℤˣ) (t : ℝ) (k : κ) (τ : ℤˣ) :
    Finset (ι → ℤˣ) :=
  Finset.univ.filter fun σ => t ≤ ((τ : ℤ) : ℝ) * hopfieldMagnetization η σ k

open Classical in
/-- Membership in `B_{k,τ}`, for rewriting. -/
theorem mem_hopfieldBallSet [DecidableEq κ] (η : ι → κ → ℤˣ) (m r : ℝ) (k : κ) (τ : ℤˣ)
    (σ : ι → ℤˣ) : σ ∈ hopfieldBallSet η m r k τ ↔
      ‖hopfieldMagnetization η σ - (((τ : ℤ) : ℝ) * m) • EuclideanSpace.single k (1 : ℝ)‖ ≤ r := by
  simp [hopfieldBallSet]

omit [Fintype κ] in
/-- Membership in `C_{k,τ}`, for rewriting. -/
theorem mem_hopfieldCoordinateSet (η : ι → κ → ℤˣ) (t : ℝ) (k : κ) (τ : ℤˣ) (σ : ι → ℤˣ) :
    σ ∈ hopfieldCoordinateSet η t k τ ↔ t ≤ ((τ : ℤ) : ℝ) * hopfieldMagnetization η σ k := by
  classical
  simp [hopfieldCoordinateSet]

/-- A sign is `1` or `-1` as a real number. -/
theorem units_cast_mul_self (τ : ℤˣ) : ((τ : ℤ) : ℝ) * ((τ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or τ with h | h <;> simp [h]

/-- A coordinate of `v - c eₖ` is at most its norm. -/
theorem abs_coord_sub_le_norm [DecidableEq κ] (v : EuclideanSpace ℝ κ) (c : ℝ) (k j : κ) :
    |v j - if j = k then c else 0| ≤ ‖v - c • EuclideanSpace.single k (1 : ℝ)‖ := by
  have := PiLp.norm_apply_le (v - c • EuclideanSpace.single k (1 : ℝ)) j
  simpa [PiLp.single_apply, Real.norm_eq_abs] using this

/-- **`B_{k,τ} ⊆ C_{k,τ}`** (the step before (4.124)): within `m / 4` of `τ m eₖ` the signed
`k`-th coordinate is at least `3 m / 4`. -/
theorem hopfieldBallSet_subset_coordinateSet [DecidableEq κ] (η : ι → κ → ℤˣ) (m : ℝ) (k : κ)
    (τ : ℤˣ) : hopfieldBallSet η m (m / 4) k τ ⊆ hopfieldCoordinateSet η (3 * m / 4) k τ := by
  intro σ hσ
  rw [mem_hopfieldBallSet] at hσ
  rw [mem_hopfieldCoordinateSet]
  have h1 := (abs_le.1 ((abs_coord_sub_le_norm _ (((τ : ℤ) : ℝ) * m) k k).trans hσ))
  simp only [ite_true] at h1
  rcases Int.units_eq_one_or τ with h | h <;> simp only [h, Units.val_one, Units.val_neg,
    Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1 ⊢ <;> linarith [h1.1, h1.2]

/-- Away from the pivot ball, the pivot coordinate is small: if `(k, τ) ≠ (k₀, 1)` and the
magnetization is within `m / 4` of `τ m eₖ`, then its `k₀`-th coordinate is at most `m / 4`. -/
theorem coord_pivot_le_of_ball [DecidableEq κ] (η : ι → κ → ℤˣ) {m : ℝ} (hm : 0 ≤ m) (k₀ k : κ)
    (τ : ℤˣ) (hne : (k, τ) ≠ (k₀, 1)) {σ : ι → ℤˣ}
    (hσ : σ ∈ hopfieldBallSet η m (m / 4) k τ) : hopfieldMagnetization η σ k₀ ≤ m / 4 := by
  rw [mem_hopfieldBallSet] at hσ
  have h1 := (abs_le.1 ((abs_coord_sub_le_norm _ (((τ : ℤ) : ℝ) * m) k k₀).trans hσ))
  by_cases hk : k₀ = k
  · subst hk
    have hτ : τ = -1 := by
      rcases Int.units_eq_one_or τ with h | h
      · exact absurd (by rw [h]) hne
      · exact h
    simp only [ite_true, hτ, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
    linarith [h1.1, h1.2]
  · simp only [hk, ite_false, sub_zero] at h1
    linarith [h1.1, h1.2]

variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- **The field term for the pivot pattern.** If `η i k₀ = 1` for all `i` and `N > 0`, then
`-H_h σ = -H_0 σ + N h m_{k₀} σ`. -/
theorem neg_hopfieldHamiltonian_const_field_eq (β h : ℝ) (η : ι → κ → ℤˣ) (k₀ : κ)
    (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι) (σ : ι → ℤˣ) :
    -hopfieldHamiltonian β (fun _ => h) η σ = -hopfieldHamiltonian β (fun _ => 0) η σ +
      Fintype.card ι * h * hopfieldMagnetization η σ k₀ := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hopfieldMagnetization_apply]
  simp only [hopfieldHamiltonian_def, hη, Units.val_one, Int.cast_one, one_mul, zero_mul,
    Finset.sum_const_zero, sub_zero]
  rw [← Finset.mul_sum]
  field_simp
  ring

/-- **The Gibbs mass of a finite set is a ratio of sums.** For a finite type `α` with the
counting measure, `(count.tilted f).real A = (∑ a ∈ A, exp (f a)) / ∑ b, exp (f b)`. -/
theorem real_count_tilted_finset {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (A : Finset α) :
    (Measure.count.tilted f).real (A : Set α) =
      (∑ a ∈ A, Real.exp (f a)) / ∑ b, Real.exp (f b) := by
  classical
  rw [← sum_measureReal_singleton A, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => real_count_tilted_singleton f a

/-- **A Gibbs mass is at most one.** For a finite type `α` with the counting measure,
`(count.tilted f).real S ≤ 1` for every set `S`. -/
theorem real_count_tilted_le_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) (S : Set α) : (Measure.count.tilted f).real S ≤ 1 := by
  classical
  have hS : S = ↑S.toFinset := by simp
  rw [hS, real_count_tilted_finset]
  exact div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => (Real.exp_pos _).le) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

variable [DecidableEq ι]

omit [DecidableEq κ] in
/-- **(4.123).** With the pivot pattern, `h ≥ 0` and `N > 0`,
`exp (3 N h m / 4) ∑_{σ ∈ C_{k₀,1}} exp (-H⁰ σ) ≤ Z = ∑ σ, exp (-H σ)`. -/
theorem exp_mul_sum_coordinateSet_le_sum_exp_neg_hopfieldHamiltonian (β h m : ℝ)
    (η : ι → κ → ℤˣ) (k₀ : κ) (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι) (hh : 0 ≤ h) :
    Real.exp (3 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) ≤
      ∑ σ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun σ hσ => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun σ _ _ => (Real.exp_pos _).le)
  rw [mem_hopfieldCoordinateSet] at hσ
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [neg_hopfieldHamiltonian_const_field_eq β h η k₀ hη hN]
  simp only [Units.val_one, Int.cast_one, one_mul] at hσ
  have hNh : 0 ≤ (Fintype.card ι : ℝ) * h := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hσ hNh]

omit [DecidableEq ι] in
/-- **(4.124).** For `(k, τ) ≠ (k₀, 1)`,
`∑_{σ ∈ B_{k,τ}} exp (-H σ) ≤ exp (N h m / 4) ∑_{σ ∈ C_{k,τ}} exp (-H⁰ σ)`. -/
theorem sum_ballSet_exp_neg_hopfieldHamiltonian_le (β h m : ℝ) (η : ι → κ → ℤˣ) (k₀ : κ)
    (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι) (hh : 0 ≤ h) (hm : 0 ≤ m) (k : κ) (τ : ℤˣ)
    (hne : (k, τ) ≠ (k₀, 1)) :
    ∑ σ ∈ hopfieldBallSet η m (m / 4) k τ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k τ,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) := by
  calc ∑ σ ∈ hopfieldBallSet η m (m / 4) k τ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ)
      ≤ ∑ σ ∈ hopfieldBallSet η m (m / 4) k τ, Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [neg_hopfieldHamiltonian_const_field_eq β h η k₀ hη hN]
        have h1 := coord_pivot_le_of_ball η hm k₀ k τ hne hσ
        have hNh : 0 ≤ (Fintype.card ι : ℝ) * h := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hNh]
    _ = Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
          ∑ σ ∈ hopfieldBallSet η m (m / 4) k τ,
            Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (hopfieldBallSet_subset_coordinateSet η m k τ)
          fun σ _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le

/-- **The selection step of the proof of Theorem 4.4.3.** If
`S (k, τ) ≤ exp (N h m / 4) S (k₀, 1)` (the two concentration bounds of Lemma 4.4.5 with
`u = h m / 8`), then for `(k, τ) ≠ (k₀, 1)` the Gibbs mass of `B_{k,τ}` is at most
`exp (-N h m / 4)`. -/
theorem measureReal_ballSet_le_exp_neg (β h m : ℝ) (η : ι → κ → ℤˣ) (k₀ : κ)
    (hη : ∀ i, η i k₀ = 1) (hN : 0 < Fintype.card ι) (hh : 0 ≤ h) (hm : 0 ≤ m) (k : κ) (τ : ℤˣ)
    (hne : (k, τ) ≠ (k₀, 1))
    (hS : ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k τ,
        Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ) ≤
      Real.exp (1 / 4 * (Fintype.card ι * h * m)) *
        ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
          Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ)) :
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β (fun _ => h) η σ).real
        (hopfieldBallSet η m (m / 4) k τ : Set (ι → ℤˣ)) ≤
      Real.exp (-(1 / 4 * (Fintype.card ι * h * m))) := by
  rw [real_count_tilted_finset]
  set a : ℝ := Fintype.card ι * h * m
  set Z : ℝ := ∑ σ, Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  have h123 := exp_mul_sum_coordinateSet_le_sum_exp_neg_hopfieldHamiltonian β h m η k₀ hη hN hh
  have h124 := sum_ballSet_exp_neg_hopfieldHamiltonian_le β h m η k₀ hη hN hh hm k τ hne
  rw [div_le_iff₀ hZ0]
  set S₀ := ∑ σ ∈ hopfieldCoordinateSet η (3 * m / 4) k₀ 1,
    Real.exp (-hopfieldHamiltonian β (fun _ => 0) η σ)
  have step1 : ∑ σ ∈ hopfieldBallSet η m (m / 4) k τ,
      Real.exp (-hopfieldHamiltonian β (fun _ => h) η σ) ≤
      Real.exp (1 / 4 * a) * (Real.exp (1 / 4 * a) * S₀) :=
    h124.trans (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le)
  have e : Real.exp (1 / 4 * a) * Real.exp (1 / 4 * a) =
      Real.exp (-(1 / 4 * a)) * Real.exp (3 / 4 * a) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ ≤ Real.exp (1 / 4 * a) * (Real.exp (1 / 4 * a) * S₀) := step1
    _ = Real.exp (-(1 / 4 * a)) * (Real.exp (3 / 4 * a) * S₀) := by
        rw [← mul_assoc, e]; ring
    _ ≤ Real.exp (-(1 / 4 * a)) * Z :=
        mul_le_mul_of_nonneg_left h123 (Real.exp_pos _).le

end SpinGlasses
