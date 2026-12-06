/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul

/-!
# The SK energy

The Gibbs energy of the Sherrington-Kirkpatrick model with pair disorder `g : FinPairs N → ℝ`,
inverse temperature `β` and external field `h` is
`skGibbsEnergy N β h g σ = (√N)⁻¹ β ∑_{i<j} g_{ij} σ_i σ_j + h ∑_i σ_i`
(Talagrand, Eq. (1.61)).  This file holds the definition and the model-level facts about it that
do not involve a Gibbs measure.

## Main declarations

* `SpinGlasses.skGibbsEnergy`, `SpinGlasses.skGibbsEnergy_def`: the energy.
* `SpinGlasses.abs_skGibbsEnergy_le`, `SpinGlasses.measurable_skGibbsEnergy`: size and measurability
  in the disorder.
* `SpinGlasses.exists_sk_linear_data`: the energy is an affine form of the disorder whose
  coefficient vector has squared norm at most `β² N / 2`.
* `SpinGlasses.skGibbsEnergy_succ_eq`: the `N + 1`-spin energy written out.
* `SpinGlasses.sk_cavity_energy_snoc`, `SpinGlasses.sk_cavity_energy_coupled_eq`: the cavity split
  of the `N + 1`-spin energy into the old-spin energy and the last spin times its cavity field.
-/

@[expose] public section

open MeasureTheory Finset

namespace SpinGlasses

/-- The Gibbs energy of the SK model with the pair disorder `g`. -/
noncomputable def skGibbsEnergy (N : ℕ) (β h : ℝ) (g : FinPairs N → ℝ) (a : Fin N → ℤˣ) : ℝ :=
  (Real.sqrt N)⁻¹ * β * (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
    h * ∑ i, ((a i : ℤ) : ℝ)

/-- Definitional equality for `skGibbsEnergy`. -/
theorem skGibbsEnergy_def (N : ℕ) (β h : ℝ) (g : FinPairs N → ℝ) (a : Fin N → ℤˣ) :
    skGibbsEnergy N β h g a =
      (Real.sqrt N)⁻¹ * β * (∑ p : FinPairs N,
        g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((a i : ℤ) : ℝ) := rfl

@[simp]
theorem skGibbsEnergy_zero_beta (N : ℕ) (h : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    skGibbsEnergy N 0 h g σ = h * ∑ i, ((σ i : ℤ) : ℝ) := by
  simp [skGibbsEnergy_def]

@[simp]
theorem skGibbsEnergy_zero_field (N : ℕ) (β : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    skGibbsEnergy N β 0 g σ =
      (Real.sqrt N)⁻¹ * β * (∑ p : FinPairs N,
        g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) := by
  simp [skGibbsEnergy_def]

theorem skGibbsEnergy_zero (N : ℕ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    skGibbsEnergy N 0 0 g σ = 0 := by
  simp [skGibbsEnergy_def]

/-- The SK Gibbs energy is invariant under negating both `β` and the disorder `g`. -/
theorem skGibbsEnergy_neg_beta (N : ℕ) (β h : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    skGibbsEnergy N (-β) h g σ = skGibbsEnergy N β h (-g) σ := by
  rw [skGibbsEnergy_def, skGibbsEnergy_def]
  simp only [Pi.neg_apply, neg_mul]
  rw [Finset.sum_neg_distrib]
  ring

/-- The absolute value of the SK Gibbs energy for any configuration is bounded by
a constant plus a multiple of the sum of absolute disorder variables. -/
theorem abs_skGibbsEnergy_le (N : ℕ) (β h : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    |skGibbsEnergy N β h g σ| ≤
      (Real.sqrt N)⁻¹ * |β| * (∑ p : FinPairs N, |g p|) + |h| * N := by
  rw [skGibbsEnergy_def]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(Real.sqrt N)⁻¹ * β * (∑ p : FinPairs N,
      g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))|
      ≤ (Real.sqrt N)⁻¹ * |β| * ∑ p : FinPairs N, |g p| := by
    rw [abs_mul, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun p _ => ?_
    rw [abs_mul, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, mul_one, mul_one]
  have h2 : |h * ∑ i : Fin N, ((σ i : ℤ) : ℝ)| ≤ |h| * N := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
    simpa using abs_sum_units_cast_le σ
  exact add_le_add h1 h2

/-- The SK energy of a fixed configuration is measurable in the disorder. -/
theorem measurable_skGibbsEnergy (N : ℕ) (β h : ℝ) (a : Fin N → ℤˣ) :
    Measurable fun g : FinPairs N → ℝ => skGibbsEnergy N β h g a := by
  simp only [skGibbsEnergy_def]
  fun_prop

/-- **The SK energy is a linear form of the disorder.**  There are coefficient vectors `a σ` with
`skGibbsEnergy N β h g σ = a σ ⬝ᵥ g + h ∑ᵢ σᵢ` and `a σ ⬝ᵥ a σ ≤ β² N / 2` (the exact value is
`β² (N - 1) / 2`: the variance of the pair field of a fixed configuration). -/
theorem exists_sk_linear_data (N : ℕ) (β h : ℝ) :
    ∃ a : (Fin N → ℤˣ) → FinPairs N → ℝ,
      (∀ σ g, skGibbsEnergy N β h g σ = a σ ⬝ᵥ g + h * ∑ i, ((σ i : ℤ) : ℝ)) ∧
      ∀ σ, a σ ⬝ᵥ a σ ≤ β ^ 2 * N / 2 := by
  refine ⟨fun σ p => (Real.sqrt N)⁻¹ * β * (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)),
    fun σ g => ?_, fun σ => ?_⟩
  · simp only [skGibbsEnergy, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [dotProduct]
    have hc : ((Real.sqrt N)⁻¹ * β) ^ 2 = β ^ 2 / N := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      ring
    have hterm : ∀ p : FinPairs N, ((Real.sqrt N)⁻¹ * β * (((σ p.val.1 : ℤ) : ℝ) *
        ((σ p.val.2 : ℤ) : ℝ))) * ((Real.sqrt N)⁻¹ * β * (((σ p.val.1 : ℤ) : ℝ) *
        ((σ p.val.2 : ℤ) : ℝ))) = β ^ 2 / N := fun p => by
      have h1 : (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
          (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) = 1 := by
        rw [mul_mul_mul_comm, ← sq, ← sq, units_cast_sq, units_cast_sq, one_mul]
      calc _ = ((Real.sqrt N)⁻¹ * β) ^ 2 * ((((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
            (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))) := by ring
        _ = β ^ 2 / N := by rw [h1, hc, mul_one]
    simp only [dotProduct, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [cast_card_finPairs]
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [show (N : ℝ) * ((N : ℝ) - 1) / 2 * (β ^ 2 / N) = β ^ 2 * ((N : ℝ) - 1) / 2 by
      field_simp]
    nlinarith [sq_nonneg β]

/-- The SK energy of `N + 1` spins in the explicit form used by Proposition 1.9.5. -/
theorem skGibbsEnergy_succ_eq (N : ℕ) (β h : ℝ) (g : FinPairs (N + 1) → ℝ) :
    skGibbsEnergy (N + 1) β h g = fun a : Fin (N + 1) → ℤˣ =>
      (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
          h * ∑ i : Fin (N + 1), (a i : ℝ) := by
  funext a
  simp only [skGibbsEnergy, Nat.cast_add, Nat.cast_one]

/-- Split a pairwise SK energy and its uniform external field into its old-spin energy and
its final-spin cavity field.  The coefficient is arbitrary, which is exactly what is needed
for Talagrand's `β₊` comparison. -/
theorem sk_cavity_energy_snoc (N : ℕ) (c h : ℝ)
    (g : FinPairs (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) :
    c * (∑ p : FinPairs (N + 1),
      g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ) =
      (c * ∑ p : FinPairs N,
        g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ *
          (σ p.val.1.castSucc : ℝ) * (σ p.val.2.castSucc : ℝ) +
        h * ∑ i : Fin N, (σ i.castSucc : ℝ)) +
      (σ (Fin.last N) : ℝ) *
        (c * ∑ i : Fin N,
          g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ * (σ i.castSucc : ℝ) + h) := by
  rw [sum_sk_pairs_succ_cavity, Fin.sum_univ_castSucc]
  ring

/-- At the coupled endpoint the cavity interaction is exactly the full SK pair
interaction. The old-pair part retains the `N+1` normalization, not the
normalization of a separate `N`-spin SK system. -/
theorem sk_cavity_energy_coupled_eq (N : ℕ) (β h : ℝ)
    (g : FinPairs (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) :
    (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs N,
          g ⟨(p.val.1.castSucc, p.val.2.castSucc),
            Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ * (σ p.val.1.castSucc : ℝ) *
            (σ p.val.2.castSucc : ℝ)) +
      (Real.sqrt (N + 1))⁻¹ * β * (σ (Fin.last N) : ℝ) *
        (∑ i : Fin N, g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ *
          (σ i.castSucc : ℝ)) +
      h * ∑ i : Fin (N + 1), (σ i : ℝ) =
    (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1),
          g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
      h * ∑ i : Fin (N + 1), (σ i : ℝ) := by
  rw [sum_sk_pairs_succ_cavity]
  ring

end SpinGlasses
