/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FieldVarianceIntegral
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging

/-!
# Concentration of the magnetization in an external field

Krzakala--Zdeborová, Exercise 2.2 (2).  Adding a field `B` to the Hamiltonian of the random field
Ising model replaces `hᵢ` by `hᵢ + B`, so the Gibbs weight is
`exp (β S² / (2N) + ∑ᵢ β σᵢ (hᵢ + B)) = exp (d σ + B (β S σ))` with `S σ = ∑ᵢ σᵢ`.  The variance of
the magnetization `S̄ = S / N`, integrated over any interval of fields, is at most `2 / (β N)`
whatever the disorder `h` (`integral_gibbs_variance_magnetization_le`); it is the generic bound
`integral_gibbs_variance_le` for the observable `β S`, `|β S| ≤ β N`.
-/

@[expose] public section

open MeasureTheory intervalIntegral

namespace SpinGlasses

/-- **Concentration of the magnetization for almost all fields** (Exercise 2.2 (2)). For `β > 0`
and any fields `h`, the Gibbs variance `⟨S̄²⟩_B - ⟨S̄⟩_B²` of the magnetization `S̄ = ∑ᵢ σᵢ / N`,
with weights `exp (β S² / (2N) + ∑ᵢ β σᵢ (hᵢ + B))`, satisfies
`∫_{B₁}^{B₂} (⟨S̄²⟩_B - ⟨S̄⟩_B²) dB ≤ 2 / (β N)`. -/
theorem integral_gibbs_variance_magnetization_le {N : ℕ} (hN : N ≠ 0) {β : ℝ} (hβ : 0 < β)
    (h : Fin N → ℝ) (B₁ B₂ : ℝ) :
    ∫ B in B₁..B₂,
      ((∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B)) * ((∑ i, ((σ i : ℤ) : ℝ)) / N) ^ 2) /
        ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B)) -
      ((∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B)) * ((∑ i, ((σ i : ℤ) : ℝ)) / N)) /
        ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B))) ^ 2) ≤ 2 / (β * N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set S : (Fin N → ℤˣ) → ℝ := fun σ => ∑ i, ((σ i : ℤ) : ℝ) with hS
  set d : (Fin N → ℤˣ) → ℝ := fun σ => β / (2 * N) * S σ ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i
  set b : (Fin N → ℤˣ) → ℝ := fun σ => β * S σ with hb
  have hw : ∀ (B : ℝ) (σ : Fin N → ℤˣ), β / (2 * N) * S σ ^ 2 +
      ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B) = d σ + B * b σ := fun B σ => by
    simp only [d, b, hS, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_assoc]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hK : ∀ σ, |b σ| ≤ β * N := fun σ => by
    simp only [b, hS, abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    calc |∑ i, ((σ i : ℤ) : ℝ)| ≤ ∑ i, |((σ i : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = N := by
        have : ∀ i, |((σ i : ℤ) : ℝ)| = 1 := fun i => by
          rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
        simp [this]
  have key := integral_gibbs_variance_le d b hK B₁ B₂
  have hZ : ∀ B : ℝ, 0 < ∑ σ : Fin N → ℤˣ, Real.exp (d σ + B * b σ) := fun B =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hbN : β * N ≠ 0 := (mul_pos hβ hN').ne'
  have hpt : ∀ B : ℝ, ((∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * S σ ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B)) * (S σ / N) ^ 2) /
        ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * S σ ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B)) -
      ((∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * S σ ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B)) * (S σ / N)) /
        ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * S σ ^ 2 +
          ∑ i, β * ((σ i : ℤ) : ℝ) * (h i + B))) ^ 2) =
      (β * N)⁻¹ ^ 2 * ((∑ σ, Real.exp (d σ + B * b σ) * b σ ^ 2) / ∑ σ, Real.exp (d σ + B * b σ) -
        ((∑ σ, Real.exp (d σ + B * b σ) * b σ) / ∑ σ, Real.exp (d σ + B * b σ)) ^ 2) := by
    intro B
    simp only [hw]
    have e1 : ∑ σ : Fin N → ℤˣ, Real.exp (d σ + B * b σ) * b σ ^ 2 =
        (β * N) ^ 2 * ∑ σ, Real.exp (d σ + B * b σ) * (S σ / N) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by simp only [b]; field_simp
    have e2 : ∑ σ : Fin N → ℤˣ, Real.exp (d σ + B * b σ) * b σ =
        (β * N) * ∑ σ, Real.exp (d σ + B * b σ) * (S σ / N) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by simp only [b]; field_simp
    rw [e1, e2]
    have := (hZ B).ne'
    field_simp
  refine (integral_congr fun B _ => hpt B).trans_le ?_
  rw [intervalIntegral.integral_const_mul]
  calc (β * N)⁻¹ ^ 2 * _ ≤ (β * N)⁻¹ ^ 2 * (2 * (β * N)) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = 2 / (β * N) := by field_simp

end SpinGlasses
