/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCovarianceRows
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapSecondMoments.SKCavityCovariance
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage

/-!
# The cavity estimates with a third-moment remainder (Talagrand, Lemma 1.9.4)

Beyond the Almeida--Thouless line the moment bounds `ν((R - q)²) ≤ K/M`, `ν((R - q)⁴) ≤ K/M²`
fail, so the error terms of Section 1.8 are kept in the form
`K (M^{-3/2} + ν(|R_{1,2} - q|³))` (Eq. (1.277)).  This file
applies the general row equation `SpinGlasses.sk_row_equation` with the exponent pairs `(3, 3/2)`
(second-order Taylor error, Eq. (1.216)) and `(3/2, 3)` (the `ν₀ → ν` error, Eq. (1.215)), and
proves the elementary inequalities that turn the two errors into the cubic remainder.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

section RowThree

variable (N : ℕ) (β h q : ℝ)

/-- **The first absolute moment is dominated by the third one:**
`M⁻¹ ν(|R_{1,2} - q|) ≤ ν(|R_{1,2} - q|³)/3 + (2/3) M^{-3/2}`. -/
theorem sk_inv_mul_abs_le_cube
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2) :
    (N + 1 : ℝ)⁻¹ * ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) ≤
      ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3) / 3 +
        2 * (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 / 3 := by
  obtain ⟨hadd, hsmul, hmono, hconst⟩ := sk_replica_avg_calculus N 2 β h ν₂ hν₂
  have hM0 : (0 : ℝ) < N + 1 := by positivity
  have hm2 : (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 2 = (N + 1 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hM0.le]
  have hpt : ∀ σ : Fin 2 → Fin (N + 1) → ℤˣ,
      (N + 1 : ℝ)⁻¹ * |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ≤
      (1 / 3) * |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3 +
        2 * (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3 / 3 := fun σ => by
    have := mul_sq_le_cube_third (abs_nonneg ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ))
      ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q)) (inv_nonneg.2 (Real.sqrt_nonneg ((N : ℝ) + 1)))
    rw [hm2] at this
    linarith only [this]
  have h1 := hmono _ _ hpt
  have hs := hsmul (1 / 3) (fun σ : Fin 2 → Fin (N + 1) → ℤˣ =>
    |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3)
  rw [hadd, hsmul, hconst, hs] at h1
  linarith only [h1]

/-- The error of a row for the exponents `(3, 3/2)` and `(3/2, 3)`: every term is a multiple of the
bound `P` of `Δ = ν(|R₁₂ - q|³)`, of `M⁻¹ ν(|R₁₂ - q|)` and of the cost of `R⁻ → R`. -/
private theorem row_error_three_le {β Δ P A X : ℝ} (hΔ : 0 ≤ Δ) (hΔP : Δ ≤ P) (hA : A ≤ P)
    (hX : X ≤ 3 * P) :
    4 * 4 ^ 2 * β ^ 2 * Real.exp (4 * (4 + 2) ^ 2 * β ^ 2) * A +
        4 * 4 ^ 2 * (4 + 2) ^ 2 * β ^ 4 * Real.exp (4 * (4 + 4) ^ 2 * β ^ 2) *
          ((32 * P) ^ (1 / 3 : ℝ) * Δ ^ (2 / 3 : ℝ)) +
        32 * (β ^ 2 * (2 * (4 + 2) ^ 2 * β ^ 2 * Real.exp (4 * (4 + 4) ^ 2 * β ^ 2) *
          ((4 * P) ^ (2 / 3 : ℝ) * Δ ^ (1 / 3 : ℝ)) + X)) ≤
      (2304 * β ^ 4 * Real.exp (256 * β ^ 2) * 32 +
        32 * β ^ 2 * (72 * β ^ 2 * Real.exp (256 * β ^ 2) * 4 + 3) +
        64 * β ^ 2 * Real.exp (144 * β ^ 2)) * P := by
  have hP := hΔ.trans hΔP
  have h1 := rpow_mul_rpow_le_of_le (s := 1 / 3) (t := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) le_rfl hΔ hΔP (by norm_num : (1 : ℝ) ≤ 32)
  have h2 := rpow_mul_rpow_le_of_le (s := 2 / 3) (t := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) le_rfl hΔ hΔP (by norm_num : (1 : ℝ) ≤ 4)
  calc _ ≤ 4 * 4 ^ 2 * β ^ 2 * Real.exp (4 * (4 + 2) ^ 2 * β ^ 2) * P +
        4 * 4 ^ 2 * (4 + 2) ^ 2 * β ^ 4 * Real.exp (4 * (4 + 4) ^ 2 * β ^ 2) * (32 * P) +
        32 * (β ^ 2 * (2 * (4 + 2) ^ 2 * β ^ 2 * Real.exp (4 * (4 + 4) ^ 2 * β ^ 2) * (4 * P) +
          3 * P)) := by gcongr
    _ = _ := by norm_num; ring

/-- **One row of the covariance system with the cubic remainder** (Talagrand, Lemma 1.9.4: the
computations of Section 1.8 "modulo an error term as in (1.277)").  For any `β`, with no
high-temperature condition and no assumption on the moments of `R_{1,2} - q`: for `x = 0`, `y = 1`
and `a ≠ c` among `4` replicas, `ν((R₀₁ - q)(R_{ac} - q))` differs from `M⁻¹ b(c) +
∑_j w_j b(c_j) ν₆((R_{ac} - q)(R_j - q))` by at most `K(β) (ν(|R_{1,2} - q|³) + M^{-3/2})`. -/
theorem sk_cov_row_bound_three (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (e : Option (Option (Fin 4)) ≃ Fin (4 + 2))
    (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₂ : skReplicaAverage% N β h ν₂ 2)
    (ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₄ : skReplicaAverage% N β h ν₄ 4)
    (ν₆ : ((Fin (4 + 2) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
    (hν₆ : skReplicaAverage% N β h ν₆ (4 + 2))
    {a c : Fin 4} (hac : a ≠ c) (E : ℝ)
    (hE : E = (2304 * β ^ 4 * Real.exp (256 * β ^ 2) * 32 +
        32 * β ^ 2 * (72 * β ^ 2 * Real.exp (256 * β ^ 2) * 4 + 3) +
        64 * β ^ 2 * Real.exp (144 * β ^ 2)) *
      (ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3) +
        (Real.sqrt ((N : ℝ) + 1))⁻¹ ^ 3)) :
    |ν₄ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) *
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ a i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ c i : ℝ)) - q)) -
      (N + 1 : ℝ)⁻¹ * skCavityBUnscaled q qhat (skCavityCoincidences (0 : Fin 4) 1 a c) -
      ∑ j : SKCavityReplicaPair 4, skCavityReplicaPairWeight 4 j *
        (skCavityBCoef β q qhat (skCavityReplicaPairCoincidences (0 : Fin 4) 1 j) *
          ν₆ (fun τ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (some (some a))) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (some (some c))) i : ℝ)) - q) *
            ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).1) i : ℝ)) ⬝ᵥ
              fun i : Fin (N + 1) => (τ (e (skCavityReplicaPairMap j).2) i : ℝ)) - q)))| ≤ E := by
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := fixedPoint_mem_Icc hfix
  have hM0 : (0 : ℝ) < N + 1 := by positivity
  have hM1 : (1 : ℝ) ≤ N + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hs1 : 1 ≤ Real.sqrt ((N : ℝ) + 1) := by rw [Real.one_le_sqrt]; exact hM1
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Real.sqrt ((N : ℝ) + 1))⁻¹ := ⟨_, rfl⟩
  rw [← hm] at hE
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.2 (Real.sqrt_nonneg _)
  have hm1 : m ≤ 1 := by rw [hm]; exact inv_le_one_of_one_le₀ hs1
  have hm2 : m ^ 2 = (N + 1 : ℝ)⁻¹ := by rw [hm, inv_pow, Real.sq_sqrt hM0.le]
  have hm3 : (N + 1 : ℝ)⁻¹ ^ 3 ≤ m ^ 3 := by
    rw [← hm2, ← pow_mul]
    exact pow_le_pow_of_le_one hm0 hm1 (by norm_num)
  have hm4 : 1 / ((N : ℝ) + 1) ^ 2 ≤ m ^ 3 := by
    have : 1 / ((N : ℝ) + 1) ^ 2 = m ^ 4 := by
      rw [show m ^ 4 = (m ^ 2) ^ 2 by ring, hm2, inv_pow, one_div]
    rw [this]
    exact pow_le_pow_of_le_one hm0 hm1 (by norm_num)
  set Δ : ℝ := ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| ^ 3) with hΔ
  have hΔ0 : 0 ≤ Δ := sk_avg_nonneg N β h 2 ν₂ hν₂ _ fun σ => by positivity
  have hP : Δ ≤ Δ + m ^ 3 := le_add_of_nonneg_right (pow_nonneg hm0 3)
  set Dabs : ℝ := ν₂ (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q|) with hDabsdef
  have hDab3 : (N + 1 : ℝ)⁻¹ * Dabs ≤ Δ / 3 + 2 * m ^ 3 / 3 := by
    have := sk_inv_mul_abs_le_cube N β h q ν₂ hν₂
    rwa [← hm] at this
  have hDabP : (N + 1 : ℝ)⁻¹ * Dabs ≤ Δ + m ^ 3 := by
    linarith only [hDab3, hΔ0, pow_nonneg hm0 3]
  have hso : ∀ r r' : Fin 4, r ≠ r' → e (some (some r)) ≠ e (some (some r')) :=
    fun r r' hr he' => hr (Option.some.inj (Option.some.inj (e.injective he')))
  have key := sk_row_equation N 4 β q h hfix qhat hqhat (x := 0) (y := 1)
    (a := a) (b := c) (by decide) hac e ν₄ hν₄ ν₆ hν₆ ν₂ hν₂ (p := 3) (r := 3 / 2) (p' := 3 / 2)
    (r' := 3) (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩) (Vf := 32 * (Δ + m ^ 3))
    (Gb := 4 * (Δ + m ^ 3)) (by
      simp only [abs_rpow_three]
      refine (sk_avg_abs_cavity_overlap_mul_pow_le hν₄ hν₂ hq hac 3).trans ?_
      linarith only [hm3])
    (fun j => (sk_avg_abs_cavity_overlap_mul_rpow_le hν₆ hν₂ (hso a c hac)
      (e.injective.ne (skCavityReplicaPair_ne j)) 3).trans (by linarith only [hm3])) hDabsdef.symm
  have e23 : (1 / (3 / 2) : ℝ) = 2 / 3 := by norm_num
  have e32 : (2 * (3 / 2 : ℝ)) = 3 := by norm_num
  simp only [e23, e32, abs_rpow_three, sum_abs_skCavityReplicaPairWeight_four, Nat.cast_ofNat,
    ← hΔ] at key
  have hX : 2 * Dabs / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) ^ 2 ≤ 3 * (Δ + m ^ 3) := by
    have e2 : 2 * Dabs / ((N : ℝ) + 1) = 2 * ((N + 1 : ℝ)⁻¹ * Dabs) := by
      rw [div_eq_mul_inv]; ring
    linarith only [e2, hDabP, hm4, hΔ0]
  rw [mul_left_comm] at key
  exact hE ▸ key.trans (row_error_three_le hΔ0 hP hDabP hX)

end RowThree

end SpinGlasses
