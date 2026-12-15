/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpVariance
public import LeanMachineLearning.SpinGlasses.Basic

/-!
# Self-averaging of the random field Ising model

Krzakala--Zdeborová, Chapter 2, Section 2.1, Theorem 7. The random field Ising model has the
Hamiltonian `H_N(s, h) = -(N / 2) (∑ s i / N) ^ 2 - ∑ h i s i` with i.i.d. fields
`h i ∼ N(0, Δ)`. Its free entropy density `Φ_N(h, β) = log Z_N(β, h) / N` satisfies
`Var Φ_N ≤ Δ β² / N`.

The proof of the notes is the Gaussian Poincaré inequality together with
`∂_{h i} Φ_N = (β / N) ⟨S i⟩`. Here it is an instance of
`ProbabilityTheory.variance_log_sum_exp_sum_mul_pi_gaussianReal_le`, a bound for the variance of
`log ∑ₐ exp (c a + ∑ᵢ s a i * y i)` that does not use the form of the deterministic energy `c`;
the Curie--Weiss coupling plays no role.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

/-- The partition function `Z_N(β, h) = ∑_σ exp (-β H_N(σ, h))` of the random field Ising model with
Hamiltonian `H_N(σ, h) = -(N / 2) (∑ σ i / N) ^ 2 - ∑ h i σ i` (Krzakala--Zdeborová, Section 2). -/
noncomputable def rfimPartition (β : ℝ) {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → ℤˣ,
    Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i)

/-- **Self-averaging of the free entropy** (Krzakala--Zdeborová, Theorem 7): for the random field
Ising model with weight `exp (β / (2 N) (∑ σ i) ^ 2 + β ∑ h i σ i)` (that is, `exp (-β H_N)`) and
i.i.d. `N(0, Δ)` fields, `Var [log Z_N / N] ≤ Δ β² / N`. The bound holds for every real `β`
and every `N`. -/
theorem variance_rfim_free_entropy_le (β : ℝ) (Δ : ℝ≥0) (N : ℕ) :
    Var[fun h : Fin N → ℝ => Real.log (rfimPartition β h) / N;
      Measure.pi fun _ : Fin N => gaussianReal 0 Δ] ≤ Δ * β ^ 2 / N := by
  unfold rfimPartition
  have hs : ∀ σ : Fin N → ℤˣ, ∑ i, (β * ((σ i : ℤ) : ℝ)) ^ 2 ≤ (β * Real.sqrt N) ^ 2 := fun σ => by
    refine le_of_eq ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    simp [mul_pow, units_cast_sq, mul_comm]
  have h := variance_log_sum_exp_sum_mul_pi_gaussianReal_le
    (fun σ : Fin N → ℤˣ => β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)
    (fun σ i => β * ((σ i : ℤ) : ℝ)) hs Δ
  have hdiv : (fun h : Fin N → ℝ => Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i)) / N)
      = fun h => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i)) := by
    ext h; rw [div_eq_inv_mul]
  rw [hdiv, variance_const_mul]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    field_simp

end SpinGlasses
