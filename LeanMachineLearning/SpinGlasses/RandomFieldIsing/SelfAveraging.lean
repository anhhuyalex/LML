/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.SpinGlasses.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import TauCeti.Probability.Concentration.SubgaussianTail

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

`SpinGlasses.measureReal_abs_rfim_free_entropy_sub_integral_ge_le` is the exponential deviation
bound, from the Gaussian concentration of the same log-sum-exp.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

/-- Shifting all fields by a constant `c` adds `c` times the sum of the spins to the field
energy. -/
theorem sum_mul_add_const {ι R : Type*} [Fintype ι] [CommSemiring R] (s h : ι → R) (c : R) :
    ∑ i, s i * (h i + c) = ∑ i, s i * h i + c * ∑ i, s i := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm c]

/-- The partition function `Z_N(β, h) = ∑_σ exp (-β H_N(σ, h))` of the random field Ising model with
Hamiltonian `H_N(σ, h) = -(N / 2) (∑ σ i / N) ^ 2 - ∑ h i σ i` (Krzakala--Zdeborová, Section 2). -/
noncomputable def rfimPartition (β : ℝ) {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → ℤˣ,
    Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i)

theorem rfimPartition_def (β : ℝ) {N : ℕ} (h : Fin N → ℝ) :
    rfimPartition β h = ∑ σ : Fin N → ℤˣ,
      Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i) :=
  rfl

theorem rfimPartition_pos (β : ℝ) {N : ℕ} (h : Fin N → ℝ) : 0 < rfimPartition β h :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

@[fun_prop]
theorem measurable_rfimPartition (β : ℝ) {N : ℕ} :
    Measurable (rfimPartition β : (Fin N → ℝ) → ℝ) := by
  simp only [funext (rfimPartition_def β)]
  fun_prop

/-- The Gibbs probability of the configuration `ρ` in the random field Ising model with fields
`h`. The Gibbs average of an observable `f` is `∑ ρ, rfimGibbsWeight β h ρ * f ρ`. -/
noncomputable def rfimGibbsWeight (β : ℝ) {N : ℕ} (h : Fin N → ℝ) (ρ : Fin N → ℤˣ) : ℝ :=
  Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) /
    rfimPartition β h

theorem rfimGibbsWeight_def (β : ℝ) {N : ℕ} (h : Fin N → ℝ) (ρ : Fin N → ℤˣ) :
    rfimGibbsWeight β h ρ =
      Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) /
        rfimPartition β h := rfl

theorem rfimGibbsWeight_nonneg (β : ℝ) {N : ℕ} (h : Fin N → ℝ) (ρ : Fin N → ℤˣ) :
    0 ≤ rfimGibbsWeight β h ρ :=
  div_nonneg (Real.exp_pos _).le (rfimPartition_pos β h).le

/-- The Gibbs average as a quotient by the partition function. -/
theorem sum_rfimGibbsWeight_mul (β : ℝ) {N : ℕ} (h : Fin N → ℝ) (f : (Fin N → ℤˣ) → ℝ) :
    ∑ ρ, rfimGibbsWeight β h ρ * f ρ =
      (∑ ρ, Real.exp (β / (2 * N) * (∑ i, ((ρ i : ℤ) : ℝ)) ^ 2 +
        ∑ i, β * ((ρ i : ℤ) : ℝ) * h i) * f ρ) / rfimPartition β h := by
  simp only [rfimGibbsWeight_def, div_mul_eq_mul_div, Finset.sum_div]

theorem sum_rfimGibbsWeight (β : ℝ) {N : ℕ} (h : Fin N → ℝ) : ∑ ρ, rfimGibbsWeight β h ρ = 1 := by
  simp only [rfimGibbsWeight_def, ← Finset.sum_div]
  exact div_self (rfimPartition_pos β h).ne'

@[fun_prop]
theorem measurable_rfimGibbsWeight (β : ℝ) {N : ℕ} (ρ : Fin N → ℤˣ) :
    Measurable fun h : Fin N → ℝ => rfimGibbsWeight β h ρ := by
  simp only [rfimGibbsWeight_def]
  fun_prop

/-- The exponent of the Gibbs weight of `rfimPartition` is bounded by `|β| N / 2 + |β| ∑ |hᵢ|`. -/
theorem abs_rfim_exponent_le {N : ℕ} (β : ℝ) (σ : Fin N → ℤˣ) (h : Fin N → ℝ) :
    |β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i| ≤
      |β| * N / 2 + |β| * ∑ i, |h i| := by
  have h1 : |β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2| ≤ |β| * N / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [abs_mul, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
      have := Int.abs_sum_units_cast_le (R := ℝ) σ
      rw [Fintype.card_fin] at this
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : |∑ i, ((σ i : ℤ) : ℝ)| ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [abs_nonneg β, mul_le_mul_of_nonneg_left h2 (abs_nonneg β)]
  have h2 : |∑ i, β * ((σ i : ℤ) : ℝ) * h i| ≤ |β| * ∑ i, |h i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The coupling vector `(β σ i)ᵢ` of a configuration has squared norm `β² N`. -/
private theorem sum_sq_mul_spin_le (β : ℝ) (N : ℕ) (σ : Fin N → ℤˣ) :
    ∑ i, (β * ((σ i : ℤ) : ℝ)) ^ 2 ≤ (β * Real.sqrt N) ^ 2 := by
  refine le_of_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp [mul_pow, mul_comm]

/-- **Self-averaging of the free entropy** (Krzakala--Zdeborová, Theorem 7): for the random field
Ising model with weight `exp (β / (2 N) (∑ σ i) ^ 2 + β ∑ h i σ i)` (that is, `exp (-β H_N)`) and
i.i.d. `N(0, Δ)` fields, `Var [log Z_N / N] ≤ Δ β² / N`. The bound holds for every real `β`
and every `N`. -/
theorem variance_rfim_free_entropy_le (β : ℝ) (Δ : ℝ≥0) (N : ℕ) :
    Var[fun h : Fin N → ℝ => Real.log (rfimPartition β h) / N;
      Measure.pi fun _ : Fin N => gaussianReal 0 Δ] ≤ Δ * β ^ 2 / N := by
  simp only [rfimPartition_def]
  have hs := sum_sq_mul_spin_le β N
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

/-- **Exponential deviation bound for the free entropy** (Krzakala--Zdeborová, Section 2.1):
`ℙ (|Φ_N - 𝔼 Φ_N| ≥ t) ≤ 2 exp (-N t² / (4 Δ β²))` for i.i.d. `N(0, Δ)` fields. -/
theorem measureReal_abs_rfim_free_entropy_sub_integral_ge_le (β : ℝ) (Δ : ℝ≥0) {N : ℕ}
    (hN : N ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N => gaussianReal 0 Δ).real
      {h | t ≤ |Real.log (rfimPartition β h) / N -
        ∫ g, Real.log (rfimPartition β g) / N ∂Measure.pi fun _ : Fin N => gaussianReal 0 Δ|} ≤
      2 * Real.exp (-(N * t ^ 2) / (4 * Δ * β ^ 2)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hs := sum_sq_mul_spin_le β N
  have h := (hasSubgaussianMGF_log_sum_exp_sum_mul_pi_gaussianReal
    (fun σ : Fin N → ℤˣ => β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)
    (fun σ i => β * ((σ i : ℤ) : ℝ)) hs Δ).measureReal_abs_ge_le
      (mul_nonneg N.cast_nonneg ht)
  have hZ (g : Fin N → ℝ) : (∑ σ : Fin N → ℤˣ,
      Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * g i)) =
      rfimPartition β g := by
    rw [rfimPartition_def]
  simp only [hZ] at h
  have hset : {g : Fin N → ℝ | t ≤ |Real.log (rfimPartition β g) / N -
        ∫ g, Real.log (rfimPartition β g) / N ∂Measure.pi fun _ : Fin N => gaussianReal 0 Δ|} =
      {g | (N : ℝ) * t ≤ |Real.log (rfimPartition β g) -
        ∫ g, Real.log (rfimPartition β g) ∂Measure.pi fun _ : Fin N => gaussianReal 0 Δ|} := by
    ext g
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, integral_div, div_sub_div_same, abs_div,
      Nat.abs_cast, le_div_iff₀ hN', mul_comm]
  rw [hset]
  refine h.trans_eq ?_
  have hv : (0 : ℝ) ≤ Δ * (β * Real.sqrt N) ^ 2 := by positivity
  congr 2
  push_cast
  rw [Real.coe_toNNReal _ hv, mul_pow β, Real.sq_sqrt N.cast_nonneg]
  field_simp
  ring

end SpinGlasses
