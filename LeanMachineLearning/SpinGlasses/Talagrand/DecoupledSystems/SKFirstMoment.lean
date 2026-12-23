/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Field
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.JensenLog
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExp
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import LeanMachineLearning.SpinGlasses.Basic
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
public import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.SKModel
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByParts
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs

/-!
# First Moment of the Partition Function & Temperature Derivative in the SK Model

This file formalizes the first-moment computation and the temperature derivative of the free
energy in the Sherrington–Kirkpatrick model
(Michel Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, 2010, Sections 1.2–1.3,
Eqs. (1.24)–(1.26) and (1.84)).

## Main Results

* `integral_exp_mul_gaussianReal_zero_one` (in `GaussianPiExp.lean`): MGF of a standard
  Gaussian `𝒩(0, 1)`.
* `SpinGlasses.integral_sk_partition_function_eq`: Exercise 1.2.3, Eq. (1.25),
  $$\frac{1}{N} \log \mathbb{E} Z_N = \frac{\beta^2}{4}\left(1 - \frac{1}{N}\right) +
    \log 2 + \log \cosh h.$$
* `SpinGlasses.integrable_log_partition_sk`: `log Z_N` is integrable over the disorder.
* `SpinGlasses.sk_free_energy_le_first_moment`: Eq. (1.24) and (1.26), first-moment bound
  $$p_N(\beta, h) \le \frac{\beta^2}{4}\left(1 - \frac{1}{N}\right) + \log 2 + \log \cosh h.$$
* `SpinGlasses.hasDerivAt_sk_free_energy_beta`: Lemma 1.3.11, Eq. (1.83) and the first line of
  (1.85), `∂p_N/∂β = N⁻¹ 𝔼⟨u_σ⟩`.
* `SpinGlasses.integral_sk_pair_field_mul`, `SpinGlasses.integral_sk_pair_field_mul_eq_overlap`:
  the covariance `𝔼 u_σ u_τ = (N R(σ, τ)² - 1) / 2` of the SK pair field.
* `SpinGlasses.hasDerivAt_sk_free_energy_beta_overlap`: Lemma 1.3.11, Eq. (1.84),
  `∂p_N/∂β = (β/2) (1 - 𝔼⟨R₁,₂²⟩)`, by Gaussian integration by parts for the Gibbs measure.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Springer, 2010, Chapter 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Real Matrix

namespace SpinGlasses

theorem sk_first_moment_term_sq (N : ℕ) (β : ℝ) (σ : Fin N → ℤˣ) (p : FinPairs N) :
    ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) ^ 2 / 2 =
      β ^ 2 / (2 * (N : ℝ)) := by
  have hsqrt : ((Real.sqrt N)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  calc ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) ^ 2 / 2
    _ = (((Real.sqrt N)⁻¹) ^ 2 * β ^ 2 * (((σ p.val.1 : ℤ) : ℝ) ^ 2) *
          (((σ p.val.2 : ℤ) : ℝ) ^ 2)) / 2 := by ring
    _ = ((N : ℝ)⁻¹ * β ^ 2 * 1 * 1) / 2 := by rw [hsqrt, Int.units_cast_sq, Int.units_cast_sq]
    _ = β ^ 2 / (2 * (N : ℝ)) := by ring

theorem sum_sk_first_moment_term_sq {N : ℕ} (hN : 0 < N) (β : ℝ) (σ : Fin N → ℤˣ) :
    ∑ p : FinPairs N,
      ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) ^ 2 / 2 =
    (N : ℝ) * (β ^ 2 / 4 * (1 - (N : ℝ)⁻¹)) := by
  simp_rw [sk_first_moment_term_sq]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cast_card_finPairs]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hN)
  field_simp
  ring

/-- The partition function of `N` independent spins in a constant field `h`. -/
theorem sum_exp_h_mul_spin {N : ℕ} (h : ℝ) :
    ∑ σ : Fin N → ℤˣ, Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ)) = (2 * Real.cosh h) ^ N := by
  simp_rw [mul_comm h, Finset.sum_mul]
  rw [Real.sum_exp_sum_units_mul_eq_prod fun _ => h, Finset.prod_const, Finset.card_fin]

/-- **Splitting the exponential of the SK energy:** `exp (t H(σ))` is the product of the
deterministic field factor `exp (t h ∑ σᵢ)` and the exponential of a linear form in the Gaussian
disorder. -/
theorem exp_mul_sk_energy_eq {N : ℕ} (β h t : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    Real.exp (t * ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ))) =
      Real.exp ((t * h) * ∑ i, ((σ i : ℤ) : ℝ)) * Real.exp (∑ p : FinPairs N,
        (t * ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))) * g p) := by
  rw [← Real.exp_add]
  congr 1
  have e : ∑ p : FinPairs N,
      (t * ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))) * g p =
      t * ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [e]
  ring

/-- For every real `t` and configuration `σ`, `exp (t H(σ))` is integrable against the Gaussian
disorder. -/
theorem integrable_exp_mul_sk_energy {N : ℕ} (β h t : ℝ) (σ : Fin N → ℤˣ) :
    Integrable (fun g : FinPairs N → ℝ => Real.exp (t * ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ))))
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simp_rw [exp_mul_sk_energy_eq]
  exact (integrable_exp_sum_mul_gaussianReal _).const_mul _

/-- **Exponential moments of the SK energy, summed over the hypercube.**  For every real `t`,
`𝔼 ∑_σ exp (t H(σ)) = (2 cosh (t h))^N exp (t² N (β²/4)(1 - 1/N))`, where `H(σ)` is the SK energy
with Gaussian disorder `g` on pairs `i < j` and constant external field `h`.  The case `t = 1` is
the first moment of the partition function (`integral_sk_partition_function`); other `t` give
the `∑_σ 𝔼 (e^{H(σ)})^t` that bounds real moments `𝔼 Z^t`, `0 < t ≤ 1`, by subadditivity. -/
theorem integral_sum_exp_mul_sk_energy {N : ℕ} (hN : 0 < N) (β h t : ℝ) :
    ∫ g : FinPairs N → ℝ, ∑ σ : Fin N → ℤˣ,
      Real.exp (t * ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
    (2 * Real.cosh (t * h)) ^ N * Real.exp (t ^ 2 * ((N : ℝ) * (β ^ 2 / 4 * (1 - (N : ℝ)⁻¹)))) := by
  rw [integral_finsetSum Finset.univ fun σ _ => integrable_exp_mul_sk_energy β h t σ]
  have h_g_int (σ : Fin N → ℤˣ) : ∫ g : FinPairs N → ℝ, Real.exp (∑ p : FinPairs N,
      (t * ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))) * g p)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      Real.exp (t ^ 2 * ((N : ℝ) * (β ^ 2 / 4 * (1 - (N : ℝ)⁻¹)))) := by
    rw [integral_exp_sum_mul_gaussianReal]
    congr 1
    rw [← sum_sk_first_moment_term_sq hN β σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  simp only [exp_mul_sk_energy_eq, integral_const_mul, h_g_int]
  rw [← Finset.sum_mul, sum_exp_h_mul_spin]

/-- The exact expectation of the SK partition function over Gaussian disorder `g` on pairs `i < j`
and constant external field `h`. -/
theorem integral_sk_partition_function {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    ∫ g : FinPairs N → ℝ, ∑ σ : Fin N → ℤˣ,
      Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
    (2 * Real.cosh h) ^ N * Real.exp ((N : ℝ) * (β ^ 2 / 4 * (1 - (N : ℝ)⁻¹))) := by
  simpa only [one_mul, one_pow] using integral_sum_exp_mul_sk_energy hN β h 1

/-- **First Moment of the SK Partition Function (Exercise 1.2.3, Eq. 1.25):**
The expectation of the SK partition function over Gaussian disorder `g` on pairs `i < j`
and constant external field `h`. -/
theorem integral_sk_partition_function_eq {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    (N : ℝ)⁻¹ * Real.log (∫ g : FinPairs N → ℝ, ∑ σ : Fin N → ℤˣ,
      Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    β ^ 2 / 4 * (1 - (N : ℝ)⁻¹) + Real.log 2 + Real.log (Real.cosh h) := by
  rw [integral_sk_partition_function hN β h]
  have hcosh_pos : 0 < 2 * Real.cosh h := mul_pos two_pos (Real.cosh_pos h)
  have hpow_pos : 0 < (2 * Real.cosh h) ^ N := pow_pos hcosh_pos N
  rw [Real.log_mul hpow_pos.ne' (Real.exp_ne_zero _)]
  rw [Real.log_exp, Real.log_pow, Real.log_two_mul_cosh]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hN)
  field_simp
  ring

/-- Rewriting a constant multiple of the pair-spin coefficient vector against a Gaussian
vector.  This keeps the finite Gaussian integrability statement below independent of a
particular SK normalization. -/
theorem dotProduct_const_pair_spin (M : ℕ) (c : ℝ)
    (σ : Fin M → ℤˣ) (g : FinPairs M → ℝ) :
    (fun p : FinPairs M => c * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) ⬝ᵥ g =
      c * ∑ p : FinPairs M, g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ) := by
  rw [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The log-partition function of the SK model is integrable over the disorder, for every size,
every coupling `a` and every field `h`. -/
theorem integrable_log_partition_sk (M : ℕ) (a h : ℝ) :
    Integrable (fun g : FinPairs M → ℝ =>
      Real.log (∑ σ : Fin M → ℤˣ,
        Real.exp (a * (∑ p : FinPairs M,
          g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ))))
      (Measure.pi fun _ : FinPairs M => gaussianReal 0 1) := by
  refine (integrable_log_sum_exp_linear_gaussian
    (fun (σ : Fin M → ℤˣ) p => a * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ))
    (fun (σ : Fin M → ℤˣ) => h * ∑ i, (σ i : ℝ))).congr ?_
  exact ae_of_all _ fun g => by
    apply congrArg Real.log
    apply Finset.sum_congr rfl
    intro σ _
    apply congrArg Real.exp
    rw [dotProduct_const_pair_spin]

/-- **First-Moment Upper Bound on Expected Free Energy (Eqs. 1.24 & 1.26):**
By Jensen's inequality and the exact first moment computation,
$$p_N(\beta, h) \le \frac{\beta^2}{4}\left(1 - \frac{1}{N}\right) + \log 2 + \log \cosh h.$$ -/
theorem sk_free_energy_le_first_moment {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
    β ^ 2 / 4 * (1 - (N : ℝ)⁻¹) + Real.log 2 + Real.log (Real.cosh h) := by
  set P : Measure (FinPairs N → ℝ) := Measure.pi fun _ : FinPairs N => gaussianReal 0 1
  set Z : (FinPairs N → ℝ) → ℝ := fun g => ∑ σ : Fin N → ℤˣ,
    Real.exp ((Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
      h * ∑ i, ((σ i : ℤ) : ℝ))
  have hZ_pos (g : FinPairs N → ℝ) : 0 < Z g := by
    dsimp [Z]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ_int : Integrable Z P := by
    dsimp [Z]
    refine integrable_finsetSum Finset.univ fun σ _ => ?_
    have h_rw : (fun g : FinPairs N → ℝ => Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ))) =
        fun g => Real.exp (h * ∑ i, ((σ i : ℤ) : ℝ)) * Real.exp (∑ p : FinPairs N,
          ((Real.sqrt N)⁻¹ * β * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) * g p) := by
      ext g
      rw [add_comm, Real.exp_add]
      congr 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h_rw]
    exact (integrable_exp_sum_mul_gaussianReal _).const_mul _
  have h_jensen := integral_log_le_log_integral hZ_pos hZ_int
    (integrable_log_partition_sk N ((Real.sqrt N)⁻¹ * β) h)
  have hN_pos : 0 < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  have h_mul := mul_le_mul_of_nonneg_left h_jensen hN_pos.le
  rw [← integral_sk_partition_function_eq hN β h]
  exact h_mul

/-- **Derivative of the SK Log-Partition Function at Fixed Disorder:**
For any fixed disorder `g`, the derivative of `log Z_N(b)` with respect to `b` equals
the Gibbs average of the Hamiltonian `⟨u_σ⟩`. -/
theorem hasDerivAt_log_sum_exp_beta (N : ℕ) (g : FinPairs N → ℝ) (h : ℝ) (β : ℝ) :
    HasDerivAt (fun b => Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp ((Real.sqrt N)⁻¹ * b *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ))))
      (∫ σ : Fin N → ℤˣ, ((Real.sqrt N)⁻¹ *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
        ∂(Measure.count.tilted fun σ => (Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ))) β := by
  set u : (Fin N → ℤˣ) → ℝ := fun σ => (Real.sqrt N)⁻¹ *
    (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
  set C : (Fin N → ℤˣ) → ℝ := fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)
  have hu (σ : Fin N → ℤˣ) : HasDerivAt (fun b => (Real.sqrt N)⁻¹ * b *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ)
      (u σ) β := by
    have hlin : (fun b => (Real.sqrt N)⁻¹ * b *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ) =
        fun b => b * u σ + C σ := by
      ext b
      dsimp [u]
      ring
    rw [hlin]
    simpa using ((hasDerivAt_id β).mul_const (u σ)).add_const (C σ)
  have hexp (σ : Fin N → ℤˣ) : HasDerivAt (fun b => Real.exp ((Real.sqrt N)⁻¹ * b *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ))
      (u σ * Real.exp (β * u σ + C σ)) β := by
    have h_eval : (Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ =
        β * u σ + C σ := by
      dsimp [u]
      ring
    have h_der := (hu σ).exp
    rw [h_eval] at h_der
    simpa [mul_comm] using h_der
  have hsum : HasDerivAt (fun b => ∑ σ : Fin N → ℤˣ, Real.exp ((Real.sqrt N)⁻¹ * b *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ))
      (∑ σ : Fin N → ℤˣ, u σ * Real.exp (β * u σ + C σ)) β :=
    HasDerivAt.fun_sum fun σ _ => hexp σ
  have hZ_pos : 0 < ∑ σ : Fin N → ℤˣ, Real.exp ((Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hlog := hsum.log hZ_pos.ne'
  have heq : (∑ σ : Fin N → ℤˣ, u σ * Real.exp (β * u σ + C σ)) /
      (∑ σ : Fin N → ℤˣ, Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ)) =
      ∫ σ : Fin N → ℤˣ, u σ ∂(Measure.count.tilted fun σ => (Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ) := by
    have h_tilt := integral_count_tilted_smul (fun σ => (Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ) u
    simp only [smul_eq_mul] at h_tilt
    rw [h_tilt, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h_eq_w : Real.exp (β * u σ + C σ) =
        Real.exp ((Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) + C σ) := by
      congr 1
      dsimp [u]
      ring
    rw [h_eq_w]
    ring
  rw [heq] at hlog
  exact hlog

/-- The disorder Hamiltonian coordinate `u_σ` is measurable. -/
lemma measurable_disorder_u (N : ℕ) (σ : Fin N → ℤˣ) :
    Measurable (fun g : FinPairs N → ℝ => (Real.sqrt N)⁻¹ *
      (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))) := by
  refine (Finset.measurable_sum Finset.univ fun p _ => ?_).const_mul _
  exact ((measurable_pi_apply p).mul_const _).mul_const _

/-- **Temperature Derivative of the Expected Free Energy (Lemma 1.3.11, Eq. (1.83) and the first
line of (1.85)):**
The derivative of the expected free energy with respect to inverse temperature `β` equals
the expected Gibbs average of the normalized Hamiltonian:
`(d/dβ) p_N(β, h) = N⁻¹ 𝔼 ⟨u_σ⟩`. -/
theorem hasDerivAt_sk_free_energy_beta {N : ℕ} (hN : 0 < N) (h : ℝ) (β : ℝ) :
    HasDerivAt (fun b => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((Real.sqrt N)⁻¹ * b *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      ((N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
        ∫ σ : Fin N → ℤˣ, ((Real.sqrt N)⁻¹ *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
        ∂(Measure.count.tilted fun σ => (Real.sqrt N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) β := by
  set P : Measure (FinPairs N → ℝ) := Measure.pi fun _ : FinPairs N => gaussianReal 0 1
  set u : (Fin N → ℤˣ) → (FinPairs N → ℝ) → ℝ := fun σ g => (Real.sqrt N)⁻¹ *
    (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
  set C : (Fin N → ℤˣ) → ℝ := fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)
  set B : (FinPairs N → ℝ) → ℝ := fun g => (Real.sqrt N)⁻¹ * ∑ p : FinPairs N, |g p|
  have h_meas (σ : Fin N → ℤˣ) : Measurable (u σ) := measurable_disorder_u N σ
  have hB : Integrable B P := by
    dsimp [B]
    exact (integrable_finsetSum Finset.univ fun p _ =>
      ((memLp_coord_pi_gaussianReal p 2).integrable (by norm_num)).abs).const_mul _
  have heq_b (g : FinPairs N → ℝ) :
      (Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))) =
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp (β * u σ g + C σ)) := by
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    dsimp [u, C]
    ring
  have hint' : Integrable (fun g => Real.log (∑ σ, Real.exp (β * u σ g + C σ))) P :=
    (integrable_log_partition_sk N ((Real.sqrt N)⁻¹ * β) h).congr (ae_of_all _ fun g => heq_b g)
  have h_path := hasDerivAt_integral_log_sum_exp_path (μ := P) (t := β) (S := Set.univ)
    (f := fun b g σ => b * u σ g + C σ) (f' := fun _ g σ => u σ g) (B := B)
    Filter.univ_mem
    (fun s σ => (((h_meas σ).const_mul s).add_const (C σ)).aemeasurable)
    (fun σ => (h_meas σ).aemeasurable)
    hint'
    (fun g s _ σ => by simpa using ((hasDerivAt_id s).mul_const (u σ g)).add_const (C σ))
    hB
    (fun g s _ σ => by
      dsimp [u, B]
      have hpos : 0 ≤ (Real.sqrt N)⁻¹ := by positivity
      calc |(Real.sqrt N)⁻¹ * ∑ p : FinPairs N,
              g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)|
        _ = (Real.sqrt N)⁻¹ *
              |∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)| := by
          rw [abs_mul, abs_of_nonneg hpos]
        _ ≤ (Real.sqrt N)⁻¹ * ∑ p : FinPairs N, |g p| := by
          refine mul_le_mul_of_nonneg_left ?_ hpos
          calc |∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)|
            _ ≤ ∑ p : FinPairs N, |g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ = ∑ p : FinPairs N, |g p| := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [abs_mul, abs_mul]
              rw [abs_unit_intCast, abs_unit_intCast, mul_one, mul_one])
  have heq_f (b : ℝ) (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
      b * u σ g + C σ = (Real.sqrt N)⁻¹ * b *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ) := by
    dsimp [u, C]
    ring
  simp_rw [heq_f] at h_path
  exact h_path.const_mul (N : ℝ)⁻¹

/-- The SK disorder sum is the linear form `c_σ ⬝ᵥ g` with `c_σ(i, j) = N^{-1/2} σᵢ σⱼ`. -/
theorem sk_disorder_eq_dotProduct (N : ℕ) (σ : Fin N → ℤˣ) (g : FinPairs N → ℝ) :
    (Real.sqrt N)⁻¹ * ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) =
      (fun p : FinPairs N => (Real.sqrt N)⁻¹ * (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
        ⬝ᵥ g := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The covariance of the pair-indexed SK Gaussian field before the elementary off-diagonal
sum is rewritten in terms of the overlap. -/
theorem integral_sk_pair_field_mul {N : ℕ} (β : ℝ)
    (σ τ : Fin N → ℤˣ) :
    ∫ g : FinPairs N → ℝ,
      ((Real.sqrt N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
        ((Real.sqrt N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      (N : ℝ)⁻¹ * β ^ 2 *
        ∑ p : FinPairs N,
          (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
            ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ) := by
  let a : FinPairs N → ℝ := fun p => ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)
  let b : FinPairs N → ℝ := fun p => ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ)
  have hmain := integral_normalized_gaussian_linear_form_mul (N : ℝ) β
    (Nat.cast_nonneg N) a b
  simpa only [a, b, dotProduct, mul_assoc] using hmain

/-- For Ising configurations, the pair coefficient sum is the square of their overlap minus
the diagonal.  This is the finite combinatorial ingredient in the SK covariance formula. -/
theorem sum_sk_pair_coefficient_eq_overlap (N : ℕ) (σ τ : Fin N → ℤˣ) :
    ∑ p : FinPairs N,
      (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
        ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ) =
      (((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) ^ 2 - N) / 2 := by
  let x : Fin N → ℝ := fun i => ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)
  have hsum : ∑ i, x i =
      (fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ) := by
    rfl
  have hx_sq (i : Fin N) : x i ^ 2 = 1 := by
    dsimp [x]
    rw [mul_pow, Int.units_cast_sq, Int.units_cast_sq]
    norm_num
  have hsquares : ∑ i, x i ^ 2 = N := by
    simp_rw [hx_sq]
    simp
  have hbase := sum_finPairs_mul_eq_sub_sum_sq_div_two N x
  rw [hsum, hsquares] at hbase
  simpa only [x, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hbase

/-- The covariance of the pair-indexed SK Gaussian field, expressed through the normalized
overlap of two Ising configurations. -/
theorem integral_sk_pair_field_mul_eq_overlap {N : ℕ} (hN : 0 < N) (β : ℝ)
    (σ τ : Fin N → ℤˣ) :
    ∫ g : FinPairs N → ℝ,
      ((Real.sqrt N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) *
        ((Real.sqrt N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      (N : ℝ) * β ^ 2 / 2 *
        ((((N : ℝ)⁻¹ *
          ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ 2 -
          (N : ℝ)⁻¹)) := by
  rw [integral_sk_pair_field_mul, sum_sk_pair_coefficient_eq_overlap]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hN)
  field_simp

/-- **Lemma 1.3.11, Eq. (1.84):** `∂p_N/∂β = (β/2) (1 - 𝔼⟨R₁,₂²⟩)`, for every `N ≥ 1`, `β` and `h`.
The Gibbs average of `u_σ` from `hasDerivAt_sk_free_energy_beta` is evaluated by Gaussian
integration by parts for the Gibbs measure (`integral_gibbs_average_gaussian`) with the covariance
`𝔼 u_σ u_τ = (N R(σ, τ)² - 1) / 2` (`integral_sk_pair_field_mul_eq_overlap` at `β = 1`).
The integrability of `log Z_N` is `integrable_log_partition_sk`. -/
theorem hasDerivAt_sk_free_energy_beta_overlap {N : ℕ} (hN : 0 < N) (h β : ℝ) :
    HasDerivAt (fun b => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ,
      Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((Real.sqrt N)⁻¹ * b *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      (β / 2 * (1 - ∫ g : FinPairs N → ℝ, ∫ s : (Fin N → ℤˣ) × (Fin N → ℤˣ),
        ((N : ℝ)⁻¹ * ((fun i => ((s.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((s.2 i : ℤ) : ℝ))) ^ 2
        ∂((Measure.count.tilted fun σ => (Real.sqrt N)⁻¹ * β *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)).prod
          (Measure.count.tilted fun σ => (Real.sqrt N)⁻¹ * β *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) β := by
  set P : Measure (FinPairs N → ℝ) := Measure.pi fun _ : FinPairs N => gaussianReal 0 1
  set c : (Fin N → ℤˣ) → FinPairs N → ℝ := fun σ p =>
    (Real.sqrt N)⁻¹ * (((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
  set x : (Fin N → ℤˣ) → (FinPairs N → ℝ) → ℝ := fun σ g => (Real.sqrt N)⁻¹ *
    ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)
  set y : (Fin N → ℤˣ) → (FinPairs N → ℝ) → ℝ := fun σ g => (Real.sqrt N)⁻¹ * β *
    ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)
  set H : (Fin N → ℤˣ) → ℝ := fun σ => h * ∑ i, ((σ i : ℤ) : ℝ)
  set R : (Fin N → ℤˣ) × (Fin N → ℤˣ) → ℝ := fun s =>
    (N : ℝ)⁻¹ * ((fun i => ((s.1 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((s.2 i : ℤ) : ℝ))
  have hxc : ∀ σ g, x σ g = c σ ⬝ᵥ g := fun σ g => sk_disorder_eq_dotProduct N σ g
  have hyc : ∀ σ g, y σ g = (β • c σ) ⬝ᵥ g := fun σ g => by
    rw [smul_dotProduct, smul_eq_mul, ← hxc]
    simp only [x, y]
    ring
  have hd := hasDerivAt_sk_free_energy_beta hN h β
  refine hd.congr_deriv ?_
  -- Gaussian integration by parts for the Gibbs average of `u_σ`
  have hxy : HasGaussianLaw (fun g s => Sum.elim x y s g) P := by
    convert hasGaussianLaw_dotProduct_family (Sum.elim c fun σ => β • c σ) using 2 with g
    funext s
    cases s with
    | inl σ => exact hxc σ g
    | inr σ => exact hyc σ g
  have hx0 : ∀ σ, ∫ g, x σ g ∂P = 0 := fun σ => by
    simp only [hxc]
    exact integral_dotProduct_pi_gaussianReal _
  have hC : ∀ σ τ, β * ((N : ℝ) / 2 * (((N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((τ i : ℤ) : ℝ))) ^ 2 - (N : ℝ)⁻¹)) = ∫ g, x σ g * y τ g ∂P := fun σ τ => by
    have hcov := integral_sk_pair_field_mul_eq_overlap hN 1 σ τ
    simp only [mul_one, one_pow] at hcov
    rw [← hcov, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [x, y]
    ring
  have hibp := integral_gibbs_average_gaussian (P := P) x y hxy hx0 _ hC H
  -- evaluate the covariance difference
  have hself : ∀ σ : Fin N → ℤˣ, ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = N := by
    intro σ
    simp [dotProduct, ← sq, Int.units_cast_sq]
  have hdiff : ∀ s : (Fin N → ℤˣ) × (Fin N → ℤˣ),
      (N : ℝ)⁻¹ * (β * ((N : ℝ) / 2 * (((N : ℝ)⁻¹ * ((fun i => ((s.1 i : ℤ) : ℝ)) ⬝ᵥ
        fun i => ((s.1 i : ℤ) : ℝ))) ^ 2 - (N : ℝ)⁻¹)) - β * ((N : ℝ) / 2 *
        (R s ^ 2 - (N : ℝ)⁻¹))) = β / 2 * (1 - R s ^ 2) := fun s => by
    rw [hself]
    field_simp
    ring
  have hRmeas : ∀ g, Integrable (fun s => R s ^ 2)
      ((Measure.count.tilted fun σ => y σ g + H σ).prod
        (Measure.count.tilted fun σ => y σ g + H σ)) := fun g => Integrable.of_finite
  have hF : Integrable (fun g => ∫ s, R s ^ 2 ∂((Measure.count.tilted fun σ => y σ g + H σ).prod
      (Measure.count.tilted fun σ => y σ g + H σ))) P := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun g => ?_)
    · refine (measurable_integral_prod_tilted_dep (μ := Measure.count)
        (e := fun g σ => y σ g + H σ) ?_ ((measurable_of_finite fun s => R s ^ 2).comp
          measurable_snd) hRmeas).aestronglyMeasurable
      refine measurable_from_prod_countable_left fun σ => ?_
      simp only [y, H]
      fun_prop
    · refine norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun s => ?_) |>.trans
        (by simp)
      have hR : |R s| ≤ 1 := by
        simpa [R, Fintype.card_fin] using abs_card_inv_mul_dotProduct_le_one (ι := Fin N)
          (fun i => ((s.1 i : ℤ) : ℝ)) (fun i => ((s.2 i : ℤ) : ℝ))
          (fun i => Int.abs_units_cast_le_one _) fun i => Int.abs_units_cast_le_one _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (R s), sq_abs (R s)]
  rw [hibp, ← integral_const_mul]
  calc ∫ g, (N : ℝ)⁻¹ * ∫ s, (β * ((N : ℝ) / 2 * (((N : ℝ)⁻¹ * ((fun i => ((s.1 i : ℤ) : ℝ)) ⬝ᵥ
          fun i => ((s.1 i : ℤ) : ℝ))) ^ 2 - (N : ℝ)⁻¹)) - β * ((N : ℝ) / 2 *
          (R s ^ 2 - (N : ℝ)⁻¹)))
          ∂((Measure.count.tilted fun σ => y σ g + H σ).prod
            (Measure.count.tilted fun σ => y σ g + H σ)) ∂P
      _ = ∫ g, β / 2 * (1 - ∫ s, R s ^ 2 ∂((Measure.count.tilted fun σ => y σ g + H σ).prod
            (Measure.count.tilted fun σ => y σ g + H σ))) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun g => ?_)
        dsimp only
        rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hdiff), integral_const_mul,
          integral_sub (integrable_const _) Integrable.of_finite, integral_const]
        simp
      _ = _ := by
        rw [integral_const_mul, integral_sub (integrable_const _) hF, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        rfl

end SpinGlasses
