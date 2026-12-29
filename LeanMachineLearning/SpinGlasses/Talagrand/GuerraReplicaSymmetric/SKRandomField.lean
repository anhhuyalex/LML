/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.GuerraToninelli
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.Subadditive
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The SK model with i.i.d. random external fields

Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Section 1.3.  After Eq. (1.61) the book
takes the Hamiltonian `(β/√N) ∑_{i<j} g_{ij} σ_i σ_j + ∑_i h_i σ_i`, where the `h_i` are independent
copies of a random variable `h`, independent of the couplings.  This file proves three results of
that section in this setting: Guerra's replica-symmetric bound (Theorem 1.3.7), the uniqueness of
the solution of Eq. (1.74) (Proposition 1.3.8), and the superadditivity and convergence of the free
energy of Guerra and Toninelli (Theorem 1.3.9).

The two theorems are first proved for a deterministic field `h : Fin N → ℝ` that depends on the
site, and then averaged over the field.  The law `μ` of `h` is any probability measure on `ℝ` with
a finite first moment; a Dirac measure gives the constant field.

## Main results

* `SpinGlasses.integral_log_sk_partition_site_field_le`: Guerra's bound for a deterministic field.
* `SpinGlasses.integral_log_sk_partition_random_field_le`: Theorem 1.3.7.
* `SpinGlasses.existsUnique_fixedPoint_random_field`: Proposition 1.3.8 with Eq. (1.74).
* `SpinGlasses.integral_log_sk_partition_site_field_add_le`: superadditivity for a deterministic
  field.
* `SpinGlasses.integral_log_sk_partition_random_field_add_le`: Theorem 1.3.9, Eq. (1.77).
* `SpinGlasses.tendsto_sk_free_energy_random_field`: Theorem 1.3.9, Eq. (1.78).

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Springer, 2011, Section 1.3.
* F. Guerra, F. L. Toninelli, *The thermodynamic limit in mean field spin glass models*,
  Comm. Math. Phys. 230, 2002.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Matrix Topology

namespace SpinGlasses

section SiteField

/-- The pair field of the SK model is a Gaussian field on the configurations. -/
theorem hasGaussianLaw_sk_pair_field (N : ℕ) (c : ℝ) :
    HasGaussianLaw (fun (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) =>
      c * ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
      (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  simpa only [dotProduct_const_pair_spin] using hasGaussianLaw_dotProduct_family
    fun (σ : Fin N → ℤˣ) (p : FinPairs N) => c * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)

/-- The pair field of the SK model is centered. -/
theorem integral_sk_pair_field_eq_zero (N : ℕ) (c : ℝ) (σ : Fin N → ℤˣ) :
    ∫ g : FinPairs N → ℝ,
      c * ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) = 0 := by
  simpa only [dotProduct_const_pair_spin] using integral_dotProduct_pi_gaussianReal
    fun p : FinPairs N => c * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)

/-- **The log-partition function of independent spins** in the field `a z_i + h_i` is the sum over
the sites of `log 2 + log cosh (a z_i + h_i)`. -/
theorem log_sum_exp_site_field {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (z h : ι → ℝ) :
    Real.log (∑ σ : ι → ℤˣ, Real.exp (a * ∑ i, z i * ((σ i : ℤ) : ℝ) +
      ∑ i, h i * ((σ i : ℤ) : ℝ))) =
      ∑ i, (Real.log 2 + Real.log (Real.cosh (a * z i + h i))) := by
  have hs (σ : ι → ℤˣ) : a * ∑ i, z i * ((σ i : ℤ) : ℝ) + ∑ i, h i * ((σ i : ℤ) : ℝ) =
      ∑ i, ((σ i : ℤ) : ℝ) * (a * z i + h i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hs, log_decoupled_partition_function_eq, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- **The expected log-partition function of independent spins**: for a field `a z_i + h_i` with
independent standard Gaussians `z_i`, it is the sum over the sites of `log 2 + 𝔼 log cosh`. -/
theorem integral_log_sum_exp_site_field {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ)
    (h : ι → ℝ) :
    ∫ z : ι → ℝ, Real.log (∑ σ : ι → ℤˣ, Real.exp (a * ∑ i, z i * ((σ i : ℤ) : ℝ) +
        ∑ i, h i * ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∑ i, (Real.log 2 + ∫ x, Real.log (Real.cosh (a * x + h i)) ∂(gaussianReal 0 1)) := by
  have hcoord : ∀ i : ι, Integrable (fun z : ι → ℝ => Real.log (Real.cosh (a * z i + h i)))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_log_cosh_affine_gaussianReal a (h i))
  simp_rw [log_sum_exp_site_field]
  refine (integral_finsetSum _ fun i _ => (integrable_const _).add (hcoord i)).trans ?_
  refine Finset.sum_congr rfl fun i _ => (integral_add (integrable_const _) (hcoord i)).trans ?_
  rw [integral_const, probReal_univ, one_smul]
  exact congrArg _ (integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
    (f := fun x => Real.log (Real.cosh (a * x + h i)))
    (integrable_log_cosh_affine_gaussianReal a (h i)).aestronglyMeasurable)

/-- **Guerra's bound for a field that depends on the site.**  For every `q ≥ 0` and every
`h : Fin N → ℝ`,
`𝔼 log Z_N ≤ ∑_i (log 2 + 𝔼 log cosh (β √q z + h_i)) + N (β²/4) (1 - q)²`.  The covariances of
the pair field and of the site field `β √q ∑_i z_i σ_i` are `(N β²/2)(R² - 1/N)` and `N β² q R`,
and `1 - R² - 2 q (1 - R) = (1 - q)² - (R - q)² ≤ (1 - q)²`. -/
theorem integral_log_sk_partition_site_field_le {N : ℕ} (hN : 0 < N) (β : ℝ) {q : ℝ}
    (hq : 0 ≤ q) (h : Fin N → ℝ) :
    ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, h i * ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      ∑ i, (Real.log 2 + ∫ x, Real.log (Real.cosh (β * √q * x + h i)) ∂(gaussianReal 0 1)) +
        N * (β ^ 2 / 4 * (1 - q) ^ 2) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hf : ∀ (σ : Fin N → ℤˣ) (z : Fin N → ℝ), β * √q * ∑ i, z i * ((σ i : ℤ) : ℝ) =
      (fun i => β * √q * ((σ i : ℤ) : ℝ)) ⬝ᵥ z := fun σ z => by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcov : ∀ σ τ : Fin N → ℤˣ, ∫ z : Fin N → ℝ, (β * √q * ∑ i, z i * ((σ i : ℤ) : ℝ)) *
      (β * √q * ∑ i, z i * ((τ i : ℤ) : ℝ)) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      N * (β ^ 2 * q) * ((N : ℝ)⁻¹ *
        ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) := fun σ τ => by
    refine (integral_decoupled_gaussian_field_mul β q hq (fun i => ((σ i : ℤ) : ℝ))
      fun i => ((τ i : ℤ) : ℝ)).trans ?_
    field_simp
  have key := integral_log_sum_exp_sub_le_half_of_covariance
    (Y := fun (σ : Fin N → ℤˣ) (g : FinPairs N → ℝ) => (√N)⁻¹ * β *
      ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
    (X := fun (σ : Fin N → ℤˣ) (z : Fin N → ℝ) => β * √q * ∑ i, z i * ((σ i : ℤ) : ℝ))
    (δ := N * β ^ 2 / 2 * (1 - q) ^ 2)
    (by simpa only [hf] using (hasGaussianLaw_dotProduct_family
      (fun (σ : Fin N → ℤˣ) (i : Fin N) => β * √q * ((σ i : ℤ) : ℝ))))
    (hasGaussianLaw_sk_pair_field N _)
    (fun σ => by simpa only [hf] using integral_dotProduct_pi_gaussianReal _)
    (integral_sk_pair_field_eq_zero N _) (fun σ τ => ?_)
    fun σ => ∑ i, h i * ((σ i : ℤ) : ℝ)
  · rw [integral_log_sum_exp_site_field] at key
    linarith
  · have h1 : (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = 1 :=
      inv_mul_units_dotProduct_self (by simp) hNr.ne' σ
    simp only [integral_sk_pair_field_mul_eq_overlap hN, hcov, h1]
    generalize (N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ)) = R
    have h0 : 0 ≤ (N : ℝ) * β ^ 2 / 2 * (R - q) ^ 2 := by positivity
    linarith

/-- **Superadditivity of the SK model with a field that depends on the site** (Guerra–Toninelli).
For `h : Fin (N + M) → ℝ`, the two subsystems have the restrictions of `h` to the first `N` and to
the last `M` sites. -/
theorem integral_log_sk_partition_site_field_add_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (β : ℝ)
    (h : Fin (N + M) → ℝ) :
    ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, h (Fin.castAdd M i) * ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) +
      ∫ g : FinPairs M → ℝ, Real.log (∑ σ : Fin M → ℤˣ, Real.exp ((√M)⁻¹ * β *
        ∑ p : FinPairs M, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, h (Fin.natAdd N i) * ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs M => gaussianReal 0 1) ≤
      ∫ g : FinPairs (N + M) → ℝ, Real.log (∑ σ : Fin (N + M) → ℤˣ,
        Real.exp ((√((N + M : ℕ) : ℝ))⁻¹ * β *
          ∑ p : FinPairs (N + M), g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, h i * ((σ i : ℤ) : ℝ)))
        ∂(Measure.pi fun _ : FinPairs (N + M) => gaussianReal 0 1) := by
  have hNM : 0 < N + M := add_pos hN hM
  have hself : ∀ {n : ℕ}, 0 < n → ∀ σ : Fin n → ℤˣ,
      (n : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ i : ℤ) : ℝ)) = 1 := fun hn σ => by
    rw [dotProduct_units_cast_self, Fintype.card_fin, inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne']
  refine (integral_log_sum_exp_add_le_of_covariance_sub_le
    ((hasGaussianLaw_sk_pair_field (N + M) ((√((N + M : ℕ) : ℝ))⁻¹ * β)).reindex
      (Fin.appendEquiv N M))
    (hasGaussianLaw_sk_pair_field N _) (hasGaussianLaw_sk_pair_field M _)
    (fun p => integral_sk_pair_field_eq_zero (N + M) _ _) (integral_sk_pair_field_eq_zero N _)
    (integral_sk_pair_field_eq_zero M _) (fun p q => ?_)
    (fun σ => ∑ i, h (Fin.castAdd M i) * ((σ i : ℤ) : ℝ))
    fun σ => ∑ i, h (Fin.natAdd N i) * ((σ i : ℤ) : ℝ)).trans_eq
    (integral_congr_ae (ae_of_all _ fun g => congrArg Real.log ?_))
  · have hconv := add_mul_apply_overlap_append_le (ξ := fun x => x ^ 2)
      (Even.convexOn_pow even_two |>.subset (Set.subset_univ _) (convex_Icc _ _)) hN hM p.1 q.1
      p.2 q.2
    have hβ := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ β ^ 2 / 2)
    simp only [integral_sk_pair_field_mul_eq_overlap hNM, integral_sk_pair_field_mul_eq_overlap hN,
      integral_sk_pair_field_mul_eq_overlap hM, hself hNM, hself hN, hself hM,
      Fin.appendEquiv_apply]
    have e : ∀ {n : ℕ}, 0 < n → ∀ x : ℝ,
        (n : ℝ) * β ^ 2 / 2 * (x - (n : ℝ)⁻¹) = β ^ 2 / 2 * (n * x) - β ^ 2 / 2 :=
        fun {n} hn x => by
      have : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
      field_simp
    simp only [e hNM, e hN, e hM]
    push_cast at hβ ⊢
    linarith
  · rw [← Equiv.sum_comp (Fin.appendEquiv N M)]
    refine Finset.sum_congr rfl fun p _ => congrArg Real.exp (congrArg _ ?_)
    simp [Fin.sum_univ_add]

end SiteField

section RandomField

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The log-partition function of the SK model is integrable over the couplings and an i.i.d.
integrable external field. -/
theorem integrable_log_sk_partition_random_field (hμ : Integrable (fun x => x) μ) (N : ℕ) (c : ℝ) :
    Integrable (fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) => Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (c * ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
        ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))))
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) :=
  integrable_log_sum_exp fun σ =>
    (((hasGaussianLaw_sk_pair_field N c).eval σ).integrable.comp_snd _).add
      ((integrable_sum_comp_eval fun i => hμ.mul_const ((σ i : ℤ) : ℝ)).comp_fst _)

/-- **Averaging the decoupled free energy over i.i.d. site fields.**  For fields `hᵢ` i.i.d. of law
`μ` with a finite first moment,
`𝔼 N⁻¹ ∑ᵢ (log 2 + 𝔼_z log cosh (a z + hᵢ)) = log 2 + 𝔼 log cosh (a z + h)`. -/
theorem integral_inv_mul_sum_log_cosh_site_field (hμ : Integrable (fun x => x) μ) {N : ℕ}
    (hN : 0 < N) (a : ℝ) :
    ∫ η : Fin N → ℝ, (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
        ∫ x, Real.log (Real.cosh (a * x + η i)) ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : Fin N => μ) =
      Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (a * p.2 + p.1))
        ∂(μ.prod (gaussianReal 0 1)) := by
  have hcosh := integrable_log_cosh_affine_prod (m := 0) (v := 1) hμ a
  have h1 : ∫ y, (Real.log 2 + ∫ x, Real.log (Real.cosh (a * x + y)) ∂(gaussianReal 0 1)) ∂μ =
      Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (a * p.2 + p.1))
        ∂(μ.prod (gaussianReal 0 1)) := by
    rw [integral_add (integrable_const _) hcosh.integral_prod_left, integral_prod _ hcosh]
    simp only [integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, integral_pi_sum_eval μ (fun y => Real.log 2 +
    ∫ x, Real.log (Real.cosh (a * x + y)) ∂(gaussianReal 0 1))
    ((integrable_const _).add hcosh.integral_prod_left), h1, Fintype.card_fin]
  exact inv_mul_cancel_left₀ (Nat.cast_pos.2 hN).ne' _

/-- **Guerra's replica-symmetric bound (Talagrand, Theorem 1.3.7) for i.i.d. external fields.**
For every `N ≥ 1`, `β` and `q ≥ 0`, and every law `μ` of the field with a finite first moment,
`p_N(β, h) ≤ log 2 + 𝔼 log cosh (β √q z + h) + (β²/4)(1 - q)²`, where `z` is a standard Gaussian
independent of `h`. -/
theorem integral_log_sk_partition_random_field_le (hμ : Integrable (fun x => x) μ) {N : ℕ}
    (hN : 0 < N) (β : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
      Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(μ.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hint := integrable_log_sk_partition_random_field μ hμ N ((√N)⁻¹ * β)
  have hsite : Integrable (fun h : Fin N → ℝ => (N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
      ∫ x, Real.log (Real.cosh (β * √q * x + h i)) ∂(gaussianReal 0 1)))
      (Measure.pi fun _ : Fin N => μ) :=
    (integrable_sum_comp_eval fun _ => (integrable_const _).add
      (integrable_log_cosh_affine_prod hμ _).integral_prod_left).const_mul _
  rw [integral_prod _ hint, ← integral_const_mul,
    ← integral_inv_mul_sum_log_cosh_site_field μ hμ hN]
  calc _ ≤ ∫ h : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i, (Real.log 2 +
          ∫ x, Real.log (Real.cosh (β * √q * x + h i)) ∂(gaussianReal 0 1)) +
            β ^ 2 / 4 * (1 - q) ^ 2) ∂(Measure.pi fun _ : Fin N => μ) :=
        integral_mono (hint.integral_prod_left.const_mul _) (hsite.add (integrable_const _))
          fun h => (mul_le_mul_of_nonneg_left (integral_log_sk_partition_site_field_le hN β hq h)
            (inv_nonneg.2 hNr.le)).trans_eq (by field_simp)
    _ = _ := by
        rw [integral_add hsite (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **The Guerra–Toninelli theorem (Talagrand, Theorem 1.3.9, Eq. (1.77)) for i.i.d. external
fields.**  With `N p_N(β, h) = 𝔼 log Z_N`, where the expectation is over the couplings and the
field, `N p_N + M p_M ≤ (N + M) p_{N+M}`. -/
theorem integral_log_sk_partition_random_field_add_le (hμ : Integrable (fun x => x) μ) {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) (β : ℝ) :
    ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) +
      ∫ ω : (Fin M → ℝ) × (FinPairs M → ℝ), Real.log (∑ σ : Fin M → ℤˣ, Real.exp ((√M)⁻¹ * β *
        ∑ p : FinPairs M, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
          ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin M => μ).prod
          (Measure.pi fun _ : FinPairs M => gaussianReal 0 1)) ≤
      ∫ ω : (Fin (N + M) → ℝ) × (FinPairs (N + M) → ℝ), Real.log (∑ σ : Fin (N + M) → ℤˣ,
        Real.exp ((√((N + M : ℕ) : ℝ))⁻¹ * β *
          ∑ p : FinPairs (N + M), ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin (N + M) => μ).prod
          (Measure.pi fun _ : FinPairs (N + M) => gaussianReal 0 1)) := by
  have hi := fun n : ℕ => integrable_log_sk_partition_random_field μ hμ n ((√n)⁻¹ * β)
  have hmN := measurePreserving_pi_comp_injective μ (Fin.castAdd_injective N M)
  have hmM := measurePreserving_pi_comp_injective μ (Fin.natAdd_injective M N)
  have hiN := (hi N).integral_prod_left
  have hiM := (hi M).integral_prod_left
  have eN := (integral_prod _ (hi N)).trans
    (hmN.integral_comp_of_aestronglyMeasurable hiN.aestronglyMeasurable).symm
  have eM := (integral_prod _ (hi M)).trans
    (hmM.integral_comp_of_aestronglyMeasurable hiM.aestronglyMeasurable).symm
  rw [eN, eM, integral_prod _ (hi (N + M))]
  refine (integral_add (hmN.integrable_comp_of_integrable hiN)
    (hmM.integrable_comp_of_integrable hiM)).symm.trans_le ?_
  exact integral_mono ((hmN.integrable_comp_of_integrable hiN).add
    (hmM.integrable_comp_of_integrable hiM)) (hi (N + M)).integral_prod_left
    fun h => integral_log_sk_partition_site_field_add_le hN hM β h

/-- **The thermodynamic limit of the SK model (Talagrand, Theorem 1.3.9, Eq. (1.78)) for i.i.d.
external fields.**  For every `β` and every law `μ` of the field with a finite first moment,
`p_N(β, h)` converges as `N → ∞`, to `sup_{N ≥ 1} p_N(β, h)`. -/
theorem tendsto_sk_free_energy_random_field (hμ : Integrable (fun x => x) μ) (β : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) atTop
      (𝓝 (sSup ((fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) '' Set.Ici 1))) := by
  simpa only [div_eq_inv_mul] using tendsto_div_atTop_sSup_of_superadditive
    (fun N M hN hM => integral_log_sk_partition_random_field_add_le μ hμ hN hM β)
    fun N hN => (inv_mul_le_iff₀ (Nat.cast_pos.2 hN)).1
      (integral_log_sk_partition_random_field_le μ hμ hN β le_rfl)

/-- The map `q ↦ 𝔼 tanh²(β √q z + h)` with a random `h` as an iterated integral. -/
private theorem integral_tanh_sq_prod_eq (w : ℝ) :
    ∫ p : ℝ × ℝ, Real.tanh (w * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) =
      ∫ y, ∫ z, Real.tanh (w * z + y) ^ 2 ∂(gaussianReal 0 1) ∂μ :=
  integral_prod _ (integrable_tanh_sq (fun p : ℝ × ℝ => w * p.2 + p.1) (by fun_prop))

/-- **Proposition 1.3.8 (Latała–Guerra) for a random external field.**  If `β ≠ 0` or `h` is not
almost surely zero, then `x ↦ 𝔼 tanh²(β √x z + h) / x` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_fixedPointMap_random_field_div {β : ℝ} (hβμ : β ≠ 0 ∨ ¬ ∀ᵐ y ∂μ, y = 0) :
    StrictAntiOn (fun x : ℝ => (∫ p : ℝ × ℝ, Real.tanh (β * √x * p.2 + p.1) ^ 2
      ∂(μ.prod (gaussianReal 0 1))) / x) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hi : ∀ w : ℝ, Integrable (fun y => ∫ z, Real.tanh (w * z + y) ^ 2 ∂(gaussianReal 0 1)) μ :=
    fun w => (integrable_tanh_sq (fun p : ℝ × ℝ => w * p.2 + p.1) (by fun_prop)).integral_prod_left
  have hlt (y : ℝ) (hy : β ≠ 0 ∨ y ≠ 0) :
      (∫ z, Real.tanh (β * √b * z + y) ^ 2 ∂(gaussianReal 0 1)) / b <
        (∫ z, Real.tanh (β * √a * z + y) ^ 2 ∂(gaussianReal 0 1)) / a :=
    strictAntiOn_fixedPointMap_div hy ha hb hab
  dsimp only
  rw [integral_tanh_sq_prod_eq, integral_tanh_sq_prod_eq, ← integral_div, ← integral_div]
  have hle : ∀ y : ℝ, (∫ z, Real.tanh (β * √b * z + y) ^ 2 ∂(gaussianReal 0 1)) / b ≤
      (∫ z, Real.tanh (β * √a * z + y) ^ 2 ∂(gaussianReal 0 1)) / a := fun y => by
    by_cases h : β ≠ 0 ∨ y ≠ 0
    · exact (hlt y h).le
    · obtain ⟨rfl, rfl⟩ : β = 0 ∧ y = 0 := by simpa [not_or] using h
      simp
  have hib := (hi (β * √b)).div_const b
  have hia := (hi (β * √a)).div_const a
  refine (integral_mono hib hia hle).lt_of_ne fun he => ?_
  have h0 : ∀ᵐ y ∂μ, ¬ (β ≠ 0 ∨ y ≠ 0) :=
    ((integral_eq_iff_of_ae_le hib hia (ae_of_all _ hle)).1 he).mono fun y hy h => (hlt y h).ne hy
  obtain hβ | hμ0 := hβμ
  · obtain ⟨y, hy⟩ := h0.exists
    exact hy (.inl hβ)
  · exact hμ0 (h0.mono fun y hy => not_not.1 fun h => hy (.inr h))

/-- **Existence and uniqueness for Eq. (1.74) (Proposition 1.3.8) for a random external field.**  If
`|β| ≤ 1` or `h` is not almost surely zero, there is exactly one `q ∈ [0, 1]` with
`q = 𝔼 tanh²(β √q z + h)`. -/
theorem existsUnique_fixedPoint_random_field {β : ℝ} (hβμ : |β| ≤ 1 ∨ ¬ ∀ᵐ y ∂μ, y = 0) :
    ∃! q : ℝ, q ∈ Set.Icc (0 : ℝ) 1 ∧
      ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q := by
  by_cases hμ0 : ∀ᵐ y ∂μ, y = 0
  · have h0 (w : ℝ) : ∫ p : ℝ × ℝ, Real.tanh (w * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) =
        ∫ z, Real.tanh (w * z + 0) ^ 2 ∂(gaussianReal 0 1) := by
      have h : ∫ y, ∫ z, Real.tanh (w * z + y) ^ 2 ∂(gaussianReal 0 1) ∂μ =
          ∫ _y, ∫ z, Real.tanh (w * z + 0) ^ 2 ∂(gaussianReal 0 1) ∂μ :=
        integral_congr_ae (hμ0.mono fun y hy => by simp only [hy])
      rw [integral_tanh_sq_prod_eq, h]
      simp
    simpa only [h0] using
      existsUnique_fixedPoint (h := 0) (.inl (hβμ.resolve_right (not_not.2 hμ0)))
  have hb : ∀ (w : ℝ) (p : ℝ × ℝ), ‖Real.tanh (w * p.2 + p.1) ^ 2‖ ≤ 1 := fun w p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (Real.tanh_sq_lt_one _).le
  have hcont : Continuous fun q : ℝ => ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2
      ∂(μ.prod (gaussianReal 0 1)) :=
    continuous_of_dominated (fun q => by fun_prop) (fun q => ae_of_all _ fun p => hb _ p)
      (integrable_const 1) (ae_of_all _ fun p => by fun_prop)
  obtain ⟨q, hq, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hcont.continuousOn zero_le_one
    fun q _ => ⟨integral_nonneg fun p => sq_nonneg _, by
      simpa using integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _)
        (integrable_const (1 : ℝ)) (ae_of_all (μ.prod (gaussianReal 0 1)) fun p =>
          (Real.tanh_sq_lt_one (β * √q * p.2 + p.1)).le)⟩
  have hpos : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∫ p : ℝ × ℝ, Real.tanh (β * √r * p.2 + p.1) ^ 2
      ∂(μ.prod (gaussianReal 0 1)) = r → 0 < r := fun r hr h => by
    refine hr.1.lt_of_ne fun h0 => hμ0 ?_
    rw [← h0, integral_tanh_sq_prod_eq] at h
    simp only [Real.sqrt_zero, mul_zero, zero_mul, zero_add, integral_const, probReal_univ,
      one_smul] at h
    have := (integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)
      (integrable_tanh_sq (fun y => y) aemeasurable_id)).1 h
    exact this.mono fun y hy => Real.tanh_injective
      ((pow_eq_zero_iff two_ne_zero |>.1 hy).trans Real.tanh_zero.symm)
  refine ⟨q, ⟨hq, hfix⟩, fun r hr => ?_⟩
  refine (strictAntiOn_fixedPointMap_random_field_div μ (β := β) (.inr hμ0)).injOn
    (hpos r hr.1 hr.2) (hpos q hq hfix) ?_
  exact (congrArg (· / r) hr.2).trans ((div_self (hpos r hr.1 hr.2).ne').trans
    ((div_self (hpos q hq hfix).ne').symm.trans (congrArg (· / q) hfix.eq.symm)))

end RandomField

end SpinGlasses
