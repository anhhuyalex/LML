/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.TanhSecondMoment
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ReplicaSymmetryBreaking
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKRandomField
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBoundField
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.RandomFieldReplicaSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKFirstMoment

/-!
# Replica symmetry breaking beyond the de Almeida–Thouless line

Let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`, and let
`α = β² 𝔼 (1 - tanh² (β √q Z + h))²`. Toninelli proved that the limit of the mean free energy of the
Sherrington-Kirkpatrick model is smaller than the replica-symmetric value if `α > 1`. This file
contains the theorem for independent random fields with a finite first moment. With the formula for
`α ≤ 1` (`RandomFieldReplicaSymmetry.lean`), the limit is the replica-symmetric value if and only if
`α ≤ 1`. A constant field is the case of a point mass.

For `h = 0` the number `q = 0` is a solution, and `α = β²` there. At every solution `q > 0` the
inequality `α > 1` holds, for all `β`. The proof is an integration by parts:
`β² q 𝔼 (1 - tanh² X)² = 𝔼 X (tanh X - tanh³ X / 3) > 𝔼 tanh² X = q` for `X = β √q Z`.

## Main results

* `SpinGlasses.inv_mul_integral_log_sk_partition_random_field_le_parisiFunctionalOfLaw`: Guerra's
  bound for every number of spins.
* `SpinGlasses.exists_lt_forall_sk_free_energy_le_of_one_lt_almeidaThouless`: Toninelli's theorem,
  as a bound for every number of spins.
* `SpinGlasses.sSup_sk_free_energy_lt_of_one_lt_almeidaThouless`: the limit.
* `SpinGlasses.tendsto_sk_free_energy_random_field_iff`: replica symmetry holds if and only if
  `α ≤ 1`; `SpinGlasses.tendsto_sk_free_energy_rsFunctional_iff` is the case of a constant field.
* `SpinGlasses.tendsto_sk_free_energy_zero_field_iff`: the case `h = 0`.
* `SpinGlasses.one_lt_almeidaThouless_zero_field`: `α > 1` at the solutions `q > 0` for `h = 0`.
* `SpinGlasses.forall_le_integral_parisiFunctionalOfLaw_iff`: the point mass at `q` minimizes the
  mean of the Parisi functional over the law of the field if and only if `α ≤ 1`;
  `SpinGlasses.forall_rsFunctional_le_parisiFunctionalOfLaw_iff` is the case of a constant field.
* `SpinGlasses.parisiInfimum_sk_eq_iff`: for `h = 0` the point mass at `0` is a Parisi measure if
  and only if `β² ≤ 1`.

## References

* F. Toninelli, *About the Almeida-Thouless transition line in the Sherrington-Kirkpatrick
  mean-field spin glass model*, Europhys. Lett. 60, 2002.
* W.-K. Chen, *On the Almeida-Thouless transition line in the Sherrington-Kirkpatrick model with
  centered Gaussian external field*, arXiv:2103.04802.
* [M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II], Theorem 13.3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

variable {β h q : ℝ}

/-! ### The covariance function `β² x² / 2` -/

/-- The covariance function `ξ(x) = β² x² / 2` of the SK model: its derivative is `β² x`, and its
tangents lie below its graph. -/
private theorem sk_covariance_function_bounds (β : ℝ) :
    (∀ x, HasDerivAt (fun x : ℝ => β ^ 2 / 2 * x ^ 2) (β ^ 2 * x) x) ∧
      ∀ a b : ℝ, β ^ 2 / 2 * b ^ 2 + β ^ 2 * b * (a - b) ≤ β ^ 2 / 2 * a ^ 2 :=
  ⟨fun x => ((hasDerivAt_pow 2 x).const_mul (β ^ 2 / 2)).congr_deriv (by norm_num; ring),
    fun a b => by linarith [mul_nonneg (sq_nonneg β) (sq_nonneg (a - b))]⟩

/-- A mean over a centered Gaussian variable and an independent variable does not depend on the sign
of the coefficient of the Gaussian variable. -/
private theorem integral_comp_sqrt_sq_mul_prod (F : ℝ → ℝ) (β q : ℝ) (ν : Measure ℝ) [SFinite ν] :
    ∫ p : ℝ × ℝ, F (√(β ^ 2 * q) * p.2 + p.1) ∂(ν.prod (gaussianReal 0 1)) =
      ∫ p : ℝ × ℝ, F (β * √q * p.2 + p.1) ∂(ν.prod (gaussianReal 0 1)) := by
  have e : √(β ^ 2 * q) = |β * √q| := by
    rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg q)]
  rw [e]
  exact integral_prod_gaussianReal_abs_mul ν 1 (fun y x => F (x + y)) _

/-- The covariance of the pair field of the SK model in the difference form of Guerra's bound. -/
private theorem integral_sk_pair_field_self_sub_eq (β : ℝ) {N : ℕ} (hN : 0 < N)
    (σ τ : Fin N → ℤˣ) :
    ∫ g : FinPairs N → ℝ, ((√N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ))
            ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
      ∫ g : FinPairs N → ℝ, ((√N)⁻¹ * β *
        ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) * ((√N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((τ p.val.1 : ℤ) : ℝ) * ((τ p.val.2 : ℤ) : ℝ))
            ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) =
      N * (β ^ 2 / 2 * 1 ^ 2 - β ^ 2 / 2 *
        ((N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ 2) := by
  simp only [integral_sk_pair_field_mul_eq_overlap hN, dotProduct_units_cast_self,
    Fintype.card_fin, inv_mul_cancel₀ (Nat.cast_pos (α := ℝ).2 hN).ne']
  ring

/-- **Guerra's bound for the SK model with a random external field** (Talagrand, Theorem 14.4.3).
For every `N ≥ 1` and every law `μ` on `[0, 1]`, the mean free energy per spin is at most the mean
of the Parisi functional over the law `ν` of the field. -/
theorem inv_mul_integral_log_sk_partition_random_field_le_parisiFunctionalOfLaw (β : ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : Integrable (fun y => y) ν) {N : ℕ} (hN : 0 < N)
    (μ : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
    (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => ν).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
      ∫ y, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + y))) (fun x => β ^ 2 * x)
        (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ ∂ν := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  obtain ⟨-, ht⟩ := sk_covariance_function_bounds β
  simpa only [Fintype.card_fin] using inv_mul_integral_log_sum_exp_add_random_field_le
    (ξ := fun x => β ^ 2 / 2 * x ^ 2) (ξ' := fun x => β ^ 2 * x) (fun a _ b _ => ht a b) (by simp)
    (by fun_prop) (by fun_prop) (hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β))
    (integral_sk_pair_field_eq_zero N _)
    (by simpa only [Fintype.card_fin] using integral_sk_pair_field_self_sub_eq β hN) ν hν μ

/-! ### Toninelli's theorem -/

/-- **Toninelli's theorem for every number of spins and random fields.** Let the fields at the sites
be independent with a law `ν` that has a finite first moment. Let `q` be a solution of
`q = 𝔼 tanh² (β √q Z + h)` with `β² 𝔼 (1 - tanh² (β √q Z + h))² > 1`. Then the mean free energies
per spin of the SK model have an upper bound that is smaller than the replica-symmetric value, for
all numbers of spins. -/
theorem exists_lt_forall_sk_free_energy_le_of_one_lt_almeidaThouless {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable (fun y => y) ν)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : 1 < β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1))) :
    ∃ L < Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2,
      ∀ N : ℕ, 0 < N → (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => ν).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤ L := by
  obtain ⟨hd, ht⟩ := sk_covariance_function_bounds β
  obtain ⟨L, hL, h⟩ := exists_lt_forall_mean_free_energy_le_of_one_lt (a := β ^ 2) (q := q) hν
    (fun a _ b _ => ht a b) (by simp) (by fun_prop) (fun x _ => (hd x).hasDerivWithinAt)
    (((hasDerivAt_id q).const_mul (β ^ 2)).congr_deriv (mul_one _)).hasDerivWithinAt
    ((integral_comp_sqrt_sq_mul_prod (fun x => Real.tanh x ^ 2) β q ν).trans hfix)
    (hAT.trans_eq (congrArg _
      (integral_comp_sqrt_sq_mul_prod (fun x => (1 - Real.tanh x ^ 2) ^ 2) β q ν).symm))
    (fun N _ => hasGaussianLaw_sk_pair_field N ((√N)⁻¹ * β))
    (fun N _ => integral_sk_pair_field_eq_zero N _) fun _ => integral_sk_pair_field_self_sub_eq β
  refine ⟨L, hL.trans_eq ?_, h⟩
  rw [integral_comp_sqrt_sq_mul_prod (fun x => Real.log (Real.cosh x)) β q ν]
  ring

/-- **Toninelli's theorem for the limit of the free energy,** with random fields. The number on the
left is the limit by `tendsto_sk_free_energy_random_field`. -/
theorem sSup_sk_free_energy_lt_of_one_lt_almeidaThouless {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable (fun y => y) ν)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q)
    (hAT : 1 < β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1))) :
    sSup ((fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => ν).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) '' Ici 1) <
      Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2 := by
  obtain ⟨L, hL, h⟩ :=
    exists_lt_forall_sk_free_energy_le_of_one_lt_almeidaThouless hν hfix hAT
  exact (csSup_le (nonempty_Ici.image _) (forall_mem_image.2 fun N hN => h N hN)).trans_lt hL

/-! ### The equivalence -/

/-- **The SK model with a random field is replica symmetric exactly up to the de Almeida–Thouless
line.** Let the fields at the sites be independent with a law `ν` that has a finite first moment,
and let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`. The mean free energy converges to the
replica-symmetric value at `q` if and only if `β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. If `ν` is the
point mass at `0`, then the statement holds for every solution `q`. For all other laws, and for
`|β| ≤ 1`, the solution is unique by `existsUnique_fixedPoint_random_field`.

For centered Gaussian fields this is the theorem of Chen (arXiv:2103.04802). -/
theorem tendsto_sk_free_energy_random_field_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun y => y) ν)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ),
        Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
            ∑ i, ω.1 i * ((σ i : ℤ) : ℝ)))
        ∂((Measure.pi fun _ : Fin N => ν).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1))) atTop
      (𝓝 (Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2)) ↔
    β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) ≤ 1 := by
  refine ⟨fun hlim => not_lt.1 fun hAT => ?_,
    tendsto_sk_free_energy_random_field_of_almeidaThouless_le_one hν hfix⟩
  obtain ⟨L, hL, hle⟩ := exists_lt_forall_sk_free_energy_le_of_one_lt_almeidaThouless hν hfix hAT
  exact (le_of_tendsto hlim ((eventually_gt_atTop 0).mono hle)).not_gt hL

/-- **The point mass at `q` is a Parisi measure exactly up to the de Almeida–Thouless line,** for a
random field with a finite first moment. Let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`. The
replica-symmetric value at `q` is a lower bound of the mean of the Parisi functional over the law
`ν` of the field if and only if `β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. It is the value of this mean
at the point mass at `q`.

For laws with two atoms, the direction from right to left answers Talagrand's Research Problem
13.3.5. -/
theorem forall_le_integral_parisiFunctionalOfLaw_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable (fun y => y) ν)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q) :
    (∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(ν.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2 ≤
      ∫ y, parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + y))) (fun x => β ^ 2 * x)
        (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ ∂ν) ↔
    β ^ 2 * ∫ p : ℝ × ℝ, (1 - Real.tanh (β * √q * p.2 + p.1) ^ 2) ^ 2
      ∂(ν.prod (gaussianReal 0 1)) ≤ 1 := by
  refine ⟨fun hle => not_lt.1 fun hAT => ?_, fun hAT μ => ?_⟩
  · obtain ⟨hd, -⟩ := sk_covariance_function_bounds β
    obtain ⟨μ, hμ⟩ := exists_integral_parisiFunctionalOfLaw_log_cosh_lt (a := β ^ 2) (q := q) hν
      (fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy (sq_nonneg β)) (by simp) (by fun_prop)
      (fun x _ => (hd x).hasDerivWithinAt)
      (((hasDerivAt_id q).const_mul (β ^ 2)).congr_deriv (mul_one _)).hasDerivWithinAt
      ((integral_comp_sqrt_sq_mul_prod (fun x => Real.tanh x ^ 2) β q _).trans hfix)
      (hAT.trans_eq (congrArg _
        (integral_comp_sqrt_sq_mul_prod (fun x => (1 - Real.tanh x ^ 2) ^ 2) β q ν).symm))
    rw [integral_comp_sqrt_sq_mul_prod (fun x => Real.log (Real.cosh x))] at hμ
    refine (hle μ).not_gt (hμ.trans_eq ?_)
    ring
  · exact le_of_tendsto (tendsto_sk_free_energy_random_field_of_almeidaThouless_le_one hν hfix hAT)
      ((eventually_gt_atTop 0).mono fun N hN =>
        inv_mul_integral_log_sk_partition_random_field_le_parisiFunctionalOfLaw β _ hν hN μ)

/-! ### Constant fields -/

/-- **Toninelli's theorem for a constant field,** for every number of spins. -/
theorem exists_lt_rsFunctional_forall_sk_free_energy_le
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : 1 < β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1) :
    ∃ L < rsFunctional β h q, ∀ N : ℕ, 0 < N →
      (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ, Real.exp ((√N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
          h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤ L := by
  simpa only [integral_pi_dirac_prod_sk_free_energy, integral_dirac_prod, rsFunctional_def] using
    exists_lt_forall_sk_free_energy_le_of_one_lt_almeidaThouless (β := β) (q := q)
      (ν := Measure.dirac h) (integrable_dirac (by simp)) (by simpa only [integral_dirac_prod])
        (by simpa only [integral_dirac_prod])

/-- **The SK model is replica symmetric exactly up to the de Almeida–Thouless line.** Let `β` and
`h` be real numbers, and let `q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`. The mean free energy
converges to the replica-symmetric value at `q` if and only if
`β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. For `h = 0` the statement holds for every solution `q`. -/
theorem tendsto_sk_free_energy_rsFunctional_iff
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ))) ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (rsFunctional β h q)) ↔
    β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
  simpa only [integral_pi_dirac_prod_sk_free_energy, integral_dirac_prod, rsFunctional_def] using
    tendsto_sk_free_energy_random_field_iff (β := β) (q := q) (ν := Measure.dirac h)
      (integrable_dirac (by simp)) (by simpa only [integral_dirac_prod])

/-- **The point mass at `q` is a Parisi measure exactly up to the de Almeida–Thouless line.** Let
`q` be a solution of `q = 𝔼 tanh² (β √q Z + h)`. The replica-symmetric value at `q` is a lower bound
of the Parisi functional of the SK model with the field `h` if and only if
`β² 𝔼 (1 - tanh² (β √q Z + h))² ≤ 1`. It is the value of the functional at the point mass at `q`. -/
theorem forall_rsFunctional_le_parisiFunctionalOfLaw_iff
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q) :
    (∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), rsFunctional β h q ≤
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h))) (fun x => β ^ 2 * x)
        (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ) ↔
    β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 := by
  simpa only [integral_dirac_prod, integral_dirac, rsFunctional_def] using
    forall_le_integral_parisiFunctionalOfLaw_iff (β := β) (q := q) (ν := Measure.dirac h)
      (integrable_dirac (by simp)) (by simpa only [integral_dirac_prod])

/-! ### The case `h = 0` -/

/-- **The condition fails at every solution `q > 0` for `h = 0`:** if `q > 0` solves
`q = 𝔼 tanh² (β √q Z)`, then `β² 𝔼 (1 - tanh² (β √q Z))² > 1`, for all `β`. -/
theorem one_lt_almeidaThouless_zero_field (hq : 0 < q)
    (hfix : ∫ z, Real.tanh (β * √q * z) ^ 2 ∂gaussianReal 0 1 = q) :
    1 < β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
  have hβ : β ≠ 0 := by
    rintro rfl
    simp only [zero_mul, Real.tanh_zero, zero_pow two_ne_zero, integral_zero] at hfix
    exact hq.ne hfix
  have h := integral_tanh_sq_lt_sq_mul_integral (mul_ne_zero hβ (Real.sqrt_pos.2 hq).ne')
  rw [hfix, mul_pow, Real.sq_sqrt hq.le, mul_right_comm] at h
  exact (lt_mul_iff_one_lt_left hq).1 h

/-- **The SK model without a field:** the mean free energy converges to `log 2 + β² / 4` if and only
if `β² ≤ 1`. -/
theorem tendsto_sk_free_energy_zero_field_iff :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp ((√N)⁻¹ * β *
          ∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)))
            ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1))
      atTop (𝓝 (Real.log 2 + β ^ 2 / 4)) ↔ β ^ 2 ≤ 1 := by
  have h := tendsto_sk_free_energy_rsFunctional_iff (β := β) (h := 0) (q := 0) (by simp)
  simpa [rsFunctional_def] using h

/-- The minimum of the Parisi functional of the SK model without a field is attained. -/
theorem isLeast_parisiInfimum_sk (β : ℝ) :
    IsLeast (range fun μ : ProbabilityMeasure (Icc (0 : ℝ) 1) => parisiFunctionalOfLaw
      (fun x => Real.log (2 * Real.cosh x)) (fun x => β ^ 2 * x)
        (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) μ)
      (parisiInfimum (fun x => β ^ 2 * x) fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) :=
  isLeast_parisiInfimum (by fun_prop) (by fun_prop)
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (sq_nonneg β)) (by simp)

/-- **The point mass at `0` is a Parisi measure of the SK model without a field if and only if
`β² ≤ 1`:** the number `log 2 + β² / 4` is the value of the Parisi functional at this point mass. -/
theorem parisiInfimum_sk_eq_iff :
    parisiInfimum (fun x => β ^ 2 * x) (fun x => x * (β ^ 2 * x) - β ^ 2 / 2 * x ^ 2) =
      Real.log 2 + β ^ 2 / 4 ↔ β ^ 2 ≤ 1 := by
  have hzm : MonotoneOn (fun x => β ^ 2 * x) (Icc 0 1) := fun x _ y _ h =>
    mul_le_mul_of_nonneg_left h (sq_nonneg β)
  have hL := isLeast_parisiInfimum_sk β
  have h := forall_rsFunctional_le_parisiFunctionalOfLaw_iff (β := β) (h := 0) (q := 0) (by simp)
  have h0 := integral_parisiFunctionalOfLaw_log_cosh_dirac (ν := Measure.dirac 0)
    (ξ := fun x => β ^ 2 / 2 * x ^ 2) (integrable_dirac (by simp)) hzm (by simp) (by fun_prop)
      ⟨0, left_mem_Icc.2 zero_le_one⟩
  simp only [integral_dirac, integral_dirac_prod, add_zero, mul_zero, Real.sqrt_zero, zero_mul,
    Real.cosh_zero, Real.log_one, integral_zero] at h0
  simp only [rsFunctional_def, add_zero, mul_zero, Real.sqrt_zero, zero_mul, Real.cosh_zero,
    Real.log_one, integral_zero, Real.tanh_zero, sub_zero, one_pow, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_const, probReal_univ,
    smul_eq_mul] at h
  rw [← h]
  refine ⟨fun he μ => he ▸ hL.2 (mem_range_self μ), fun hle => le_antisymm ?_ ?_⟩
  · refine (hL.2 (mem_range_self (⟨Measure.dirac ⟨0, left_mem_Icc.2 zero_le_one⟩,
      inferInstance⟩ : ProbabilityMeasure (Icc (0 : ℝ) 1)))).trans
      (h0.le.trans_eq (by ring))
  · obtain ⟨μ, hμ⟩ := hL.1
    exact (hle μ).trans_eq hμ

end SpinGlasses
