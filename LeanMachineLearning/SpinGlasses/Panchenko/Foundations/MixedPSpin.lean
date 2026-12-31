/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.PowerSeries
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.WeightedSquares
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductTensor
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeries
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeriesLaw
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.Foundations.FreeEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
public import Mathlib.Analysis.SpecificLimits.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram

/-!
# Pure and mixed `p`-spin models

The pure `p`-spin Hamiltonian ([Panchenko, 2013, Eq. (1.13)]) is
`H_{N,p}(σ) = N^{-(p-1)/2} ∑_{i₁,…,i_p} g_{i₁…i_p} σ_{i₁} ⋯ σ_{i_p}` with i.i.d. standard Gaussian
disorder `g : (Fin p → ι) → ℝ`, and the mixed `p`-spin Hamiltonian is the series
`H_N(σ) = ∑ₚ β_p H_{N,p}(σ)` ([Panchenko, 2013, Eq. (1.14)]) with independent disorders
`g p : (Fin p → ι) → ℝ`.  Both are *Gaussian linear forms* of the disorder, so the covariance
`𝔼[H_N(σ¹) H_N(σ²)] = N ξ(R(σ¹, σ²))` with `ξ(x) = ∑ₚ β_p² x^p` is the diagonal covariance of the
Gaussian series of `ForMathlib/Probability/Distributions/Gaussian/GaussianSeries.lean`, evaluated
with `∑_{i : Fin p → ι} ∏ₖ σ¹(iₖ) σ²(iₖ) = (σ¹ ⬝ᵥ σ²)^p`.

No definition is introduced (`purePSpinHamiltonian`, `xiCovarianceFunction`,
`mixedPSpinHamiltonian`, `mixedPartitionFunction` and `mixedFreeEnergy` of the original sketch are
written out; the Hamiltonian is passed through its defining equation `hH`).  The probabilistic facts
are stated for any family of configurations `v : S → ι → ℝ` and need only `‖v s‖² ≤ N`.  This
contains the hypercube (`v σ i = σ i`, where `‖v σ‖² = N`), the cube `[-1, 1]^N` and the sphere of
radius `√N` of the spherical models.  The free-energy
statements of Milestones 3–5 apply to the mixed model as soon as measurability and integrability of
the coordinates `G ↦ H_N(G, σ)` are known: they are proved here
(`SpinGlasses.mixedPSpin_measurable`, `SpinGlasses.mixedPSpin_integrable`).

## Main declarations

* `SpinGlasses.integral_purePSpin_mul_purePSpin`: `𝔼[H_{N,p}(σ¹) H_{N,p}(σ²)] = N R(σ¹, σ²)^p`.
* `SpinGlasses.summable_abs_of_summable_two_pow_mul_sq`: Panchenko's condition `∑ 2^p β_p² < ∞`
  implies `∑ |β_p| < ∞`, which gives the convergence of `ξ` on `[-1, 1]`.
* `SpinGlasses.integral_mixedPSpin_mul_mixedPSpin`: `𝔼[H_N(σ¹) H_N(σ²)] = N ξ(R(σ¹, σ²))`.
* `SpinGlasses.mixedPSpin_hasGaussianLaw`: `H_N` is a Gaussian process.
* `SpinGlasses.mixedPSpin_hasGaussianLaw_and_covariance`: these facts for `N` Ising spins.
* `SpinGlasses.mixedPSpin_smooth_approximation_error_bound`,
  `SpinGlasses.mixedPSpin_hasDerivAt_free_energy`: the mixed free energy, via Milestones 3 and 5.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

section Pure

variable {ι : Type*} [Fintype ι]

/-- The `p`-spin form with coefficient `c` is a linear form of the disorder, with coefficient
vector `idx ↦ c * ∏ₖ σ(idxₖ)`. -/
private lemma mul_sum_mul_prod_eq_dotProduct {p : ℕ} (c : ℝ) (σ : ι → ℝ) (g : (Fin p → ι) → ℝ) :
    c * ∑ idx, g idx * ∏ k, σ (idx k) = (fun idx : Fin p → ι => c * ∏ k, σ (idx k)) ⬝ᵥ g := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ => by ring

/-- The coefficient vector of the pure `p`-spin Hamiltonian in the disorder:
`H_{N,p}(σ) = u ⬝ᵥ g` with `u i = N^{-(p-1)/2} ∏ₖ σ(iₖ)`.  Its Gram matrix is
`u(σ) ⬝ᵥ u(τ) = N (N⁻¹ σ ⬝ᵥ τ)^p` for `p ≥ 1`. -/
theorem pureCoeff_dotProduct_pureCoeff [Nonempty ι] {p : ℕ} (hp : 1 ≤ p) (σ τ : ι → ℝ) :
    (fun idx : Fin p → ι => (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∏ k, σ (idx k)) ⬝ᵥ
        (fun idx : Fin p → ι => (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∏ k, τ (idx k)) =
      Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ)) ^ p := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) =
      ((Fintype.card ι : ℝ)⁻¹) ^ (p - 1) := by
    rw [← mul_pow, Real.inv_sqrt_mul_self hN.le]
  have h := dotProduct_prod_prod_eq_pow (κ := Fin p) σ τ
  rw [Fintype.card_fin] at h
  simp only [← smul_eq_mul, ← Pi.smul_def, smul_dotProduct, dotProduct_smul]
  simp only [h, smul_eq_mul]
  rw [← mul_assoc, hc]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel, mul_pow, pow_succ, inv_pow]
  field_simp

/-- **Covariance of the pure `p`-spin Hamiltonian** ([Panchenko, 2013, Eq. (1.13)]): for
`H_{N,p}(σ) = N^{-(p-1)/2} ∑_{i} g_i ∏ₖ σ(iₖ)` with i.i.d. standard Gaussian `g`,
`𝔼[H_{N,p}(σ) H_{N,p}(τ)] = N (N⁻¹ σ ⬝ τ)^p`. -/
theorem integral_purePSpin_mul_purePSpin [Nonempty ι] {p : ℕ} (hp : 1 ≤ p) (σ τ : ι → ℝ) :
    ∫ g : (Fin p → ι) → ℝ,
        ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∑ idx, g idx * ∏ k, σ (idx k)) *
          ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∑ idx, g idx * ∏ k, τ (idx k))
        ∂(Measure.pi fun _ : Fin p → ι => gaussianReal 0 1) =
      Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ)) ^ p := by
  rw [← pureCoeff_dotProduct_pureCoeff hp, ← integral_dotProduct_mul_dotProduct_pi_gaussianReal]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  beta_reduce
  rw [mul_sum_mul_prod_eq_dotProduct, mul_sum_mul_prod_eq_dotProduct]

/-- **The `p`-spin model becomes the random energy model as `p → ∞`** (Krzakala--Zdeborová,
Exercise 15.1): for finitely many configurations with `σ ⬝ᵥ σ = N` and `|σ ⬝ᵥ τ| < N` for
distinct `σ`, `τ`, the energies converge in law to independent centered Gaussians of variance
`N`. On the hypercube the condition excludes `τ = -σ`, for which
`H_{N,p}(τ) = (-1)^p H_{N,p}(σ)`. -/
theorem tendsto_integral_purePSpin [Nonempty ι] {A E : Type*} [Fintype A] [DecidableEq A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : A → ι → ℝ}
    (hself : ∀ a, σ a ⬝ᵥ σ a = Fintype.card ι)
    (hne : Pairwise fun a b => |σ a ⬝ᵥ σ b| < Fintype.card ι)
    (F : BoundedContinuousFunction (EuclideanSpace ℝ A) E) :
    Filter.Tendsto (fun p : ℕ => ∫ g : (Fin p → ι) → ℝ,
        F (WithLp.toLp 2 fun a =>
          (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∑ idx, g idx * ∏ k, σ a (idx k))
        ∂(Measure.pi fun _ : Fin p → ι => gaussianReal 0 1)) Filter.atTop
      (nhds (∫ x, F x ∂(multivariateGaussian 0
        (Matrix.diagonal fun _ : A => (Fintype.card ι : ℝ))))) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h := tendsto_integral_dotProduct_pi_gaussianReal (l := Filter.atTop)
    (K := fun p => Fin p → ι)
    (a := fun p a idx => (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∏ k, σ a (idx k))
    (S := Matrix.diagonal fun _ : A => (Fintype.card ι : ℝ))
    (Matrix.PosSemidef.diagonal fun _ => hN.le) ?_ F
  · simpa only [mul_sum_mul_prod_eq_dotProduct] using h
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  have hcov : (fun p : ℕ => Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * (σ a ⬝ᵥ σ b)) ^ p)
      =ᶠ[Filter.atTop] fun p => Matrix.of (fun r s =>
        (fun idx : Fin p → ι => (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∏ k, σ r (idx k)) ⬝ᵥ
          fun idx => (Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) * ∏ k, σ s (idx k)) a b := by
    filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    exact (pureCoeff_dotProduct_pureCoeff hp _ _).symm
  refine Filter.Tendsto.congr' hcov ?_
  rcases eq_or_ne a b with rfl | hab
  · simp [hself, hN.ne']
  have hlt : |(Fintype.card ι : ℝ)⁻¹ * (σ a ⬝ᵥ σ b)| < 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hN, inv_mul_lt_one₀ hN]
    exact hne hab
  simpa [hab] using
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).const_mul (Fintype.card ι : ℝ)

end Pure

section Summability

variable {β : ℕ → ℝ}

/-- Panchenko's decay condition `∑ₚ 2^p β_p² < ∞` implies `∑ₚ |β_p| < ∞`, since
`|β_p| ≤ (2^p β_p² + 2^{-p}) / 2`. -/
theorem summable_abs_of_summable_two_pow_mul_sq (hβ : Summable fun p => (2 : ℝ) ^ p * β p ^ 2) :
    Summable fun p => |β p| :=
  .abs_of_mul_sq (u := fun p => 2 ^ p) (fun _ => by positivity)
    (by simpa [inv_pow] using summable_geometric_two) hβ

end Summability

section Mixed

variable {ι : Type*} [Fintype ι] [Nonempty ι] {β : ℕ → ℝ}

local notation "gaussianDisorder" =>
  Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1

/-- The Gram matrix of the coefficient vectors:
`⟨a_p(σ), a_p(τ)⟩ = β_p² N (N⁻¹ σ ⬝ τ)^p`, using `β₀ = 0` for `p = 0`. -/
private lemma mixedCoeff_dotProduct (hβ0 : β 0 = 0) (p : ℕ) (σ τ : ι → ℝ) :
    (fun idx : Fin p → ι => β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
        ∏ k, σ (idx k))) ⬝ᵥ
      (fun idx : Fin p → ι => β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
        ∏ k, τ (idx k))) =
      β p ^ 2 * (Fintype.card ι * ((Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ τ)) ^ p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [hβ0]
  · rw [← pureCoeff_dotProduct_pureCoeff hp σ τ]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => by ring

/-- The coefficient vectors are summable in `ℓ²`: `‖a_p(σ)‖ ≤ |β_p| √N` for `‖σ‖² ≤ N`. -/
private lemma summable_sqrt_mixedCoeff (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|)
    {σ : ι → ℝ} (hσ : σ ⬝ᵥ σ ≤ Fintype.card ι) :
    Summable fun p => Real.sqrt
      ((fun idx : Fin p → ι => β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
        ∏ k, σ (idx k))) ⬝ᵥ
      (fun idx : Fin p → ι => β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
        ∏ k, σ (idx k)))) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hR0 : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ σ) :=
    mul_nonneg (inv_nonneg.2 hN.le) (Finset.sum_nonneg fun i _ => mul_self_nonneg (σ i))
  have hR1 : (Fintype.card ι : ℝ)⁻¹ * (σ ⬝ᵥ σ) ≤ 1 :=
    (le_abs_self _).trans (abs_inv_mul_dotProduct_le_one_of_dotProduct_self_le σ σ hσ hσ)
  refine Summable.of_nonneg_of_le (fun p => Real.sqrt_nonneg _) (fun p => ?_)
    (hβ.mul_right (Real.sqrt (Fintype.card ι)))
  rw [mixedCoeff_dotProduct hβ0]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow |β p|, sq_abs, Real.sq_sqrt hN.le]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hN.le (pow_le_one₀ hR0 hR1))
    (sq_nonneg _)

variable {S : Type*} (v : S → ι → ℝ) (H : (∀ p : ℕ, (Fin p → ι) → ℝ) → S → ℝ)
  (hH : ∀ g s, H g s = ∑' p, β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
    ∑ idx, g p idx * ∏ k, v s (idx k)))

include hH

omit [Nonempty ι] in
private lemma mixedPSpin_eq_tsum (g : ∀ p : ℕ, (Fin p → ι) → ℝ) (s : S) :
    H g s = ∑' p, (fun idx : Fin p → ι => β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
      ∏ k, v s (idx k))) ⬝ᵥ g p := by
  rw [hH]
  refine tsum_congr fun p => ?_
  simp only [← mul_assoc (β p)]
  exact mul_sum_mul_prod_eq_dotProduct _ _ _

omit [Nonempty ι] in
/-- **The mixed `p`-spin Hamiltonian is measurable in the disorder.** -/
theorem mixedPSpin_measurable (s : S) : Measurable fun g => H g s := by
  simp only [mixedPSpin_eq_tsum v H hH]
  exact measurable_tsum_dotProduct _

/-- **The mixed `p`-spin Hamiltonian is integrable in the disorder** at every configuration `v s`
with `‖v s‖² ≤ N`, when `∑ₚ |β_p| < ∞` and `β₀ = 0`. -/
theorem mixedPSpin_integrable (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|) {s : S}
    (hs : v s ⬝ᵥ v s ≤ Fintype.card ι) : Integrable (fun g => H g s) gaussianDisorder := by
  simp only [mixedPSpin_eq_tsum v H hH]
  exact integrable_tsum_dotProduct (summable_sqrt_mixedCoeff hβ0 hβ hs)

/-- The mixed `p`-spin Hamiltonian is centered. -/
theorem integral_mixedPSpin_eq_zero (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|) {s : S}
    (hs : v s ⬝ᵥ v s ≤ Fintype.card ι) : ∫ g, H g s ∂gaussianDisorder = 0 := by
  simp only [mixedPSpin_eq_tsum v H hH]
  exact integral_tsum_dotProduct_eq_zero (summable_sqrt_mixedCoeff hβ0 hβ hs)

/-- **Covariance of the mixed `p`-spin Hamiltonian** ([Panchenko, 2013, Eq. (1.14)]): for
`H_N(s) = ∑ₚ β_p N^{-(p-1)/2} ∑_{i} g_{p,i} ∏ₖ (v s)(iₖ)` with independent standard Gaussian
disorders, `∑ₚ |β_p| < ∞`, `β₀ = 0` and `‖v s‖², ‖v t‖² ≤ N`,
`𝔼[H_N(s) H_N(t)] = N ξ(N⁻¹ v s ⬝ v t)` with `ξ(x) = ∑ₚ β_p² x^p`. -/
theorem integral_mixedPSpin_mul_mixedPSpin (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|)
    {s t : S} (hs : v s ⬝ᵥ v s ≤ Fintype.card ι) (ht : v t ⬝ᵥ v t ≤ Fintype.card ι) :
    ∫ g, H g s * H g t ∂gaussianDisorder =
      Fintype.card ι * ∑' p, β p ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * (v s ⬝ᵥ v t)) ^ p := by
  simp only [mixedPSpin_eq_tsum v H hH]
  rw [integral_tsum_dotProduct_mul_tsum_dotProduct (summable_sqrt_mixedCoeff hβ0 hβ hs)
    (summable_sqrt_mixedCoeff hβ0 hβ ht), ← tsum_mul_left]
  exact tsum_congr fun p => by rw [mixedCoeff_dotProduct hβ0]; ring

/-- **The mixed `p`-spin Hamiltonian is a Gaussian process:** on a finite family of configurations
`v s` with `‖v s‖² ≤ N` the vector `(H_N(s))_s` has a Gaussian law, since each `H_N(s)` is a
Gaussian series of the independent Gaussian disorders
(`ProbabilityTheory.hasGaussianLaw_tsum_dotProduct`). -/
theorem mixedPSpin_hasGaussianLaw [Finite S] (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|)
    (hv : ∀ s, v s ⬝ᵥ v s ≤ Fintype.card ι) :
    HasGaussianLaw (fun g (s : S) => H g s) gaussianDisorder := by
  simp only [mixedPSpin_eq_tsum v H hH]
  exact hasGaussianLaw_tsum_dotProduct (ρ := fun p => Fin p → ι) (S := S)
    fun s => summable_sqrt_mixedCoeff hβ0 hβ (hv s)

end Mixed

section FreeEnergy

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {β : ℕ → ℝ}

local notation "gaussianDisorder" =>
  Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → ι => gaussianReal 0 1

variable (H : (∀ p : ℕ, (Fin p → ι) → ℝ) → (ι → ℤˣ) → ℝ)
  (hH : ∀ g σ, H g σ = ∑' p, β p * ((Real.sqrt (Fintype.card ι))⁻¹ ^ (p - 1) *
    ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ)))
  (hβ0 : β 0 = 0) (hβ : Summable fun p => |β p|) {t : ℝ}

include hH hβ0 hβ

/-- **Smooth approximation for the mixed `p`-spin model** ([Panchenko, 2013, Eq. (1.7)]): for
`t > 0`, `|(N t)⁻¹ 𝔼 log Z_N(t) - N⁻¹ 𝔼 max_σ H_N(σ)| ≤ log 2 / t`.  This is
`smooth_approximation_error_bound` once integrability of the coordinates is known
(`mixedPSpin_integrable`). -/
theorem mixedPSpin_smooth_approximation_error_bound (ht : 0 < t) :
    |((Fintype.card ι : ℝ) * t)⁻¹ * ∫ g, Real.log (∑ σ, Real.exp (t * H g σ)) ∂gaussianDisorder -
        (Fintype.card ι : ℝ)⁻¹ * ∫ g, (H g).max ∂gaussianDisorder| ≤ Real.log 2 / t :=
  smooth_approximation_error_bound ht fun σ => mixedPSpin_integrable
    (fun (σ : ι → ℤˣ) i => ((σ i : ℤ) : ℝ)) H hH hβ0 hβ (dotProduct_units_cast_self σ).le

/-- **Temperature derivative of the mixed `p`-spin free energy:** at every `t`,
`(d/dt) N⁻¹ 𝔼 log Z_N(t) = N⁻¹ 𝔼 ⟨H_N⟩_t`, where `⟨·⟩_t` is the Gibbs average
(`hasDerivAt_integral_log_sum_exp`). -/
theorem mixedPSpin_hasDerivAt_free_energy :
    HasDerivAt (fun s => (Fintype.card ι : ℝ)⁻¹ *
        ∫ g, Real.log (∑ σ, Real.exp (s * H g σ)) ∂gaussianDisorder)
      ((Fintype.card ι : ℝ)⁻¹ * ∫ g, ∫ σ, H g σ ∂(Measure.count.tilted fun σ => t * H g σ)
        ∂gaussianDisorder) t :=
  (hasDerivAt_integral_log_sum_exp (β := t) fun σ => mixedPSpin_integrable
    (fun (σ : ι → ℤˣ) i => ((σ i : ℤ) : ℝ)) H hH hβ0 hβ
    (dotProduct_units_cast_self σ).le).const_mul _

end FreeEnergy

section Covariance

/-- **The law of the mixed `p`-spin Hamiltonian on `N ≥ 1` Ising spins** (Panchenko, Eqs. (1.14),
(3.3)): it is a centered Gaussian vector with the covariance `N ξ(R(σ, τ))`, where
`ξ(x) = ∑ₚ β_p² x^p` and `R` is the overlap. The theorems about the limit `N → ∞` use only these
three facts. -/
theorem mixedPSpin_hasGaussianLaw_and_covariance {N : ℕ} (hN : 0 < N) {β : ℕ → ℝ} (hβ0 : β 0 = 0)
    (hβ : Summable fun p => |β p|) {H : (∀ p : ℕ, (Fin p → Fin N) → ℝ) → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ g σ, H g σ = ∑' p, β p * ((Real.sqrt N)⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ))) {μ : Measure (∀ p : ℕ, (Fin p → Fin N) → ℝ)}
    (hμ : μ = Measure.infinitePi fun p : ℕ => Measure.pi fun _ : Fin p → Fin N =>
      gaussianReal 0 1) :
    HasGaussianLaw (fun g σ => H g σ) μ ∧ (∀ σ, ∫ g, H g σ ∂μ = 0) ∧
      ∀ σ τ, ∫ g, H g σ * H g τ ∂μ = N * ∑' p, β p ^ 2 *
        ((N : ℝ)⁻¹ * ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((τ i : ℤ) : ℝ))) ^ p := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hH' : ∀ g σ, H g σ = ∑' p, β p * ((Real.sqrt (Fintype.card (Fin N)))⁻¹ ^ (p - 1) *
      ∑ idx, g p idx * ∏ k, ((σ (idx k) : ℤ) : ℝ)) := by simpa only [Fintype.card_fin] using hH
  have hσ := fun σ : Fin N → ℤˣ => (dotProduct_units_cast_self σ).le
  rw [hμ]
  exact ⟨mixedPSpin_hasGaussianLaw (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) H hH' hβ0 hβ hσ,
    fun σ => integral_mixedPSpin_eq_zero (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) H hH' hβ0 hβ
      (hσ σ), fun σ τ => by
    simpa only [Fintype.card_fin] using integral_mixedPSpin_mul_mixedPSpin
      (fun (σ : Fin N → ℤˣ) i => ((σ i : ℤ) : ℝ)) H hH' hβ0 hβ (hσ σ) (hσ τ)⟩

end Covariance

end SpinGlasses
