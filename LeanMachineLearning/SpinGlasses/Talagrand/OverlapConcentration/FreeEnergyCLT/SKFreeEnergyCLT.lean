/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.FreeEnergyCLT.SKCenteredPathODE
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentODEInduction
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumExpansion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKFixedPointRS
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import Mathlib.Probability.Distributions.Gaussian.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCosh
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The central limit theorem for the free energy (Talagrand, Theorem 1.4.11)

For `β² < 1/4`, a deterministic field `h`, and `q` the fixed point of the replica-symmetric
equation, the normalized free energy `A_N = N⁻¹ log Z_N(β, h)` of the SK model satisfies, for each
`k`, with `a(k)` the `k`-th moment of a standard Gaussian,
`𝔼 (A_N - SK(β, h))^k = N^{-k/2} a(k) b^{⌊k/2⌋} + O(N^{-(k+1)/2})`,
where `b = 𝔼 (log cosh Y)² - (𝔼 log cosh Y)² - β² q² / 2` and `Y = β √q z + h`.

The proof assembles: the differential equation of the centered moments along the smart path with
remainder `O(N^{-(m+1)/2})` (`exists_sk_centered_path_ode`, which uses Lemma 1.4.12, Theorem 1.4.10
along the path and the fourth overlap moment); the quantitative moment expansion of an i.i.d.
centered sum at the decoupled endpoint (`abs_integral_pow_avg_sub_le`, Eq. (1.122)); and the
induction on the degree (`Real.clt_induction`, ForMathlib `MomentODEInduction`).

**Scope.** The external fields `hᵢ` are i.i.d. with any Gaussian law `μ` (the book's
`h_i = c y_i + d`), independent of the disorder; a deterministic field is the case `μ = δ_h`.
The centering is the replica-symmetric value, as in the book.

## Main declarations

* `SpinGlasses.exists_abs_integral_pow_avg_log_cosh_sub_le`: Eq. (1.122), the decoupled endpoint.
* `SpinGlasses.sk_free_energy_clt_random_field`: Theorem 1.4.11, Eq. (1.109), for Gaussian fields.
* `SpinGlasses.sk_free_energy_clt`: the same for a deterministic field.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.4.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The decoupled endpoint** (Talagrand, Eq. (1.122)).  For independent `h ∼ μ` Gaussian and
`z ∼ 𝒩(0, 1)`, the moments of the average of `N` independent copies of
`log cosh (a z + h) - 𝔼 log cosh (a z + h)` are, up to `O(N^{-(m+1)/2})`, those of a centered
Gaussian with the variance `N⁻¹ (𝔼 (log cosh Y)² - (𝔼 log cosh Y)²)`, `Y = a z + h`. -/
theorem exists_abs_integral_pow_avg_log_cosh_sub_le (a : ℝ) (μ : Measure ℝ) [IsGaussian μ]
    (m : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      |∫ ω : (Fin N → ℝ) × (Fin N → ℝ), ((N : ℝ)⁻¹ * ∑ i,
          (Real.log (Real.cosh (a * ω.2 i + ω.1 i)) -
            ∫ p : ℝ × ℝ, Real.log (Real.cosh (a * p.2 + p.1)) ∂(μ.prod (gaussianReal 0 1)))) ^ m
          ∂((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) -
        ((√N)⁻¹) ^ m * (∫ x : ℝ, x ^ m ∂(gaussianReal 0 1)) *
          (∫ p : ℝ × ℝ, Real.log (Real.cosh (a * p.2 + p.1)) ^ 2 ∂(μ.prod (gaussianReal 0 1)) -
            (∫ p : ℝ × ℝ, Real.log (Real.cosh (a * p.2 + p.1))
              ∂(μ.prod (gaussianReal 0 1))) ^ 2) ^ (m / 2)| ≤ C * ((√N)⁻¹) ^ (m + 1) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ → ℝ, ∀ p, L p = Real.log (Real.cosh (a * p.2 + p.1)) :=
    ⟨_, fun _ => rfl⟩
  have hLi (j : ℕ) : Integrable (fun p => L p ^ j) (μ.prod (gaussianReal 0 1)) := by
    simp only [hL]
    exact integrable_pow_log_cosh_affine_prod (IsGaussian.memLp_id μ j (by simp)) a
  have h1 : Integrable L (μ.prod (gaussianReal 0 1)) := by simpa only [pow_one] using hLi 1
  have hvar : ∫ p, (L p - ∫ y, L y ∂(μ.prod (gaussianReal 0 1))) ^ 2 ∂(μ.prod (gaussianReal 0 1)) =
      ∫ p, L p ^ 2 ∂(μ.prod (gaussianReal 0 1)) -
        (∫ p, L p ∂(μ.prod (gaussianReal 0 1))) ^ 2 := by
    have hL2 := (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2 (hLi 2)
    rw [← variance_eq_integral hL2.aemeasurable, variance_eq_sub hL2]
    simp only [Pi.pow_apply]
  obtain ⟨C, -, hC⟩ := abs_integral_pow_avg_sub_le (ν := μ.prod (gaussianReal 0 1)) (m := m)
    (f := fun p => L p - ∫ y, L y ∂(μ.prod (gaussianReal 0 1)))
    (a := fun k => ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1))
    (fun j _ => integrable_sub_pow_of_integrable_abs_pow h1.aestronglyMeasurable (c := 0)
      (by simpa only [sub_zero, abs_pow] using (hLi j).abs) _)
    (by rw [integral_sub_const_of_isProbabilityMeasure _ _ _ h1, sub_self]) (by simp)
    (by simp [integral_id_gaussianReal]) integral_pow_add_two_gaussianReal
  refine ⟨C, fun N hN => ?_⟩
  have h := hC N hN
  rw [hvar, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ)
    (fun _ => gaussianReal 0 1)).symm.integral_comp'] at h
  simp only [hL] at h
  exact h

/-- **Theorem 1.4.11 of Talagrand (Spin Glasses, Vol. I), Eq. (1.109): the central limit theorem
for the free energy** of the SK model with i.i.d. Gaussian external fields `hᵢ ∼ μ`, independent
of the disorder.  For `β² < 1/4` and `q = 𝔼 tanh² (β √q z + h)`, every `k` has a constant `C`
such that for all `N > 0`,
`|𝔼 (N⁻¹ log Z_N - SK(β, μ))^k - N^{-k/2} a(k) b^{⌊k/2⌋}| ≤ C N^{-(k+1)/2}`,
with `a(k) = 𝔼 g^k` the Gaussian moments,
`SK(β, μ) = log 2 + 𝔼 log cosh Y + (β²/4) (1 - q)²` and
`b = 𝔼 (log cosh Y)² - (𝔼 log cosh Y)² - β² q² / 2`, where `Y = β √q z + h`, `z ∼ 𝒩(0, 1)` and
`h ∼ μ` are independent. -/
theorem sk_free_energy_clt_random_field (β q : ℝ) (μ : Measure ℝ) [IsGaussian μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), ((N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp ((√N)⁻¹ * β *
            ∑ p : FinPairs N, ω.2 p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ) +
              ∑ i, ω.1 i * ((σ i : ℤ) : ℝ))) -
          (Real.log 2 + ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
            ∂(μ.prod (gaussianReal 0 1)) + β ^ 2 / 4 * (1 - q) ^ 2)) ^ k
          ∂((Measure.pi fun _ : Fin N => μ).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) -
        ((√N)⁻¹) ^ k * (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) *
          ((∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1)) ^ 2
              ∂(μ.prod (gaussianReal 0 1)) -
            (∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
              ∂(μ.prod (gaussianReal 0 1))) ^ 2) -
            β ^ 2 * q ^ 2 / 2) ^ (k / 2)| ≤ C * ((√N)⁻¹) ^ (k + 1) := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1)) ^ 2
      ∂(μ.prod (gaussianReal 0 1)) - (∫ p : ℝ × ℝ, Real.log (Real.cosh (β * √q * p.2 + p.1))
        ∂(μ.prod (gaussianReal 0 1))) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := exists_sk_centered_path_ode β q μ hfix hβ
  choose Cd hCd using exists_abs_integral_pow_avg_log_cosh_sub_le (β * √q) μ
  obtain ⟨C, hC0, hC⟩ := Real.exists_clt_const (β ^ 2 * q ^ 2) K Cd
  refine ⟨max (C k) 0, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨ψ, hψ0, hψ_0, hψ_π, hψ_ode⟩ := hK hN
  have hb (s : ℝ) : HasDerivAt (fun s => V + (-(β ^ 2 * q ^ 2 / 2)) * Real.cos s ^ 2)
      (β ^ 2 * q ^ 2 * Real.sin s * Real.cos s) s :=
    (((Real.hasDerivAt_cos_sq s).const_mul (-(β ^ 2 * q ^ 2 / 2))).const_add V).congr_deriv
      (by ring)
  have key := Real.clt_induction (ε := (√N)⁻¹) (B := β ^ 2 * q ^ 2)
    (a := fun k => ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) (by positivity) (by simp)
    (by simp [integral_id_gaussianReal]) integral_pow_add_two_gaussianReal hb hψ0
    (C_rem := K) (C_dec := Cd) (C := C) (by rw [hC0]) (fun m hm => hψ_ode m hm)
    (fun m _ => by
      simpa only [hψ_π, Real.cos_pi_div_two, zero_pow two_ne_zero, mul_zero, add_zero, hV]
        using hCd m N hN) hC k (s := 0) ⟨le_rfl, by positivity⟩
  simp only [hψ_0, skPathRS, Real.cos_zero, one_pow, mul_one, hV, ← sub_eq_add_neg] at key
  exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- **Theorem 1.4.11 of Talagrand (Spin Glasses, Vol. I), Eq. (1.109): the central limit theorem
for the free energy** of the SK model with a deterministic field `h`.  For `β² < 1/4` and `q` with
`q = 𝔼 tanh² (β √q z + h)`, every `k` has a constant `C` such that for all `N > 0`,
`|𝔼 (N⁻¹ log Z_N - SK(β, h))^k - N^{-k/2} a(k) b^{⌊k/2⌋}| ≤ C N^{-(k+1)/2}`,
with `a(k) = 𝔼 g^k` the Gaussian moments, `SK(β, h) = rsFunctional β h q` and
`b = 𝔼 (log cosh Y)² - (𝔼 log cosh Y)² - β² q² / 2`, `Y = β √q z + h`.  It is the case
`μ = δ_h` of `sk_free_energy_clt_random_field`. -/
theorem sk_free_energy_clt (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : β ^ 2 < 1 / 4) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |∫ g : FinPairs N → ℝ, ((N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp (skGibbsEnergy N β h g σ)) - rsFunctional β h q) ^ k
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) -
        ((Real.sqrt N)⁻¹) ^ k * (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) *
          ((∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + h)) ^ 2 ∂(gaussianReal 0 1) -
            (∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + h)) ∂(gaussianReal 0 1)) ^ 2) -
            β ^ 2 * q ^ 2 / 2) ^ (k / 2)| ≤ C * ((Real.sqrt N)⁻¹) ^ (k + 1) := by
  have hfix' : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2
      ∂((Measure.dirac h).prod (gaussianReal 0 1)) = q := by
    rw [integral_dirac_prod]
    exact hfix
  obtain ⟨C, hC0, hC⟩ := sk_free_energy_clt_random_field β q (Measure.dirac h) hfix' hβ k
  refine ⟨C, hC0, fun N hN => ?_⟩
  have := hC N hN
  simp only [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod, ← Finset.mul_sum]
    at this
  simpa only [skGibbsEnergy_def, rsFunctional_def] using this

end SpinGlasses
