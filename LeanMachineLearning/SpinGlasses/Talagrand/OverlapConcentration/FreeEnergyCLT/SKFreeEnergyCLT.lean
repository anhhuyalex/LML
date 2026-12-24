/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.FreeEnergyCLT.SKCenteredPathODE
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentODEInduction
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.IidSumExpansion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein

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

* `SpinGlasses.sk_free_energy_clt_random_field`: Theorem 1.4.11, Eq. (1.109), for Gaussian fields.
* `SpinGlasses.sk_free_energy_clt`: the same for a deterministic field.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.4.11.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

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
  set ν := μ.prod (gaussianReal 0 1) with hν
  set L : ℝ × ℝ → ℝ := fun p => Real.log (Real.cosh (β * √q * p.2 + p.1)) with hL
  have hYm : Measurable fun p : ℝ × ℝ => β * √q * p.2 + p.1 := by fun_prop
  have hLi : ∀ j, Integrable (fun p => L p ^ j) ν := fun j => by
    have hY : MemLp (fun p : ℝ × ℝ => β * √q * p.2 + p.1) j ν :=
      (((memLp_id_gaussianReal (j : NNReal)).comp_measurePreserving
        (measurePreserving_snd (μ := μ) (ν := gaussianReal 0 1))).const_mul _).add
        ((IsGaussian.memLp_id μ j (by simp)).comp_measurePreserving
          (measurePreserving_fst (μ := μ) (ν := gaussianReal 0 1)))
    exact integrable_pow_log_cosh_of_integrable_abs_pow hYm.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hY.integrable_norm_pow')
  have hLm : Measurable L := (Real.continuous_log_cosh.measurable).comp hYm
  set c0 : ℝ := ∫ p, L p ∂ν with hc0
  set V0 : ℝ := ∫ p, L p ^ 2 ∂ν - c0 ^ 2 with hV0
  set a : ℕ → ℝ := fun k => ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) with ha_def
  have ha0 : a 0 = 1 := by simp [ha_def]
  have ha1 : a 1 = 0 := by simp [ha_def, integral_id_gaussianReal]
  have ha : ∀ k, a (k + 2) = (k + 1) * a k := fun k => integral_pow_add_two_gaussianReal k
  -- the centered variable
  have hint : ∀ j, Integrable (fun p => (L p - c0) ^ j) ν := fun j =>
    integrable_sub_pow_of_integrable_abs_pow hLm.aestronglyMeasurable (c := 0)
      (by simpa only [sub_zero, abs_pow] using (hLi j).abs) c0
  have h1 : Integrable L ν := by simpa using hLi 1
  have h0 : ∫ p, (L p - c0) ∂ν = 0 := by
    rw [integral_sub_const_of_isProbabilityMeasure _ _ _ h1, ← hc0, sub_self]
  have hσ : ∫ p, (L p - c0) ^ 2 ∂ν = V0 := by
    have hL2 : MemLp L 2 ν := (memLp_two_iff_integrable_sq hLm.aestronglyMeasurable).2 (hLi 2)
    change (∫ p, (L p - ∫ y, L y ∂ν) ^ 2 ∂ν) = (∫ p, L p ^ 2 ∂ν) - (∫ p, L p ∂ν) ^ 2
    rw [← variance_eq_integral hL2.aemeasurable, variance_eq_sub hL2]
    rfl
  obtain ⟨K, hK⟩ := exists_sk_centered_path_ode β q μ hfix hβ
  have hex : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      |∫ y : Fin N → ℝ × ℝ, ((N : ℝ)⁻¹ * ∑ i, (L (y i) - c0)) ^ m
          ∂(Measure.pi fun _ : Fin N => ν) -
        ((√N)⁻¹) ^ m * a m * (∫ p, (L p - c0) ^ 2 ∂ν) ^ (m / 2)| ≤
      C * ((√N)⁻¹) ^ (m + 1) := fun m hm =>
    abs_integral_pow_avg_sub_le (f := fun p => L p - c0) (fun j _ => hint j) h0 ha0 ha1 ha
  choose! Cd hCd0 hCd using hex
  obtain ⟨C, hC0, hC⟩ := Real.exists_clt_const (β ^ 2 * q ^ 2) K Cd
  refine ⟨max (C k) 0, le_max_right _ _, fun N hN => ?_⟩
  obtain ⟨ψ, hψ0, hψ_0, hψ_π, hψ_ode⟩ := hK hN
  have hε : 0 ≤ (√N)⁻¹ := by positivity
  set b : ℝ → ℝ := fun s => V0 + (-(β ^ 2 * q ^ 2 / 2)) * Real.cos s ^ 2 with hb_def
  have hb : ∀ s, HasDerivAt b (β ^ 2 * q ^ 2 * Real.sin s * Real.cos s) s := fun s =>
    (((Real.hasDerivAt_cos_sq s).const_mul (-(β ^ 2 * q ^ 2 / 2))).const_add V0).congr_deriv
      (by ring)
  have hπ : ∀ m, ψ m (Real.pi / 2) = ∫ y : Fin N → ℝ × ℝ, ((N : ℝ)⁻¹ * ∑ i, (L (y i) - c0)) ^ m
      ∂(Measure.pi fun _ : Fin N => ν) := fun m => by
    rw [hψ_π m, ← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N) (fun _ => μ)
      (fun _ => gaussianReal 0 1)).integral_comp']
    rfl
  have hdec : ∀ m, 1 ≤ m → |ψ m (Real.pi / 2) -
      ((√N)⁻¹) ^ m * a m * b (Real.pi / 2) ^ (m / 2)| ≤
        Cd m * ((√N)⁻¹) ^ (m + 1) := fun m hm => by
    have hbpi : b (Real.pi / 2) = ∫ p, (L p - c0) ^ 2 ∂ν := by
      simp [hb_def, hσ]
    rw [hbpi, hπ m]
    exact hCd m hm N hN
  have key := Real.clt_induction (ε := (√N)⁻¹) (B := β ^ 2 * q ^ 2) hε ha0 ha1 ha hb hψ0
    (C_rem := K) (C_dec := Cd) (C := C) (by rw [hC0]) (fun m hm => hψ_ode m hm) hdec hC k
    (s := 0) ⟨le_rfl, by positivity⟩
  have hRS : skPathRS β μ q 0 = Real.log 2 + ∫ p : ℝ × ℝ,
      Real.log (Real.cosh (β * √q * p.2 + p.1)) ∂ν + β ^ 2 / 4 * (1 - q) ^ 2 := by
    simp only [skPathRS, Real.cos_zero, one_pow, mul_one, hν]
  rw [hψ_0 k, hRS] at key
  have hb0 : b 0 = (∫ p, L p ^ 2 ∂ν - c0 ^ 2) - β ^ 2 * q ^ 2 / 2 := by
    simp [hb_def, hV0]
    ring
  rw [hb0] at key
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
