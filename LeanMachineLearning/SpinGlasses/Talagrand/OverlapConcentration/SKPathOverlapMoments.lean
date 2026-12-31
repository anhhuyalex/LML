/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKOverlapConcentration
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Overlap moments along the whole smart path (Talagrand, Eqs. (1.103) and (1.88))

The proof of Theorem 1.4.11 needs the *fourth* moment of `R_{1,2} - q` along the smart path,
`ν_t ((R_{1,2} - q)^4) ≤ K / N²` uniformly in `t`.  The exponential bound
`ν_t (exp (N a_t (R_{1,2} - q)²)) ≤ (1/2 - 2β²)^{-1/2}` with
`a_t = 1/4 + β² - 2β² cos² t ≥ 1/4 - β²` holds along the whole path
(`sk_path_expected_exp_overlap_le_random_field`), and `y^r ≤ r! exp y` turns it into every even
moment (`integral_integral_pow_le_factorial_div_pow_mul`).  The external fields may be random,
i.i.d. of any law `μ`; the constant field is the case `μ = δ_h`.

## Main declarations

* `SpinGlasses.sk_path_expected_pow_overlap_le_random_field`,
  `SpinGlasses.sk_path_expected_pow_overlap_le`: `ν_t ((R_{1,2} - q)^{2r}) ≤ K_r / N^r` for all
  `t ∈ [0, π/2]`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Eqs. (1.88), (1.103).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Even overlap moments along the smart path for a random external field (Talagrand,
Eq. (1.88) along the path).**  For `β² < 1/4`, external fields i.i.d. of law `μ`, the fixed point
`q`, every `r` and every `t ∈ [0, π/2]`,
`𝔼⟨(R₁,₂ - q)^{2r}⟩_t ≤ r! (1/2 - 2β²)^{-1/2} / ((1/4 - β²)^r N^r)`. -/
theorem sk_path_expected_pow_overlap_le_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) (r : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * r)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤
      (Nat.factorial r : ℝ) * (√(1 / 2 - 2 * β ^ 2))⁻¹ /
        ((1 / 4 - β ^ 2) ^ r * (N : ℝ) ^ r) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hs0 : 0 < 1 / 4 - β ^ 2 := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / 4 + β ^ 2 - 2 * β ^ 2 * Real.cos t ^ 2 := ⟨_, rfl⟩
  have ha0 : 1 / 4 - β ^ 2 ≤ a := by
    have := Real.cos_sq_le_one t
    rw [ha]
    nlinarith [sq_nonneg β]
  have hexp := sk_path_expected_exp_overlap_le_random_field hN β q hfix hβ ht
  rw [← ha] at hexp
  have hg (b : Fin N → ℤˣ) := (by fun_prop : Measurable
    fun ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)) =>
      Real.cos t * ((√N)⁻¹ * β *
        ∑ p : FinPairs N, ω.2.1 p * ((b p.val.1 : ℤ) : ℝ) * ((b p.val.2 : ℤ) : ℝ)) +
      Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((b i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((b i : ℤ) : ℝ))
  simp_rw [pow_mul]
  have hC0 : 0 ≤ (√(1 / 2 - 2 * β ^ 2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine (integral_integral_pow_le_factorial_div_pow_mul (c := N * a) (fun σ => sq_nonneg _)
    (mul_pos hNpos (hs0.trans_le ha0)) (fun _ => Integrable.of_finite)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun b => (hg b).aemeasurable) _)
    r).trans ?_
  have ha' : 0 < a := hs0.trans_le ha0
  calc _ ≤ r.factorial / (N * a) ^ r * (√(1 / 2 - 2 * β ^ 2))⁻¹ := by gcongr
    _ ≤ r.factorial / ((1 / 4 - β ^ 2) * N) ^ r * (√(1 / 2 - 2 * β ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (by nlinarith) r)) hC0
    _ = _ := by rw [mul_pow]; field_simp

/-- **Even overlap moments along the whole smart path (Talagrand, Eq. (1.88) along the path).**
For `β² < 1/4`, a fixed point `q`, every `r` and every `t ∈ [0, π/2]`,
`𝔼⟨(R₁,₂ - q)^{2r}⟩_t ≤ r! (1/2 - 2β²)^{-1/2} / ((1/4 - β²)^r N^r)`. -/
theorem sk_path_expected_pow_overlap_le {N : ℕ} (hN : 0 < N) (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : β ^ 2 < 1 / 4) (r : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * r)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            h * ∑ i, ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
      (Nat.factorial r : ℝ) * (Real.sqrt (1 / 2 - 2 * β ^ 2))⁻¹ /
        ((1 / 4 - β ^ 2) ^ r * (N : ℝ) ^ r) := by
  have := sk_path_expected_pow_overlap_le_random_field hN β q (μ := Measure.dirac h)
    (by rwa [integral_dirac_prod]) hβ r ht
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod] at this
  simpa only [← Finset.mul_sum] using this

end SpinGlasses
