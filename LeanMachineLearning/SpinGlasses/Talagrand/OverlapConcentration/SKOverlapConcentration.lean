/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKLatalaBase
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapConcentration.SKLatalaCompensated
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Exponential concentration of the overlap (Talagrand, Theorem 1.4.1)

For `β < 1/2` the overlap `R₁,₂` of two replicas concentrates around the fixed point `q` of the
self-consistency equation `q = 𝔼 tanh² (β √q z + h)` at the sub-Gaussian scale `N^{-1/2}`.
The proof combines the compensated monotonicity along the smart path
(`sk_compensated_path_le_decoupled`) with the base case at the decoupled endpoint
(`integral_decoupled_exp_overlap_sq_le_random_field`).

Every result is first proved for random external fields: the `hᵢ` are i.i.d. of an arbitrary law
`μ`, independent of the couplings, and `q = 𝔼 tanh² (β √q z + h)` with `z` independent of `h`
(Talagrand allows such fields from Section 1.4 on).  The compensated monotonicity holds for every
deterministic field, so it is applied for each value of the field and integrated.  The book's
constant field `h` is the case `μ = δ_h` (`Measure.pi_dirac`, `integral_dirac_prod`).

## Main declarations

* `SpinGlasses.sk_overlap_concentration_exp_random_field`,
  `SpinGlasses.sk_overlap_concentration_exp`:
  `𝔼⟨exp (s N (R₁,₂ - q)²)⟩ ≤ (1 - 2 s - 4 β²)^{-1/2}` (Theorem 1.4.1).
* `SpinGlasses.sk_path_expected_exp_overlap_le_random_field`: the exponential bound along the
  whole smart path (Eq. (1.103)).
* `SpinGlasses.sk_path_expected_sq_overlap_le_random_field`: `𝔼⟨(R₁,₂ - q)²⟩_t ≤ K / N` uniformly
  along the smart path (Eqs. (1.89) and (1.103)).
* `SpinGlasses.sk_overlap_moment_le_of_exp_unif_random_field`: all even moments (Eq. (1.88)).

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.4.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Exponential overlap concentration for a random external field (Talagrand, Theorem 1.4.1).**
Let the external fields `hᵢ` be i.i.d. of law `μ`, independent of the couplings, and let
`q = 𝔼 tanh² (β √q z + h)` with `z` standard Gaussian independent of `h`.  For `s ≥ 0` and
`2 s + 4 β² < 1`, the SK model satisfies `𝔼⟨exp (s N (R₁,₂ - q)²)⟩ ≤ (1 - 2 s - 4 β²)^{-1/2}`. -/
theorem sk_overlap_concentration_exp_random_field {N : ℕ} (hN : 0 < N) (β q s : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hs : 0 ≤ s) (hβ : 2 * s + 4 * β ^ 2 < 1) :
    ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * s) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            (√N)⁻¹ * β *
              (∑ p : FinPairs N, ω.2 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
      (√(1 - 2 * s - 4 * β ^ 2))⁻¹ := by
  have hq : 0 ≤ q := hfix ▸ integral_nonneg fun x => sq_nonneg _
  refine (integral_prod_le_integral_prod_of_ae_nonneg
    (ae_of_all _ fun ω => integral_nonneg fun σ => (Real.exp_pos _).le)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun a : Fin N → ℤˣ =>
      (by fun_prop : Measurable fun ω : (Fin N → ℝ) × (Fin N → ℝ) =>
        β * √q * (∑ i, ω.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ)).aemeasurable) _)
    (ae_of_all _ fun η => sk_compensated_le_decoupled hN β q s
      (fun a => ∑ i, η i * ((a i : ℤ) : ℝ)) hq hs)).trans ?_
  have := integral_decoupled_exp_overlap_sq_le_random_field hN β q hfix (lam := s + 2 * β ^ 2)
    (by positivity) (by linarith)
  convert this using 3
  ring

/-- **Exponential overlap concentration (Talagrand, Theorem 1.4.1).**  At the fixed point
`q = 𝔼 tanh² (β √q z + h)`, for `s ≥ 0` and `2 s + 4 β² < 1`, the SK model satisfies
`𝔼⟨exp (s N (R₁,₂ - q)²)⟩ ≤ (1 - 2 s - 4 β²)^{-1/2}`. -/
theorem sk_overlap_concentration_exp {N : ℕ} (hN : 0 < N) (β h q s : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hs : 0 ≤ s) (hβ : 2 * s + 4 * β ^ 2 < 1) :
    ∫ g : FinPairs N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * s) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            (Real.sqrt N)⁻¹ * β *
              (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              h * ∑ i, ((a i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      (Real.sqrt (1 - 2 * s - 4 * β ^ 2))⁻¹ := by
  have := sk_overlap_concentration_exp_random_field hN β q s (μ := Measure.dirac h)
    (by rwa [integral_dirac_prod]) hs hβ
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod] at this
  simpa only [← Finset.mul_sum] using this

/-- **Exponential overlap concentration for a random external field (Talagrand, Theorem 1.4.1),
second-moment form (Eq. (1.89)).**  For `β² < 1/4`, external fields i.i.d. of law `μ` and the
fixed point `q`, `𝔼⟨(R₁,₂ - q)²⟩ ≤ K / N` with `K = ((1/2 - 2 β²)^{-1/2} - 1) / (1/4 - β²)`. -/
theorem sk_expected_sq_overlap_le_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) :
    ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            (√N)⁻¹ * β *
              (∑ p : FinPairs N, ω.2 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
      ((√(1 / 2 - 2 * β ^ 2))⁻¹ - 1) / ((1 / 4 - β ^ 2) * N) := by
  have hs0 : 0 < 1 / 4 - β ^ 2 := by linarith
  have hconc := sk_overlap_concentration_exp_random_field hN β q (1 / 4 - β ^ 2) hfix hs0.le
    (by nlinarith)
  rw [show 1 - 2 * (1 / 4 - β ^ 2) - 4 * β ^ 2 = 1 / 2 - 2 * β ^ 2 by ring] at hconc
  have hg (a : Fin N → ℤˣ) := (by fun_prop : Measurable fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) =>
    (√N)⁻¹ * β * (∑ p : FinPairs N, ω.2 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
      ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
  exact integral_integral_le_of_integral_integral_exp_le (fun σ => sq_nonneg _) (by positivity)
    (by rw [mul_comm]) (fun _ => Integrable.of_finite) (fun _ => Integrable.of_finite)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun a => (hg a).aemeasurable) _)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun a => (hg a).aemeasurable) _) hconc

/-- **Second moment of the overlap for the SK model (Eq. (1.89)).**  For `β² < 1/4`, at the fixed
point `q = 𝔼 tanh² (β √q z + h)`, `𝔼⟨(R₁,₂ - q)²⟩ ≤ K / N` with
`K = ((1/2 - 2 β²)^{-1/2} - 1) / (1/4 - β²)`.  This is the endpoint `t = 0` of
`sk_path_expected_sq_overlap_le`, obtained directly from Theorem 1.4.1 at `s = 1/4 - β²`. -/
theorem sk_expected_sq_overlap_le {N : ℕ} (hN : 0 < N) (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : β ^ 2 < 1 / 4) :
    ∫ g : FinPairs N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            (Real.sqrt N)⁻¹ * β *
              (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
              h * ∑ i, ((a i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
      ((Real.sqrt (1 / 2 - 2 * β ^ 2))⁻¹ - 1) / ((1 / 4 - β ^ 2) * N) := by
  have := sk_expected_sq_overlap_le_random_field hN β q (μ := Measure.dirac h)
    (by rwa [integral_dirac_prod]) hβ
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod] at this
  simpa only [← Finset.mul_sum] using this

/-- **The exponential overlap bound along the smart path for a random external field
(Talagrand, Eq. (1.103)).**  For `β² < 1/4`, external fields i.i.d. of law `μ` and the fixed
point `q = 𝔼 tanh² (β √q z + h)`, with `a_t = 1/4 + β² - 2 β² cos² t`,
`𝔼⟨exp (a_t N (R₁,₂ - q)²)⟩_t ≤ (1/2 - 2 β²)^{-1/2}` for every `t ∈ [0, π/2]`. -/
theorem sk_path_expected_exp_overlap_le_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * (1 / 4 + β ^ 2 - 2 * β ^ 2 * Real.cos t ^ 2)) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤
      (√(1 / 2 - 2 * β ^ 2))⁻¹ := by
  have hq : 0 ≤ q := hfix ▸ integral_nonneg fun x => sq_nonneg _
  refine (integral_prod_le_integral_prod_of_ae_nonneg
    (ae_of_all _ fun ω => integral_nonneg fun σ => (Real.exp_pos _).le)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun a : Fin N → ℤˣ =>
      (by fun_prop : Measurable fun ω : (Fin N → ℝ) × (Fin N → ℝ) =>
        β * √q * (∑ i, ω.2 i * ((a i : ℤ) : ℝ)) + ∑ i, ω.1 i * ((a i : ℤ) : ℝ)).aemeasurable) _)
    (ae_of_all _ fun η => sk_compensated_path_le_decoupled hN β q (1 / 4 + β ^ 2)
      (fun a => ∑ i, η i * ((a i : ℤ) : ℝ)) hq (by nlinarith [sq_nonneg β]) ht)).trans ?_
  have := integral_decoupled_exp_overlap_sq_le_random_field hN β q hfix
    (lam := 1 / 4 + β ^ 2) (by positivity) (by linarith)
  convert this using 3
  ring

/-- **The exponential overlap bound along the whole smart path (Talagrand, Eq. (1.103))** for
`β² < 1/4`: with `a_t = 1/4 + β² - 2 β² cos² t`,
`𝔼⟨exp (a_t N (R₁,₂ - q)²)⟩_t ≤ (1/2 - 2 β²)^{-1/2}`. -/
theorem sk_path_expected_exp_overlap_le {N : ℕ} (hN : 0 < N) (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : β ^ 2 < 1 / 4) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        Real.exp ((N * (1 / 4 + β ^ 2 - 2 * β ^ 2 * Real.cos t ^ 2)) * (((N : ℝ)⁻¹ *
          ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2)
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            h * ∑ i, ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
      (Real.sqrt (1 / 2 - 2 * β ^ 2))⁻¹ := by
  have := sk_path_expected_exp_overlap_le_random_field hN β q (μ := Measure.dirac h)
    (by rwa [integral_dirac_prod]) hβ ht
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod] at this
  simpa only [← Finset.mul_sum] using this

/-- **Uniform second-moment bound along the smart path for a random external field
(Eqs. (1.89) and (1.103)).**  For `β² < 1/4`, external fields i.i.d. of law `μ`, the fixed point
`q` and every `t ∈ [0, π/2]`, `𝔼⟨(R₁,₂ - q)²⟩_t ≤ K / N` with
`K = ((1/2 - 2 β²)^{-1/2} - 1) / (1/4 - β²)`. -/
theorem sk_path_expected_sq_overlap_le_random_field {N : ℕ} (hN : 0 < N) (β q : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : β ^ 2 < 1 / 4) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (Fin N → ℝ) × ((FinPairs N → ℝ) × (Fin N → ℝ)), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((√N)⁻¹ * β *
              ∑ p : FinPairs N, ω.2.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * √q * ∑ i, ω.2.2 i * ((a i : ℤ) : ℝ)) +
            ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : Fin N => μ).prod
          ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin N => gaussianReal 0 1))) ≤
      ((√(1 / 2 - 2 * β ^ 2))⁻¹ - 1) / ((1 / 4 - β ^ 2) * N) := by
  have hNpos : (0 : ℝ) < N := by positivity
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
  exact integral_integral_le_of_integral_integral_exp_le (fun σ => sq_nonneg _)
    (mul_pos (by linarith) hNpos) (by rw [mul_comm]; gcongr) (fun _ => Integrable.of_finite)
    (fun _ => Integrable.of_finite)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun b => (hg b).aemeasurable) _)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun b => (hg b).aemeasurable) _) hexp

/-- **Uniform second-moment bound along the smart path (Eqs. (1.89) and (1.103)).**  For
`β² < 1/4` and every `t ∈ [0, π/2]`, the expected squared overlap of two replicas under the
smart-path energy at time `t` is at most `K / N`, with
`K = ((1/2 - 2 β²)^{-1/2} - 1) / (1/4 - β²)`. -/
theorem sk_path_expected_sq_overlap_le {N : ℕ} (hN : 0 < N) (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : β ^ 2 < 1 / 4) {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    ∫ ω : (FinPairs N → ℝ) × (Fin N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
        (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
            Real.cos t * ((Real.sqrt N)⁻¹ * β *
              ∑ p : FinPairs N, ω.1 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
            Real.sin t * (β * Real.sqrt q * ∑ i, ω.2 i * ((a i : ℤ) : ℝ)) +
            h * ∑ i, ((a i : ℤ) : ℝ))
        ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
      ((Real.sqrt (1 / 2 - 2 * β ^ 2))⁻¹ - 1) / ((1 / 4 - β ^ 2) * N) := by
  have := sk_path_expected_sq_overlap_le_random_field hN β q (μ := Measure.dirac h)
    (by rwa [integral_dirac_prod]) hβ ht
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod] at this
  simpa only [← Finset.mul_sum] using this

/-- **Higher overlap moments for a random external field, uniformly in `β` (Talagrand,
Eq. (1.88)).**  For `β² ≤ β₀² < 1/4`, external fields i.i.d. of law `μ` and the fixed point `q`,
`𝔼⟨(R_{1,2} - q)^{2r}⟩ ≤ K / N^r` with `K = r! ((1 - 4β₀²)/4)^{-r} ((1 - 4β₀²)/2)^{-1/2}`, which
depends on `β₀` and `r` only. -/
theorem sk_overlap_moment_le_of_exp_unif_random_field (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β q : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ N : ℕ, 0 < N →
      ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * r)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
              (√N)⁻¹ * β *
                (∑ p : FinPairs N, ω.2 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
                ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
        K / (N : ℝ) ^ r := by
  set s : ℝ := (1 - 4 * β₀ ^ 2) / 4 with hsdef
  have hs0 : 0 < s := by linarith
  set C : ℝ := (√(1 - 2 * s - 4 * β₀ ^ 2))⁻¹ with hCdef
  have hC0 : 0 < C := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  refine ⟨r.factorial * s⁻¹ ^ r * C, by positivity, fun β q μ _ hfix hββ N hN => ?_⟩
  have hconc := (sk_overlap_concentration_exp_random_field hN β q s hfix hs0.le
    (by linarith)).trans (inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt
      (by linarith)) : (√(1 - 2 * s - 4 * β ^ 2))⁻¹ ≤ C)
  have hg (a : Fin N → ℤˣ) := (by fun_prop : Measurable fun ω : (Fin N → ℝ) × (FinPairs N → ℝ) =>
    (√N)⁻¹ * β * (∑ p : FinPairs N, ω.2 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
      ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
  simp_rw [pow_mul]
  refine (integral_integral_pow_le_factorial_div_pow_mul (c := N * s) (fun σ => sq_nonneg _)
    (by positivity) (fun _ => Integrable.of_finite)
    (integrable_integral_pi_count_tilted_det (R := Fin 2) (fun a => (hg a).aemeasurable) _)
    r).trans ?_
  calc _ ≤ r.factorial / ((N : ℝ) * s) ^ r * C := by gcongr
    _ = _ := by rw [mul_pow, inv_pow]; field_simp

/-- **Higher overlap moments for the SK model, uniformly in `β` (Talagrand Eq. (1.88)).**
For `β² ≤ β₀² < 1/4` and at the fixed point `q = 𝔼 tanh² (β √q z + h)`, for every `r`,
the `2r`-th moment of `R_{1,2} - q` satisfies `𝔼⟨(R_{1,2} - q)^{2r}⟩ ≤ K / N^r`,
where `K = r! ((1 - 4β₀²)/4)^{-r} ((1 - 4β₀²)/2)^{-1/2}` depends on `β₀` and `r` only, not on
`β`, `h`, `q` or `N`. -/
theorem sk_overlap_moment_le_of_exp_unif (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ),
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      β ^ 2 ≤ β₀ ^ 2 → ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * r)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
              (Real.sqrt N)⁻¹ * β *
                (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
                h * ∑ i, ((a i : ℤ) : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        K / (N : ℝ) ^ r := by
  obtain ⟨K, hK0, hK⟩ := sk_overlap_moment_le_of_exp_unif_random_field β₀ hβ₀ r
  refine ⟨K, hK0, fun β h q hfix hββ N hN => ?_⟩
  have := hK β q (Measure.dirac h) (by rwa [integral_dirac_prod]) hββ N hN
  rw [Measure.pi_dirac (fun _ : Fin N => h), integral_dirac_prod] at this
  simpa only [← Finset.mul_sum] using this

/-- **Higher overlap moments for a random external field (Talagrand, Eq. (1.88)).**  For
`β < 1/2`, external fields i.i.d. of law `μ` and the fixed point `q`, for every `r`,
`𝔼⟨(R_{1,2} - q)^{2r}⟩ ≤ K / N^r` with `K` independent of `N`. -/
theorem sk_overlap_moment_le_of_exp_random_field (β q : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(μ.prod (gaussianReal 0 1)) = q)
    (hβ : 4 * β ^ 2 < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      ∫ ω : (Fin N → ℝ) × (FinPairs N → ℝ), ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * r)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
              (√N)⁻¹ * β *
                (∑ p : FinPairs N, ω.2 p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
                ∑ i, ω.1 i * ((a i : ℤ) : ℝ))
          ∂((Measure.pi fun _ : Fin N => μ).prod
            (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) ≤
        K / (N : ℝ) ^ r := by
  obtain ⟨K, hK0, hK⟩ := sk_overlap_moment_le_of_exp_unif_random_field β hβ r
  exact ⟨K, hK0, fun N hN => hK β q μ hfix le_rfl N hN⟩

/-- **Higher overlap moments for the SK model (Talagrand Eq. (1.88)).**
For `β < 1/2` and at the fixed point `q = 𝔼 tanh² (β √q z + h)`, for every `r`,
the `2r`-th moment of `R_{1,2} - q` satisfies `𝔼⟨(R_{1,2} - q)^{2r}⟩ ≤ K / N^r` with `K`
independent of `N` (the case `β₀ = |β|` of `sk_overlap_moment_le_of_exp_unif`). -/
theorem sk_overlap_moment_le_of_exp (β h q : ℝ)
    (hfix : ∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hβ : 4 * β ^ 2 < 1) (r : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs N → ℝ, ∫ σ : Fin 2 → (Fin N → ℤˣ),
          (((N : ℝ)⁻¹ * ((fun i => ((σ 0 i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ 1 i : ℤ) : ℝ))) - q) ^ (2 * r)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
              (Real.sqrt N)⁻¹ * β *
                (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
                h * ∑ i, ((a i : ℤ) : ℝ))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        K / (N : ℝ) ^ r := by
  obtain ⟨K, hK0, hK⟩ := sk_overlap_moment_le_of_exp_unif β hβ r
  exact ⟨K, hK0, fun N hN => hK β h q hfix le_rfl N hN⟩

end SpinGlasses
