/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshQuadratic
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.CoshCorrelation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianCoshStep
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardPair
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedSecondMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSquareExponential
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The overlap of the perceptron vanishes when the second moment is of the annealed order

Consider the Ising perceptron with `N` spins, `M ~ α N` Gaussian patterns and the activation `f`.
Let the free energy per spin converge to the annealed value `α ℓ`. Two samples `σ`, `σ'` from the
Gibbs measure have the overlap `R = N⁻¹ σ · σ'`. This file proves that `𝔼 ⟨R²⟩ → 0`, for the model
itself and without any added perturbation, if the second moment of the partition function,
restricted to the pairs with `ε ≤ |R|`, is exponentially smaller than the square of its mean.

The second moment over the patterns is computed one pattern at a time. For a pair with the overlap
`r` it is the `M`-th power of the mean of `exp (f U + f V)` for a standard Gaussian pair with
covariance `r`. If this mean is at most `exp (2 ℓ + κ r² / 2)` with `α κ < 1`, the sum over the
configurations is controlled by the exponential moment of `N R² / 2` for uniform signs. The
free energy is close to its limit with probability tending to `1`, so the denominator of the Gibbs
measure is not too small.

For `f x = log cosh (β x)` this is the visible layer of a machine with two layers of signs. The
mean for a pair is `exp (β²) cosh (β² r)`, and the condition holds exactly for `α β⁴ ≤ 1`.

## Main results

* `SpinGlasses.lintegral_exp_sum_add_sum_patternField`: the second moment for one pair of
  configurations.
* `SpinGlasses.lintegral_gibbs_overlap_ge_le`: the bound for a fixed number of spins.
* `SpinGlasses.tendsto_integral_sq_overlap_of_pair_le`: `𝔼 ⟨R²⟩ → 0` for a general activation.
* `SpinGlasses.tendsto_integral_sq_overlap_log_cosh_of_mul_le_one`: two layers of signs, for
  `α β⁴ ≤ 1`.

## References

* A. Barra, G. Genovese, F. Guerra, *Equilibrium statistical mechanics of bipartite spin systems*,
  2011, arXiv:1012.1261, for the annealed free energy of two layers of signs by the second moment of
  the whole partition function.

No source was found for the theorems in this file. For the SK model without a field see
`SpinGlasses.tendsto_integral_sq_sk_overlap_zero_field`, which has a different proof.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {N M : ℕ}

/-- **The second moment of the partition function for one pair of configurations.** The mean of the
product of the Gibbs weights of `σ` and `σ'` over `M` independent Gaussian patterns is the `M`-th
power of the mean of `exp (f U + f V)`, where `U` and `V` are standard Gaussian variables whose
covariance is the overlap of `σ` and `σ'`. -/
theorem lintegral_exp_sum_add_sum_patternField (hN : N ≠ 0) (hf : Measurable f)
    (σ σ' : Fin N → ℤˣ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (∑ a, f patternField[N, σ, x a] +
        ∑ a, f patternField[N, σ', x a])) ∂patternLaw[M, N] =
      (∫⁻ z, ENNReal.ofReal (Real.exp (f z.1 + f (overlap[N, σ, σ'] * z.1 +
        √(1 - overlap[N, σ, σ'] ^ 2) * z.2))) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) ^ M := by
  have h2 : HasGaussianLaw (fun x : Fin N → ℝ => (patternField[N, σ, x], patternField[N, σ', x]))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    (isGaussianProcess_patternField N).hasGaussianLaw_prodMk
  have h0 (τ : Fin N → ℤˣ) : ∫ x, patternField[N, τ, x]
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = 0 := by
    simpa using integral_comp_patternField hN (F := fun y => y) (by fun_prop) τ
  have h1 (τ : Fin N → ℤˣ) : ∫ x, patternField[N, τ, x] ^ 2
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) = 1 := integral_patternField_sq hN τ
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (f p.1 + f p.2)) := by fun_prop
  have hr : overlap[N, σ, σ'] ∈ Icc (-1 : ℝ) 1 := overlap_mem_Icc σ σ'
  have hv (τ : Fin N → ℤˣ) : Var[fun x => patternField[N, τ, x];
      Measure.pi fun _ : Fin N => gaussianReal 0 1] = 1 := by
    rw [variance_of_integral_eq_zero (by fun_prop) (h0 τ)]; exact h1 τ
  have hm := h2.map_prodMk_eq_of_variance_eq_one (h0 σ) (h0 σ') (hv σ) (hv σ') hr (by
    rw [covariance_eq_sub (by exact h2.fst.memLp_two) (by exact h2.snd.memLp_two)]
    simp [h0, ← integral_patternField_mul_patternField σ σ'])
  have e (x : Fin M → Fin N → ℝ) : ENNReal.ofReal (Real.exp (∑ a, f patternField[N, σ, x a] +
      ∑ a, f patternField[N, σ', x a])) =
      ∏ a, ENNReal.ofReal (Real.exp (f patternField[N, σ, x a] + f patternField[N, σ', x a])) := by
    rw [← Finset.sum_add_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  simp only [e]
  rw [TauCeti.lintegral_fintype_prod_eq_prod _ (f := fun _ y => ENNReal.ofReal
    (Real.exp (f patternField[N, σ, y] + f patternField[N, σ', y]))) fun _ => by fun_prop,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have := lintegral_map (μ := Measure.pi fun _ : Fin N => gaussianReal 0 1) hF
    (g := fun x => (patternField[N, σ, x], patternField[N, σ', x])) (by fun_prop)
  rw [← this, hm, lintegral_map hF (by fun_prop)]

/-- **The second moment restricted to overlaps of size at least `ε`.** Suppose that for `ε ≤ |r| ≤
1` the mean of `exp (f U + f V)` for a standard Gaussian pair with covariance `r` is at most `exp
(2 ℓ + κ r² / 2)`, and let `M κ ≤ θ₀ N` with `θ₀ ≤ θ` and `0 ≤ θ < 1`. Then the mean over the
patterns and over two independent uniform configurations, restricted to `ε ≤ |R|`, is at most `exp
(2 M ℓ - (θ - θ₀) N ε² / 2) / √(1 - θ)`. -/
theorem setLIntegral_overlap_exp_le (hN : N ≠ 0) (hf : Measurable f) {ε κ ℓ θ₀ θ : ℝ} (hε : 0 ≤ ε)
    (hθ₀ : θ₀ ≤ θ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hM : M * κ ≤ θ₀ * N)
    (h : ∀ r ∈ Icc (-1 : ℝ) 1, ε ≤ |r| → ∫⁻ z, ENNReal.ofReal (Real.exp (f z.1 +
      f (r * z.1 + √(1 - r ^ 2) * z.2))) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (2 * ℓ + κ * r ^ 2 / 2))) :
    ∫⁻ p in {p : (Fin N → ℤˣ) × (Fin N → ℤˣ) | ε ≤ |overlap[N, p.1, p.2]|},
      ∫⁻ x, ENNReal.ofReal (Real.exp (∑ a, f patternField[N, p.1, x a] +
        ∑ a, f patternField[N, p.2, x a])) ∂patternLaw[M, N]
        ∂(uniformOn univ).prod (uniformOn univ) ≤
      ENNReal.ofReal (Real.exp (2 * M * ℓ - (θ - θ₀) * N * ε ^ 2 / 2) * (√(1 - θ))⁻¹) := by
  have hN' : (0 : ℝ) < N := by positivity
  have hb (p : (Fin N → ℤˣ) × (Fin N → ℤˣ)) (hp : ε ≤ |overlap[N, p.1, p.2]|) :
      ∫⁻ x, ENNReal.ofReal (Real.exp (∑ a, f patternField[N, p.1, x a] +
        ∑ a, f patternField[N, p.2, x a])) ∂patternLaw[M, N] ≤
      ENNReal.ofReal (Real.exp (2 * M * ℓ - (θ - θ₀) * N * ε ^ 2 / 2) *
        Real.exp (θ / (2 * N) * (∑ i, ((p.2 i : ℤ) : ℝ) * ((p.1 i : ℤ) : ℝ)) ^ 2)) := by
    rw [lintegral_exp_sum_add_sum_patternField hN hf]
    refine (pow_le_pow_left (h _ (overlap_mem_Icc _ _) hp) M).trans ?_
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hS : ∑ i, ((p.2 i : ℤ) : ℝ) * ((p.1 i : ℤ) : ℝ) = N * overlap[N, p.1, p.2] := by
      rw [mul_inv_cancel_left₀ hN'.ne', dotProduct]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hS]
    generalize overlap[N, p.1, p.2] = r at hp
    have h1 : ε ^ 2 ≤ r ^ 2 := by rw [← sq_abs r]; gcongr
    have h2 : θ / (2 * N) * (N * r) ^ 2 = θ * N * r ^ 2 / 2 := by field_simp
    have h3 := mul_le_mul_of_nonneg_right hM (sq_nonneg r)
    have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hθ₀) hN'.le)
    rw [h2]
    linarith
  set C := Real.exp (2 * M * ℓ - (θ - θ₀) * N * ε ^ 2 / 2) with hC
  have hI (σ : Fin N → ℤˣ) : ∫⁻ σ' : Fin N → ℤˣ, ENNReal.ofReal (C * Real.exp (θ / (2 * N) *
      (∑ i, ((σ' i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2)) ∂uniformOn univ ≤
        ENNReal.ofReal (C * (√(1 - θ))⁻¹) := by
    rw [← ofReal_integral_eq_lintegral_ofReal .of_finite
      (.of_forall fun _ => by positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have h1 : 2 * ((Finset.univ : Finset (Fin N)).card : ℝ) * (θ / (2 * N)) = θ := by
      rw [Finset.card_univ, Fintype.card_fin]; field_simp
    have h2 := integral_exp_mul_sq_sum_units_le Finset.univ σ (s := θ / (2 * N)) (by positivity)
      (by rwa [h1])
    rwa [h1, ← uniformOn_pi, pi_univ] at h2
  refine (setLIntegral_mono' (toFinite _).measurableSet hb).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_prod _ (measurable_of_finite _).aemeasurable]
  refine (lintegral_mono hI).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The mean of the squared overlap of two samples from a random measure `G x` is at most `ε²` plus
the mean probability that the overlap has size at least `ε`. No measurability in `x` is needed. -/
theorem integral_sq_overlap_le_add_toReal {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] (G : X → Measure (Fin N → ℤˣ)) [∀ x, IsProbabilityMeasure (G x)]
    {ε : ℝ} (hfin : ∫⁻ x, ((G x).prod (G x)) {p | ε ≤ |overlap[N, p.1, p.2]|} ∂P ≠ ∞) :
    ∫ x, ∫ σ, ∫ σ', overlap[N, σ, σ'] ^ 2 ∂G x ∂G x ∂P ≤
      ε ^ 2 + (∫⁻ x, ((G x).prod (G x)) {p | ε ≤ |overlap[N, p.1, p.2]|} ∂P).toReal := by
  set A := {p : (Fin N → ℤˣ) × (Fin N → ℤˣ) | ε ≤ |overlap[N, p.1, p.2]|} with hA
  have hpt (x : X) : ENNReal.ofReal ‖∫ σ, ∫ σ', overlap[N, σ, σ'] ^ 2 ∂G x ∂G x‖ ≤
      ENNReal.ofReal (ε ^ 2) + ((G x).prod (G x)) A := by
    rw [← integral_prod (fun p : (Fin N → ℤˣ) × (Fin N → ℤˣ) => overlap[N, p.1, p.2] ^ 2)
      .of_finite, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
      ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_add (sq_nonneg _)
      measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_indicator_one ((toFinite A).measurableSet)]
    have h1 : ε ^ 2 = ∫ _, ε ^ 2 ∂((G x).prod (G x)) := by simp
    rw [h1, ← integral_add .of_finite .of_finite]
    refine integral_mono .of_finite .of_finite fun p => ?_
    by_cases hp : p ∈ A
    · have h2 := overlap_mem_Icc p.1 p.2
      simp only [indicator_of_mem hp, Pi.one_apply]
      nlinarith [h2.1, h2.2, sq_nonneg ε]
    · simp only [indicator_of_notMem hp, add_zero]
      exact sq_le_sq.2 ((not_le.1 hp).le.trans (le_abs_self ε))
  refine (Real.le_norm_self _).trans ((norm_integral_le_lintegral_norm _).trans ?_)
  rw [← ENNReal.toReal_ofReal (sq_nonneg ε), ← ENNReal.toReal_add ENNReal.ofReal_ne_top hfin]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin⟩) ?_
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- **Large overlaps have small probability, for a fixed number of spins.** Under the hypotheses of
`setLIntegral_overlap_exp_le`, for all real `m` and `δ`, the mean Gibbs probability of `ε ≤ |R|` is
at most the probability that the free energy per spin differs from `m` by at least `δ`, plus
`exp (2 M ℓ - 2 N (m - δ) - (θ - θ₀) N ε² / 2) / √(1 - θ)`. -/
theorem lintegral_gibbs_overlap_ge_le (hN : N ≠ 0) (hf : Measurable f) {ε κ ℓ θ₀ θ m δ : ℝ}
    (hε : 0 ≤ ε) (hθ₀ : θ₀ ≤ θ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hM : M * κ ≤ θ₀ * N)
    (h : ∀ r ∈ Icc (-1 : ℝ) 1, ε ≤ |r| → ∫⁻ z, ENNReal.ofReal (Real.exp (f z.1 +
      f (r * z.1 + √(1 - r ^ 2) * z.2))) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (2 * ℓ + κ * r ^ 2 / 2))) :
    ∫⁻ x, ((Measure.count.tilted fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a]).prod
        (Measure.count.tilted fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a]))
          {p | ε ≤ |overlap[N, p.1, p.2]|} ∂patternLaw[M, N] ≤
      patternLaw[M, N] {x | δ ≤ |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - m|} +
        ENNReal.ofReal (Real.exp (2 * M * ℓ - 2 * N * (m - δ) - (θ - θ₀) * N * ε ^ 2 / 2) *
          (√(1 - θ))⁻¹) := by
  have hN' : (0 : ℝ) < N := by positivity
  simp only [count_tilted_eq_uniformOn_tilted]
  have hE : Measurable (Function.uncurry fun (x : Fin M → Fin N → ℝ) (σ : Fin N → ℤˣ) =>
      ∑ a, f patternField[N, σ, x a]) := measurable_from_prod_countable_left fun σ => by
    simp only [Function.uncurry]; fun_prop
  refine (lintegral_tilted_prod_tilted_le _ (uniformOn univ) hE (toFinite _).measurableSet
    (Real.exp_pos (N * (m - δ)))).trans (add_le_add (measure_mono fun x hx => ?_) ?_)
  · have hx' : Real.log (∫ σ, Real.exp (∑ a, f patternField[N, σ, x a])
        ∂uniformOn (univ : Set (Fin N → ℤˣ))) < N * (m - δ) := by
      rw [Real.log_lt_iff_lt_exp (integral_exp_pos .of_finite)]
      exact hx
    rw [← perceptronFreeEnergy_eq_log_integral_uniformOn, ← inv_mul_lt_iff₀ hN'] at hx'
    have h1 : δ ≤ m - (N : ℝ)⁻¹ * perceptronFreeEnergy f x := by linarith
    exact h1.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  · refine (mul_le_mul_right (setLIntegral_overlap_exp_le hN hf hε hθ₀ hθ0 hθ hM h) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_neg]
    rw [← Real.exp_add]
    congr 3
    push_cast
    ring

/-- **Overlaps of size at least `ε` disappear.** Let `M N / N → α`, and let the free energy per
spin converge in mean to `α ℓ`. If for `ε ≤ |r| ≤ 1` the mean of `exp (f U + f V)` for a standard
Gaussian pair with covariance `r` is at most `exp (2 ℓ + κ r² / 2)` with `α κ < 1`, then the mean
Gibbs probability of `ε ≤ |R|` tends to `0`. -/
theorem tendsto_lintegral_gibbs_overlap_ge {M : ℕ → ℕ} {α ℓ ε κ : ℝ} (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1)) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hF : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - α * ℓ|
      ∂patternLaw[M N, N]) atTop (𝓝 0)) (hε : 0 < ε) (hκ : α * κ < 1)
    (h : ∀ r ∈ Icc (-1 : ℝ) 1, ε ≤ |r| → ∫⁻ z, ENNReal.ofReal (Real.exp (f z.1 +
      f (r * z.1 + √(1 - r ^ 2) * z.2))) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
        ENNReal.ofReal (Real.exp (2 * ℓ + κ * r ^ 2 / 2))) :
    Tendsto (fun N : ℕ => ∫⁻ x,
      ((Measure.count.tilted fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a]).prod
        (Measure.count.tilted fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a]))
          {p | ε ≤ |overlap[N, p.1, p.2]|} ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨θ₀, h0, h1⟩ := exists_between (max_lt hκ one_pos)
  obtain ⟨θ, h2, h3⟩ := exists_between h1
  have h0' := max_lt_iff.1 h0
  have hθ : 0 < θ := h0'.2.trans h2
  set δ := (θ - θ₀) * ε ^ 2 / 16 with hδ
  have hδ0 : 0 < δ := by have := sub_pos.2 h2; positivity
  have hD (N : ℕ) : Integrable (fun x => (N : ℝ)⁻¹ * perceptronFreeEnergy f x - α * ℓ)
      patternLaw[M N, N] :=
    ((integrable_perceptronFreeEnergy_of_integrable hi N (M N)).const_mul _).sub
      (integrable_const _)
  have hP := tendsto_measureReal_le_abs_of_tendsto_integral_abs (.of_forall hD) hF hδ0
  have hexp : Tendsto (fun N : ℕ => Real.exp (-(4 * δ) * N) * (√(1 - θ))⁻¹) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (by linarith : -(4 * δ) < 0))).mul_const (√(1 - θ))⁻¹
  have hlim := ENNReal.tendsto_ofReal (hP.add hexp)
  rw [add_zero, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  have hM1 := (hM.mul_const κ).eventually_lt_const h0'.1
  have hM2 := ((hM.sub_const α).mul_const ℓ).eventually_lt_const (by simpa using hδ0)
  filter_upwards [hM1, hM2, eventually_ne_atTop 0] with N hN1 hN2 hN
  refine (lintegral_gibbs_overlap_ge_le hN hf hε.le h2.le hθ.le h3 (m := α * ℓ) (δ := δ)
    (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hN1; exact hN1.le) h).trans ?_
  rw [ENNReal.ofReal_add measureReal_nonneg (by positivity),
    ofReal_measureReal (measure_ne_top _ _)]
  refine add_le_add_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 ?_) (by positivity))) _
  have h5 := mul_le_mul_of_nonneg_left hN2.le (Nat.cast_nonneg (α := ℝ) N)
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN)] at h5
  have h6 : (θ - θ₀) * N * ε ^ 2 / 2 = 8 * (N * δ) := by rw [hδ]; ring
  rw [h6]
  linarith

/-- **The overlap concentrates at zero, by the second moment.** Let `M N / N → α`, and let the free
energy per spin converge in mean to `α ℓ`. Suppose that for every `ε > 0` there is `κ` with `α κ <
1` such that for `ε ≤ |r| ≤ 1` the mean of `exp (f U + f V)` for a standard Gaussian pair with
covariance `r` is at most `exp (2 ℓ + κ r² / 2)`. Then `𝔼 ⟨R²⟩ → 0` for the overlap `R` of two
samples from the Gibbs measure. The activation `f` is only measurable and integrable. -/
theorem tendsto_integral_sq_overlap_of_pair_le {M : ℕ → ℕ} {α ℓ : ℝ} (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1)) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hF : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy f x - α * ℓ|
      ∂patternLaw[M N, N]) atTop (𝓝 0))
    (h : ∀ ε > 0, ∃ κ, α * κ < 1 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, ε ≤ |r| → ∫⁻ z, ENNReal.ofReal
      (Real.exp (f z.1 + f (r * z.1 + √(1 - r ^ 2) * z.2)))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
          ENNReal.ofReal (Real.exp (2 * ℓ + κ * r ^ 2 / 2))) :
    Tendsto (fun N : ℕ => ∫ x, ∫ σ, ∫ σ', overlap[N, σ, σ'] ^ 2
      ∂(Measure.count.tilted fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a])
      ∂(Measure.count.tilted fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a])
      ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun N => ha.trans_le <| integral_nonneg fun _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _, fun η hη => ?_⟩
  obtain ⟨κ, hκ, hr⟩ := h (√(η / 2)) (Real.sqrt_pos.2 (half_pos hη))
  have hlim := tendsto_lintegral_gibbs_overlap_ge hf hi hM hF (Real.sqrt_pos.2 (half_pos hη)) hκ hr
  filter_upwards [hlim.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hη))] with N hN
  have : ∀ x : Fin (M N) → Fin N → ℝ, IsProbabilityMeasure (Measure.count.tilted
      fun σ : Fin N → ℤˣ => ∑ a, f patternField[N, σ, x a]) :=
    fun x => isProbabilityMeasure_tilted .of_finite
  refine (integral_sq_overlap_le_add_toReal _ hN.ne_top).trans_lt ?_
  have h1 := (ENNReal.toReal_lt_toReal hN.ne_top ENNReal.ofReal_ne_top).2 hN
  rw [ENNReal.toReal_ofReal (half_pos hη).le] at h1
  rw [Real.sq_sqrt (half_pos hη).le]
  linarith

/-- **The pair moment of `log cosh (β x)` away from correlation zero.** Let `0 ≤ α` and `α β⁴ ≤ 1`.
For every `ε > 0` there is `κ` with `α κ < 1` such that for `ε ≤ |r| ≤ 1` the mean of
`cosh (β U) cosh (β V)` for a standard Gaussian pair with covariance `r` is at most
`exp (β² + κ r² / 2)`. The inequality `α κ < 1` is strict also on the line `α β⁴ = 1`, because
`log cosh x < x² / 2` for `x ≠ 0`. -/
theorem exists_lintegral_exp_log_cosh_add_log_cosh_le {α β ε : ℝ} (hα : 0 ≤ α)
    (hαβ : α * β ^ 4 ≤ 1) (hε : 0 < ε) :
    ∃ κ, α * κ < 1 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, ε ≤ |r| → ∫⁻ z, ENNReal.ofReal
      (Real.exp (Real.log (Real.cosh (β * z.1)) +
        Real.log (Real.cosh (β * (r * z.1 + √(1 - r ^ 2) * z.2)))))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) ≤
          ENNReal.ofReal (Real.exp (2 * (β ^ 2 / 2) + κ * r ^ 2 / 2)) := by
  obtain ⟨κ, hκ, h⟩ : ∃ κ, α * κ < 1 ∧ ∀ r ∈ Icc (-1 : ℝ) 1, ε ≤ |r| →
      Real.log (Real.cosh (β ^ 2 * r)) ≤ κ * r ^ 2 / 2 := by
    rcases eq_or_ne β 0 with rfl | hβ
    · exact ⟨0, by simp, fun r _ _ => by simp⟩
    · obtain ⟨κ, hκ, h⟩ := Real.exists_lt_sq_forall_log_cosh_mul_le (pow_ne_zero 2 hβ)
        (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs))
        (K := Icc (-1 : ℝ) 1 ∩ {r | ε ≤ |r|}) fun h => (abs_pos.1 (hε.trans_le h.2)) rfl
      refine ⟨κ, ?_, fun r hr hr' => h r ⟨hr, hr'⟩⟩
      rcases hα.eq_or_lt with rfl | hα
      · simp
      · refine (mul_lt_mul_of_pos_left hκ hα).trans_le (le_trans (le_of_eq ?_) hαβ)
        ring
  refine ⟨κ, hκ, fun r hr hr' => ?_⟩
  obtain ⟨h1, h2⟩ := integrable_and_integral_cosh_mul_cosh_gaussianReal_prod β hr
  simp only [Real.exp_add, Real.exp_log (Real.cosh_pos _)]
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun _ => mul_nonneg
    (Real.cosh_pos _).le (Real.cosh_pos _).le), h2, mul_div_cancel₀ _ two_ne_zero]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  exact (Real.log_le_iff_le_exp (Real.cosh_pos _)).1 (h r hr hr')

/-- **The overlap of a two-layer machine vanishes up to the critical line.** Let `M N / N → α` and
`α β⁴ ≤ 1`. For `N` visible and `M N` hidden units with values `±1` and the couplings
`β N^{-1/2} g`, the Gibbs measure of the visible layer is the one of the perceptron with the
activation `log cosh (β x)`. The overlap `R` of two samples from it satisfies `𝔼 ⟨R²⟩ → 0`, without
any added perturbation, also on the line `α β⁴ = 1`. -/
theorem tendsto_integral_sq_overlap_log_cosh_of_mul_le_one {M : ℕ → ℕ} {α β : ℝ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hαβ : α * β ^ 4 ≤ 1) :
    Tendsto (fun N : ℕ => ∫ x, ∫ σ, ∫ σ', overlap[N, σ, σ'] ^ 2
      ∂(Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a])))
      ∂(Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, Real.log (Real.cosh (β * patternField[N, σ, x a])))
      ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  have hm : Measurable fun y => Real.log (Real.cosh (β * y)) := by fun_prop
  have hi : Integrable (fun y => Real.log (Real.cosh (β * y))) (gaussianReal 0 1) := by
    simpa using integrable_log_cosh_affine_gaussianReal β 0
  have he : Integrable (fun y => Real.exp (Real.log (Real.cosh (β * y)))) (gaussianReal 0 1) := by
    simpa using integrable_exp_log_cosh_add_mul 0 β
  have hF := tendsto_integral_abs_perceptronFreeEnergy_sub_of_integrable hm hi he hM
  rw [perceptronParisiValue_log_cosh hα hαβ] at hF
  have h := tendsto_integral_sq_overlap_of_pair_le (f := fun y => Real.log (Real.cosh (β * y)))
    (ℓ := β ^ 2 / 2) hm hi hM hF
  beta_reduce at h
  exact h fun ε hε => exists_lintegral_exp_log_cosh_add_log_cosh_le hα hαβ hε

end SpinGlasses
