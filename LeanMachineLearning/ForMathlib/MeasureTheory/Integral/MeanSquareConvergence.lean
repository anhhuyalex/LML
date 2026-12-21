/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralPowJensen
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convergence of a moment to zero gives convergence of the means

Let `D n` be a function on a probability space `Ω n` that may depend on `n`. If a moment
`∫⁻ ‖D n‖ ^ p` with `p ≠ 0` tends to `0`, then so do `∫⁻ ‖D n‖` and `∫ D n`. The proof is Jensen's
inequality `(∫⁻ ‖D‖) ^ p ≤ ∫⁻ ‖D‖ ^ p`.

## Main declarations

* `MeasureTheory.tendsto_lintegral_zero_of_tendsto_lintegral_pow`: for functions with values in
  `[0, ∞]`.
* `MeasureTheory.tendsto_integral_zero_of_tendsto_lintegral_enorm_pow`: for functions with values
  in a normed space.
* `MeasureTheory.tendsto_integral_zero_of_lintegral_ofReal_sq`: the case of real functions and the
  second moment.
* `MeasureTheory.tendsto_lintegral_ofReal_abs_zero_of_tendsto_integral_sq`: the first absolute
  moments of square integrable functions.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]

/-- If the `n`-th moments `∫⁻ (f i) ^ n` of nonnegative functions tend to `0` on probability spaces
that may vary with `i`, then the means `∫⁻ f i` tend to `0`. -/
theorem tendsto_lintegral_zero_of_tendsto_lintegral_pow {f : ∀ i, Ω i → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) (P i)) {n : ℕ} (hn : n ≠ 0)
    (h : Tendsto (fun i => ∫⁻ ω, f i ω ^ n ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, f i ω ∂P i) l (𝓝 0) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hroot := (ENNReal.continuous_rpow_const (y := (n : ℝ)⁻¹)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hn')] at hroot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hroot (fun _ => zero_le)
    fun i => ?_
  rw [Function.comp_apply, ENNReal.le_rpow_inv_iff hn', ENNReal.rpow_natCast]
  exact pow_lintegral_le_lintegral_pow (hf i) hn

/-- If the `n`-th moments `∫⁻ ‖D i‖ ^ n` of functions with values in a normed space tend to `0` on
probability spaces that may vary with `i`, then the means `∫ D i` tend to `0`. -/
theorem tendsto_integral_zero_of_tendsto_lintegral_enorm_pow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ∀ i, Ω i → E} (hD : ∀ i, AEStronglyMeasurable (D i) (P i)) {n : ℕ}
    (hn : n ≠ 0) (h : Tendsto (fun i => ∫⁻ ω, ‖D i ω‖ₑ ^ n ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_zero_of_tendsto_lintegral_pow (fun i => (hD i).eNorm) hn h)
  refine squeeze_zero_norm (fun i => ?_) h1
  simpa only [Function.comp_apply, ofReal_norm] using norm_integral_le_lintegral_norm (D i)

/-- If the second moments `∫⁻ (D i)²` tend to `0` on probability spaces that may vary with `i`, then
the means `∫ D i` tend to `0`. -/
theorem tendsto_integral_zero_of_lintegral_ofReal_sq {D : ∀ i, Ω i → ℝ}
    (hD : ∀ i, AEMeasurable (D i) (P i))
    (h : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (D i ω ^ 2) ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, D i ω ∂P i) l (𝓝 0) := by
  refine tendsto_integral_zero_of_tendsto_lintegral_enorm_pow
    (fun i => (hD i).aestronglyMeasurable) two_ne_zero ?_
  refine h.congr fun i => lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- If the second moments `∫ (D i)²` of square integrable functions tend to `0` on probability
spaces that may vary with `i`, then `∫⁻ |D i|` tends to `0`. -/
theorem tendsto_lintegral_ofReal_abs_zero_of_tendsto_integral_sq {D : ∀ i, Ω i → ℝ}
    (hD : ∀ i, MemLp (D i) 2 (P i))
    (h : Tendsto (fun i => ∫ ω, D i ω ^ 2 ∂P i) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal |D i ω| ∂P i) l (𝓝 0) := by
  refine tendsto_lintegral_zero_of_tendsto_lintegral_pow
    (fun i => (hD i).aestronglyMeasurable.aemeasurable.norm.ennreal_ofReal) two_ne_zero ?_
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.tendsto_ofReal h).congr fun i => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hD i).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
  simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

end MeasureTheory
