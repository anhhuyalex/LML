/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelMutualInfo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.Basic
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeEndpoints
import Mathlib.Probability.Independence.Integration

/-!
# Mutual information of the spike-Wigner model

The observation of the spike-Wigner model is an additive Gaussian channel for the signal
`(xᵢ xⱼ / √N)`, `i ≤ j`. So its mean free entropy is the channel free entropy, and the limit of the
free entropy gives the limit of the mutual information per variable.

## Main results

* `ProbabilityTheory.gaussianChannelFreeEntropy_spikeWigner`: the channel free entropy is
  `𝔼 log Z_B`.
* `ProbabilityTheory.tendsto_gaussianChannelMutualInfo_spikeWigner`:
  `I / N → lam (𝔼 x²)² / 4 - sup_m f_RS(m)`.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (12.101)-(12.103).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped NNReal Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem measurable_spikeWignerSignal_apply (lam : ℝ) (p : SymPairs ι) :
    Measurable fun x : ι → ℝ => spikeWignerSignal lam x p := by
  simp only [spikeWignerSignal_def]
  fun_prop

/-- The coordinates of the rank-one signal of a bounded prior have second moments. -/
private theorem memLp_two_spikeWignerSignal (hμ : ∀ᵐ x ∂μ, |x| ≤ R) (lam : ℝ) (p : SymPairs ι) :
    MemLp (fun x => spikeWignerSignal lam x p) 2 (Measure.pi fun _ : ι => μ) := by
  refine .of_bound (measurable_spikeWignerSignal_apply lam p).aestronglyMeasurable
    (√(lam / Fintype.card ι) * R * R) ((Measure.ae_forall_pi_of_ae μ hμ).mono fun x hx => ?_)
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx p.val.1)
  rw [spikeWignerSignal_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hx _) (sqrt_nonneg _)) (hx _) (abs_nonneg _)
    (by positivity)

/-- **The spike-Wigner model as a Gaussian channel** (Zdeborová, (12.101)): the free entropy of the
channel with input `(x*ᵢ x*ⱼ / √N)`, `i ≤ j`, at signal-to-noise ratio `lam` is `𝔼 log Z_B`. -/
theorem gaussianChannelFreeEntropy_spikeWigner (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ}
    (hlam : 0 < lam) :
    gaussianChannelFreeEntropy ((Measure.pi fun _ : ι => μ).map fun x =>
        WithLp.toLp 2 (spikeWignerSignal 1 x)) lam =
      ∫ x₀, ∫ ξ, log (spikeWignerZ μ lam x₀ ξ) ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ) := by
  rw [← separableFreeEntropy_pairs_eq]
  refine (gaussianChannelFreeEntropy_map_toLp (measurable_spikeWignerSignal_apply 1)
    (memLp_two_spikeWignerSignal hμ 1) hlam).trans (separableFreeEntropy_congr_mul _ fun p x => ?_)
  rw [spikeWignerSignal_def, div_eq_mul_one_div lam, sqrt_mul hlam.le]
  ring

/-- The second mixed moments of the coordinates of a product measure. -/
private theorem integral_sq_mul_sq_pi (i j : ι) :
    ∫ x, x i ^ 2 * x j ^ 2 ∂Measure.pi (fun _ : ι => μ) = (∫ x, x ^ 2 ∂μ) ^ 2 +
      if i = j then (∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2 else 0 := by
  split_ifs with hij
  · subst hij
    simp only [← pow_add]
    rw [integral_comp_eval (μ := fun _ : ι => μ) (i := i) (f := fun a => a ^ (2 + 2))
      (by fun_prop)]
    ring
  have h := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ (a : ℝ) => a ^ 2)
    fun _ => by fun_prop).indepFun hij
  rw [add_zero, sq (∫ x, x ^ 2 ∂μ)]
  refine (h.integral_fun_mul_eq_mul_integral (Measurable.aestronglyMeasurable (by fun_prop))
    (Measurable.aestronglyMeasurable (by fun_prop))).trans ?_
  congr 1 <;> exact integral_comp_eval (μ := fun _ : ι => μ) (f := fun a => a ^ 2) (by fun_prop)

/-- The mean squared norm of the rank-one signal. -/
theorem integral_norm_sq_map_spikeWignerSignal [Nonempty ι] (hμ : ∀ᵐ x ∂μ, |x| ≤ R) :
    ∫ y, ‖y‖ ^ 2 ∂(Measure.pi fun _ : ι => μ).map (fun x =>
        WithLp.toLp 2 (spikeWignerSignal 1 x)) =
      Fintype.card ι * (∫ x, x ^ 2 ∂μ) ^ 2 / 2 +
        ((∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2 / 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set E := fun i j : ι => ∫ x, x i ^ 2 * x j ^ 2 ∂Measure.pi fun _ : ι => μ with hE
  have hsum : ∫ y, ‖y‖ ^ 2 ∂(Measure.pi fun _ : ι => μ).map (fun x =>
      WithLp.toLp 2 (spikeWignerSignal 1 x)) =
      (∑ p : SymPairs ι, E p.val.1 p.val.2) / Fintype.card ι := by
    rw [sum_div]
    refine (integral_norm_sq_map_toLp (measurable_spikeWignerSignal_apply 1)
      (memLp_two_spikeWignerSignal hμ 1)).trans (sum_congr rfl fun p _ => ?_)
    rw [hE, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [spikeWignerSignal_def, mul_pow]
    rw [sq_sqrt (by positivity)]
    ring
  have hE' (i j : ι) : E i j = (∫ x, x ^ 2 ∂μ) ^ 2 +
      if i = j then (∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2 else 0 :=
    integral_sq_mul_sq_pi i j
  have h2 := two_mul_sum_symPairs_eq E fun i j => by simp only [hE, mul_comm]
  have h3 : (∑ i, ∑ j, E i j) + ∑ i, E i i =
      Fintype.card ι ^ 2 * (∫ x, x ^ 2 ∂μ) ^ 2 +
        Fintype.card ι * (2 * (∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2) := by
    have hrow (i : ι) : ∑ j, E i j = Fintype.card ι * (∫ x, x ^ 2 ∂μ) ^ 2 +
        ((∫ x, x ^ 4 ∂μ) - (∫ x, x ^ 2 ∂μ) ^ 2) := by
      simp only [hE', sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, nsmul_eq_mul]
    have hdiag (i : ι) : E i i = ∫ x, x ^ 4 ∂μ := by rw [hE', ite_eq_left rfl]; ring
    simp only [hrow, hdiag, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  field_simp
  linear_combination h2 + h3

/-- **Mutual information of the spike-Wigner model** (Zdeborová, (12.103)): for a bounded prior and
`lam > 0`, the mutual information between the rank-one signal and the observation, per variable,
tends to `lam (𝔼 x²)² / 4` minus the limit of the free entropy. -/
theorem tendsto_gaussianChannelMutualInfo_spikeWigner (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun N : ℕ => gaussianChannelMutualInfo ((Measure.pi fun _ : Fin (N + 1) => μ).map
        fun x => WithLp.toLp 2 (spikeWignerSignal 1 x)) lam / ((N + 1 : ℕ) : ℝ)) atTop
      (𝓝 (lam * (∫ x, x ^ 2 ∂μ) ^ 2 / 4 -
        sSup (spikeRSFreeEntropy μ lam '' Icc 0 (R ^ 2)))) := by
  set ρ := ∫ x, x ^ 2 ∂μ with hρ
  set κ := ∫ x, x ^ 4 ∂μ
  have h1 : Tendsto (fun N : ℕ => (κ - ρ ^ 2 / 2) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 := (((tendsto_const_nhds (x := ρ ^ 2 / 2)).add h1).const_mul (lam / 2)).sub
    (tendsto_integral_log_spikeWignerZ hμ hlam.le)
  rw [show lam * ρ ^ 2 / 4 = lam / 2 * (ρ ^ 2 / 2 + 0) by ring]
  refine h2.congr' (Eventually.of_forall fun N => Eq.symm ?_)
  dsimp only
  rw [gaussianChannelMutualInfo_def, gaussianChannelFreeEntropy_spikeWigner hμ hlam,
    integral_norm_sq_map_spikeWignerSignal hμ, Fintype.card_fin, ← hρ]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end ProbabilityTheory
