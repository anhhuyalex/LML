/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.IidCoordinates
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExponentialLawLargeNumbers
import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergence

/-!
# Convergence of empirical measures with a growth

Let `ρ` be a probability measure, and let `x k`, `k < M`, be independent with the law `ρ`. Let
`n → ∞` and `M / n → α`. The measures `n⁻¹ ∑ k, δ_{x k}` converge to `α ρ` against all continuous
functions with `|f| ≤ C (1 + w)` for a weight `w ≥ 0`:

* outside events of exponentially small probability, if `exp (θ w)` is integrable for some `θ > 0`;
* outside events whose probability tends to zero, if `w` is integrable.

Here `n` need not be equal to `M`, so `α` is the number of samples per dimension, and `α = 0` is
allowed.

## Main results

* `ProbabilityTheory.tendstoWithGrowth_empirical_exponentiallyLikely`
* `ProbabilityTheory.tendstoWithGrowth_empirical_asymptoticallyLikely`
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} {n M : ι → ℕ} {ρ : Measure X}
  [IsProbabilityMeasure ρ] {α : ℝ≥0}

/-- A bound for the error of the integral against an empirical measure. -/
private theorem dist_inv_mul_lt {N : ℕ} (hN : 0 < N) {s m a ε : ℝ} {K : ℕ}
    (h1 : |s - K * m| < ε / 2 * N) (h2 : |(K : ℝ) / N - a| * |m| < ε / 2) :
    dist ((N : ℝ)⁻¹ * s) (a * m) < ε := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have e : (N : ℝ)⁻¹ * s - a * m = (N : ℝ)⁻¹ * (s - K * m) + ((K : ℝ) / N - a) * m := by
    field_simp
    ring
  rw [Real.dist_eq, e]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hN')]
  have h3 : (N : ℝ)⁻¹ * |s - K * m| < ε / 2 := by
    rwa [inv_mul_lt_iff₀ hN', mul_comm (N : ℝ)]
  linarith only [h2, h3]

/-- The part of the error that does not depend on the sample. -/
private theorem eventually_card_div_sub_mul_lt
    (hM : Tendsto (fun i => (M i : ℝ) / n i) l (𝓝 α)) (m : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, |(M i : ℝ) / n i - α| * |m| < ε := by
  have h : Tendsto (fun i => |(M i : ℝ) / n i - α| * |m|) l (𝓝 0) := by
    simpa using ((hM.sub_const (α : ℝ)).abs).mul_const |m|
  exact h.eventually (gt_mem_nhds hε)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [MeasurableSingletonClass X] {w : X → ℝ}

/-- **Empirical measures converge with the growth `w`, outside events of exponentially small
probability**, if an exponential moment of `w` is finite. -/
theorem tendstoWithGrowth_empirical_exponentiallyLikely (hw : ∀ x, 0 ≤ w x) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x => Real.exp (θ * w x)) ρ) (hn : Tendsto n l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / n i) l (𝓝 α)) :
    TendstoWithGrowth w
      (fun x : Σ i, Fin (M i) → X => (n x.1 : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (x.2 k))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => ρ) (α • ρ) := by
  refine tendstoWithGrowth_iff.2 fun f hf ⟨C, hC⟩ => ?_
  simp only [integral_smul_sum_dirac]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  have hfm := hf.measurable
  have heval := measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) 0
  simp only [← (Measure.measurePreserving_prefixMap ρ _).map_eq]
  refine tendsto_exponentiallyLikely_map (P := fun _ => Measure.infinitePi fun _ : ℕ => ρ)
    (φ := fun i ω (k : Fin (M i)) => ω k)
    (fun i => (measurable_pi_iff.2 fun k => measurable_pi_apply _).aemeasurable)
    (X := fun i x => (n i : ℝ)⁻¹ * ∑ k, f (x k)) (fun i => by fun_prop) ?_
  have hC' : 0 < |C| + 1 := by positivity
  have hexp : Integrable (fun ω : ℕ → X => Real.exp (θ / (|C| + 1) * |f (ω 0)|))
      (Measure.infinitePi fun _ => ρ) := by
    refine heval.integrable_comp_of_integrable (g := fun x => Real.exp (θ / (|C| + 1) * |f x|)) ?_
    refine (hint.const_mul (Real.exp θ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hC']
    have h1 : |f x| ≤ (|C| + 1) * (1 + w x) := (hC x).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (by linarith only [hw x]))
    linarith only [mul_le_mul_of_nonneg_left h1 hθ.le]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, hc, hLLN⟩ := exists_measureReal_le_abs_sum_sub_le_exp
    (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => f) fun _ => hfm)
    (fun k => identDistrib_comp_eval_infinitePi ρ hfm k 0) (div_pos hθ hC') hexp (α + 1)
    (half_pos hε)
  refine eventually_exponentiallyLikely_of_measureReal_le (K := max 2 c⁻¹) (by positivity) ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0), eventually_card_div_sub_mul_lt hM
    (∫ x, f x ∂ρ) (half_pos hε), hM.eventually (gt_mem_nhds (lt_add_one (α : ℝ)))] with i hi h1 h2
  have hi' : (0 : ℝ) < n i := Nat.cast_pos.2 hi
  refine (measureReal_mono fun ω hω => ?_).trans ((hLLN (n i) (M i)
    ((div_lt_iff₀ hi').1 h2).le).trans ?_)
  · rw [mem_ofPred_eq, ← integral_map heval.aemeasurable (by fun_prop), heval.map_eq]
    by_contra! hlt
    rw [Finset.sum_range] at hlt
    exact hω (dist_inv_mul_lt hi hlt h1)
  · refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    calc (n i : ℝ) = c * n i * c⁻¹ := by field_simp
      _ ≤ c * n i * max 2 c⁻¹ := by gcongr; exact le_max_right _ _

/-- **Empirical measures converge with the growth `w`, with probability tending to one**, if `w` is
integrable. -/
theorem tendstoWithGrowth_empirical_asymptoticallyLikely (hint : Integrable w ρ)
    (hn : Tendsto n l atTop) (hM : Tendsto (fun i => (M i : ℝ) / n i) l (𝓝 α)) :
    TendstoWithGrowth w
      (fun x : Σ i, Fin (M i) → X => (n x.1 : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (x.2 k))
      (asymptoticallyLikely l fun i => Measure.pi fun _ : Fin (M i) => ρ) (α • ρ) := by
  refine tendstoWithGrowth_iff.2 fun f hf ⟨C, hC⟩ => ?_
  simp only [integral_smul_sum_dirac]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_natCast]
  have hfm := hf.measurable
  have hfi : Integrable f ρ :=
    (((integrable_const 1).add hint).const_mul C).mono' (by fun_prop) (ae_of_all _ hC)
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_asymptoticallyLikely_iff.2 ?_
  refine (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).1 ?_
  refine tendsto_order.2 ⟨fun b hb => .of_forall fun i => hb.trans_le ENNReal.toReal_nonneg,
    fun b hb => ?_⟩
  rw [ENNReal.toReal_zero] at hb
  have hη : 0 < b * ε / (4 * (α + 1)) := by positivity
  obtain ⟨C', -, hC'⟩ := exists_forall_integral_abs_sum_sub_le hfi hη
  filter_upwards [hn.eventually (eventually_gt_atTop 0), eventually_card_div_sub_mul_lt hM
    (∫ x, f x ∂ρ) (half_pos hε), hM.eventually (gt_mem_nhds (lt_add_one (α : ℝ))),
    ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop
      (by positivity : 0 < b * ε / 4)).eventually (eventually_gt_atTop C')] with i hi h1 h2 h3
  have hi' : (0 : ℝ) < n i := Nat.cast_pos.2 hi
  have hint' : Integrable (fun x : Fin (M i) → X => |∑ k, f (x k) - M i * ∫ x, f x ∂ρ|)
      (Measure.pi fun _ => ρ) :=
    ((integrable_sum_comp_eval fun _ => hfi).sub (integrable_const _)).abs
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint'
    (ε / 2 * n i)).trans (hC' (M i))
  have h4 : b * ε / (4 * (α + 1)) * M i ≤ b * ε / 4 * n i := by
    calc b * ε / (4 * (α + 1)) * M i ≤ b * ε / (4 * (α + 1)) * ((α + 1) * n i) := by
          gcongr
          exact ((div_lt_iff₀ hi').1 h2).le
      _ = b * ε / 4 * n i := by field_simp
  refine lt_of_le_of_lt (measureReal_mono fun ω hω => ?_) (lt_of_mul_lt_mul_left
    (hmarkov.trans_lt (?_ : _ < ε / 2 * n i * b)) (by positivity))
  · by_contra hlt
    rw [mem_ofPred_eq, not_le] at hlt
    exact hω (dist_inv_mul_lt hi hlt h1)
  · rw [Function.comp_apply] at h3
    linarith only [h3, h4]

end ProbabilityTheory
