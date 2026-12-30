/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SideChannelConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalConcentration
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The variance of the log-partition function of a separable Gaussian channel

For a product prior on the hidden signal, the log-partition function `log Z (ξ, z)` of the channel
`Y_k = a_k u_k(ξ) + z_k`, `|u_k| ≤ B`, fluctuates in the noise by Gaussian concentration and in the
signal by the Efron–Stein inequality: if changing the coordinate `ξ_i` moves the kernel
`x ↦ ∑_k a_k² u_k(ξ) u_k(x)` by at most `c_i`, then
`Var (log Z) ≤ 2 B² ∑_k a_k² + ∑_i c_i²`.

## Main results

* `ProbabilityTheory.variance_separableLogZ_pi_le`.

## References

* J. Barbier, *Overlap matrix concentration in optimal Bayesian inference*, Inf. Inference
  (2020), arXiv:1904.02808.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

variable {K : Type*} [Fintype K]

/-- Changing the hidden signal moves the log-partition function at most as much as it moves the
kernel `x ↦ ∑_k a_k² u_k(ξ) u_k(x)`. -/
theorem abs_separableLogZ_sub_le_of_kernel {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] [NeZero ν] {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) {ξ ξ' : α} {c : ℝ}
    (hc : ∀ x, |∑ k, a k ^ 2 * (u k ξ - u k ξ') * u k x| ≤ c) (z : K → ℝ) :
    |separableLogZ ν a u ξ z - separableLogZ ν a u ξ' z| ≤ c := by
  have hm (η : α) : Measurable fun x =>
      ∑ j, (((a j * u j η) + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2) :=
    Finset.measurable_sum _ fun j _ => (((hu j).const_mul _).const_mul _).sub
      ((((hu j).const_mul _).pow_const 2).div_const 2)
  have hi (η : α) : Integrable (fun x => Real.exp
      (∑ j, (((a j * u j η) + z j) * (a j * u j x) - (a j * u j x) ^ 2 / 2))) ν := by
    refine integrable_of_measurable_bound (hm η).exp
      (M := Real.exp (∑ j, |(a j * u j η) + z j| * (|a j| * B))) fun x => ?_
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (Finset.sum_le_sum fun j _ => ?_)
    refine (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul (a j)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hub j x) (abs_nonneg _))
      (abs_nonneg _)
  rw [separableLogZ_def, separableLogZ_def]
  refine abs_log_integral_exp_sub_le (hi ξ) (hi ξ') (ae_of_all _ fun x => ?_)
  rw [← Finset.sum_sub_distrib]
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)) (hc x)
  ring

/-- **Gaussian fluctuations** of the log-partition function at a fixed hidden signal. -/
theorem variance_separableLogZ_noise_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] [NeZero ν] {u : K → α → ℝ} (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) (ξ : α) :
    Var[fun z => separableLogZ ν a u ξ z; Measure.pi fun _ : K => gaussianReal 0 1] ≤
      2 * (B ^ 2 * ∑ k, a k ^ 2) := by
  set v := B ^ 2 * ∑ k, a k ^ 2 with hv
  have hv0 : 0 ≤ v := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hav (x : α) : (fun k => a k * u k x) ⬝ᵥ (fun k => a k * u k x) ≤ v := by
    rw [hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hub k x) 2
    rw [sq_abs] at h
    calc a k * u k x * (a k * u k x) = a k ^ 2 * u k x ^ 2 := by ring
      _ ≤ a k ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = B ^ 2 * a k ^ 2 := mul_comm _ _
  have h := hasSubgaussianMGF_log_integral_exp_gaussianSignalEnergy (G := ν)
    (a := fun x k => a k * u k x) (Measurable.of_eval fun k => (hu k).const_mul (a k)) hav
    (fun k => a k * u k ξ)
  have e : (fun z => separableLogZ ν a u ξ z) = fun z => Real.log (∫ s, Real.exp
      (∑ k, (((fun k => a k * u k ξ) + z) k * (a k * u k s) - (a k * u k s) ^ 2 / 2)) ∂ν) := by
    funext z
    exact separableLogZ_def _ _ _ _ _
  rw [← e] at h
  refine h.variance_le.trans_eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal v hv0]
  rfl

/-- **Efron–Stein** for the mean over the noise of the log-partition function. -/
theorem variance_integral_separableLogZ_le {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] {u : K → (∀ i, Ω i) → ℝ} (hu : ∀ k, Measurable (u k))
    {B : ℝ} (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) {c : I → ℝ}
    (hc : ∀ i (ξ : ∀ i, Ω i) (y : Ω i) x,
      |∑ k, a k ^ 2 * (u k ξ - u k (Function.update ξ i y)) * u k x| ≤ c i) :
    Var[fun ξ => ∫ z, separableLogZ (Measure.pi μ) a u ξ z
        ∂Measure.pi (fun _ : K => gaussianReal 0 1); Measure.pi μ] ≤ ∑ i, c i ^ 2 := by
  set γ := Measure.pi fun _ : K => gaussianReal 0 1 with hγ
  have hFm : Measurable fun ξ => ∫ z, separableLogZ (Measure.pi μ) a u ξ z ∂γ :=
    (measurable_separableLogZ hu a).stronglyMeasurable.integral_prod_right'.measurable
  have hint (η : ∀ i, Ω i) : Integrable (fun z => separableLogZ (Measure.pi μ) a u η z) γ :=
    integrable_separableLogZ hu hub a (A := ∑ k, |a k|) (fun k =>
      Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_univ k)) η
  have hy (i : I) : Nonempty (Ω i) := inferInstance
  refine variance_pi_le_sum_sq_of_abs_sub_le (μ := μ) hFm
    (ψ := fun i ξ => ∫ z, separableLogZ (Measure.pi μ) a u
      (Function.update ξ i (Classical.choice (hy i))) z ∂γ)
    (fun i => hFm.comp (measurable_update_left (a := i))) (fun i ξ y => by
      simp only [Function.update_idem]) fun i ξ => ?_
  rw [← integral_sub (hint _) (hint _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := c i) (ae_of_all _ fun z => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]
  exact abs_separableLogZ_sub_le_of_kernel hu hub a (hc i ξ _) z

/-- **The variance of the log-partition function** of a separable Gaussian channel with a product
prior. -/
theorem variance_separableLogZ_pi_le {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] {u : K → (∀ i, Ω i) → ℝ} (hu : ∀ k, Measurable (u k))
    {B : ℝ} (hub : ∀ k x, |u k x| ≤ B) (a : K → ℝ) {c : I → ℝ}
    (hc : ∀ i (ξ : ∀ i, Ω i) (y : Ω i) x,
      |∑ k, a k ^ 2 * (u k ξ - u k (Function.update ξ i y)) * u k x| ≤ c i) :
    Var[fun p => separableLogZ (Measure.pi μ) a u p.1 p.2;
        (Measure.pi μ).prod (Measure.pi fun _ : K => gaussianReal 0 1)] ≤
      2 * (B ^ 2 * ∑ k, a k ^ 2) + ∑ i, c i ^ 2 := by
  set γ := Measure.pi fun _ : K => gaussianReal 0 1 with hγ
  set f := fun p : (∀ i, Ω i) × (K → ℝ) => separableLogZ (Measure.pi μ) a u p.1 p.2 with hf
  have hfm : Measurable f := measurable_separableLogZ hu a
  set v := B ^ 2 * ∑ k, a k ^ 2 with hv
  have hv0 : 0 ≤ v := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hL : MemLp f 2 ((Measure.pi μ).prod γ) := memLp_separableLogZ (Measure.pi μ) hu hub a
  have hz (ξ : ∀ i, Ω i) : Var[fun z => f (ξ, z); γ] ≤ 2 * v :=
    variance_separableLogZ_noise_le hu hub a ξ
  have hξ := variance_integral_separableLogZ_le μ hu hub a hc
  rw [variance_prod_eq hL]
  refine add_le_add ?_ hξ
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => variance_nonneg _ _)
    (integrable_const (2 * v)) (ae_of_all _ hz)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

end ProbabilityTheory
