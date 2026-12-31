/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.HoeffdingLogSumExp
import TauCeti.Probability.Distributions.Gaussian.SmallBall
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Neurons with an uncertain sign under Gaussian initialization

For a Gaussian weight matrix `W₀` with `m` rows, the number of rows `w` with `|w ⬝ x| ≤ τ ‖x‖` is at
most `m τ + √(m/2 · ln(1/δ))` with probability at least `1 − δ`. This is Lemma 4.2 in Section 4.2 of
the deep learning theory notes (Telgarsky 2021). The proof combines a bound for the Gaussian density
with Hoeffding's inequality.

## Main results

* `NTK.signAmbiguous` : the set of these rows.
* `NTK.prob_signAmbiguous_le_tau` : the probability for one row is at most `τ`.
* `NTK.reluSignConcentration` : Lemma 4.2.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory NNReal Filter
open scoped Matrix

namespace NTK

variable {d m : ℕ}

/-! ### Sign concentration under Gaussian initialization (Lemma 4.2) -/

/-- The set of neuron indices whose inner product with `x` is small in absolute value.
  `signAmbiguous τ x W₀ = {j : |wⱼ₀ᵀx| ≤ τ‖x‖}`. -/
noncomputable def signAmbiguous (τ : ℝ) (x : Fin d → ℝ) (W₀ : Fin m → Fin d → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j =>
    |∑ k : Fin d, W₀ j k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x))

/-- The linear map sending a row vector `w` to the dot product `∑ k, w k * x k`. -/
noncomputable def dotMap {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ k, w k * x k
  map_add' w₁ w₂ := by simp [Finset.sum_add_distrib, add_mul]
  map_smul' c w := by simp [Finset.mul_sum, mul_assoc]

/-- The continuous linear functional associated to `dotMap x`. -/
noncomputable def dotCLM {d : ℕ} (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (dotMap x)

/-- The pushforward of `𝒩(0, I_d)` by `w ↦ ∑ k, w k * x k` is a centred 1D Gaussian with
variance `x ⬝ᵥ x`. This is `map_gaussianRowMeasure_dotProduct` with the dot product written out. -/
lemma map_gaussianRowMeasure_dot {d : ℕ} (x : Fin d → ℝ) :
    Measure.map (fun w => ∑ k, w k * x k) (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      gaussianReal 0 (Real.toNNReal (x ⬝ᵥ x)) := map_gaussianRowMeasure_dotProduct x

/-- For a standard Gaussian row `w`, the probability that `|w ⬝ x| ≤ τ ‖x‖` is at most `τ` (the sign
of the preactivation is ambiguous at scale `τ`). -/
lemma prob_signAmbiguous_le_tau {d : ℕ} (x : Fin d → ℝ) (hx : 0 < x ⬝ᵥ x) (τ : ℝ) (hτ : 0 < τ) :
    (Measure.pi fun _ : Fin d => gaussianReal 0 1).real {w | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ
        x)} ≤ τ := by
  have hlaw : HasLaw (fun w : Fin d → ℝ => ∑ k, w k * x k) (gaussianReal 0 (x ⬝ᵥ x).toNNReal)
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    ⟨(dotCLM x).continuous.aemeasurable, map_gaussianRowMeasure_dot x⟩
  have h := hlaw.measure_abs_sub_le_le_of_gaussianReal (Real.toNNReal_pos.2 hx).ne' 0
    (τ * √(x ⬝ᵥ x))
  simp only [sub_zero] at h
  refine ENNReal.toReal_le_of_le_ofReal hτ.le (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have hone : √(2 / Real.pi) ≤ 1 :=
    Real.sqrt_le_one.2 ((div_le_one Real.pi_pos).2 Real.two_le_pi)
  have hsqrt : √(2 / (Real.pi * (x ⬝ᵥ x))) * √(x ⬝ᵥ x) = √(2 / Real.pi) := by
    rw [← Real.sqrt_mul (by positivity)]
    field_simp
  rw [Real.coe_toNNReal _ hx.le, mul_left_comm, hsqrt]
  exact mul_le_of_le_one_right hτ.le hone

/-- Hoeffding bound for the number of coordinates among `m` i.i.d. draws that land in an event `S`
of probability at most `p`: it exceeds `m p + t` with probability at most `exp (-2 t² / m)`. -/
lemma hoeffding_indicators_pi
    (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set Ω) [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (p : ℝ) (hp : μ.real S ≤ p)
    (t : ℝ) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin m => μ)).real
      {ω : Fin m → Ω | (m : ℝ) * p + t < (Finset.univ.filter (fun j => ω j ∈ S)).card}
      ≤ Real.exp (- 2 * t ^ 2 / m) := by
  have hsub := hasSubgaussianMGF_sum_comp_pi (ι := Fin m) μ (ψ := S.indicator 1) (lo := 0) (hi := 1)
    (measurable_one.indicator hS).aemeasurable (Eventually.of_forall fun x => by
      by_cases hx : x ∈ S <;> simp [hx])
  refine (measureReal_mono fun ω hω => ?_).trans ((hsub.measure_ge_le ht).trans_eq ?_)
  · have hcard : ((Finset.univ.filter fun j => ω j ∈ S).card : ℝ) =
        ∑ j, S.indicator (1 : Ω → ℝ) (ω j) := by
      simp [Set.indicator_apply]
    have hmean : (m : ℝ) * μ.real S ≤ m * p := mul_le_mul_of_nonneg_left hp m.cast_nonneg
    rw [Set.mem_ofPred_eq, hcard] at hω
    rw [Set.mem_ofPred_eq, integral_indicator_one hS, Fintype.card_fin]
    linarith
  · congr 1
    simp
    ring

/-- **Lemma 4.2** (Telgarsky 2021 / Hoeffding concentration).
Let `x ∈ ℝᵈ` with `‖x‖ > 0` and let `W₀ ~ 𝒩(0, Iᵈ)^{⊗m}`.
For any `τ > 0` and `δ ∈ (0,1)`, with probability at least `1 − δ` over `W₀`,
  `|{j : |wⱼ₀ᵀx| ≤ τ‖x‖₂}| ≤ mτ + √(m/2 · ln(1/δ))`.

**Proof:** Each indicator is Bernoulli with mean `≤ τ` (Gaussian density bound);
apply Hoeffding's inequality to the i.i.d. sum. -/
theorem reluSignConcentration
    (x : Fin d → ℝ) (hx : 0 < x ⬝ᵥ x)
    (τ : ℝ) (hτ : 0 < τ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real {W₀ |
      (m : ℝ) * τ + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) <
        (signAmbiguous τ x W₀).card} ≤ δ := by
  by_cases hm : m = 0
  · subst hm
    have h_empty : {W₀ : Fin 0 → Fin d → ℝ | ((0 : ℕ) : ℝ) * τ +
      Real.sqrt (((0 : ℕ) : ℝ) / 2 * Real.log (1 / δ)) < ↑(signAmbiguous τ x W₀).card} = ∅ := by
      ext W₀
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have h_card : (signAmbiguous τ x W₀).card = 0 := Finset.card_eq_zero.mpr (by simp
          [signAmbiguous])
      rw [h_card, Nat.cast_zero]
      norm_num
    rw [h_empty, measureReal_empty]
    exact hδ.le
  have h_m_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have h_prob := prob_signAmbiguous_le_tau x hx τ hτ
  have h_t_nonneg : 0 ≤ Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) := Real.sqrt_nonneg _
  have hS_meas : MeasurableSet {w : Fin d → ℝ | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x)} := by
    apply measurableSet_le
    · exact (Measurable.norm (dotCLM x).continuous.measurable)
    · exact measurable_const
  have h_hoeffding := hoeffding_indicators_pi m (Measure.pi fun _ : Fin d => gaussianReal 0 1)
    {w | |∑ k, w k * x k| ≤ τ * Real.sqrt (x ⬝ᵥ x)} hS_meas τ h_prob
    (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) h_t_nonneg
  have h_one_lt_div : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h_one_lt_div
  have h_sq : (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) ^ 2 = (m : ℝ) / 2 * Real.log (1 / δ) :=
    Real.sq_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg m) zero_le_two) h_log_pos)
  have h_calc : -2 * (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) ^ 2 / (m : ℝ) =
      -Real.log (1 / δ) := by
    rw [h_sq]
    calc
      -2 * ((m : ℝ) / 2 * Real.log (1 / δ)) / (m : ℝ)
      _ = -((2 * ((m : ℝ) / 2)) * Real.log (1 / δ)) / (m : ℝ) := by ring
      _ = -((m : ℝ) * Real.log (1 / δ)) / (m : ℝ) := by
        have : 2 * ((m : ℝ) / 2) = (m : ℝ) := mul_div_cancel₀ (m : ℝ) two_ne_zero
        rw [this]
      _ = -Real.log (1 / δ) * ((m : ℝ) / (m : ℝ)) := by ring
      _ = -Real.log (1 / δ) := by rw [div_self h_m_pos.ne', mul_one]
  have h_exp : Real.exp (- 2 * (Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))) ^ 2 / m) = δ := by
    rw [h_calc, Real.exp_neg, Real.exp_log (zero_lt_one.trans_le h_one_lt_div)]
    rw [one_div, inv_inv]
  exact h_hoeffding.trans (le_of_eq h_exp)

end NTK

end
