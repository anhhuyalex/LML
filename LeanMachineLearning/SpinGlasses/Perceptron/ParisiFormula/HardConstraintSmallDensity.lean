/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintThreshold
import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The number of solutions of the Ising perceptron at a small density

Let `C` be a measurable set that contains a half-line `[τ, ∞)`, and let
`6144 (3 + τ² / 2) α < 1 / 112`. Then the variational value `𝒫_C(α)` of the hard constraint `C` is a
real number larger than `-1 / 112`. So the logarithm of the fraction of the solutions, truncated at
`-N / 112` and divided by `N`, converges in mean to `𝒫_C(α)`, and solutions exist with a probability
that tends to one. The distance of `𝒫_C(α)` to the variational value of a soft constraint has an
explicit bound.

## Main results

* `SpinGlasses.tendsto_integral_abs_log_max_ncard_sub_toReal`: the limit, with the truncation.
* `SpinGlasses.tendsto_integral_abs_log_ncard_sub_toReal`: the limit, without truncation.
* `SpinGlasses.perceptronParisiValue_sub_toReal_mem_Icc`: the explicit bound for soft constraints.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Chapter 9.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {C : Set ℝ} {M : ℕ → ℕ} {α τ : ℝ}

/-- **The variational value of a hard constraint at a small density is a real number,** and it is
larger than `-1 / 112`. -/
theorem coe_toReal_perceptronWeightParisiValue (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hα : 0 ≤ α) (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) :
    ((perceptronWeightParisiValue (C.indicator 1) α).toReal : EReal) =
        perceptronWeightParisiValue (C.indicator 1) α ∧
      (perceptronWeightParisiValue (C.indicator 1) α).toReal ∈
        Icc (-(6144 * (3 + τ ^ 2 / 2) * α)) 0 := by
  have h1 := neg_mul_le_perceptronWeightParisiValue hC hCτ hα hατ
  have h2 : perceptronWeightParisiValue (C.indicator 1) α ≤ 0 := perceptronWeightParisiValue_nonpos
    (indicator_nonneg fun _ _ => zero_le_one) (indicator_le_self' fun _ _ => zero_le_one) hα
  have h := EReal.coe_toReal (h2.trans_lt EReal.zero_lt_top).ne
    ((EReal.bot_lt_coe _).trans_le h1).ne'
  rw [← h] at h1 h2
  exact ⟨h, EReal.coe_le_coe_iff.1 h1, EReal.coe_nonpos.1 h2⟩

/-- **The number of solutions at a small density.** Let `C ⊇ [τ, ∞)` be measurable, let
`6144 (3 + τ² / 2) α < 1 / 112`, and let `M N / N → α`. Then
`N⁻¹ log (max (exp (-N / 112)) (|solutions| / 2 ^ N))` converges in mean to `𝒫_C(α)`. -/
theorem tendsto_integral_abs_log_max_ncard_sub_toReal (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
      (perceptronWeightParisiValue (C.indicator 1) α).toReal| ∂patternLaw[M N, N])
        atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  obtain ⟨h1, h2, -⟩ := coe_toReal_perceptronWeightParisiValue hC hCτ hα hατ
  have h := tendsto_integral_abs_log_max_ncard_sub (κ := 1 / 112) hC hCτ (by norm_num)
    (by linarith [Real.log_two_gt_d9]) hM
  rw [max_eq_right (by rw [← h1]; exact EReal.coe_le_coe_iff.2 (by linarith))] at h
  simpa only [one_div_mul_eq_div] using h

/-- **The number of solutions at a small density, without truncation:** `N⁻¹ log |solutions|`
converges in mean to `log 2 + 𝒫_C(α)`, where `log 0 = 0`. -/
theorem tendsto_integral_abs_log_ncard_sub_toReal (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
        ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
      (Real.log 2 + (perceptronWeightParisiValue (C.indicator 1) α).toReal)| ∂patternLaw[M N, N])
        atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  obtain ⟨h1, h2, -⟩ := coe_toReal_perceptronWeightParisiValue hC hCτ hα hατ
  have h := tendsto_integral_abs_log_ncard_sub hC hCτ hM
  rwa [← h1, ← EReal.coe_add, max_eq_right (EReal.coe_nonneg.2 (by
    linarith [Real.log_two_gt_d9])), EReal.toReal_coe] at h

/-- **The variational value of a soft constraint against that of the hard constraint.** If `f ≤ 0`
has linear growth and is zero on `C ⊇ [τ, ∞)`, and `α` is small, then
`0 ≤ 𝒫_f(α) - 𝒫_C(α) ≤ α K (𝔼 (exp f(g) - 1_C(g))) ^ (1 / 12288)`, and `K` depends on `τ` only. -/
theorem perceptronParisiValue_sub_toReal_mem_Icc (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hf0 : ∀ y, f y ≤ 0) (hfC : ∀ y ∈ C, f y = 0)
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hα : 0 ≤ α)
    (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) :
    perceptronParisiValue f α - (perceptronWeightParisiValue (C.indicator 1) α).toReal ∈ Icc 0
      (α * (12288 * √(2 * Real.exp (2 + τ ^ 2 / 2)) *
        (∫ y, (Real.exp (f y) - C.indicator 1 y) ∂gaussianReal 0 1) ^ (1 / 12288 : ℝ))) := by
  obtain ⟨h1, h2, -⟩ := coe_toReal_perceptronWeightParisiValue hC hCτ hα hατ
  have hv : Measurable (C.indicator (1 : ℝ → ℝ)) := measurable_one.indicator hC
  have hvτ : (Ici τ).indicator 1 ≤ C.indicator (1 : ℝ → ℝ) :=
    indicator_le_indicator_of_subset hCτ fun _ => zero_le_one
  have hvf (y : ℝ) : C.indicator 1 y ≤ Real.exp (f y) := by
    by_cases hy : y ∈ C
    · simp [hy, hfC y hy]
    · simp [hy, (Real.exp_pos _).le]
  have hle : (perceptronWeightParisiValue (C.indicator 1) α).toReal ≤
      perceptronParisiValue f α := by
    rw [← EReal.coe_le_coe_iff, h1, ← perceptronWeightParisiValue_exp hf hfO hα]
    exact perceptronWeightParisiValue_mono hv hvτ hf.exp
      (fun y => Real.exp_le_one_iff.2 (hf0 y)) hvf hα
  refine ⟨sub_nonneg.2 hle, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have hM := tendsto_natCeil_mul_natCast_div hα
  have h3 := eventually_integral_abs_log_max_weight_sub_le (M := fun N => ⌈α * N⌉₊) (κ := 1 / 112)
    (κ' := 1 / 8) (c := 1 / 2) (m := 1 / 12288) hv hvτ hf hfO hvf hf0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun N hN σ => ?_) hM (half_pos hδ)
  · obtain ⟨N, h3, h4⟩ := (h3.and ((tendsto_integral_abs_log_max_ncard_sub_toReal hC hCτ hατ
      hM).eventually_lt_const (half_pos hδ))).exists
    simp only [← ncard_patternField_mem_div_eq_integral, one_div_mul_eq_div] at h3
    rw [max_eq_right (by linarith), show (1 / 12288 : ℝ)⁻¹ = 12288 by norm_num] at h3
    have hi := (integrable_log_max_ncard_patternField_mem (b := -(N / 112 : ℝ))
      (neg_nonpos.2 (by positivity)) hC patternLaw[⌈α * N⌉₊, N]).const_mul (N : ℝ)⁻¹
    have hif := (hi.sub (integrable_const (perceptronParisiValue f α))).abs
    have hig := (hi.sub (integrable_const
      (perceptronWeightParisiValue (C.indicator 1) α).toReal)).abs
    have h5 := (integral_mono (integrable_const (perceptronParisiValue f α -
      (perceptronWeightParisiValue (C.indicator 1) α).toReal)) (hif.add hig) fun x => by
        rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, abs_sub_comm (_ * _)]
        exact (le_abs_self _).trans (abs_sub_le _ _ _)).trans_eq (integral_add hif hig)
    rw [integral_const, probReal_univ, one_smul] at h5
    exact h5.trans ((add_le_add h3 h4.le).trans_eq (by ring))
  · refine (measureReal_mono fun σ' hσ' => (mem_ofPred.1 hσ').le).trans
      ((measureReal_uniformOn_le_overlap_le hN (t := 1 / 2) (by norm_num) σ).trans_eq ?_)
    ring_nf

end SpinGlasses
