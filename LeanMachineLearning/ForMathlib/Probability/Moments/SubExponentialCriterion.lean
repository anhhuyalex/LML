/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSubOneBound
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Criteria for sub-exponential variables

For a centered variable `X`, the exponential moments `𝔼 exp (t X)` with `|t| ≤ K` are controlled by
`𝔼 X² exp (K |X|)`. So `X` is sub-exponential with a small first parameter if this weighted second
moment is small. One finite exponential moment of `|X|`, or an exponential tail bound, is also
enough.

## Main results

* `ProbabilityTheory.hasSubexponentialMGF_of_integral_sq_mul_exp_le`: a centered variable with
  `𝔼 X² exp (K |X|) ≤ V` is sub-exponential with the parameters `V` and `K⁻¹`.
* `ProbabilityTheory.hasSubexponentialMGF_of_integral_exp_mul_abs_le`: the criterion
  `𝔼 exp (a |X|) ≤ M`.
* `ProbabilityTheory.hasSubexponentialMGF_of_measureReal_abs_ge_le`: an exponential tail bound.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {K V κ : ℝ}

/-- **Sub-exponential variables from a weighted second moment.** A centered variable `X` with
`𝔼 X² exp (K |X|) ≤ V` satisfies `𝔼 exp (t X) ≤ exp (V t² / 2)` for `|t| ≤ K`. -/
theorem hasSubexponentialMGF_of_integral_sq_mul_exp_le (hX : AEMeasurable X P) (hK : 0 < K)
    (h0 : ∫ ω, X ω ∂P = 0) (hi : Integrable (fun ω => X ω ^ 2 * Real.exp (K * |X ω|)) P)
    (hV : ∫ ω, X ω ^ 2 * Real.exp (K * |X ω|) ∂P ≤ V) :
    HasSubexponentialMGF X V K⁻¹ P := by
  have hXi : Integrable X P := by
    refine ((integrable_const 1).add hi).mono' hX.aestronglyMeasurable (.of_forall fun ω => ?_)
    have h1 := mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity : 0 ≤ K * |X ω|))
      (sq_nonneg (X ω))
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|X ω| - 1), sq_abs (X ω)]
  have hle {t : ℝ} (ht : K⁻¹ * |t| ≤ 1) (ω : Ω) : Real.exp (t * X ω) ≤
      1 + t * X ω + t ^ 2 / 2 * (X ω ^ 2 * Real.exp (K * |X ω|)) := by
    have ht' : |t| ≤ K := by rwa [inv_mul_le_iff₀ hK, mul_one] at ht
    refine (Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (t * X ω)).trans ?_
    have h1 : Real.exp |t * X ω| ≤ Real.exp (K * |X ω|) := by
      rw [abs_mul]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht' (abs_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (t * X ω) ^ 2 / 2)
    refine (add_le_add_right h2 _).trans_eq ?_
    ring
  have hd (t : ℝ) : Integrable
      (fun ω => 1 + t * X ω + t ^ 2 / 2 * (X ω ^ 2 * Real.exp (K * |X ω|))) P :=
    ((integrable_const _).add (hXi.const_mul t)).add (hi.const_mul _)
  have hexp {t : ℝ} (ht : K⁻¹ * |t| ≤ 1) : Integrable (fun ω => Real.exp (t * X ω)) P :=
    (hd t).mono' (hX.const_mul t).exp.aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle ht ω)
  refine ⟨fun t ht => hexp ht, fun t ht => (integral_mono (hexp ht) (hd t) (hle ht)).trans ?_⟩
  have h1 : Integrable (fun ω => 1 + t * X ω) P := (integrable_const _).add (hXi.const_mul t)
  rw [integral_add h1 (hi.const_mul _), integral_add (integrable_const _) (hXi.const_mul t)]
  rw [integral_const_mul, integral_const_mul, h0]
  have h2 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ t ^ 2 / 2)
  have h3 := Real.add_one_le_exp (V * t ^ 2 / 2)
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  linarith

/-- **Sub-exponential variables from one exponential moment of the absolute value.** A centered
variable `X` with `𝔼 exp (a |X|) ≤ M` for some `a > 0` is sub-exponential with the parameters
`2 M / a²` and `a⁻¹`. -/
theorem hasSubexponentialMGF_of_integral_exp_mul_abs_le {a M : ℝ} (hX : AEMeasurable X P)
    (ha : 0 < a) (h0 : ∫ ω, X ω ∂P = 0) (hi : Integrable (fun ω ↦ Real.exp (a * |X ω|)) P)
    (hM : ∫ ω, Real.exp (a * |X ω|) ∂P ≤ M) : HasSubexponentialMGF X (2 * M / a ^ 2) a⁻¹ P := by
  have hXi : Integrable X P := by
    refine (hi.const_mul a⁻¹).mono' hX.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, ← div_eq_inv_mul, le_div_iff₀' ha]
    linarith [Real.add_one_le_exp (a * |X ω|)]
  have hle {t : ℝ} (ht : a⁻¹ * |t| ≤ 1) (ω : Ω) :
      Real.exp (t * X ω) ≤ 1 + t * X ω + (t / a) ^ 2 * Real.exp (a * |X ω|) := by
    have h1 : |t / a| ≤ 1 := by rwa [abs_div, abs_of_pos ha, div_eq_inv_mul]
    have h2 := Real.exp_mul_le_one_add_add_sq_mul_exp_abs h1 (a * X ω)
    rw [abs_mul, abs_of_pos ha, ← mul_assoc, div_mul_cancel₀ _ ha.ne'] at h2
    nlinarith [mul_nonneg (sq_nonneg (t / a)) (mul_nonneg ha.le (abs_nonneg (X ω))),
      sq_nonneg (t / a)]
  have hd (t : ℝ) : Integrable (fun ω ↦ 1 + t * X ω + (t / a) ^ 2 * Real.exp (a * |X ω|)) P :=
    ((integrable_const _).add (hXi.const_mul t)).add (hi.const_mul _)
  have hexp {t : ℝ} (ht : a⁻¹ * |t| ≤ 1) : Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
    (hd t).mono' (hX.const_mul t).exp.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle ht ω)
  refine ⟨fun t ht ↦ hexp ht, fun t ht ↦ (integral_mono (hexp ht) (hd t) (hle ht)).trans ?_⟩
  have h1 : Integrable (fun ω ↦ 1 + t * X ω) P := (integrable_const _).add (hXi.const_mul t)
  rw [integral_add h1 (hi.const_mul _), integral_add (integrable_const _) (hXi.const_mul t)]
  rw [integral_const_mul, integral_const_mul, h0]
  have h2 := mul_le_mul_of_nonneg_left hM (sq_nonneg (t / a))
  have h3 := Real.add_one_le_exp (2 * M / a ^ 2 * t ^ 2 / 2)
  have h4 : 2 * M / a ^ 2 * t ^ 2 / 2 = (t / a) ^ 2 * M := by field
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  linarith

/-- **Sub-exponential variables from an exponential tail bound.** A centered variable `X` with
`P (|X| ≥ u) ≤ κ exp (-b u)` for all `u > 0` is sub-exponential with the parameters
`8 (1 + κ) / b²` and `2 / b`. -/
theorem hasSubexponentialMGF_of_measureReal_abs_ge_le {b : ℝ} (hX : AEMeasurable X P)
    (h0 : ∫ ω, X ω ∂P = 0) (hb : 0 < b)
    (h : ∀ u, 0 < u → P.real {ω | u ≤ |X ω|} ≤ κ * Real.exp (-(b * u))) :
    HasSubexponentialMGF X (8 * (1 + κ) / b ^ 2) (2 / b) P := by
  obtain ⟨hi, hle⟩ := integral_exp_mul_le_of_measureReal_le (c := b / 2) (Y := fun ω ↦ |X ω|)
    (by fun_prop) (by positivity) (half_lt_self hb) h
  have h1 := hasSubexponentialMGF_of_integral_exp_mul_abs_le hX (half_pos hb) h0 hi hle
  have h2 : 2 * (P.real Set.univ + κ * (b / 2) / (b - b / 2)) / (b / 2) ^ 2 =
      8 * (1 + κ) / b ^ 2 := by
    rw [probReal_univ, sub_half]
    field
  rwa [h2, inv_div] at h1

end ProbabilityTheory
