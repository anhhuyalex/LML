/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# A criterion for sub-exponential variables with a weighted second moment

For a centered variable `X`, the exponential moments `𝔼 exp (t X)` with `|t| ≤ K` are controlled by
`𝔼 X² exp (K |X|)`. So `X` is sub-exponential with a small first parameter if this weighted second
moment is small.

## Main results

* `ProbabilityTheory.hasSubexponentialMGF_of_integral_sq_mul_exp_le`: a centered variable with
  `𝔼 X² exp (K |X|) ≤ V` is sub-exponential with the parameters `V` and `K⁻¹`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
  {K V : ℝ}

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

end ProbabilityTheory
