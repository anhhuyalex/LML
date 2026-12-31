/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
public import LeanMachineLearning.Optimization.NTK.Basic
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil

/-!
# Linearization of a shallow network with a smooth activation

This file proves Proposition 4.1 in Section 4.2 of the deep learning theory notes (Telgarsky 2021).
If `σ` is `β`-smooth, that is `|σ''| ≤ β`, then the network `f` and its linearization `f₀,V` at `V`
satisfy

  `|f(x; W) − f₀,V(x; W)| ≤ β/(2√m) · ‖W − V‖_F²`

for any `x` with Euclidean norm at most `1`. No probabilistic argument is needed.

## Main results

* `NTK.BetaSmooth` : predicate for `β`-smooth activations.
* `NTK.smoothLinearizationBound` : Proposition 4.1.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory NNReal Filter
open scoped Matrix

namespace NTK

variable {d m : ℕ}

/-! ### β-smooth activations (Definition 4.4) -/

/-- **Definition 4.4**.
An activation `σ : ℝ → ℝ` is *`β`-smooth* if `σ` is twice differentiable everywhere
and `|σ''(z)| ≤ β` for all `z ∈ ℝ`. -/
structure BetaSmooth (σ : ℝ → ℝ) (β : ℝ) : Prop where
  /-- `σ` is differentiable everywhere. -/
  differentiable : Differentiable ℝ σ
  /-- The derivative `σ'` is also differentiable everywhere. -/
  differentiable' : Differentiable ℝ (deriv σ)
  /-- Second derivative is bounded: `|σ''(z)| ≤ β`. -/
  hessian_bound   : ∀ z : ℝ, |deriv (deriv σ) z| ≤ β

/-- The smoothness constant of a `β`-smooth activation is nonnegative. -/
lemma BetaSmooth.β_nonneg {σ : ℝ → ℝ} {β : ℝ} (h : BetaSmooth σ β) : 0 ≤ β :=
  (abs_nonneg (deriv (deriv σ) 0)).trans (h.hessian_bound 0)

/-- Taylor's theorem for `β`-smooth activations:
  `|σ(r) − σ(s) − σ'(s)·(r − s)| ≤ β(r − s)²/2`. -/
lemma BetaSmooth.taylor_bound
    {σ : ℝ → ℝ} {β : ℝ} (hσ : BetaSmooth σ β) (r s : ℝ) :
    |σ r - σ s - deriv σ s * (r - s)| ≤ β * (r - s) ^ 2 / 2 := by
  have h := norm_sub_sub_smul_le_of_norm_deriv_deriv_le (x₀ := s) (x := r)
    (fun t _ => (hσ.differentiable t).hasDerivAt.hasDerivWithinAt)
    (fun t _ => (hσ.differentiable' t).hasDerivAt.hasDerivWithinAt) fun t _ => hσ.hessian_bound t
  rw [Real.norm_eq_abs, smul_eq_mul, sq_abs, mul_comm (r - s)] at h
  linarith only [h]

/-! ### Smooth linearization bound (Proposition 4.1) -/

/-- **Proposition 4.1** (Telgarsky 2021).
For a `β`-smooth activation `σ` and outer coefficients `|aⱼ| ≤ 1`,
and for any `x` with Euclidean norm at most `1` and any weight matrices `W, V`:
  `|f(x; W) − f₀,V(x; W)| ≤ β/(2√m) · ‖W − V‖_F²`.

**Proof sketch:** Apply the Taylor bound to each neuron and sum using Cauchy-Schwarz.
No probabilistic argument is needed; the bound holds for any `W, V ∈ ℝ^{m×d}`. -/
theorem smoothLinearizationBound
    {σ : ℝ → ℝ} {β : ℝ}
    (hσ : BetaSmooth σ β)
    (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (x : Fin d → ℝ)
    (hx : x ⬝ᵥ x ≤ 1)
    (W V : Fin m → Fin d → ℝ) :
    |evalSingle σ W a x - linearization (σ := σ) (σ' := deriv σ) a x V W|
    ≤ β / (2 * Real.sqrt m) * Real.sqrt (∑ i : Fin m, ∑ j : Fin d, (W i j - V i j) ^ 2) ^ 2 := by
  have hterm (j : Fin m) : |a j * (σ (W j ⬝ᵥ x) - σ (V j ⬝ᵥ x) -
      deriv σ (V j ⬝ᵥ x) * ((W j - V j) ⬝ᵥ x))| ≤ β / 2 * ((W j - V j) ⬝ᵥ x) ^ 2 := by
    rw [abs_mul, sub_dotProduct]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ha j)).trans ((hσ.taylor_bound _ _).trans_eq ?_)
    ring
  have hsum : ∑ j, ((W j - V j) ⬝ᵥ x) ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin d, (W i j - V i j) ^ 2 :=
    (sum_dotProduct_sq_le (fun j => W j - V j) x).trans
      (mul_le_of_le_one_right (by positivity) hx)
  rw [evalSingle_sub_linearization, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  calc (m : ℝ)⁻¹.sqrt * |∑ j, a j * (σ (W j ⬝ᵥ x) - σ (V j ⬝ᵥ x) -
        deriv σ (V j ⬝ᵥ x) * ((W j - V j) ⬝ᵥ x))|
      ≤ (m : ℝ)⁻¹.sqrt * (β / 2 * ∑ i : Fin m, ∑ j : Fin d, (W i j - V i j) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)) (Real.sqrt_nonneg _)
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (div_nonneg hσ.β_nonneg zero_le_two)
    _ = β / (2 * √m) * ∑ i : Fin m, ∑ j : Fin d, (W i j - V i j) ^ 2 := by
        rw [Real.sqrt_inv]
        ring

end NTK

end
