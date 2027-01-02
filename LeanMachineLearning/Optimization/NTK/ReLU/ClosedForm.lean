/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.NTK.ReLU.HalfSpaceAgreement
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.Optimization.NTK.Shallow.Kernel
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import LeanMachineLearning.Optimization.NTK.ReLU.ChoSaul

/-!
# The ReLU NTK in closed form

For unit vectors `x, x'` the limiting NTK of the ReLU network is
`k(x, x') = xᵀx' · (π − arccos(xᵀx')) / (2π)` (Proposition 4.2 of Telgarsky 2021).

The mass of the intersection of two half-spaces is
`ProbabilityTheory.integral_threshold_mul_threshold_pi_gaussianReal`.
-/
@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Matrix

namespace NTK

open NeuralNetwork (relu threshold)

variable {d : ℕ}

/-- The dot product of two unit vectors lies in `[-1, 1]` (Cauchy–Schwarz). -/
lemma dotProduct_mem_Icc_of_unit {x x' : Fin d → ℝ} (hx : x ⬝ᵥ x = 1) (hx' : x' ⬝ᵥ x' = 1) :
    x ⬝ᵥ x' ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 (abs_dotProduct_le_of_self_le x x' hx.le hx'.le)

/--
**Orthant probability for two half-spaces.** For unit vectors `x, x'`, the standard Gaussian gives
the intersection of the half-spaces `{w | wᵀx ≥ 0}` and `{w | wᵀx' ≥ 0}` the mass
`(π − arccos(xᵀx')) / (2π)`.

This is `ProbabilityTheory.integral_threshold_mul_threshold_pi_gaussianReal` for unit vectors. See
Section 4.3 (Proposition 4.2)
of Telgarsky's Deep Learning Theory lecture notes or Cho & Saul (2009), "Kernel Methods for Deep
Learning".
-/
lemma prob_halfspace_intersect
    (x x' : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1)
    (hx' : x' ⬝ᵥ x' = 1) :
    ∫ w : Fin d → ℝ, threshold (w ⬝ᵥ x) * threshold (w ⬝ᵥ x') ∂(Measure.pi fun _ : Fin d =>
        gaussianReal 0 1) =
      (Real.pi - Real.arccos (x ⬝ᵥ x')) / (2 * Real.pi) := by
  have h := integral_threshold_mul_threshold_pi_gaussianReal (x := x) (y := x') (by simp [hx])
    (by simp [hx'])
  simp only [hx, hx', mul_one, sqrt_one, div_one] at h
  rw [integral_congr_ae (g := fun w => threshold (x ⬝ᵥ w) * threshold (x' ⬝ᵥ w))
    (.of_forall fun w => by simp only [dotProduct_comm w]), h, arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-- **Proposition 4.2** (ReLU NTK closed form, Telgarsky 2021).
For `σ' = 1[· ≥ 0]` (the ReLU derivative) and `x, x' ∈ ℝᵈ` with
`x ⬝ᵥ x = x' ⬝ᵥ x' = 1`:
  `k(x, x') = (xᵀx') · (π − arccos(xᵀx')) / (2π)`.

**Proof sketch:**
- By rotational invariance of `𝒩(0, Iᵈ)`, we may project `w` onto `span(x, x')`.
- In the 2D plane, `w` is effectively uniform on the unit circle.
- The event `{wᵀx ≥ 0} ∩ {wᵀx' ≥ 0}` is a sector of angle `π − θ` where `θ = arccos(xᵀx')`.
- The probability of this sector is `(π − θ)/(2π)`.
- Multiplying by `xᵀx'` gives the result. -/
theorem reluNTK_closedForm
    (x x' : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1)
    (hx' : x' ⬝ᵥ x' = 1) :
    shallowLimitingNTK threshold x x' =
      (x ⬝ᵥ x') * (Real.pi - Real.arccos (x ⬝ᵥ x')) / (2 * Real.pi) := by
  simp only [shallowLimitingNTK_def]
  rw [prob_halfspace_intersect x x' hx hx']
  ring

/-- The ReLU NTK is nonneg when `xᵀx' ≥ 0`. -/
lemma reluNTK_nonneg_of_nonneg_inner
    (x x' : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1) (hx' : x' ⬝ᵥ x' = 1)
    (hinn : 0 ≤ x ⬝ᵥ x') :
    0 ≤ shallowLimitingNTK threshold x x' := by
  rw [reluNTK_closedForm x x' hx hx']
  apply div_nonneg
  · apply mul_nonneg hinn
    linarith [Real.arccos_le_pi (x ⬝ᵥ x'), Real.pi_pos]
  · linarith [Real.pi_pos]

/-- The ReLU NTK at equal inputs normalized by the local inner product. -/
lemma reluNTK_self
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x = 1) :
    shallowLimitingNTK threshold x x = 1 / 2 := by
  rw [reluNTK_closedForm x x hx hx]
  rw [hx]
  simp [Real.arccos_one]
  ring_nf
  simp [Real.pi_pos.ne']

end NTK

end
