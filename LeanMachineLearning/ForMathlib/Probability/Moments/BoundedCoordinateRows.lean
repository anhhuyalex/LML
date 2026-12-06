/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Random vectors with independent bounded centered coordinates

Let `ε k`, `k : κ`, be independent real random variables with values in `[-1, 1]`, mean zero and
second moment one (for instance independent uniform signs). The random vector
`ω ↦ (ε k ω)ₖ` of `EuclideanSpace ℝ κ` has sub-Gaussian projections on the unit ball, and
`𝔼 ⟪row, x⟫ ^ 2 = ‖x‖ ^ 2`.

* `ProbabilityTheory.hasSubgaussianMGF_inner_row_one`: `⟪row, x⟫` is sub-Gaussian with parameter
  `1` when `‖x‖ ≤ 1`.
* `ProbabilityTheory.integral_inner_row_sq`: `𝔼 ⟪row, x⟫ ^ 2 = ‖x‖ ^ 2`
  (`ProbabilityTheory.integral_inner_row_sq_of_memLp`: for square-integrable coordinates).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype κ]

/-- The inner product of the row `(ε k ω)ₖ` with `x` is `∑ k, x k * ε k ω`. -/
theorem inner_row_eq_sum (ε : κ → Ω → ℝ) (x : EuclideanSpace ℝ κ) (ω : Ω) :
    ⟪(WithLp.toLp 2 fun k => ε k ω : EuclideanSpace ℝ κ), x⟫ = ∑ k, x k * ε k ω := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Sub-Gaussian projections of a row with independent bounded centered coordinates.** -/
theorem hasSubgaussianMGF_inner_row_one [IsProbabilityMeasure P] {ε : κ → Ω → ℝ}
    (hind : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (hb : ∀ k, ∀ᵐ ω ∂P, ε k ω ∈ Set.Icc (-1 : ℝ) 1) (h0 : ∀ k, ∫ ω, ε k ω ∂P = 0)
    (x : EuclideanSpace ℝ κ) (hx : ‖x‖ ≤ 1) :
    HasSubgaussianMGF
      (fun ω => ⟪(WithLp.toLp 2 fun k => ε k ω : EuclideanSpace ℝ κ), x⟫) 1 P := by
  have h1 := fun k => ((hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm k) (hb k)
    (h0 k)).mono (c' := 1) (by rw [← NNReal.coe_le_coe]; norm_num [nnnorm])).const_mul (x k)
  have hind' : iIndepFun (fun k ω => x k * ε k ω) P :=
    hind.comp (fun k t => x k * t) fun k => measurable_const.mul measurable_id
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hind' (s := Finset.univ) fun k _ => h1 k
  have h2 : ∑ k, x k ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [sq_abs]
  have h3 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  refine (hsum.mono ?_).congr (Filter.Eventually.of_forall fun ω => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    change ∑ k, x k ^ 2 * 1 ≤ 1
    simpa [h2] using h3
  · simp [inner_row_eq_sum]

/-- **Second moment of a projection, square-integrable coordinates.** If the coordinates `ε k`
are independent, square-integrable, centered and of second moment `1`, then
`𝔼 ⟪row, x⟫ ^ 2 = ‖x‖ ^ 2`: the covariance of the row is the identity. No normalization of `P`
is needed. -/
theorem integral_inner_row_sq_of_memLp {ε : κ → Ω → ℝ}
    (hind : iIndepFun ε P) (hL2 : ∀ k, MemLp (ε k) 2 P) (h0 : ∀ k, ∫ ω, ε k ω ∂P = 0)
    (h2 : ∀ k, ∫ ω, ε k ω ^ 2 ∂P = 1) (x : EuclideanSpace ℝ κ) :
    ∫ ω, ⟪(WithLp.toLp 2 fun k => ε k ω : EuclideanSpace ℝ κ), x⟫ ^ 2 ∂P = ‖x‖ ^ 2 := by
  have hint : ∀ k l, Integrable (fun ω => ε k ω * ε l ω) P := fun k l =>
    (hL2 k).integrable_mul (hL2 l)
  have hcross : ∀ k l, k ≠ l → ∫ ω, ε k ω * ε l ω ∂P = 0 := fun k l hkl => by
    have hi : IndepFun (ε k) (ε l) P := hind.indepFun hkl
    rw [IndepFun.integral_fun_mul_eq_mul_integral hi (hL2 k).aestronglyMeasurable
      (hL2 l).aestronglyMeasurable, h0 k, zero_mul]
  have hexp : ∀ ω, (∑ k, x k * ε k ω) ^ 2 =
      ∑ k, ∑ l, (x k * x l) * (ε k ω * ε l ω) := fun ω => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [inner_row_eq_sum, hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    (hint k l).const_mul _]
  have hk : ∀ k, ∫ ω, ∑ l, (x k * x l) * (ε k ω * ε l ω) ∂P = x k ^ 2 := fun k => by
    rw [integral_finsetSum _ fun l _ => (hint k l).const_mul _]
    rw [Finset.sum_eq_single k]
    · rw [integral_const_mul]
      have : ∫ ω, ε k ω * ε k ω ∂P = 1 := by simp_rw [← sq]; exact h2 k
      rw [this]; ring
    · intro l _ hl
      rw [integral_const_mul, hcross k l (Ne.symm hl), mul_zero]
    · simp
  rw [Finset.sum_congr rfl fun k _ => hk k, EuclideanSpace.norm_sq_eq]
  simp [sq_abs]

/-- **Second moment of a projection.** If moreover `𝔼 ε k ^ 2 = 1`, then
`𝔼 ⟪row, x⟫ ^ 2 = ‖x‖ ^ 2`: the covariance of the row is the identity. The bounded case of
`integral_inner_row_sq_of_memLp`. -/
theorem integral_inner_row_sq [IsProbabilityMeasure P] {ε : κ → Ω → ℝ}
    (hind : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (hb : ∀ k, ∀ᵐ ω ∂P, ε k ω ∈ Set.Icc (-1 : ℝ) 1) (h0 : ∀ k, ∫ ω, ε k ω ∂P = 0)
    (h2 : ∀ k, ∫ ω, ε k ω ^ 2 ∂P = 1) (x : EuclideanSpace ℝ κ) :
    ∫ ω, ⟪(WithLp.toLp 2 fun k => ε k ω : EuclideanSpace ℝ κ), x⟫ ^ 2 ∂P = ‖x‖ ^ 2 :=
  integral_inner_row_sq_of_memLp hind (fun k => MemLp.of_bound (hm k).aestronglyMeasurable 1
    ((hb k).mono fun ω h => by rw [Real.norm_eq_abs]; exact abs_le.2 h)) h0 h2 x

end ProbabilityTheory
