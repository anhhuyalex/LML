/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FreeEnergy.Pressure
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartition
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.PosSemidef
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Geometry
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Model.Disorder
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The pressure is `O(β)` at small `β`

For `‖q‖_F, ‖ρ‖_F ≤ d` the replica-symmetric pressure satisfies
`|G(b, (q, ρ))| ≤ b² d²/2 + |b| d² + b² d³`, so `F(b) = G(b, z(b)) → 0` as `b → 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Matrix
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- `∫ |y_u| dγ ≤ √(q_uu)` for the centered Gaussian field of covariance `q`. -/
theorem integral_abs_skVectorGaussianLaw_le {d : ℕ} (q : Fin d → Fin d → ℝ)
    (hq : (Matrix.of q).PosSemidef) (u : Fin d) :
    ∫ y, |y u| ∂(skVectorGaussianLaw 1 q) ≤ Real.sqrt (q u u) := by
  have := isGaussian_skVectorGaussianLaw 1 q
  have hmem : MemLp (fun y : Fin d → ℝ => y u) 2 (skVectorGaussianLaw 1 q) :=
    ((IsGaussian.hasGaussianLaw_id (μ := skVectorGaussianLaw 1 q)).eval u).memLp_two
  refine Real.le_sqrt_of_sq_le ((sq_integral_abs_le_integral_sq hmem.integrable_sq).trans_eq ?_)
  simpa only [← sq, one_pow, one_mul] using integral_skVectorGaussianLaw_mul 1 q hq u u

/-- **A bound for the random part of the free energy**, for an arbitrary integrable field `X`:
`|𝔼 log ∫ ℰ dμ| ≤ (b²/2) r ∑ᵤᵥ |ρᵤᵥ - qᵤᵥ| + |b| √r ∑ᵤ 𝔼|Xᵤ|`. -/
theorem abs_skVectorGaussianFreeEnergy_le {D Ω : Type*} [Fintype D] [MeasurableSpace Ω]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → D → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) {r : ℝ} (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ r)
    (ρ q : D → D → ℝ) {P : Measure Ω} [IsProbabilityMeasure P] {X : D → Ω → ℝ}
    (hX : ∀ u, Integrable (X u) P) (b : ℝ) :
    |skVectorGaussianFreeEnergy μ ξ ρ q P X b| ≤
      b ^ 2 / 2 * ∑ u, ∑ v, r * |ρ u v - q u v| +
        |b| * Real.sqrt r * ∑ u, ∫ ω, |X u ω| ∂P := by
  have hD (a : α) : |b ^ 2 / 2 * ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v)| ≤
      b ^ 2 / 2 * ∑ u, ∑ v, r * |ρ u v - q u v| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 2)]
    gcongr
    exact abs_double_sum_spin_mul_le ξ hbound a a fun u v => ρ u v - q u v
  have hpt (ω : Ω) : ‖Real.log (∫ a, Real.exp (b * ∑ u, X u ω * ξ a u +
      b ^ 2 / 2 * ∑ u, ∑ v, ξ a u * ξ a v * (ρ u v - q u v)) ∂μ)‖ ≤
      b ^ 2 / 2 * ∑ u, ∑ v, r * |ρ u v - q u v| + |b| * Real.sqrt r * ∑ u, |X u ω| := by
    have h := abs_log_partition_le (μ := μ) (X := fun u a => ξ a u)
      (((measurable_double_sum_spin_mul ξ hξ fun u v => ρ u v - q u v).comp
        (f := fun a => (a, a)) (by fun_prop)).const_mul (b ^ 2 / 2)) hξ hD
      (fun u a => abs_spin_le ξ hbound a u) fun u => b * X u ω
    simp only [probReal_univ, Real.log_one, abs_zero, zero_add, mul_assoc b, ← Finset.mul_sum,
      abs_mul, mul_right_comm _ _ (Real.sqrt r), add_comm (b ^ 2 / 2 * _) (b * _)] at h
    rw [Real.norm_eq_abs]
    exact h.trans_eq (by simp only [← Finset.mul_sum])
  have hi := integrable_finsetSum Finset.univ fun u _ => (hX u).abs
  rw [skVectorGaussianFreeEnergy_def]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add (hi.const_mul _))
    (ae_of_all _ hpt)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, integral_finsetSum _ fun u _ => (hX u).abs]

/-- The entries of a `d × d` matrix of Frobenius norm at most `d` have absolute sum at most
`d²`. -/
private theorem sum_sum_abs_le_sq {d : ℕ} {M : Fin d → Fin d → ℝ}
    (hM : ∑ u, ∑ v, M u v ^ 2 ≤ (d : ℝ) ^ 2) : ∑ u, ∑ v, |M u v| ≤ (d : ℝ) ^ 2 := by
  calc ∑ u, ∑ v, |M u v| ≤ ∑ u, ∑ v, (M u v ^ 2 + 1) / 2 := by
        gcongr with u _ v _
        linarith only [sq_nonneg (|M u v| - 1), sq_abs (M u v)]
    _ = (∑ u, ∑ v, M u v ^ 2 + (d : ℝ) ^ 2) / 2 := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib]
        simp [sq]
    _ ≤ (d : ℝ) ^ 2 := by linarith only [hM]

/-- **The pressure is small for small `b`.**  For `q ⪰ 0` and `‖q‖_F, ‖ρ‖_F ≤ d`,
`|G(b, (q, ρ))| ≤ b² d²/2 + |b| d² + b² d³`. -/
theorem abs_skVectorPressure_le {d : ℕ} (μ : Measure α) [IsProbabilityMeasure μ]
    (ξ : α → Fin d → ℝ) (hξ : ∀ u, Measurable (fun a => ξ a u))
    (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (b : ℝ)
    {z : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)}
    (hz : (Matrix.of z.1).PosSemidef) (hq2 : ∑ u, ∑ v, z.1 u v ^ 2 ≤ (d : ℝ) ^ 2)
    (hρ2 : ∑ u, ∑ v, z.2 u v ^ 2 ≤ (d : ℝ) ^ 2) :
    |skVectorPressure μ ξ b z| ≤
      b ^ 2 * (d : ℝ) ^ 2 / 2 + |b| * (d : ℝ) ^ 2 + b ^ 2 * (d : ℝ) ^ 3 := by
  have := isGaussian_skVectorGaussianLaw 1 z.1
  have hG := abs_skVectorGaussianFreeEnergy_le μ ξ hξ hbound z.2 z.1
    (P := skVectorGaussianLaw 1 z.1) (X := fun u y => y u)
    (fun u => ((IsGaussian.hasGaussianLaw_id (μ := skVectorGaussianLaw 1 z.1)).eval u).integrable) b
  have h1 : ∑ u, ∑ v, (d : ℝ) * |z.2 u v - z.1 u v| ≤ 2 * (d : ℝ) ^ 3 :=
    calc _ ≤ ∑ u, ∑ v, (d : ℝ) * (|z.2 u v| + |z.1 u v|) := by gcongr; exact abs_sub _ _
      _ = d * (∑ u, ∑ v, |z.2 u v| + ∑ u, ∑ v, |z.1 u v|) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ d * ((d : ℝ) ^ 2 + (d : ℝ) ^ 2) := by
        gcongr
        exacts [sum_sum_abs_le_sq hρ2, sum_sum_abs_le_sq hq2]
      _ = _ := by ring
  have h2 : ∑ u, ∫ y : Fin d → ℝ, |y u| ∂(skVectorGaussianLaw 1 z.1) ≤ d * Real.sqrt d :=
    (Finset.sum_le_card_nsmul _ _ (Real.sqrt d) fun u _ =>
      (integral_abs_skVectorGaussianLaw_le z.1 hz u).trans (Real.sqrt_le_sqrt
        ((le_abs_self _).trans (abs_entry_le_of_sum_sq_le z.1 hq2 u u)))).trans_eq (by simp)
  have h3 : |-(b ^ 2 / 4) * (∑ u, ∑ v, z.2 u v ^ 2 - ∑ u, ∑ v, z.1 u v ^ 2)| ≤
      b ^ 2 / 2 * (d : ℝ) ^ 2 := by
    have h0 (M : Fin d → Fin d → ℝ) : 0 ≤ ∑ u, ∑ v, M u v ^ 2 := by positivity
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b ^ 2 / 4)]
    gcongr
    · norm_num
    · exact abs_sub_le_of_nonneg_of_le (h0 _) hρ2 (h0 _) hq2
  rw [skVectorPressure_def]
  calc _ ≤ b ^ 2 / 2 * (d : ℝ) ^ 2 +
        (b ^ 2 / 2 * (2 * (d : ℝ) ^ 3) + |b| * Real.sqrt d * (d * Real.sqrt d)) :=
      (abs_add_le _ _).trans (add_le_add h3 (hG.trans (by gcongr)))
    _ = _ := by linear_combination |b| * d * Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) d)

end SpinGlasses
