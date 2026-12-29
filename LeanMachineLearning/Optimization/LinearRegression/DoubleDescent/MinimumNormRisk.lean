/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.ConvergenceInMeasureCalculus
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.DoubleDescentLimits
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.GramProjector
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.BiasProjector
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.SampleBottleneckLimits

/-!
# The risk of the minimum-norm interpolator on a Gaussian design

For an `m × d` standard Gaussian design with `d / m → γ > 1`, the minimum-norm interpolator has
risk converging in probability to `(1 - γ⁻¹) ‖θ‖² + σ² (γ - 1)⁻¹`. In terms of the sampling ratio
`α = m / d` this is `(1 - α) ‖θ‖² + σ² α / (1 - α)`.

It is the case `S = 1` of the random-feature risk of `DoubleDescentLimits.lean`; the Gaussian
feature matrix there is replaced by the identity, so only the design limits are needed.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, Section 18.1.
-/

@[expose]
public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal

namespace LinearRegression.DoubleDescent

/-- With the identity as feature matrix, the risk splits into the part of `θ` outside the row
space of the design and the noise term `σ² Tr ((X Xᵀ)⁻¹)`. -/
theorem conditionalRisk_one_of_lt {m d : ℕ} (hmd : m < d) (σ_sq : ℝ) (θ : Fin d → ℝ)
    (X : Matrix (Fin m) (Fin d) ℝ) :
    conditionalRisk σ_sq θ X (1 : Matrix (Fin d) (Fin d) ℝ) =
      ((1 - gramProjector Xᵀ) *ᵥ θ) ⬝ᵥ ((1 - gramProjector Xᵀ) *ᵥ θ) +
        σ_sq * ((X * Xᵀ)⁻¹).trace := by
  have h : ¬ d ≤ min m d := by omega
  have hA : (X * Xᵀ)⁻¹ * (X * Xᵀ) * (X * Xᵀ)⁻¹ = (X * Xᵀ)⁻¹ := by
    by_cases hdet : IsUnit (X * Xᵀ).det
    · rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
    · rw [nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mul, Matrix.zero_mul]
  have hsymm : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [conditionalRisk_def, minNormOperator_of_sample h h, Matrix.mul_one, Matrix.one_mul]
  refine congr_arg₂ (· + ·) ?_ (congr_arg (σ_sq * ·) (congr_arg trace ?_))
  · have e : Xᵀ * (X * Xᵀ)⁻¹ * X - 1 = -(1 - gramProjector Xᵀ) := by
      rw [gramProjector_def, transpose_transpose, neg_sub]
    rw [e, neg_mulVec, neg_dotProduct_neg]
  · rw [transpose_mul, transpose_transpose, hsymm, Matrix.mul_assoc, ← Matrix.mul_assoc X,
      ← Matrix.mul_assoc, hA]

/-- The limit of the risk for designs with at least one row and more columns than rows. -/
private theorem tendsto_measure_minNormRisk_deviation_of_forall_lt
    {mm d : ℕ → ℕ} {γ r σ_sq : ℝ} (hγ : 1 < γ)
    (hm : ∀ k, 0 < mm k) (hmd : ∀ k, mm k < d k) (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (d k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (θ : ∀ k, Fin (d k) → ℝ) (hθ : Tendsto (fun k => θ k ⬝ᵥ θ k) atTop (𝓝 r))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun k =>
      (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (d k) => gaussianReal 0 1)
        {a | ε ≤ edist (conditionalRisk σ_sq (θ k) (Matrix.of a)
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ))
          ((1 - γ⁻¹) * r + σ_sq * (γ - 1)⁻¹)}) atTop (𝓝 0) := by
  set P := fun k => Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (d k) =>
    gaussianReal 0 1
  set c := fun k => (1 - (mm k : ℝ) / d k) * (θ k ⬝ᵥ θ k) with hc
  set B := fun k (a : Fin (mm k) → Fin (d k) → ℝ) =>
    ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ k) ⬝ᵥ ((1 - gramProjector (Matrix.of a)ᵀ) *ᵥ θ k)
    with hB
  set T := fun k (a : Fin (mm k) → Fin (d k) → ℝ) => ((Matrix.of a * (Matrix.of a)ᵀ)⁻¹).trace
  have hρ : Tendsto (fun k => (mm k : ℝ) / (d k : ℝ)) atTop (𝓝 γ⁻¹) :=
    (hγ'.inv₀ (by positivity)).congr fun k => by simp [inv_div]
  have hc' : Tendsto c atTop (𝓝 ((1 - γ⁻¹) * r)) := (tendsto_const_nhds.sub hρ).mul hθ
  have hT (δ : ℝ≥0∞) (hδ : 0 < δ) :
      Tendsto (fun k => P k {a | δ ≤ edist (T k a) (γ - 1)⁻¹}) atTop (𝓝 0) := by
    refine (forall_tendsto_measureReal_le_dist_iff (μ := P) (X := T)).1 (fun t ht => ?_) δ hδ
    exact (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).2
      (tendsto_measure_design_trace_inv_deviation hγ hm (fun k => (hmd k).le) hmm hγ' ht)
  have hBc (δ : ℝ≥0∞) (hδ : 0 < δ) :
      Tendsto (fun k => P k {a | δ ≤ edist (B k a - c k) 0}) atTop (𝓝 0) := by
    refine (forall_tendsto_measureReal_le_dist_iff (μ := P)
      (X := fun k a => B k a - c k)).1 (fun t ht => ?_) δ hδ
    refine (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).2 ?_
    obtain ⟨M, hM⟩ := hθ.bddAbove_range
    have h := tendsto_measure_resid_deviation d mm (fun k => (hmd k).le) hmm (M := max M 1)
      (lt_of_lt_of_le one_pos (le_max_right _ _)) ht θ
      fun k => (hM ⟨k, rfl⟩).trans (le_max_left _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    simp only [Real.dist_eq, sub_zero]
    exact measure_preimage_transpose_le (ι := Fin (mm k)) (κ := Fin (d k)) _
      {S | t ≤ |((1 - gramProjector (Matrix.of S)) *ᵥ θ k) ⬝ᵥ
        ((1 - gramProjector (Matrix.of S)) *ᵥ θ k) - c k|}
  have htriple := fun δ (hδ : (0 : ℝ≥0∞) < δ) => tendsto_measure_le_edist_prodMk hBc
    (fun _ h => tendsto_measure_le_edist_prodMk
      (fun _ h' => tendsto_measure_le_edist_const (μ := P) hc' h') hT h) hδ
  have h := tendsto_measure_le_edist_comp_of_continuousWithinAt (s := Set.univ)
    (g := fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 + σ_sq * p.2.2) htriple (fun _ _ => Set.mem_univ _)
    (by fun_prop) hε
  refine h.congr fun k => congrArg (P k) (Set.ext fun a => ?_)
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, conditionalRisk_one_of_lt (hmd k), zero_add]
  simp only [hB, T, sub_add_cancel]

/-- **The risk of the minimum-norm interpolator** (Zdeborová, Section 18.1): if `m_k → ∞`,
`d_k / m_k → γ > 1` and `‖θ_k‖² → r`, the risk on a standard Gaussian `m_k × d_k` design converges
in probability to `(1 - γ⁻¹) r + σ² (γ - 1)⁻¹`. -/
theorem tendsto_measure_minNormRisk_deviation {mm d : ℕ → ℕ} {γ r σ_sq : ℝ} (hγ : 1 < γ)
    (hmm : Tendsto mm atTop atTop)
    (hγ' : Tendsto (fun k => (d k : ℝ) / (mm k : ℝ)) atTop (𝓝 γ))
    (θ : ∀ k, Fin (d k) → ℝ) (hθ : Tendsto (fun k => θ k ⬝ᵥ θ k) atTop (𝓝 r))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun k =>
      (Measure.pi fun _ : Fin (mm k) => Measure.pi fun _ : Fin (d k) => gaussianReal 0 1)
        {a | ε ≤ edist (conditionalRisk σ_sq (θ k) (Matrix.of a)
            (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ))
          ((1 - γ⁻¹) * r + σ_sq * (γ - 1)⁻¹)}) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((hmm.eventually_gt_atTop 0).and (hγ'.eventually_const_lt hγ))
  have h (k : ℕ) := hK (k + K) (Nat.le_add_left K k)
  have hK' := tendsto_add_atTop_nat K
  exact (tendsto_add_atTop_iff_nat K).1 (tendsto_measure_minNormRisk_deviation_of_forall_lt
    hγ (fun k => (h k).1)
    (fun k => by exact_mod_cast (one_lt_div (Nat.cast_pos.2 (h k).1)).1 (h k).2)
    (hmm.comp hK') (hγ'.comp hK') (fun k => θ (k + K)) (hθ.comp hK') hε)

end LinearRegression.DoubleDescent
