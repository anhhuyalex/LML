/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Interpolation.LogPartition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPrice
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# Gaussian interpolation with an extra smooth parameter

`ProbabilityTheory.hasDerivAt_integral_comp_trig` differentiates `s ↦ 𝔼 F (cos s X + sin s Y)` for a
functional `F` that does not depend on `s`. In Talagrand's cavity in `M` (Section 2.3) the
normalizer is a Gaussian smoothing whose variance depends on `s`. Here `F` also depends on a
parameter `τ(s)` in a normed space `T`, and the derivative acquires the explicit term
`𝔼 (∂_τ F)(τ s, Z_s) τ'(s)` besides the covariance-difference term.

* `hasDerivAt_integral_comp_trig_param`.

The law of `(X, Y)` is that of `B ξ` for a standard Gaussian vector `ξ`, so the path is
`[cos s I | sin s I] B ξ` and the formula is the case of Price's theorem
`hasDerivAt_integral_comp_prodMk_mulVec_pi_gaussianReal` for this family of matrices.
-/

@[expose] public section

open MeasureTheory Finset
open scoped Real Matrix

namespace ProbabilityTheory

variable {κ Ω T : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {X Y : κ → Ω → ℝ}

/-- The `ℓ¹` norm of the rotated vector `cos s a + sin s b` is at most that of `(a, b)`. -/
lemma sum_abs_cos_mul_add_sin_mul_le (s : ℝ) (v : κ ⊕ κ → ℝ) :
    ∑ l, |Real.cos s * v (Sum.inl l) + Real.sin s * v (Sum.inr l)| ≤ ∑ p, |v p| := by
  rw [Fintype.sum_sum_type]
  calc ∑ l, |Real.cos s * v (Sum.inl l) + Real.sin s * v (Sum.inr l)|
      ≤ ∑ l, (|v (Sum.inl l)| + |v (Sum.inr l)|) :=
        Finset.sum_le_sum fun l _ => (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one s))
          (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one s)))
    _ = _ := Finset.sum_add_distrib

/-- An exponential bound can be weakened in its constant and its rate. -/
private lemma le_mul_exp_of_le {x K a C c S : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (hK : K ≤ C)
    (ha : a ≤ c) (h : x ≤ K * Real.exp (a * S)) : x ≤ C * Real.exp (c * S) :=
  h.trans ((mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ha hS)) hC))

variable [DecidableEq κ]

/-- The entries of `[a I | b I] B`. -/
private lemma fromCols_smul_one_mul_apply {μ : Type*} (a b : ℝ) (B : Matrix (κ ⊕ κ) μ ℝ)
    (l : κ) (i : μ) :
    (Matrix.fromCols (a • (1 : Matrix κ κ ℝ)) (b • 1) * B : Matrix κ μ ℝ) l i =
      a * B (Sum.inl l) i + b * B (Sum.inr l) i := by
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

omit [DecidableEq κ] in
/-- For `B` with `B Bᵀ` the covariance of the independent centered pair `(X, Y)`, the matrix `A' Aᵀ`
of the trigonometric family `A = [cos t I | sin t I] B` is `sin t cos t` times the difference of
the covariances. -/
private lemma sum_trig_deriv_mul_trig {B : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ}
    (hB : ∀ a b, ∑ i, B a i * B b i =
      ∫ ω, Sum.elim X Y a ω * Sum.elim X Y b ω ∂P)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) (t : ℝ) (l k : κ) :
    ∑ i, (-Real.sin t * B (Sum.inl l) i + Real.cos t * B (Sum.inr l) i) *
        (Real.cos t * B (Sum.inl k) i + Real.sin t * B (Sum.inr k) i) =
      Real.sin t * Real.cos t *
        ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) := by
  have hsum : ∑ i, (-Real.sin t * B (Sum.inl l) i + Real.cos t * B (Sum.inr l) i) *
        (Real.cos t * B (Sum.inl k) i + Real.sin t * B (Sum.inr k) i) =
      -Real.sin t * Real.cos t * ∑ i, B (Sum.inl l) i * B (Sum.inl k) i +
      -Real.sin t * Real.sin t * ∑ i, B (Sum.inl l) i * B (Sum.inr k) i +
      Real.cos t * Real.cos t * ∑ i, B (Sum.inr l) i * B (Sum.inl k) i +
      Real.cos t * Real.sin t * ∑ i, B (Sum.inr l) i * B (Sum.inr k) i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 : ∫ ω, Y l ω * X k ω ∂P = 0 := by
    simpa [mul_comm] using h0 k l
  rw [hsum]
  simp only [hB, Sum.elim_inl, Sum.elim_inr, h0, h1]
  ring

omit [Fintype κ] [DecidableEq κ] in
/-- One constant and one rate for the four exponential bounds. -/
private lemma exists_common_exp_bound [Finite κ] (C₀ c₀ Cτ cτ c₁ c₂ : ℝ) (D : κ → ℝ)
    (D2 : κ → κ → ℝ) :
    ∃ C c : ℝ, 0 ≤ C ∧ C₀ ≤ C ∧ (∀ l, D l ≤ C) ∧ Cτ ≤ C ∧ (∀ k l, D2 k l ≤ C) ∧
      c₀ ≤ c ∧ c₁ ≤ c ∧ cτ ≤ c ∧ c₂ ≤ c := by
  have := Fintype.ofFinite κ
  have hD : 0 ≤ ∑ l, |D l| := by positivity
  have hD2 : 0 ≤ ∑ k, ∑ l, |D2 k l| := by positivity
  refine ⟨|C₀| + ∑ l, |D l| + |Cτ| + ∑ k, ∑ l, |D2 k l|, |c₀| + |c₁| + |cτ| + |c₂|,
    by positivity, by linarith [le_abs_self C₀, abs_nonneg Cτ], fun l => ?_,
    by linarith [le_abs_self Cτ, abs_nonneg C₀], fun k l => ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.single_le_sum (f := fun l => |D l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)
    linarith [le_abs_self (D l), abs_nonneg C₀, abs_nonneg Cτ]
  · have := (Finset.single_le_sum (f := fun l => |D2 k l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, |D2 k l|)
      (fun _ _ => by positivity) (Finset.mem_univ k))
    linarith [le_abs_self (D2 k l), abs_nonneg C₀, abs_nonneg Cτ]
  all_goals
    linarith [le_abs_self c₀, le_abs_self c₁, le_abs_self cτ, le_abs_self c₂, abs_nonneg c₀,
      abs_nonneg c₁, abs_nonneg cτ, abs_nonneg c₂]

/-- An expectation along the trigonometric path, written with the standard Gaussian vector `ξ`
such that `(X, Y)` has the law of `B ξ`. -/
private lemma integral_comp_trig_eq_integral_fromCols_mulVec
    (hXY : AEMeasurable (fun ω s => Sum.elim X Y s ω) P) {B : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ}
    (hmap : P.map (fun ω s => Sum.elim X Y s ω) =
      (Measure.pi fun _ : κ ⊕ κ => gaussianReal 0 1).map (fun ξ => B *ᵥ ξ))
    (s : ℝ) {G : (κ → ℝ) → ℝ} (hG : Continuous G) :
    ∫ ω, G (fun m => Real.cos s * X m ω + Real.sin s * Y m ω) ∂P =
      ∫ ξ, G ((Matrix.fromCols (Real.cos s • (1 : Matrix κ κ ℝ)) (Real.sin s • 1) * B :
        Matrix κ (κ ⊕ κ) ℝ) *ᵥ ξ) ∂Measure.pi fun _ : κ ⊕ κ => gaussianReal 0 1 := by
  set H : (κ ⊕ κ → ℝ) → ℝ :=
    fun v => G (fun m => Real.cos s * v (Sum.inl m) + Real.sin s * v (Sum.inr m))
  have hH : Continuous H := hG.comp (by fun_prop)
  change ∫ ω, H (fun a => Sum.elim X Y a ω) ∂P = _
  rw [← integral_map hXY hH.aestronglyMeasurable, hmap,
    integral_map (by fun_prop : Continuous fun ξ => B *ᵥ ξ).aemeasurable
      hH.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ξ => congrArg G (funext fun m => ?_))
  simp only [← Matrix.mulVec_mulVec, Matrix.fromCols_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]

/-- **Derivative of a Gaussian functional along the trigonometric path with an extra parameter.**
For independent centered Gaussian vectors `X`, `Y` and a `C²` functional `F (τ, y)` with
exponentially bounded value and partial derivatives (uniformly in the parameter `τ`), and a
differentiable parameter path `τ(s)`, the derivative of `s ↦ 𝔼 F (τ s, cos s X + sin s Y)` at `t`
is the covariance-difference term of `hasDerivAt_integral_comp_trig` for `F (τ t, ·)` plus the
explicit term `𝔼 (∂_τ F)(τ t, Z_t) τ'(t)`. -/
theorem hasDerivAt_integral_comp_trig_param
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0) {F : T × (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {τ τ' : ℝ → T} (hτ : ∀ s, HasDerivAt τ (τ' s) s)
    {C₀ c₀ : ℝ} (hF0 : ∀ c y, |F (c, y)| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|))
    {D : κ → ℝ} {c₁ : ℝ}
    (hF1 : ∀ c l y, |fderiv ℝ F (c, y) (0, Pi.single l 1)| ≤ D l * Real.exp (c₁ * ∑ l, |y l|))
    {Cτ cτ : ℝ}
    (hFτ : ∀ s y, |fderiv ℝ F (τ s, y) (τ' s, 0)| ≤ Cτ * Real.exp (cτ * ∑ l, |y l|))
    {D2 : κ → κ → ℝ} {c₂ : ℝ} (t : ℝ)
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1)) y
      (Pi.single k 1)| ≤ D2 k l * Real.exp (c₂ * ∑ l, |y l|)) :
    HasDerivAt (fun s => ∫ ω, F (τ s, fun l => Real.cos s * X l ω + Real.sin s * Y l ω) ∂P)
      ((Real.sin t * Real.cos t * ∑ l, ∑ k, ((∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P) *
        ∫ ω, fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1))
          (fun m => Real.cos t * X m ω + Real.sin t * Y m ω) (Pi.single k 1) ∂P) +
        ∫ ω, fderiv ℝ F (τ t, fun m => Real.cos t * X m ω + Real.sin t * Y m ω)
          (τ' t, 0) ∂P) t := by
  have hmean : ∀ a, ∫ ω, Sum.elim X Y a ω ∂P = 0 := Sum.forall.2 ⟨hX, hY⟩
  obtain ⟨B, hmap, hcov⟩ := exists_matrix_map_eq_pi_gaussianReal (X := Sum.elim X Y) hXY hmean
  have hB (a b : κ ⊕ κ) : ∑ i, B a i * B b i =
      ∫ ω, Sum.elim X Y a ω * Sum.elim X Y b ω ∂P := by
    refine (congrFun₂ hcov a b).trans ?_
    simp [covariance, hmean]
  set A : ℝ → Matrix κ (κ ⊕ κ) ℝ := fun s =>
    Matrix.fromCols (Real.cos s • (1 : Matrix κ κ ℝ)) (Real.sin s • 1) * B with hAdef
  set A' : ℝ → Matrix κ (κ ⊕ κ) ℝ := fun s =>
    Matrix.fromCols (-Real.sin s • (1 : Matrix κ κ ℝ)) (Real.cos s • 1) * B with hA'def
  have htrans (s : ℝ) {G : (κ → ℝ) → ℝ} (hG : Continuous G) :
      ∫ ω, G (fun m => Real.cos s * X m ω + Real.sin s * Y m ω) ∂P =
        ∫ ξ, G (A s *ᵥ ξ) ∂Measure.pi fun _ : κ ⊕ κ => gaussianReal 0 1 :=
    integral_comp_trig_eq_integral_fromCols_mulVec hXY.aemeasurable hmap s hG
  obtain ⟨C, c, hC, hK0, hK1, hKτ, hK2, hc0, hc1, hcτ, hc2⟩ :=
    exists_common_exp_bound C₀ c₀ Cτ cτ c₁ c₂ D D2
  have hle {x K a : ℝ} (y : κ → ℝ) (hK : K ≤ C) (ha : a ≤ c)
      (h : x ≤ K * Real.exp (a * ∑ l, |y l|)) : x ≤ C * Real.exp (c * ∑ l, |y l|) :=
    le_mul_exp_of_le (by positivity) hC hK ha h
  have hFt : ContDiff ℝ 2 fun y => F (τ t, y) := hF.comp (contDiff_const.prodMk contDiff_id)
  have h := hasDerivAt_integral_comp_prodMk_mulVec_pi_gaussianReal (hF.of_le one_le_two)
    (τ := τ) (τ' := τ') (t := t) (C := C) (c := c)
    (.of_forall fun s => ⟨hτ s, fun y => hle y hK0 hc0 (hF0 _ y),
      fun l y => hle y (hK1 l) hc1 (hF1 _ l y), fun y => hle y hKτ hcτ (hFτ s y)⟩) hFt
    (fun k l y => hle y (hK2 k l) hc2 (hF2 k l y)) (A := A) (A' := A')
    (.of_forall fun s l i => by
      simp only [hAdef, hA'def, fromCols_smul_one_mul_apply]
      exact ((Real.hasDerivAt_cos s).mul_const _).add ((Real.hasDerivAt_sin s).mul_const _))
    (fun l i => by
      simp only [hA'def, fromCols_smul_one_mul_apply]
      exact (by fun_prop : Continuous fun s => -Real.sin s * B (Sum.inl l) i +
        Real.cos s * B (Sum.inr l) i).continuousAt)
  have hfun : (fun s => ∫ ω, F (τ s, fun l => Real.cos s * X l ω + Real.sin s * Y l ω) ∂P) =
      fun s => ∫ ξ, F (τ s, A s *ᵥ ξ) ∂Measure.pi fun _ : κ ⊕ κ => gaussianReal 0 1 :=
    funext fun s => htrans s (G := fun y => F (τ s, y))
      (hF.continuous.comp (continuous_const.prodMk continuous_id))
  rw [hfun]
  refine h.congr_deriv (congrArg₂ (· + ·) ?_ ?_)
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    have hH : Continuous fun y => fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y
        (Pi.single l 1)) y (Pi.single k 1) :=
      ((((hFt.fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    simp only [hAdef, hA'def, fromCols_smul_one_mul_apply]
    rw [sum_trig_deriv_mul_trig hB h0, htrans t hH, mul_assoc]
  · exact (htrans t (G := fun y => fderiv ℝ F (τ t, y) (τ' t, 0))
      (((hF.continuous_fderiv two_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const)).symm

end ProbabilityTheory
