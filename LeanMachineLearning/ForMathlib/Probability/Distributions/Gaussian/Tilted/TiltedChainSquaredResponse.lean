/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.SchurTest
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ContinuousBilinearForm
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.HadamardLoewner
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import TauCeti.MeasureTheory.Integral.PosSemidef

import Mathlib.Tactic.Linarith

/-!
# The squared second derivatives along a tilted chain

Let `V 0, …, V n` be a recursion of Parisi type with Gaussian steps, where `V n` is convex, and let
`B j` be the matrix of the second derivatives of `V j` at the position after `j` steps, in finitely
many directions. The response budget controls the entrywise square of the average of `B (i + 1)`
over the step `i`. This average is at most `B i`, and the diagonals of the differences form a
telescoping sum. So the sum of the matrices `𝔼 B j ⊙ B j` is also controlled, up to a positive
semidefinite matrix with a bounded diagonal.

This is the form of Lemma 3.2 of Marinari, Mourrat and Parisi, "The Edwards–Anderson model in large
dimension", for finitely many levels. For a continuum of levels there is no error matrix.

## Main results

* `ProbabilityTheory.exists_posSemidef_sum_integral_sq_fderiv_fderiv_le`: the bound for the sum.
-/

public section

open MeasureTheory Function
open scoped NNReal Matrix

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
  {L : Fin n → F →L[ℝ] E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {D : ℝ≥0}
  (hV : ∀ (i : Fin n) x,
    V i x = logMeanExp (fun z => V (i + 1) (x + L i z)) (stdGaussian F) (ζ i))
  (hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n))

/-- The law of the steps of the chain. -/
local notation "𝐏" => Measure.tilted (Measure.pi fun _ : Fin n => stdGaussian F)
  (tiltedChainLogDensity (fun i => L i) ζ V n)

/-- The position of the chain after `j` steps. -/
local notation "𝐗[" j "]" => tiltedChainPosition (fun i => L i) j

/-- The matrix of the second derivatives of a function at `x` in the directions `e k`. -/
local notation "𝐁[" U "," e "," x "]" =>
  Matrix.of fun k l => fderiv ℝ (fderiv ℝ U) x (e k) (e l)

/-- The matrix of the second derivatives at the level `i + 1`, averaged over the step `i` from the
position `x`. -/
local notation "𝐐[" i "," e "," x "]" => Matrix.of fun k l =>
  ∫ z, fderiv ℝ (fderiv ℝ (V (Fin.val i + 1))) (x + L i z) (e k) (e l)
    ∂Measure.tilted (stdGaussian F) fun z => ζ (Fin.val i) * V (Fin.val i + 1) (x + L i z)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The matrix of the second derivatives of a convex function is positive semidefinite. -/
private theorem posSemidef_fderiv_fderiv {U : E → ℝ} {D₂ K : ℝ≥0} (h : HasLipschitzHessian D D₂ K U)
    {x : E} (hpos : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ U) x v v) {κ : Type*} [Finite κ] (e : κ → E) :
    (𝐁[U, e, x]).PosSemidef := by
  have := Fintype.ofFinite κ
  refine .of_dotProduct_mulVec_nonneg ?_ fun w => (hpos (∑ k, w k • e k)).trans_eq
    (ContinuousLinearMap.dotProduct_mulVec_apply_apply _ e w).symm
  ext k l
  exact h.fderiv_fderiv_comm _ (e l) (e k)

include hV hn

/-- At one step from `x`: the averaged matrix `Q` of the second derivatives at the next level is
positive semidefinite and at most the matrix `B` of the second derivatives at `x`. -/
private theorem posSemidef_step (hζ : ∀ i < n, 0 ≤ ζ i)
    (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) {κ : Type*} [Finite κ] (e : κ → E)
    (i : Fin n) (x : E) :
    (𝐐[i, e, x]).PosSemidef ∧ (𝐁[V i, e, x] - 𝐐[i, e, x]).PosSemidef := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  have hP := isProbabilityMeasure_tilted (integrable_exp_mul_recursion hA hexp hV hn i x)
  have hc : Continuous fun z => x + L i z := by fun_prop
  constructor
  · refine TauCeti.posSemidef_integral (M := fun z => 𝐁[V (i + 1), e, x + L i z])
      (ae_of_all _ fun z => ?_) fun k l => ?_
    · exact posSemidef_fderiv_fderiv h
        (fderiv_fderiv_recursion_nonneg hA hexp hV hn hζ hpos i.isLt _) e
    · exact .of_bound ((h.continuous_fderiv_fderiv_apply _ _).comp hc).aestronglyMeasurable _
        (ae_of_all _ fun z => h.norm_fderiv_fderiv_apply_le _ _ _)
  · have hm (k : κ) : MemLp (fun z => fderiv ℝ (V (i + 1)) (x + L i z) (e k)) 2
        ((stdGaussian F).tilted fun z => ζ i * V (i + 1) (x + L i z)) :=
      .of_bound ((h.lipschitzWith_fderiv_apply (e k)).continuous.comp hc).aestronglyMeasurable _
        (ae_of_all _ fun z => ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le _) (e k))
    convert (posSemidef_covariance hm).smul (hζ i i.isLt) using 1
    ext k l
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      covariance_eq_sub (hm k) (hm l), fderiv_fderiv_recursion_eq hA hexp hV hn, Pi.mul_apply,
      add_sub_cancel_left]

/-- **The Markov property for the second derivatives:** their mean at the level `i + 1` is the mean
over the first `i` steps of the average over the step `i`. -/
private theorem integral_fderiv_fderiv_step (i : Fin n) (u w : E) :
    ∫ y, ∫ z, fderiv ℝ (fderiv ℝ (V (i + 1))) (𝐗[(i : ℕ)] y + L i z) u w
        ∂Measure.tilted (stdGaussian F) fun z => ζ i * V (i + 1) (𝐗[(i : ℕ)] y + L i z) ∂𝐏 =
      ∫ y, fderiv ℝ (fderiv ℝ (V (i + 1))) (𝐗[(i + 1 : ℕ)] y) u w ∂𝐏 := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  have hVm (j : ℕ) (hj : j ≤ n) : Measurable (V j) := by
    obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
    exact h.differentiable.continuous.measurable
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  have key := integral_tiltedChain_step (ν := fun _ : Fin n => stdGaussian F) hA hVm
    (integrable_exp_mul_recursion hA hexp hV hn) hV i
    (H := fun y => fderiv ℝ (fderiv ℝ (V (i + 1))) (𝐗[(i + 1 : ℕ)] y) u w)
    ((h.continuous_fderiv_fderiv_apply u w).measurable.comp
      (measurable_tiltedChainPosition hA _)).stronglyMeasurable
    (fun y => h.norm_fderiv_fderiv_apply_le _ u w)
    fun y y' hy => by simp only [dependsOn_tiltedChainPosition _ _ hy]
  simp only [tiltedChainPosition_succ_update] at key
  exact key.symm

/-- The entries of the two matrices at the level `i` are measurable and bounded. -/
private theorem measurable_and_abs_le_step (i : Fin n) (u w : E) :
    ∃ C, (Measurable fun x => ∫ z, fderiv ℝ (fderiv ℝ (V (i + 1))) (x + L i z) u w
        ∂Measure.tilted (stdGaussian F) fun z => ζ i * V (i + 1) (x + L i z)) ∧
      ∀ x, ‖∫ z, fderiv ℝ (fderiv ℝ (V (i + 1))) (x + L i z) u w
        ∂Measure.tilted (stdGaussian F) fun z => ζ i * V (i + 1) (x + L i z)‖ ≤ C := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  have hm : Measurable fun p : E × F => p.1 + L i p.2 :=
    measurable_fst.add ((hA i).comp measurable_snd)
  refine ⟨D₂ * ‖u‖ * ‖w‖, (stronglyMeasurable_integral_tilted_dep
    (e := fun x z => ζ i * V (i + 1) (x + L i z))
    (Y := fun x z => fderiv ℝ (fderiv ℝ (V (i + 1))) (x + L i z) u w)
    ((h.differentiable.continuous.measurable.comp hm).const_mul _)
    ((h.continuous_fderiv_fderiv_apply u w).measurable.comp hm).stronglyMeasurable).measurable,
    fun x => norm_integral_tilted_le_of_ae_norm_le
      (Y := fun z => fderiv ℝ (fderiv ℝ (V (i + 1))) (x + L i z) u w)
      (integrable_exp_mul_recursion hA hexp hV hn i x)
      (ae_of_all _ fun z => h.norm_fderiv_fderiv_apply_le _ u w)⟩

/-- The law of the chain is a probability measure, and the powers of the entries of both matrices
are integrable. -/
private theorem integrable_pow_entries {κ : Type*} (e : κ → E) :
    IsProbabilityMeasure 𝐏 ∧ (∀ j ≤ n, ∀ (p : ℕ) (k l : κ),
      Integrable (fun y => fderiv ℝ (fderiv ℝ (V j)) (𝐗[j] y) (e k) (e l) ^ p) 𝐏) ∧
      ∀ (i : Fin n) (p : ℕ) (k l : κ),
        Integrable (fun y => (𝐐[i, e, 𝐗[(i : ℕ)] y]) k l ^ p) 𝐏 := by
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  have hreg {j : ℕ} (hj : j ≤ n) := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
  have hVm (j : ℕ) (hj : j ≤ n) : Measurable (V j) := by
    obtain ⟨D₂, K, h⟩ := hreg hj
    exact h.differentiable.continuous.measurable
  have hP : IsProbabilityMeasure 𝐏 := isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm
    (integrable_exp_mul_recursion hA hexp hV hn) hV le_rfl
  refine ⟨hP, fun j hj p k l => ?_, fun i p k l => ?_⟩
  · obtain ⟨D₂, K, h⟩ := hreg hj
    refine .of_bound (((h.continuous_fderiv_fderiv_apply _ _).measurable.comp
      (measurable_tiltedChainPosition hA _)).pow_const p).aestronglyMeasurable
      ((D₂ * ‖e k‖ * ‖e l‖) ^ p) (ae_of_all _ fun y => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_fderiv_fderiv_apply_le _ _ _) p
  · obtain ⟨C, h1, h2⟩ := measurable_and_abs_le_step hV hn i (e k) (e l)
    refine .of_bound ((h1.comp (measurable_tiltedChainPosition hA _)).pow_const p
      ).aestronglyMeasurable (C ^ p) (ae_of_all _ fun y => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h2 _) p

/-- The Schur test and the response budget bound the squares of the averaged matrices. -/
private theorem posSemidef_smul_one_sub_sum_sq (hζ : ∀ i < n, 0 ≤ ζ i)
    (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) {κ : Type*} [Finite κ] [DecidableEq κ]
    {e : κ → E} (he : ∀ x k, |fderiv ℝ (V n) x (e k)| ≤ 1)
    {f : Fin n → κ → F} (hf : ∀ i, Orthonormal ℝ (f i)) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ i k, L i (f i k) = c • e k) :
    ((c ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) - Matrix.of fun k l => ∑ i : Fin n,
      ∫ y, (𝐐[i, e, 𝐗[(i : ℕ)] y]) k l ^ 2 ∂𝐏).PosSemidef := by
  have := Fintype.ofFinite κ
  obtain ⟨hP, -, iQ⟩ := integrable_pow_entries hV hn e
  have hsymm (i : Fin n) (x : E) (k l : κ) : (𝐐[i, e, x]) l k = (𝐐[i, e, x]) k l := by
    simpa using (posSemidef_step hV hn hζ hpos e i x).1.isHermitian.apply k l
  refine Matrix.IsSymm.posSemidef_smul_one_sub_of_sum_le ?_ (fun k l => ?_) fun k => ?_
  · ext k l
    simp only [Matrix.transpose_apply, Matrix.of_apply (f := fun _ _ => Finset.sum _ _)]
    exact Finset.sum_congr rfl fun i _ => by simp only [hsymm i _ k l]
  · rw [Matrix.of_apply]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _
  · have h := mul_sum_integral_sum_sq_response_le hV hn hζ hpos (e k) (s := Finset.univ) hf
      (e := e) (c := c) fun i l _ => hL i l
    have h1 : ∫ y, fderiv ℝ (V n) (𝐗[n] y) (e k) ^ 2 ∂𝐏 ≤ 1 := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) (integrable_const 1)
        (ae_of_all _ fun y => ?_)).trans_eq (by simp)
      exact (sq_le_one_iff_abs_le_one _).2 (he _ k)
    have hc2 : 0 < c ^ 2 := by positivity
    rw [← mul_le_mul_iff_right₀ hc2, mul_inv_cancel₀ hc2.ne']
    refine le_trans (le_of_eq ?_) (h.trans ((sub_le_self _ (sq_nonneg _)).trans h1))
    congr 1
    simp only [Matrix.of_apply (f := fun _ _ => Finset.sum _ _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun l _ => iQ i 2 k l).symm

/-- One level: replacing `B ⊙ B` by `Q ⊙ Q` costs a positive semidefinite matrix. Its diagonal is at
most twice the decrease of the diagonal of `𝔼 B` from the level `i` to the level `i + 1`. -/
private theorem posSemidef_and_diag_le_step (hζ : ∀ i < n, 0 ≤ ζ i)
    (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) {κ : Type*} [Finite κ] {e : κ → E}
    (hB : ∀ j ≤ n, ∀ x k, fderiv ℝ (fderiv ℝ (V j)) x (e k) (e k) ≤ 1) (i : Fin n) :
    (Matrix.of fun k l => ∫ y, fderiv ℝ (fderiv ℝ (V i)) (𝐗[(i : ℕ)] y) (e k) (e l) ^ 2 ∂𝐏 -
        ∫ y, (𝐐[i, e, 𝐗[(i : ℕ)] y]) k l ^ 2 ∂𝐏).PosSemidef ∧
      ∀ k, ∫ y, fderiv ℝ (fderiv ℝ (V i)) (𝐗[(i : ℕ)] y) (e k) (e k) ^ 2 ∂𝐏 -
          ∫ y, (𝐐[i, e, 𝐗[(i : ℕ)] y]) k k ^ 2 ∂𝐏 ≤
        2 * (∫ y, fderiv ℝ (fderiv ℝ (V i)) (𝐗[(i : ℕ)] y) (e k) (e k) ∂𝐏 -
          ∫ y, fderiv ℝ (fderiv ℝ (V (i + 1))) (𝐗[(i + 1 : ℕ)] y) (e k) (e k) ∂𝐏) := by
  obtain ⟨hP, iB, iQ⟩ := integrable_pow_entries hV hn e
  have hstep (x : E) := posSemidef_step hV hn hζ hpos e i x
  constructor
  · convert TauCeti.posSemidef_integral (μ := 𝐏) (M := fun y =>
      𝐁[V i, e, 𝐗[(i : ℕ)] y] ⊙ 𝐁[V i, e, 𝐗[(i : ℕ)] y] -
        𝐐[i, e, 𝐗[(i : ℕ)] y] ⊙ 𝐐[i, e, 𝐗[(i : ℕ)] y]) (ae_of_all _ fun y => ?_)
      (fun k l => ?_) using 1
    · ext k l
      refine (integral_sub (iB i i.isLt.le 2 k l) (iQ i 2 k l)).symm.trans ?_
      exact integral_congr_ae (ae_of_all _ fun y => by
        simp only [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.of_apply, pow_two])
    · obtain ⟨h1, h2⟩ := hstep (𝐗[(i : ℕ)] y)
      exact h1.hadamard_sub_hadamard (by simpa using h1.add h2) h2 h2
    · exact ((iB i i.isLt.le 2 k l).sub (iQ i 2 k l)).congr (ae_of_all _ fun y => by
        simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.hadamard_apply, Matrix.of_apply,
          pow_two])
  · intro k
    have iB1 : Integrable (fun y => fderiv ℝ (fderiv ℝ (V i)) (𝐗[(i : ℕ)] y) (e k) (e k)) 𝐏 := by
      simpa only [pow_one] using iB i i.isLt.le 1 k k
    have iQ1 : Integrable (fun y => (𝐐[i, e, 𝐗[(i : ℕ)] y]) k k) 𝐏 := by
      simpa only [pow_one] using iQ i 1 k k
    rw [← integral_fderiv_fderiv_step hV hn i (e k) (e k),
      ← integral_sub (iB i i.isLt.le 2 k k) (iQ i 2 k k)]
    refine (integral_mono ((iB i i.isLt.le 2 k k).sub (iQ i 2 k k)) ((iB1.sub iQ1).const_mul 2)
      fun y => ?_).trans_eq ?_
    · obtain ⟨h1, h2⟩ := hstep (𝐗[(i : ℕ)] y)
      have h3 := h1.diag_nonneg (i := k)
      have h4 := h2.diag_nonneg (i := k)
      have h5 := hB i i.isLt.le (𝐗[(i : ℕ)] y) k
      rw [Matrix.sub_apply] at h4
      simp only [Pi.sub_apply]
      simp only [Matrix.of_apply] at h3 h4 ⊢
      nlinarith only [h3, h4, h5]
    · rw [integral_const_mul]
      exact congrArg _ (integral_sub iB1 iQ1)

/-- **The sum of the squared second derivatives over the levels.** Let `V 0, …, V n` be a recursion
of Parisi type with Gaussian steps `L i z` and weights `ζ i ≥ 0`, where `V n` is convex. Let `e k`
be finitely many vectors with `|V n' (e k)| ≤ 1` and `V j'' (e k, e k) ≤ 1` at every level, and let
every step map `L i` send an orthonormal family `f i` to `c` times the family `e`. Let `B j` be the
matrix with the entries `V j''(X j)(e k, e l)`. Then `∑ j ≤ n, 𝔼 B j ⊙ B j` is at most `c⁻²` times
the identity plus a positive semidefinite matrix with diagonal entries of at most `2`. -/
theorem exists_posSemidef_sum_integral_sq_fderiv_fderiv_le (hζ : ∀ i < n, 0 ≤ ζ i)
    (hpos : ∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x v v) {κ : Type*} [Finite κ] [DecidableEq κ]
    {e : κ → E} (he : ∀ x k, |fderiv ℝ (V n) x (e k)| ≤ 1)
    (hB : ∀ j ≤ n, ∀ x k, fderiv ℝ (fderiv ℝ (V j)) x (e k) (e k) ≤ 1)
    {f : Fin n → κ → F} (hf : ∀ i, Orthonormal ℝ (f i)) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ i k, L i (f i k) = c • e k) :
    ∃ R : Matrix κ κ ℝ, R.PosSemidef ∧ (∀ k, R k k ≤ 2) ∧
      ((c ^ 2)⁻¹ • (1 : Matrix κ κ ℝ) + R - Matrix.of fun k l => ∑ j ∈ Finset.range (n + 1),
        ∫ y, fderiv ℝ (fderiv ℝ (V j)) (𝐗[j] y) (e k) (e l) ^ 2 ∂𝐏).PosSemidef := by
  obtain ⟨hP, iB, -⟩ := integrable_pow_entries hV hn e
  have hstep := posSemidef_and_diag_le_step hV hn hζ hpos hB
  have hlast (y : Fin n → F) : (𝐁[V n, e, 𝐗[n] y]).PosSemidef := by
    obtain ⟨D₂, K, h⟩ := hn
    exact posSemidef_fderiv_fderiv h (hpos _) e
  let S (j : ℕ) : Matrix κ κ ℝ := Matrix.of fun k l =>
    ∫ y, fderiv ℝ (fderiv ℝ (V j)) (𝐗[j] y) (e k) (e l) ^ 2 ∂𝐏
  let M (i : Fin n) : Matrix κ κ ℝ := Matrix.of fun k l =>
    ∫ y, (𝐐[i, e, 𝐗[(i : ℕ)] y]) k l ^ 2 ∂𝐏
  refine ⟨∑ i : Fin n, (S i - M i) + S n, ?_, fun k => ?_, ?_⟩
  · refine (Matrix.posSemidef_sum _ fun i _ => (hstep i).1).add ?_
    convert TauCeti.posSemidef_integral (μ := 𝐏) (M := fun y =>
      𝐁[V n, e, 𝐗[n] y] ⊙ 𝐁[V n, e, 𝐗[n] y]) (ae_of_all _ fun y => (hlast y).hadamard (hlast y))
      (fun k l => ?_) using 1
    · ext k l
      simp only [S, Matrix.of_apply, Matrix.hadamard_apply, pow_two]
    · simpa only [Matrix.of_apply, Matrix.hadamard_apply, pow_two] using iB n le_rfl 2 k l
  · let g (j : ℕ) : ℝ := ∫ y, fderiv ℝ (fderiv ℝ (V j)) (𝐗[j] y) (e k) (e k) ∂𝐏
    have h1 : ∑ i : Fin n, 2 * (g i - g (i + 1)) = 2 * (g 0 - g n) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => g j - g (j + 1)),
        Finset.sum_range_sub']
    have h2 := (Finset.sum_le_sum fun i _ => (hstep i).2 k).trans_eq h1
    have i1 (j : ℕ) (hj : j ≤ n) :
        Integrable (fun y => fderiv ℝ (fderiv ℝ (V j)) (𝐗[j] y) (e k) (e k)) 𝐏 := by
      simpa only [pow_one] using iB j hj 1 k k
    have h3 : S n k k ≤ g n := integral_mono (iB n le_rfl 2 k k) (i1 n le_rfl) fun y => by
      have h4 := (hlast y).diag_nonneg (i := k)
      simp only [Matrix.of_apply] at h4
      nlinarith only [h4, hB n le_rfl (𝐗[n] y) k]
    have h5 : 0 ≤ g n := integral_nonneg fun y => (hlast y).diag_nonneg (i := k)
    have h6 : g 0 ≤ 1 := (integral_mono (i1 0 n.zero_le) (integrable_const 1) fun y =>
      hB 0 n.zero_le _ k).trans_eq (by simp)
    rw [Matrix.add_apply, Matrix.sum_apply]
    exact (add_le_add h2 h3).trans (by linarith)
  · convert posSemidef_smul_one_sub_sum_sq hV hn hζ hpos he hf hc hL using 1
    ext k l
    simp only [S, M, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply,
      Finset.sum_range_succ, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun j =>
        ∫ y, fderiv ℝ (fderiv ℝ (V j)) (𝐗[j] y) (e k) (e l) ^ 2 ∂𝐏)]
    ring

end ProbabilityTheory
