/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.BoundedDerivative
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpNoise

/-!
# Log-mean-exponentials of functions with a bounded and Lipschitz second derivative

A recursion of Parisi type replaces a function `U` on a normed space again and again by a
log-mean-exponential `x ↦ t⁻¹ log 𝔼 exp (t U(x + Z))`. This file shows that the functions with a
bounded first derivative and a bounded and Lipschitz second derivative are closed under this step,
and it computes the second derivative.

## Main definitions

* `HasLipschitzHessian D D₂ K U`: the function `U` is twice differentiable, its derivatives are at
  most `D` and `D₂`, and its second derivative has the Lipschitz constant `K`.

## Main results

* `ProbabilityTheory.hasLipschitzHessian_logMeanExp`: the class is closed under
  log-mean-exponentials, and the bound `D` of the first derivative does not change.
* `ProbabilityTheory.fderiv_logMeanExp_of_hasLipschitzHessian`: the first derivative is a tilted
  mean.
* `ProbabilityTheory.fderiv_fderiv_logMeanExp_of_hasLipschitzHessian`: the second derivative is the
  tilted mean of the second derivative plus `t` times the tilted covariance of the first one.
* `HasLipschitzHessian.logMeanExp_comp_add`, `HasLipschitzHessian.fderiv_logMeanExp_comp_add`,
  `HasLipschitzHessian.fderiv_fderiv_logMeanExp_comp_add`: the same for `W x ω = U (x + Z ω)`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Functions with a Lipschitz second derivative:** `U` is twice differentiable, the norms of its
first and second derivatives are at most `D` and `D₂`, and the second derivative has the Lipschitz
constant `K`. -/
structure HasLipschitzHessian (D D₂ K : ℝ≥0) (U : E → ℝ) : Prop where
  differentiable : Differentiable ℝ U
  differentiable_fderiv : Differentiable ℝ (fderiv ℝ U)
  norm_fderiv_le : ∀ x, ‖fderiv ℝ U x‖ ≤ D
  norm_fderiv_fderiv_le : ∀ x, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ D₂
  lipschitzWith : LipschitzWith K (fderiv ℝ (fderiv ℝ U))

/-- A multiple of a bounded Lipschitz function. It is stated for a general normed space `G`, because
instances for iterated spaces of continuous linear maps are not found automatically. -/
private theorem norm_const_smul_le_and_lipschitzWith {X G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → G} {B K : ℝ≥0} (hB : ∀ x, ‖f x‖ ≤ B)
    (hK : LipschitzWith K f) (c : ℝ) :
    (∀ x, ‖c • f x‖ ≤ ‖c‖ * B) ∧ LipschitzWith (‖c‖₊ * K) fun x => c • f x :=
  ⟨fun x => (norm_smul c (f x)).trans_le (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg c)),
    (lipschitzWith_smul c).comp hK⟩

namespace HasLipschitzHessian

variable {D D₂ K : ℝ≥0} {U : E → ℝ}

/-- A function in the class is Lipschitz. -/
theorem lipschitzWith_self (hU : HasLipschitzHessian D D₂ K U) : LipschitzWith D U :=
  lipschitzWith_of_nnNorm_fderiv_le hU.differentiable hU.norm_fderiv_le

/-- A function in the class has a continuous second derivative. -/
theorem contDiff_two (hU : HasLipschitzHessian D D₂ K U) : ContDiff ℝ 2 U := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
  exact ⟨hU.differentiable, by simp,
    contDiff_one_iff_fderiv.2 ⟨hU.differentiable_fderiv, hU.lipschitzWith.continuous⟩⟩

/-- The square of a derivative in the direction `u` is at most `(D * ‖u‖) ^ 2`. -/
theorem abs_sq_fderiv_apply_le (hU : HasLipschitzHessian D D₂ K U) (x u : E) :
    |fderiv ℝ U x u ^ 2| ≤ (D * ‖u‖) ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (ContinuousLinearMap.le_of_opNorm_le _ (hU.norm_fderiv_le x) u) 2

/-- The first derivative of a function in the class is Lipschitz. -/
theorem lipschitzWith_fderiv (hU : HasLipschitzHessian D D₂ K U) : LipschitzWith D₂ (fderiv ℝ U) :=
  lipschitzWith_of_nnNorm_fderiv_le hU.differentiable_fderiv hU.norm_fderiv_fderiv_le

/-- The derivative of a function in the class, in a fixed direction, is Lipschitz. -/
theorem lipschitzWith_fderiv_apply (hU : HasLipschitzHessian D D₂ K U) (v : E) :
    LipschitzWith (D₂ * ‖v‖₊) fun x => fderiv ℝ U x v :=
  .of_dist_le_mul fun x y => by
    have h := (fderiv ℝ U x - fderiv ℝ U y).le_of_opNorm_le
      ((dist_eq_norm _ _).symm.trans_le (hU.lipschitzWith_fderiv.dist_le_mul x y)) v
    rw [dist_eq_norm, ← _root_.sub_apply]
    exact h.trans_eq (by push_cast; ring)

/-- The bound for the second derivative in two directions. -/
theorem norm_fderiv_fderiv_apply_le (hU : HasLipschitzHessian D D₂ K U) (x u v : E) :
    ‖fderiv ℝ (fderiv ℝ U) x u v‖ ≤ D₂ * ‖u‖ * ‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _
    (ContinuousLinearMap.le_of_opNorm_le _ (hU.norm_fderiv_fderiv_le x) u) v

/-- The second derivative in two directions is continuous. -/
theorem continuous_fderiv_fderiv_apply (hU : HasLipschitzHessian D D₂ K U) (u v : E) :
    Continuous fun x => fderiv ℝ (fderiv ℝ U) x u v :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).continuous.comp hU.lipschitzWith.continuous)

/-- The second derivative is symmetric. -/
theorem fderiv_fderiv_comm (hU : HasLipschitzHessian D D₂ K U) (x u v : E) :
    fderiv ℝ (fderiv ℝ U) x u v = fderiv ℝ (fderiv ℝ U) x v u :=
  second_derivative_symmetric (fun y => (hU.differentiable y).hasFDerivAt)
    (hU.differentiable_fderiv x).hasFDerivAt u v

/-- An affine function has the second derivative `0`. -/
theorem const_add_clm (c : ℝ) (l : E →L[ℝ] ℝ) (hl : ‖l‖ ≤ D) :
    HasLipschitzHessian D 0 0 fun x => c + l x := by
  have h : fderiv ℝ (fun x => c + l x) = fun _ => l :=
    funext fun x => (l.hasFDerivAt.const_add c).fderiv
  refine ⟨by fun_prop, ?_, ?_, ?_, ?_⟩ <;> rw [h]
  · fun_prop
  · exact fun _ => hl
  · intro x
    rw [fderiv_fun_const]
    exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le
  · simp

/-- The second derivative of a translation. -/
theorem _root_.fderiv_fderiv_comp_add (U : E → ℝ) (x z : E) :
    fderiv ℝ (fderiv ℝ fun x => U (x + z)) x = fderiv ℝ (fderiv ℝ U) (x + z) := by
  rw [show fderiv ℝ (fun x => U (x + z)) = fun x => fderiv ℝ U (x + z) from
    funext fun x => fderiv_comp_add_right z]
  exact fderiv_comp_add_right z

/-- The class is invariant under translations. -/
theorem comp_add_const (hU : HasLipschitzHessian D D₂ K U) (z : E) :
    HasLipschitzHessian D D₂ K fun x => U (x + z) := by
  have h1 : fderiv ℝ (fun x => U (x + z)) = fun x => fderiv ℝ U (x + z) :=
    funext fun x => fderiv_comp_add_right z
  have h2 := funext fun x => fderiv_fderiv_comp_add U x z
  refine ⟨hU.differentiable.comp (by fun_prop), ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact hU.differentiable_fderiv.comp (by fun_prop)
  · rw [h1]; exact fun x => hU.norm_fderiv_le _
  · rw [h2]; exact fun x => hU.norm_fderiv_fderiv_le _
  · rw [h2]
    simpa [Function.comp_def] using hU.lipschitzWith.comp (isometry_add_right z).lipschitzWith

/-- The second derivative of a multiple. -/
theorem fderiv_fderiv_const_mul (hU : HasLipschitzHessian D D₂ K U) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ fun x => c * U x) x = c • fderiv ℝ (fderiv ℝ U) x := by
  rw [show fderiv ℝ (fun x => c * U x) = fun x => c • fderiv ℝ U x from
    funext fun x => fderiv_const_mul (hU.differentiable x) c]
  exact fderiv_fun_const_smul (hU.differentiable_fderiv x) c

/-- The class is closed under multiplication by constants. -/
theorem const_mul (hU : HasLipschitzHessian D D₂ K U) (c : ℝ) :
    HasLipschitzHessian (‖c‖₊ * D) (‖c‖₊ * D₂) (‖c‖₊ * K) fun x => c * U x := by
  have h1 : fderiv ℝ (fun x => c * U x) = fun x => c • fderiv ℝ U x :=
    funext fun x => fderiv_const_mul (hU.differentiable x) c
  have h2 := funext (hU.fderiv_fderiv_const_mul c)
  refine ⟨hU.differentiable.const_mul c, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [h1]; exact hU.differentiable_fderiv.const_smul c
  · rw [h1, norm_smul]
    exact mul_le_mul_of_nonneg_left (hU.norm_fderiv_le x) (norm_nonneg c)
  · rw [h2]
    exact (norm_const_smul_le_and_lipschitzWith hU.norm_fderiv_fderiv_le hU.lipschitzWith c).1 x
  · rw [h2]
    exact (norm_const_smul_le_and_lipschitzWith hU.norm_fderiv_fderiv_le hU.lipschitzWith c).2

/-- The second derivative of a sum of two functions of the class. -/
theorem fderiv_fderiv_add {D' D₂' K' : ℝ≥0} {W : E → ℝ} (hU : HasLipschitzHessian D D₂ K U)
    (hW : HasLipschitzHessian D' D₂' K' W) (x : E) : fderiv ℝ (fderiv ℝ fun x => U x + W x) x =
      fderiv ℝ (fderiv ℝ U) x + fderiv ℝ (fderiv ℝ W) x := by
  rw [show fderiv ℝ (fun x => U x + W x) = fun x => fderiv ℝ U x + fderiv ℝ W x from
    funext fun x => fderiv_fun_add (hU.differentiable x) (hW.differentiable x)]
  exact fderiv_fun_add (hU.differentiable_fderiv x) (hW.differentiable_fderiv x)

/-- The class is closed under sums. -/
theorem add {D' D₂' K' : ℝ≥0} {W : E → ℝ} (hU : HasLipschitzHessian D D₂ K U)
    (hW : HasLipschitzHessian D' D₂' K' W) :
    HasLipschitzHessian (D + D') (D₂ + D₂') (K + K') fun x => U x + W x := by
  have h1 : fderiv ℝ (fun x => U x + W x) = fun x => fderiv ℝ U x + fderiv ℝ W x :=
    funext fun x => fderiv_fun_add (hU.differentiable x) (hW.differentiable x)
  have h2 := funext (hU.fderiv_fderiv_add hW)
  refine ⟨hU.differentiable.add hW.differentiable, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [h1]; exact hU.differentiable_fderiv.add hW.differentiable_fderiv
  · rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hU.norm_fderiv_le x) (hW.norm_fderiv_le x))
  · rw [h2]
    exact norm_add_le_of_le (E := E →L[ℝ] E →L[ℝ] ℝ) (hU.norm_fderiv_fderiv_le x)
      (hW.norm_fderiv_fderiv_le x)
  · rw [h2]
    exact hU.lipschitzWith.add hW.lipschitzWith

/-- A finite sum of functions of the class is in the class, and its second derivative is the sum of
the second derivatives. -/
theorem _root_.exists_hasLipschitzHessian_sum {ι : Type*} (s : Finset ι) {U : ι → E → ℝ}
    (hU : ∀ i ∈ s, ∃ D D₂ K, HasLipschitzHessian D D₂ K (U i)) :
    (∃ D D₂ K, HasLipschitzHessian D D₂ K fun x => ∑ i ∈ s, U i x) ∧
      ∀ x, fderiv ℝ (fderiv ℝ fun x => ∑ i ∈ s, U i x) x =
        ∑ i ∈ s, fderiv ℝ (fderiv ℝ (U i)) x := by
  induction s using Finset.cons_induction_on with
  | empty =>
    refine ⟨⟨0, 0, 0, by simpa using const_add_clm (E := E) (D := 0) 0 0 (by simp)⟩, fun x => ?_⟩
    simp only [Finset.sum_empty, fderiv_fun_const]
  | cons i s hi ih =>
    obtain ⟨⟨D, D₂, K, h⟩, h'⟩ := ih fun j hj => hU j (Finset.mem_cons_of_mem hj)
    obtain ⟨D', D₂', K', hi'⟩ := hU i (Finset.mem_cons_self i s)
    simp only [Finset.sum_cons]
    exact ⟨⟨_, _, _, hi'.add h⟩, fun x => (hi'.fderiv_fderiv_add h x).trans (by rw [h'])⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first derivative after an affine change of variables. -/
theorem fderiv_comp_add_clm (hU : HasLipschitzHessian D D₂ K U) (x : E) (L : F →L[ℝ] E) (z : F) :
    fderiv ℝ (fun z => U (x + L z)) z = (fderiv ℝ U (x + L z)).comp L :=
  ((hU.differentiable _).hasFDerivAt.comp z (L.hasFDerivAt.const_add x)).fderiv

/-- The derivative of `U' (x + L z) u` in `z`. -/
theorem hasFDerivAt_fderiv_apply_comp_add_clm (hU : HasLipschitzHessian D D₂ K U) (x u : E)
    (L : F →L[ℝ] E) (z : F) : HasFDerivAt (fun z => fderiv ℝ U (x + L z) u)
      ((fderiv ℝ (fderiv ℝ U) (x + L z) u).comp L) z := by
  have h := ((hU.differentiable_fderiv (x + L z)).hasFDerivAt.comp z
    (L.hasFDerivAt.const_add x)).clm_apply (hasFDerivAt_const u z)
  refine h.congr_fderiv ?_
  ext v
  simpa using hU.fderiv_fderiv_comm (x + L z) (L v) u

/-- The derivative of `z ↦ U' (x + L z) ∘ L`. -/
private theorem hasFDerivAt_fderiv_comp_clm (hU : HasLipschitzHessian D D₂ K U) (x : E)
    (L : F →L[ℝ] E) (z : F) : HasFDerivAt (fun z => (fderiv ℝ U (x + L z)).comp L)
      ((fderiv ℝ (fderiv ℝ U) (x + L z)).bilinearComp L L) z := by
  have h := ((hU.differentiable_fderiv (x + L z)).hasFDerivAt.comp z
    (L.hasFDerivAt.const_add x)).clm_comp (hasFDerivAt_const L z)
  refine h.congr_fderiv ?_
  ext v w
  simp

/-- The second derivative after an affine change of variables. -/
theorem fderiv_fderiv_comp_add_clm (hU : HasLipschitzHessian D D₂ K U) (x : E) (L : F →L[ℝ] E)
    (z : F) : fderiv ℝ (fderiv ℝ fun z => U (x + L z)) z =
      (fderiv ℝ (fderiv ℝ U) (x + L z)).bilinearComp L L := by
  rw [show fderiv ℝ (fun z => U (x + L z)) = _ from funext (hU.fderiv_comp_add_clm x L)]
  exact (hU.hasFDerivAt_fderiv_comp_clm x L z).fderiv

private theorem norm_bilinearComp_le (B : E →L[ℝ] E →L[ℝ] ℝ) (L : F →L[ℝ] E) :
    ‖B.bilinearComp L L‖ ≤ ‖B‖ * ‖L‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  have h := B.le_of_opNorm₂_le_of_le le_rfl (L.le_opNorm v) (L.le_opNorm w)
  exact h.trans_eq (by ring)

/-- The class is closed under affine changes of variables. -/
theorem comp_add_clm (hU : HasLipschitzHessian D D₂ K U) (x : E) (L : F →L[ℝ] E) :
    HasLipschitzHessian (D * ‖L‖₊) (D₂ * ‖L‖₊ ^ 2) (K * ‖L‖₊ ^ 3) fun z => U (x + L z) := by
  have h1 := funext (hU.fderiv_comp_add_clm x L)
  have h2 := funext (hU.fderiv_fderiv_comp_add_clm x L)
  refine ⟨hU.differentiable.comp (by fun_prop), ?_, fun z => ?_, fun z => ?_,
    .of_dist_le_mul fun z w => ?_⟩
  · rw [h1]
    exact fun z => (hU.hasFDerivAt_fderiv_comp_clm x L z).differentiableAt
  · rw [h1]
    exact (ContinuousLinearMap.opNorm_comp_le _ L).trans
      (mul_le_mul_of_nonneg_right (hU.norm_fderiv_le _) (norm_nonneg L))
  · rw [h2]
    exact (norm_bilinearComp_le _ L).trans
      (mul_le_mul_of_nonneg_right (hU.norm_fderiv_fderiv_le _) (sq_nonneg _))
  · rw [h2, dist_eq_norm]
    have h3 : ‖fderiv ℝ (fderiv ℝ U) (x + L z) - fderiv ℝ (fderiv ℝ U) (x + L w)‖ ≤
        K * (‖L‖ * ‖z - w‖) := by
      refine ((dist_eq_norm _ _).symm.trans_le (hU.lipschitzWith.dist_le_mul _ _)).trans ?_
      rw [dist_add_left, dist_eq_norm, ← map_sub]
      exact mul_le_mul_of_nonneg_left (L.le_opNorm _) K.coe_nonneg
    refine ((norm_bilinearComp_le (fderiv ℝ (fderiv ℝ U) (x + L z) -
      fderiv ℝ (fderiv ℝ U) (x + L w)) L).trans
        (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))).trans_eq ?_
    rw [dist_eq_norm]
    push_cast
    ring

/-- The second derivative of a function that is invariant under a linear map `R` is invariant. -/
theorem fderiv_fderiv_map_of_invariant (hU : HasLipschitzHessian D D₂ K U)
    (R : E →L[ℝ] E) (hR : ∀ x, U (R x) = U x) (x u w : E) :
    fderiv ℝ (fderiv ℝ U) (R x) (R u) (R w) = fderiv ℝ (fderiv ℝ U) x u w := by
  have h := hU.fderiv_fderiv_comp_add_clm 0 R x
  simp only [zero_add, hR] at h
  simp [h]

section Residuals

variable (hU : HasLipschitzHessian D D₂ K U) {κ : Type*} (s : Finset κ) (e : κ → E) (c w : κ → ℝ)
  (L : F →L[ℝ] E)

include hU

/-- **The derivative of a weighted sum of squared residuals** `c k - U'(L y)(e k)`: the second
derivative of `U` is applied to `-2` times the vector `∑ k ∈ s, w k (c k - U'(L y)(e k)) e k`. -/
theorem hasFDerivAt_sum_sq_sub_fderiv (y : F) :
    HasFDerivAt (fun y => ∑ k ∈ s, w k * (c k - fderiv ℝ U (L y) (e k)) ^ 2)
      ((fderiv ℝ (fderiv ℝ U) (L y)
        ((-2 : ℝ) • ∑ k ∈ s, (w k * (c k - fderiv ℝ U (L y) (e k))) • e k)).comp L) y := by
  have h (k : κ) : HasFDerivAt (fun y => w k * (c k - fderiv ℝ U (L y) (e k)) ^ 2)
      ((-2 * (w k * (c k - fderiv ℝ U (L y) (e k)))) •
        (fderiv ℝ (fderiv ℝ U) (L y) (e k)).comp L) y := by
    have h1 := hU.hasFDerivAt_fderiv_apply_comp_add_clm 0 (e k) L y
    simp only [zero_add] at h1
    refine (((h1.const_sub (c k)).pow 2).const_mul (w k)).congr_fderiv ?_
    ext v
    simp
    ring
  refine (HasFDerivAt.fun_sum fun k _ => h k).congr_fderiv ?_
  ext v
  simp [Finset.mul_sum, mul_assoc]

/-- The vector `∑ k ∈ s, w k (c k - U'(L y)(e k)) e k` is a bounded Lipschitz function of `y`. -/
theorem exists_lipschitzWith_sum_sub_fderiv_smul : ∃ B Λ : ℝ≥0,
    LipschitzWith Λ (fun y => ∑ k ∈ s, (w k * (c k - fderiv ℝ U (L y) (e k))) • e k) ∧
      ∀ y, ‖∑ k ∈ s, (w k * (c k - fderiv ℝ U (L y) (e k))) • e k‖ ≤ B := by
  refine exists_lipschitzWith_sum_smul_const s (fun k _ => ?_) e
  refine ⟨‖w k‖₊ * (‖c k‖₊ + D * ‖e k‖₊), _, (lipschitzWith_smul (w k)).comp
    ((LipschitzWith.const (c k)).sub ((hU.lipschitzWith_fderiv_apply (e k)).comp L.lipschitzWith)),
    fun y => ?_⟩
  rw [norm_mul]
  push_cast
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  exact add_le_add le_rfl (ContinuousLinearMap.le_of_opNorm_le _ (hU.norm_fderiv_le _) _)

end Residuals

end HasLipschitzHessian

private theorem aestronglyMeasurable_smulRight {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ω → E →L[ℝ] ℝ} {g : Ω → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun ω => (f ω).smulRight (g ω)) μ :=
  (by fun_prop : Continuous fun p : (E →L[ℝ] ℝ) × F =>
    p.1.smulRight p.2).comp_aestronglyMeasurable (hf.prodMk hg)

private theorem aestronglyMeasurable_clm_apply {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ω → E →L[ℝ] F} (u : E)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun ω => f ω u) μ :=
  (ContinuousLinearMap.apply ℝ F u).continuous.comp_aestronglyMeasurable hf

private theorem integral_tilted_clm_apply {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ω → E →L[ℝ] F} {e : Ω → ℝ} {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hC : ∀ ω, ‖f ω‖ ≤ C) (u : E) :
    (∫ ω, f ω ∂μ.tilted e) u = ∫ ω, f ω u ∂μ.tilted e :=
  ContinuousLinearMap.integral_apply
    (.of_bound (hf.mono_ac (tilted_absolutelyContinuous _ _)) C (ae_of_all _ hC)) u

omit [NormedSpace ℝ E] in
private theorem lipschitzWith_add_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L₁ L₂ L₃ : ℝ≥0} {f g h : E → F} (hf : LipschitzWith L₁ f) (hg : LipschitzWith L₂ g)
    (hh : LipschitzWith L₃ h) (t : ℝ) :
    LipschitzWith (L₁ + ‖t‖₊ * (L₂ + L₃)) fun x => f x + t • (g x - h x) :=
  hf.add ((lipschitzWith_smul t).comp (hg.sub hh))

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {t : ℝ}
  {D D₂ K : ℝ≥0}

section Parameter

variable {W : E → Ω → ℝ} (hW : ∀ ω, HasLipschitzHessian D D₂ K (W · ω))
  (hm : ∀ x, AEStronglyMeasurable (W x) μ)
  (hm' : ∀ x, AEStronglyMeasurable (fun ω => fderiv ℝ (W · ω) x) μ)
  (h0 : t = 0 → ∀ x, Integrable (W x) μ)
  (hi : ∀ x, Integrable (fun ω => Real.exp (t * W x ω)) μ)

include hW hm hm' h0 hi in
/-- **The derivative of a log-mean-exponential** is the tilted mean of the derivatives. -/
theorem fderiv_logMeanExp_of_hasLipschitzHessian (x : E) :
    fderiv ℝ (fun x => logMeanExp (W x) μ t) x =
      ∫ ω, fderiv ℝ (W · ω) x ∂μ.tilted fun ω => t * W x ω :=
  (hasFDerivAt_logMeanExp_of_norm_le
    (ae_of_all _ fun ω x => ((hW ω).differentiable x).hasFDerivAt)
    (ae_of_all _ fun ω x => (hW ω).norm_fderiv_le x) hm (hm' x) (h0 · x) (hi x)).fderiv

variable (hm₂ : ∀ x, AEStronglyMeasurable (fun ω => fderiv ℝ (fderiv ℝ (W · ω)) x) μ)

include hW hm hm' h0 hi hm₂ in
private theorem hasFDerivAt_fderiv_logMeanExp (x : E) :
    HasFDerivAt (fderiv ℝ fun x => logMeanExp (W x) μ t)
      ((∫ ω, fderiv ℝ (fderiv ℝ (W · ω)) x ∂μ.tilted fun ω => t * W x ω) +
        t • ((∫ ω, (fderiv ℝ (W · ω) x).smulRight (fderiv ℝ (W · ω) x)
            ∂μ.tilted fun ω => t * W x ω) -
          (∫ ω, fderiv ℝ (W · ω) x ∂μ.tilted fun ω => t * W x ω).smulRight
            (∫ ω, fderiv ℝ (W · ω) x ∂μ.tilted fun ω => t * W x ω))) x := by
  rw [funext (fderiv_logMeanExp_of_hasLipschitzHessian hW hm hm' h0 hi)]
  exact hasFDerivAt_integral_tilted_of_norm_le
    (ae_of_all _ fun ω x => ((hW ω).differentiable x).hasFDerivAt)
    (ae_of_all _ fun ω x => (hW ω).norm_fderiv_le x) hm (hm' x) (hi x)
    (ae_of_all _ fun ω x => ((hW ω).differentiable_fderiv x).hasFDerivAt)
    (ae_of_all _ fun ω x => (hW ω).norm_fderiv_le x)
    (ae_of_all _ fun ω x => (hW ω).norm_fderiv_fderiv_le x) hm' (hm₂ x)

include hW hm hm' h0 hi hm₂ in
/-- **The second derivative of a log-mean-exponential** is the tilted mean of the second derivatives
plus `t` times the tilted covariance of the first derivatives. -/
theorem fderiv_fderiv_logMeanExp_of_hasLipschitzHessian (x u v : E) :
    fderiv ℝ (fderiv ℝ fun x => logMeanExp (W x) μ t) x u v =
      (∫ ω, fderiv ℝ (fderiv ℝ (W · ω)) x u v ∂μ.tilted fun ω => t * W x ω) +
        t * ((∫ ω, fderiv ℝ (W · ω) x u * fderiv ℝ (W · ω) x v ∂μ.tilted fun ω => t * W x ω) -
          (∫ ω, fderiv ℝ (W · ω) x u ∂μ.tilted fun ω => t * W x ω) *
            ∫ ω, fderiv ℝ (W · ω) x v ∂μ.tilted fun ω => t * W x ω) := by
  have h1 (ω : Ω) := (hW ω).norm_fderiv_le x
  have h2 (ω : Ω) := (hW ω).norm_fderiv_fderiv_le x
  have h3 (ω : Ω) : ‖(fderiv ℝ (W · ω) x).smulRight (fderiv ℝ (W · ω) x)‖ ≤ D * D :=
    (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
      (mul_le_mul (h1 ω) (h1 ω) (norm_nonneg _) D.val_nonneg)
  have hs := aestronglyMeasurable_smulRight (hm' x) (hm' x)
  rw [(hasFDerivAt_fderiv_logMeanExp hW hm hm' h0 hi hm₂ x).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, integral_tilted_clm_apply (hm' x) h1]
  rw [integral_tilted_clm_apply (hm₂ x) h2, integral_tilted_clm_apply hs h3,
    integral_tilted_clm_apply (aestronglyMeasurable_clm_apply u (hm₂ x)) fun ω =>
      ContinuousLinearMap.le_of_opNorm_le _ (h2 ω) u,
    integral_tilted_clm_apply (aestronglyMeasurable_clm_apply u hs) fun ω =>
      ContinuousLinearMap.le_of_opNorm_le _ (h3 ω) u]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul]

include hW hm hm' h0 hi hm₂ in
/-- **Log-mean-exponentials preserve the class of functions with a Lipschitz second derivative.**
The bound `D` of the first derivative does not change. -/
theorem hasLipschitzHessian_logMeanExp :
    ∃ D₂' K', HasLipschitzHessian D D₂' K' fun x => logMeanExp (W x) μ t := by
  have hd : ∀ᵐ ω ∂μ, ∀ x, HasFDerivAt (W · ω) (fderiv ℝ (W · ω) x) x :=
    ae_of_all _ fun ω x => ((hW ω).differentiable x).hasFDerivAt
  have hD : ∀ᵐ ω ∂μ, ∀ x, ‖fderiv ℝ (W · ω) x‖ ≤ D := ae_of_all _ fun ω => (hW ω).norm_fderiv_le
  have hL (ω : Ω) := (hW ω).lipschitzWith_fderiv
  have l1 := lipschitzWith_integral_tilted_of_norm_le hd hD hm hm' hi hD (ae_of_all _ hL) hm'
  have l2 := lipschitzWith_integral_tilted_of_norm_le hd hD hm hm' hi
    (ae_of_all _ fun ω => (hW ω).norm_fderiv_fderiv_le)
    (ae_of_all _ fun ω => (hW ω).lipschitzWith) hm₂
  have l3 := lipschitzWith_integral_tilted_of_norm_le (C := D * D) hd hD hm hm' hi
    (ae_of_all _ fun ω x => (ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
      (mul_le_mul ((hW ω).norm_fderiv_le x) ((hW ω).norm_fderiv_le x) (norm_nonneg _)
        D.val_nonneg))
    (ae_of_all _ fun ω => (hL ω).smulRight_of_norm_le (hL ω) (hW ω).norm_fderiv_le
      (hW ω).norm_fderiv_le)
    fun x => aestronglyMeasurable_smulRight (hm' x) (hm' x)
  have hD' (x : E) := norm_integral_tilted_le_of_ae_norm_le (hi x) (hD.mono fun ω h => h x)
  have l4 := l1.smulRight_of_norm_le l1 hD' hD'
  have e1 := funext (fderiv_logMeanExp_of_hasLipschitzHessian hW hm hm' h0 hi)
  have hB := hasFDerivAt_fderiv_logMeanExp hW hm hm' h0 hi hm₂
  refine ⟨D₂ + 2 * Real.nnabs t * D * D, K + 2 * Real.nnabs t * D * D₂ + ‖t‖₊ *
    (D * D₂ + D * D₂ + 2 * Real.nnabs t * D * (D * D) +
      (D * (D₂ + 2 * Real.nnabs t * D * D) + D * (D₂ + 2 * Real.nnabs t * D * D))),
    fun x => (hasFDerivAt_logMeanExp_of_norm_le hd hD hm (hm' x) (h0 · x) (hi x)).differentiableAt,
    fun x => (hB x).differentiableAt, fun x => ?_, fun x => ?_, ?_⟩
  · rw [e1]
    exact hD' x
  · rw [e1]
    exact norm_fderiv_le_of_lipschitz ℝ l1
  · rw [funext fun x => (hB x).fderiv]
    exact lipschitzWith_add_smul_sub l2 l3 l4 t

end Parameter

/-! ### Functions of a noisy point -/

section Noise

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {U : E → ℝ} {Z : Ω → E}

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
private theorem aestronglyMeasurable_comp_add {F : Type*} [TopologicalSpace F]
    [TopologicalSpace.PseudoMetrizableSpace F] {f : E → F} (hf : Continuous f)
    (hZ : AEMeasurable Z μ) (x : E) : AEStronglyMeasurable (fun ω => f (x + Z ω)) μ :=
  hf.stronglyMeasurable.aestronglyMeasurable.comp_aemeasurable (hZ.const_add x)

variable (hU : HasLipschitzHessian D D₂ K U) (hZ : AEMeasurable Z μ)
  (h0 : t = 0 → ∀ x, Integrable (fun ω => U (x + Z ω)) μ)
  (hi : ∀ x, Integrable (fun ω => Real.exp (t * U (x + Z ω))) μ)

include hU hZ h0 hi

/-- **A step of a recursion of Parisi type preserves the class of functions with a Lipschitz second
derivative,** for noise with any law. The bound `D` of the first derivative does not change. -/
theorem _root_.HasLipschitzHessian.logMeanExp_comp_add :
    ∃ D₂' K', HasLipschitzHessian D D₂' K' fun x => logMeanExp (fun ω => U (x + Z ω)) μ t := by
  refine hasLipschitzHessian_logMeanExp (W := fun x ω => U (x + Z ω))
    (fun ω => hU.comp_add_const (Z ω))
    (aestronglyMeasurable_comp_add hU.differentiable.continuous hZ) (fun x => ?_) h0 hi fun x => ?_
  · simpa only [fderiv_comp_add_right] using
      aestronglyMeasurable_comp_add hU.differentiable_fderiv.continuous hZ x
  · simpa only [fderiv_fderiv_comp_add] using
      aestronglyMeasurable_comp_add hU.lipschitzWith.continuous hZ x

/-- The first derivative of a step is the tilted mean of the first derivative. -/
theorem _root_.HasLipschitzHessian.fderiv_logMeanExp_comp_add (x : E) :
    fderiv ℝ (fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) x =
      ∫ ω, fderiv ℝ U (x + Z ω) ∂μ.tilted fun ω => t * U (x + Z ω) :=
  (hasFDerivAt_logMeanExp_comp_add (fun x => (hU.differentiable x).hasFDerivAt)
    hU.differentiable_fderiv.continuous.stronglyMeasurable hU.norm_fderiv_le hZ (h0 · x)
    (hi x)).fderiv

/-- **The second derivative of a step** is the tilted mean of the second derivative plus `t` times
the tilted covariance of the first derivative. -/
theorem _root_.HasLipschitzHessian.fderiv_fderiv_logMeanExp_comp_add (x u v : E) :
    fderiv ℝ (fderiv ℝ fun x => logMeanExp (fun ω => U (x + Z ω)) μ t) x u v =
      (∫ ω, fderiv ℝ (fderiv ℝ U) (x + Z ω) u v ∂μ.tilted fun ω => t * U (x + Z ω)) +
        t * ((∫ ω, fderiv ℝ U (x + Z ω) u * fderiv ℝ U (x + Z ω) v
            ∂μ.tilted fun ω => t * U (x + Z ω)) -
          (∫ ω, fderiv ℝ U (x + Z ω) u ∂μ.tilted fun ω => t * U (x + Z ω)) *
            ∫ ω, fderiv ℝ U (x + Z ω) v ∂μ.tilted fun ω => t * U (x + Z ω)) := by
  have h := fderiv_fderiv_logMeanExp_of_hasLipschitzHessian (W := fun x ω => U (x + Z ω))
    (fun ω => hU.comp_add_const (Z ω))
    (aestronglyMeasurable_comp_add hU.differentiable.continuous hZ)
    (fun x => by simpa only [fderiv_comp_add_right] using
      aestronglyMeasurable_comp_add hU.differentiable_fderiv.continuous hZ x) h0 hi
    (fun x => by simpa only [fderiv_fderiv_comp_add] using
      aestronglyMeasurable_comp_add hU.lipschitzWith.continuous hZ x) x u v
  simpa only [fderiv_comp_add_right, fderiv_fderiv_comp_add] using h

end Noise

end ProbabilityTheory
