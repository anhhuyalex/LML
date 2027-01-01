/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Activation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Statistics.Learning.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDotProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherComplexityOperations
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherContraction
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherNormSum
import LeanMachineLearning.Optimization.NTK.Foundations.MatrixUtil
import TauCeti.Statistics.Learning.Rademacher.KernelBall

/-!
# The Rademacher complexity of deep networks

Peeling the layers of a network one after the other bounds its empirical Rademacher complexity by
the product of the norms of the weight matrices. The supremum over the networks is under an
exponential, so a layer costs the factor `2` in front of an exponential moment. The depth then
occurs only in a logarithm, and the bounds do not depend on the widths of the hidden layers.

The networks are the multilayer perceptrons `TauCeti.Neuromanifold.MLPSpec` without biases, with `L`
hidden layers and a linear output layer.

## Main results

* `NeuralNetwork.expect_exp_mul_iSup_le_two_mul_of_layer`: one layer, for arbitrary norms.
* `NeuralNetwork.empiricalRademacherComplexity_realizeWeights_le_of_frobenius`: bounds for the
  Frobenius norms of the weight matrices, and positively homogeneous activations.
* `NeuralNetwork.empiricalRademacherComplexity_realizeWeights_le_of_frobenius_of_sum_sq_le`: the
  depth is multiplied by the operator norm of the sample only.
* `NeuralNetwork.empiricalRademacherComplexity_realizeWeights_le_of_rows`: bounds for the `ℓ¹` norms
  of the rows of the weight matrices.
* `NeuralNetwork.empiricalRademacherComplexity_mul_unitInterval_eq_one`: a counterexample to a bound
  by a multiple of `√(log d)` for inputs of dimension `d = 1`.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 14.
* N. Golowich, A. Rakhlin and O. Shamir, *Size-independent sample complexity of neural networks*,
  COLT 2018.
-/

public section

open Finset Matrix NeuralNetwork Real Set TauCeti TauCeti.Neuromanifold
open scoped BigOperators NNReal

namespace NeuralNetwork

variable {ι S T : Type*} [Fintype ι] [DecidableEq ι]

/-- **Peeling one layer.** Let `v s` be the inputs of finitely many units with a `ρ`-Lipschitz
activation `φ`, where `φ 0 = 0`. Suppose that the signed sums of the inputs are at most `a` times
the largest norm `N t` of the signed sums of the previous layer, and that the norms `N' t` of the
signed sums of the next layer are at most `b` times the largest signed sum of the outputs of the
units. Then the exponential moment of the largest `N' t` is at most twice the exponential moment of
`b * ρ * a` times the largest `N t`. -/
theorem expect_exp_mul_iSup_le_two_mul_of_layer [Finite S] [Nonempty S] [Nonempty T] {φ : ℝ → ℝ}
    {ρ : ℝ≥0} (hφ : LipschitzWith ρ φ) (h0 : φ 0 = 0) {v : S → ι → ℝ} {N N' : T → (ι → Bool) → ℝ}
    {a b l : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l)
    (hN : ∀ s σ, |∑ i, labelSign (σ i) * v s i| ≤ a * ⨆ t, N t σ)
    (hN' : ∀ t σ, N' t σ ≤ b * ⨆ s, |∑ i, labelSign (σ i) * φ (v s i)|) :
    𝔼 σ : ι → Bool, exp (l * ⨆ t, N' t σ) ≤
      2 * 𝔼 σ : ι → Bool, exp (l * (b * ρ * a) * ⨆ t, N t σ) := by
  have hlb : 0 ≤ l * b := mul_nonneg hl hb
  have hc : ConvexOn ℝ Set.univ fun x ↦ exp (l * b * x) :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (l * b))
  have hm : Monotone fun x ↦ exp (l * b * x) := fun x y hxy ↦
    exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hlb)
  have h := hc.sum_comp_iSup_abs_sum_labelSign_mul_le_two_mul hm (fun _ ↦ (exp_pos _).le)
    (u := fun s i ↦ φ (v s i)) (v := fun s i ↦ ρ * v s i)
    (fun i ↦ (Set.finite_range _).bddAbove)
    (fun i s t ↦ by
      rw [← mul_sub, abs_mul, NNReal.abs_eq]
      simpa only [Real.dist_eq] using hφ.dist_le_mul (v s i) (v t i))
    fun i t ↦ by
      rw [abs_mul, NNReal.abs_eq]
      simpa only [Real.dist_eq, h0, sub_zero] using hφ.dist_le_mul (v t i) 0
  rw [Finset.mul_expect, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Finset.mul_sum]
  gcongr
  refine le_trans (Finset.sum_le_sum fun σ _ ↦ exp_le_exp.2 ?_) (h.trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ciSup_le (hN' · σ)) hl
  · gcongr 2 * ?_
    refine Finset.sum_le_sum fun σ _ ↦ exp_le_exp.2 ?_
    calc l * b * ⨆ s, |∑ i, labelSign (σ i) * (ρ * v s i)|
        ≤ l * b * (ρ * (a * ⨆ t, N t σ)) := by
          gcongr
          refine ciSup_le fun s ↦ ?_
          simp only [mul_left_comm _ (ρ : ℝ), ← Finset.mul_sum]
          rw [abs_mul, NNReal.abs_eq]
          exact mul_le_mul_of_nonneg_left (hN s σ) ρ.coe_nonneg
      _ = l * (b * ρ * a) * ⨆ t, N t σ := by ring

/-- **Peeling all layers.** If the step from the layer `i` to the layer `i + 1` multiplies the
exponential moment by `2` and the largest norm by `a i`, then `i` layers multiply them by `2 ^ i`
and by the product of the first `i` numbers `a`. -/
theorem expect_exp_mul_iSup_le_two_pow_mul_partialProd {L : ℕ} {a : Fin L → ℝ} (ha : ∀ i, 0 ≤ a i)
    {N : Fin (L + 1) → (ι → Bool) → ℝ}
    (h : ∀ i l, 0 ≤ l → 𝔼 σ, exp (l * N i.succ σ) ≤ 2 * 𝔼 σ, exp (l * a i * N i.castSucc σ))
    (i : Fin (L + 1)) {l : ℝ} (hl : 0 ≤ l) :
    𝔼 σ, exp (l * N i σ) ≤ 2 ^ (i : ℕ) * 𝔼 σ, exp (l * Fin.partialProd a i * N 0 σ) := by
  induction i using Fin.induction generalizing l with
  | zero => simp
  | succ i ih =>
    calc _ ≤ 2 * 𝔼 σ, exp (l * a i * N i.castSucc σ) := h i l hl
      _ ≤ 2 * (2 ^ (i : ℕ) * 𝔼 σ, exp (l * a i * Fin.partialProd a i.castSucc * N 0 σ)) := by
          gcongr
          exact ih (mul_nonneg hl (ha i))
      _ = _ := by
          rw [Fin.partialProd_succ, Fin.val_succ, pow_succ', mul_assoc 2]
          simp only [mul_assoc, mul_comm (a i)]

/-! ### One layer with a matrix of weights -/

section Layer

variable {m p : Type*} [Fintype m] [Fintype p] [Finite T] [Nonempty T] {φ : ℝ → ℝ} {ρ : ℝ≥0}
  {W : T → Matrix m p ℝ} {u : T → ι → p → ℝ} {B l : ℝ}

omit [DecidableEq ι] [Fintype m] [Finite T] [Nonempty T] in
/-- A signed sum of the inputs of a unit is the input for the signed sum. -/
private theorem sum_labelSign_mul_mulVec (σ : ι → Bool) (t : T) (a : m) :
    ∑ k, labelSign (σ k) * (W t *ᵥ u t k) a = (W t *ᵥ ∑ k, labelSign (σ k) • u t k) a := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]

omit [Fintype m] in
/-- One coordinate of `W x` is at most the Euclidean norm of the row times the norm of `x`. -/
private theorem abs_mulVec_apply_le (W : Matrix m p ℝ) (x : p → ℝ) (a : m) :
    |(W *ᵥ x) a| ≤ ‖WithLp.toLp 2 (W a)‖ * ‖WithLp.toLp 2 x‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 (W a)) (WithLp.toLp 2 x)
  rwa [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at h

open scoped Matrix.Norms.Frobenius in
/-- One coordinate of `W x` is at most the Frobenius norm of `W` times the norm of `x`. -/
private theorem abs_mulVec_apply_le_frobenius_mul (W : Matrix m p ℝ) (x : p → ℝ) (a : m) :
    |(W *ᵥ x) a| ≤ ‖W‖ * ‖WithLp.toLp 2 x‖ := by
  refine (abs_mulVec_apply_le W x a).trans ?_
  gcongr
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [NTK.matrix_frobenius_norm_sq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun a ↦ ∑ j, W a j ^ 2)
    (fun a _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ a)

open scoped Matrix.Norms.Operator in
/-- **Peeling a layer whose rows have `ℓ¹` norms at most `B`**, for the largest coordinate of the
signed sums of the outputs. -/
theorem expect_exp_mul_iSup_norm_layer_le (hφ : LipschitzWith ρ φ) (h0 : φ 0 = 0)
    (hW : ∀ t, ‖W t‖ ≤ B) (hl : 0 ≤ l) :
    𝔼 σ : ι → Bool, exp (l * ⨆ t, ‖∑ k, labelSign (σ k) • fun a ↦ φ ((W t *ᵥ u t k) a)‖) ≤
      2 * 𝔼 σ : ι → Bool, exp (l * (ρ * B) * ⨆ t, ‖∑ k, labelSign (σ k) • u t k‖) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW (Classical.arbitrary T))
  have hbdd (σ : ι → Bool) : BddAbove (range fun t ↦ ‖∑ k, labelSign (σ k) • u t k‖) :=
    (Set.finite_range _).bddAbove
  have h := expect_exp_mul_iSup_le_two_mul_of_layer (S := Option (T × m)) hφ h0
    (v := fun s k ↦ s.elim 0 fun q ↦ (W q.1 *ᵥ u q.1 k) q.2)
    (N := fun t σ ↦ ‖∑ k, labelSign (σ k) • u t k‖)
    (N' := fun t σ ↦ ‖∑ k, labelSign (σ k) • fun a ↦ φ ((W t *ᵥ u t k) a)‖) (a := B) (b := 1)
    zero_le_one hl ?_ ?_
  · simpa only [one_mul] using h
  · rintro (_ | ⟨t, a⟩) σ
    · simpa using mul_nonneg hB (Real.iSup_nonneg fun t ↦ norm_nonneg _)
    · simp only [Option.elim_some, sum_labelSign_mul_mulVec]
      calc _ ≤ ‖W t *ᵥ ∑ k, labelSign (σ k) • u t k‖ := norm_le_pi_norm (_ : m → ℝ) a
        _ ≤ ‖W t‖ * ‖∑ k, labelSign (σ k) • u t k‖ := linfty_opNorm_mulVec _ _
        _ ≤ _ := mul_le_mul (hW t) (le_ciSup (hbdd σ) t) (norm_nonneg _) hB
  · intro t σ
    have hS : BddAbove (range fun s : Option (T × m) ↦ |∑ k, labelSign (σ k) *
        φ (s.elim 0 fun q ↦ (W q.1 *ᵥ u q.1 k) q.2)|) := (Set.finite_range _).bddAbove
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun s ↦ abs_nonneg _)).2 fun a ↦ ?_
    simpa [Finset.sum_apply] using le_ciSup hS (some (t, a))

open scoped Matrix.Norms.Frobenius in
/-- **Peeling a layer whose weight matrix has Frobenius norm at most `B`**, for the Euclidean norm
of the signed sums of the outputs. The activation is positively homogeneous. -/
theorem expect_exp_mul_iSup_norm_toLp_layer_le (hφ : LipschitzWith ρ φ) (hh : PosHomogeneous φ)
    (hW : ∀ t, ‖W t‖ ≤ B) (hl : 0 ≤ l) :
    𝔼 σ : ι → Bool, exp (l * ⨆ t, ‖WithLp.toLp 2
        (∑ k, labelSign (σ k) • fun a ↦ φ ((W t *ᵥ u t k) a))‖) ≤
      2 * 𝔼 σ : ι → Bool, exp (l * (ρ * B) * ⨆ t, ‖WithLp.toLp 2
        (∑ k, labelSign (σ k) • u t k)‖) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hW (Classical.arbitrary T))
  let r (t : T) (a : m) : ℝ := ‖WithLp.toLp 2 (W t a)‖
  have hr (t : T) (a : m) (x : p → ℝ) : |(W t *ᵥ x) a| ≤ r t a * ‖WithLp.toLp 2 x‖ :=
    abs_mulVec_apply_le (W t) x a
  have hr0 (t : T) (a : m) (x : p → ℝ) (h : r t a = 0) : (W t *ᵥ x) a = 0 := by
    simpa [h] using hr t a x
  have h := expect_exp_mul_iSup_le_two_mul_of_layer (S := Option (T × m)) hφ hh.zero
    (v := fun s k ↦ s.elim 0 fun q ↦ (r q.1 q.2)⁻¹ * (W q.1 *ᵥ u q.1 k) q.2)
    (N := fun t σ ↦ ‖WithLp.toLp 2 (∑ k, labelSign (σ k) • u t k)‖)
    (N' := fun t σ ↦ ‖WithLp.toLp 2 (∑ k, labelSign (σ k) • fun a ↦ φ ((W t *ᵥ u t k) a))‖)
    (a := 1) (b := B) hB hl ?_ ?_
  · simpa only [mul_one, mul_comm B] using h
  · rintro (_ | ⟨t, a⟩) σ
    · simpa using Real.iSup_nonneg fun t ↦ norm_nonneg
        (WithLp.toLp 2 (∑ k, labelSign (σ k) • u t k))
    · simp only [Option.elim_some, mul_left_comm _ (r t a)⁻¹, ← Finset.mul_sum,
        sum_labelSign_mul_mulVec, one_mul]
      rw [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _)]
      refine (inv_mul_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (hr t a _)).trans ?_
      exact le_ciSup (f := fun t ↦ ‖WithLp.toLp 2 (∑ k, labelSign (σ k) • u t k)‖)
        (Set.finite_range _).bddAbove t
  · intro t σ
    set M := ⨆ s : Option (T × m), |∑ k, labelSign (σ k) *
      φ (s.elim 0 fun q ↦ (r q.1 q.2)⁻¹ * (W q.1 *ᵥ u q.1 k) q.2)| with hM
    have hM0 : 0 ≤ M := Real.iSup_nonneg fun s ↦ abs_nonneg _
    have hrow (a : m) : |∑ k, labelSign (σ k) * φ ((W t *ᵥ u t k) a)| ≤ r t a * M := by
      have hscale (k : ι) : φ ((W t *ᵥ u t k) a) = r t a * φ ((r t a)⁻¹ * (W t *ᵥ u t k) a) := by
        rcases (norm_nonneg (WithLp.toLp 2 (W t a))).eq_or_lt' with h | h
        · simp [hr0 t a _ h, hh.zero]
        · rw [← hh h, mul_inv_cancel_left₀ h.ne']
      simp only [hscale, mul_left_comm _ (r t a), ← Finset.mul_sum]
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun s : Option (T × m) ↦ |∑ k,
        labelSign (σ k) * φ (s.elim 0 fun q ↦ (r q.1 q.2)⁻¹ * (W q.1 *ᵥ u q.1 k) q.2)|)
        (Set.finite_range _).bddAbove (some (t, a))) (norm_nonneg _)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hB hM0) two_ne_zero).1 ?_
    calc ‖WithLp.toLp 2 (∑ k, labelSign (σ k) • fun a ↦ φ ((W t *ᵥ u t k) a))‖ ^ 2
        = ∑ a, |∑ k, labelSign (σ k) * φ ((W t *ᵥ u t k) a)| ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq, Finset.sum_apply]
      _ ≤ ∑ a, (r t a * M) ^ 2 := Finset.sum_le_sum fun a _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hrow a) 2
      _ = (‖W t‖ * M) ^ 2 := by
          simp only [mul_pow, ← Finset.sum_mul, NTK.matrix_frobenius_norm_sq, r,
            EuclideanSpace.real_norm_sq_eq]
      _ ≤ (B * M) ^ 2 := by gcongr; exact hW t

end Layer

/-! ### Deep networks -/

section Network

variable {L n : ℕ} (A : MLPSpec ℝ (L + 1)) {ρ : Fin L → ℝ≥0} {B : Fin (L + 1) → ℝ}

/-- The last step: a bound for the exponential moments of every selection from a class of networks
with `L` hidden layers by the exponential moments for the inputs. -/
private theorem empiricalRademacherComplexity_le_of_two_pow {T Z : Type*} {f : T → Z → ℝ}
    {z : Fin n → Z} {N : (Fin n → Bool) → ℝ} {C K b V : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) (hV : 0 ≤ V)
    (h : ∀ τ : (Fin n → Bool) → T, ∀ l, 0 ≤ l →
      𝔼 σ, exp (l * ∑ k, labelSign (σ k) * f (τ σ) (z k)) ≤ 2 ^ L * 𝔼 σ, exp (l * C * N σ))
    (hN : ∀ l, 0 ≤ l → 𝔼 σ, exp (l * N σ) ≤ K * exp (l * b + V * l ^ 2 / 2)) :
    empiricalRademacherComplexity f z ≤
      ((C * (b + √(2 * V * (L * log 2 + log K))) / n : ℝ) : EReal) := by
  refine empiricalRademacherComplexity_le_of_forall_selection fun τ ↦ ?_
  have h₁ := Finset.expect_le_add_sqrt_of_forall_expect_exp_le (K := 2 ^ L * K) (m := C * b)
    (v := C ^ 2 * V) (S := fun σ : Fin n → Bool ↦ ∑ k, labelSign (σ k) * f (τ σ) (z k))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hK) (by positivity) fun l hl ↦ by
      refine (h τ l hl).trans ?_
      rw [mul_assoc]
      gcongr
      refine (hN _ (mul_nonneg hl hC)).trans_eq ?_
      ring_nf
  refine h₁.trans_eq ?_
  have h₂ : 2 * (C ^ 2 * V) * (L * log 2 + log K) = C ^ 2 * (2 * V * (L * log 2 + log K)) := by
    ring
  rw [log_mul (by positivity) (by positivity), log_pow, h₂, Real.sqrt_mul (sq_nonneg C),
    Real.sqrt_sq hC]
  ring

/-- The product of all numbers as the last partial product. -/
private theorem partialProd_last (a : Fin L → ℝ) : Fin.partialProd a (Fin.last L) = ∏ i, a i := by
  simp [Fin.partialProd, List.prod_ofFn, List.take_of_length_le]

/-- The outputs of a hidden layer of a network without biases. -/
private theorem evalPrefix_zeroBias_succ (w : A.Weights) (x : Fin (A.width 0) → ℝ) (i : Fin L) :
    A.evalPrefix (A.zeroBias w) x i.succ.castSucc = fun a ↦ A.activation i
      ((w i.castSucc *ᵥ A.evalPrefix (A.zeroBias w) x i.castSucc.castSucc) a) := by
  refine (A.evalPrefix_succ (A.zeroBias w) x i.castSucc).trans (funext fun a ↦ ?_)
  simp only [MLPSpec.layerActivation_castSucc, MLPSpec.zeroBias_apply, Pi.zero_apply, add_zero]

/-- The output of a network without biases. -/
private theorem realizeWeights_eq_mulVec_evalPrefix (w : A.Weights) (x : Fin (A.width 0) → ℝ) :
    A.realizeWeights w x =
      w (Fin.last L) *ᵥ A.evalPrefix (A.zeroBias w) x (Fin.last L).castSucc := by
  rw [MLPSpec.realizeWeights_def, Function.comp_apply, MLPSpec.realize_def]
  refine (A.evalPrefix_succ_of_val_add_one_eq (A.zeroBias w) x (Fin.last L) rfl).trans ?_
  simp only [MLPSpec.zeroBias_apply, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- **The exponential moments of a class of deep networks** with bounds for the Frobenius norms of
the weight matrices, in terms of the signed sums of the inputs. -/
theorem expect_exp_mul_sum_labelSign_mul_realizeWeights_le
    (hφ : ∀ i, LipschitzWith (ρ i) (A.activation i)) (hh : ∀ i, PosHomogeneous (A.activation i))
    {w : (ι → Bool) → A.Weights} (hw : ∀ σ i, ‖w σ i‖ ≤ B i)
    (j : (ι → Bool) → Fin (A.width (Fin.last (L + 1)))) (x : ι → Fin (A.width 0) → ℝ) {l : ℝ}
    (hl : 0 ≤ l) :
    𝔼 σ : ι → Bool, exp (l * ∑ k, labelSign (σ k) * A.realizeWeights (w σ) (x k) (j σ)) ≤
      2 ^ L * 𝔼 σ : ι → Bool, exp (l * (B (Fin.last L) * ∏ i, (ρ i * B i.castSucc)) *
        ‖∑ k, labelSign (σ k) • WithLp.toLp 2 (x k)‖) := by
  have hB (i) : 0 ≤ B i := (norm_nonneg _).trans (hw (fun _ ↦ true) i)
  let h (τ : ι → Bool) (i : Fin (L + 2)) (k : ι) : Fin (A.width i) → ℝ :=
    A.evalPrefix (A.zeroBias (w τ)) (x k) i
  let N (i : Fin (L + 1)) (σ : ι → Bool) : ℝ :=
    ⨆ τ, ‖WithLp.toLp 2 (∑ k, labelSign (σ k) • h τ i.castSucc k)‖
  have hstep := expect_exp_mul_iSup_le_two_pow_mul_partialProd (N := N)
    (a := fun i ↦ ρ i * B i.castSucc) (fun i ↦ mul_nonneg (ρ i).coe_nonneg (hB _))
    (fun i l hl ↦ by
      have h₁ := expect_exp_mul_iSup_norm_toLp_layer_le (hφ i) (hh i)
        (W := fun τ ↦ w τ i.castSucc) (u := fun τ k ↦ h τ i.castSucc.castSucc k)
        (fun τ ↦ hw τ i.castSucc) hl
      simpa only [N, h, evalPrefix_zeroBias_succ] using h₁) (Fin.last L)
    (mul_nonneg hl (hB (Fin.last L)))
  rw [partialProd_last] at hstep
  refine le_trans (Finset.expect_le_expect fun σ _ ↦ exp_le_exp.2 ?_) (hstep.trans_eq ?_)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl
    simp only [realizeWeights_eq_mulVec_evalPrefix]
    rw [sum_labelSign_mul_mulVec (W := fun σ ↦ w σ (Fin.last L))
      (u := fun σ k ↦ h σ (Fin.last L).castSucc k)]
    calc _ ≤ ‖w σ (Fin.last L)‖ * ‖WithLp.toLp 2
            (∑ k, labelSign (σ k) • h σ (Fin.last L).castSucc k)‖ :=
          (le_abs_self _).trans (abs_mulVec_apply_le_frobenius_mul _ _ _)
      _ ≤ B (Fin.last L) * N (Fin.last L) σ :=
          mul_le_mul (hw σ _) (le_ciSup (f := fun τ ↦ ‖WithLp.toLp 2
            (∑ k, labelSign (σ k) • h τ (Fin.last L).castSucc k)‖)
            (Set.finite_range _).bddAbove σ) (norm_nonneg _) (hB _)
  · have h0 (σ : ι → Bool) : N 0 σ = ‖∑ k, labelSign (σ k) • WithLp.toLp 2 (x k)‖ := by
      refine (iSup_congr fun τ ↦ ?_).trans ciSup_const
      change ‖WithLp.toLp 2 (∑ k, labelSign (σ k) • A.evalPrefix (A.zeroBias (w τ)) (x k) 0)‖ = _
      simp only [MLPSpec.evalPrefix_zero, WithLp.toLp_sum, WithLp.toLp_smul]
    simp only [h0, Fin.val_last, mul_assoc]

open scoped Matrix.Norms.Operator in
/-- **The exponential moments of a class of deep networks** with bounds for the largest `ℓ¹` norm of
a row of each weight matrix, in terms of the signed sums of the inputs. -/
theorem expect_exp_mul_sum_labelSign_mul_realizeWeights_le_of_rows
    (hφ : ∀ i, LipschitzWith (ρ i) (A.activation i)) (h0 : ∀ i, A.activation i 0 = 0)
    {w : (ι → Bool) → A.Weights} (hw : ∀ σ i, ‖w σ i‖ ≤ B i)
    (j : (ι → Bool) → Fin (A.width (Fin.last (L + 1)))) (x : ι → Fin (A.width 0) → ℝ) {l : ℝ}
    (hl : 0 ≤ l) :
    𝔼 σ : ι → Bool, exp (l * ∑ k, labelSign (σ k) * A.realizeWeights (w σ) (x k) (j σ)) ≤
      2 ^ L * 𝔼 σ : ι → Bool, exp (l * (B (Fin.last L) * ∏ i, (ρ i * B i.castSucc)) *
        ‖∑ k, labelSign (σ k) • x k‖) := by
  have hB (i) : 0 ≤ B i := (norm_nonneg _).trans (hw (fun _ ↦ true) i)
  let h (τ : ι → Bool) (i : Fin (L + 2)) (k : ι) : Fin (A.width i) → ℝ :=
    A.evalPrefix (A.zeroBias (w τ)) (x k) i
  let N (i : Fin (L + 1)) (σ : ι → Bool) : ℝ :=
    ⨆ τ, ‖∑ k, labelSign (σ k) • h τ i.castSucc k‖
  have hstep := expect_exp_mul_iSup_le_two_pow_mul_partialProd (N := N)
    (a := fun i ↦ ρ i * B i.castSucc) (fun i ↦ mul_nonneg (ρ i).coe_nonneg (hB _))
    (fun i l hl ↦ by
      have h₁ := expect_exp_mul_iSup_norm_layer_le (hφ i) (h0 i)
        (W := fun τ ↦ w τ i.castSucc) (u := fun τ k ↦ h τ i.castSucc.castSucc k)
        (fun τ ↦ hw τ i.castSucc) hl
      simpa only [N, h, evalPrefix_zeroBias_succ] using h₁) (Fin.last L)
    (mul_nonneg hl (hB (Fin.last L)))
  rw [partialProd_last] at hstep
  refine le_trans (Finset.expect_le_expect fun σ _ ↦ exp_le_exp.2 ?_) (hstep.trans_eq ?_)
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hl
    simp only [realizeWeights_eq_mulVec_evalPrefix]
    rw [sum_labelSign_mul_mulVec (W := fun σ ↦ w σ (Fin.last L))
      (u := fun σ k ↦ h σ (Fin.last L).castSucc k)]
    calc _ ≤ ‖w σ (Fin.last L)‖ * ‖∑ k, labelSign (σ k) • h σ (Fin.last L).castSucc k‖ :=
          (le_abs_self _).trans ((norm_le_pi_norm (_ : _ → ℝ) _).trans (linfty_opNorm_mulVec _ _))
      _ ≤ B (Fin.last L) * N (Fin.last L) σ :=
          mul_le_mul (hw σ _) (le_ciSup (f := fun τ ↦
            ‖∑ k, labelSign (σ k) • h τ (Fin.last L).castSucc k‖)
            (Set.finite_range _).bddAbove σ) (norm_nonneg _) (hB _)
  · have h0 (σ : ι → Bool) : N 0 σ = ‖∑ k, labelSign (σ k) • x k‖ := by
      refine (iSup_congr fun τ ↦ ?_).trans ciSup_const
      change ‖∑ k, labelSign (σ k) • A.evalPrefix (A.zeroBias (w τ)) (x k) 0‖ = _
      simp only [MLPSpec.evalPrefix_zero]
    simp only [h0, Fin.val_last, mul_assoc]

variable {T : Type*} {w : T → A.Weights}

open scoped Matrix.Norms.Frobenius in
/-- **The Rademacher complexity of deep networks and Frobenius norms** (Golowich, Rakhlin and
Shamir). Let the activations of the `L` hidden layers be positively homogeneous and `ρ i`-Lipschitz,
and let the Frobenius norms of the `L + 1` weight matrices be at most `B i`. Then the empirical
Rademacher complexity of the coordinates of these networks is at most
`∏ B i * ∏ ρ i * ‖X‖_F * (1 + √(2 L log 2)) / n`, where the sample is the matrix `X`. The widths do
not occur in the bound. -/
theorem empiricalRademacherComplexity_realizeWeights_le_of_frobenius
    (hφ : ∀ i, LipschitzWith (ρ i) (A.activation i)) (hh : ∀ i, PosHomogeneous (A.activation i))
    (hw : ∀ t i, ‖w t i‖ ≤ B i)
    (j : T → Fin (A.width (Fin.last (L + 1)))) (z : Fin n → Fin (A.width 0) → ℝ) :
    empiricalRademacherComplexity (fun t x ↦ A.realizeWeights (w t) x (j t)) z ≤
      ((B (Fin.last L) * (∏ i, (ρ i * B i.castSucc)) * (√(∑ k, ∑ a, z k a ^ 2) *
        (1 + √(2 * L * log 2))) / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr hT =>
  have hB (i) : 0 ≤ B i := (norm_nonneg _).trans (hw hT.some i)
  have hsq : ∑ k, ‖WithLp.toLp 2 (z k)‖ ^ 2 = ∑ k, ∑ a, z k a ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
  have h := empiricalRademacherComplexity_le_of_two_pow (K := 1)
    (C := B (Fin.last L) * ∏ i, (ρ i * B i.castSucc))
    (V := ∑ k, ∑ a, z k a ^ 2) (b := √(∑ k, ∑ a, z k a ^ 2))
    (f := fun t x ↦ A.realizeWeights (w t) x (j t)) (z := z)
    (mul_nonneg (hB _) (Finset.prod_nonneg fun i _ ↦ mul_nonneg (ρ i).coe_nonneg (hB _))) le_rfl
    (by positivity) (fun τ l hl ↦ expect_exp_mul_sum_labelSign_mul_realizeWeights_le A hφ hh
      (fun σ i ↦ hw (τ σ) i) (fun σ ↦ j (τ σ)) z hl) fun l hl ↦ by
      rw [one_mul, ← hsq]
      refine (expect_exp_mul_norm_sum_labelSign_smul_le _ l).trans (exp_le_exp.2 ?_)
      gcongr
      exact expect_norm_sum_labelSign_smul_le _
  refine h.trans_eq (congrArg _ ?_)
  have hsqrt : √(2 * (∑ k, ∑ a, z k a ^ 2) * (L * log 2 + log 1)) =
      √(∑ k, ∑ a, z k a ^ 2) * √(2 * L * log 2) := by
    rw [← Real.sqrt_mul (by positivity), log_one, add_zero]
    congr 1
    ring
  rw [hsqrt]
  ring

open scoped Matrix.Norms.Frobenius in
/-- **The Rademacher complexity of deep networks and the operator norm of the sample.** In
`empiricalRademacherComplexity_realizeWeights_le_of_frobenius` let also
`∑ k, ⟪g, z k⟫ ^ 2 ≤ s ^ 2 * ‖g‖ ^ 2` for all vectors `g`. So `s` is a bound for the operator norm
of the matrix `X` of the sample. Then the factor `1 + √(2 L log 2)` of `‖X‖_F` can be replaced by
`‖X‖_F + 2 s √(2 L log 2)`: the depth is multiplied by the operator norm only. -/
theorem empiricalRademacherComplexity_realizeWeights_le_of_frobenius_of_sum_sq_le
    (hφ : ∀ i, LipschitzWith (ρ i) (A.activation i)) (hh : ∀ i, PosHomogeneous (A.activation i))
    (hw : ∀ t i, ‖w t i‖ ≤ B i)
    (j : T → Fin (A.width (Fin.last (L + 1)))) (z : Fin n → Fin (A.width 0) → ℝ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : ∀ g : Fin (A.width 0) → ℝ, ∑ k, (g ⬝ᵥ z k) ^ 2 ≤ s ^ 2 * ∑ a, g a ^ 2) :
    empiricalRademacherComplexity (fun t x ↦ A.realizeWeights (w t) x (j t)) z ≤
      ((B (Fin.last L) * (∏ i, (ρ i * B i.castSucc)) * (√(∑ k, ∑ a, z k a ^ 2) +
        2 * s * √(2 * L * log 2)) / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr hT =>
  have hB (i) : 0 ≤ B i := (norm_nonneg _).trans (hw hT.some i)
  have hsq : ∑ k, ‖WithLp.toLp 2 (z k)‖ ^ 2 = ∑ k, ∑ a, z k a ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]
  have hweak (g : EuclideanSpace ℝ (Fin (A.width 0)) →L[ℝ] ℝ) (hg : ‖g‖ ≤ 1) :
      ∑ k, g (WithLp.toLp 2 (z k)) ^ 2 ≤ s ^ 2 := by
    obtain ⟨y, rfl⟩ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (A.width 0)))).surjective g
    rw [LinearIsometryEquiv.norm_map] at hg
    have h := hs y.ofLp
    rw [← EuclideanSpace.real_norm_sq_eq] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) (h.trans
      (mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ (norm_nonneg _) hg)))
    rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.real_inner_eq_dotProduct,
      WithLp.ofLp_toLp]
  have h := empiricalRademacherComplexity_le_of_two_pow (K := 1)
    (C := B (Fin.last L) * ∏ i, (ρ i * B i.castSucc))
    (V := 4 * s ^ 2) (b := √(∑ k, ∑ a, z k a ^ 2))
    (f := fun t x ↦ A.realizeWeights (w t) x (j t)) (z := z)
    (mul_nonneg (hB _) (Finset.prod_nonneg fun i _ ↦ mul_nonneg (ρ i).coe_nonneg (hB _))) le_rfl
    (by positivity) (fun τ l hl ↦ expect_exp_mul_sum_labelSign_mul_realizeWeights_le A hφ hh
      (fun σ i ↦ hw (τ σ) i) (fun σ ↦ j (τ σ)) z hl) fun l hl ↦ by
      rw [one_mul, ← hsq]
      refine (expect_exp_mul_norm_sum_labelSign_smul_le_of_sum_sq_le _ hweak l).trans
        (exp_le_exp.2 ?_)
      gcongr
      exact expect_norm_sum_labelSign_smul_le _
  refine h.trans_eq (congrArg _ ?_)
  have hsqrt : √(2 * (4 * s ^ 2) * (L * log 2 + log 1)) = 2 * s * √(2 * L * log 2) := by
    have h₁ : 2 * (4 * s ^ 2) * (L * log 2 + log 1) = (2 * s) ^ 2 * (2 * L * log 2) := by
      rw [log_one]
      ring
    rw [h₁, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt]

open scoped Matrix.Norms.Operator in
/-- **The Rademacher complexity of deep networks and the `ℓ¹` norms of the rows.** Let the
activations of the `L` hidden layers be `ρ i`-Lipschitz with the value `0` at `0`, let the `ℓ¹`
norms of the rows of the `L + 1` weight matrices be at most `B i`, and let `∑ k, z k a ^ 2 ≤ V` for
every coordinate `a` of the sample. Then the empirical Rademacher complexity of the coordinates of
these networks is at most `∏ B i * ∏ ρ i * √(2 V ((L + 1) log 2 + log d)) / n`, where `d` is the
dimension of the inputs. -/
theorem empiricalRademacherComplexity_realizeWeights_le_of_rows
    (hφ : ∀ i, LipschitzWith (ρ i) (A.activation i)) (h0 : ∀ i, A.activation i 0 = 0)
    (hw : ∀ t i, ‖w t i‖ ≤ B i)
    (j : T → Fin (A.width (Fin.last (L + 1)))) (z : Fin n → Fin (A.width 0) → ℝ) {V : ℝ}
    (hV : ∀ a, ∑ k, z k a ^ 2 ≤ V) :
    empiricalRademacherComplexity (fun t x ↦ A.realizeWeights (w t) x (j t)) z ≤
      ((B (Fin.last L) * (∏ i, (ρ i * B i.castSucc)) *
        √(2 * V * ((L + 1) * log 2 + log (A.width 0))) / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr hT =>
  have hB (i) : 0 ≤ B i := (norm_nonneg _).trans (hw hT.some i)
  have h := empiricalRademacherComplexity_le_of_two_pow (K := 2 * max (A.width 0 : ℝ) 1)
    (C := B (Fin.last L) * ∏ i, (ρ i * B i.castSucc)) (V := max V 0) (b := 0)
    (f := fun t x ↦ A.realizeWeights (w t) x (j t)) (z := z)
    (mul_nonneg (hB _) (Finset.prod_nonneg fun i _ ↦ mul_nonneg (ρ i).coe_nonneg (hB _)))
    (by linarith [le_max_right (A.width 0 : ℝ) 1]) (le_max_right V 0)
    (fun τ l hl ↦ expect_exp_mul_sum_labelSign_mul_realizeWeights_le_of_rows A hφ h0
      (fun σ i ↦ hw (τ σ) i) (fun σ ↦ j (τ σ)) z hl) fun l hl ↦ by
      simpa only [mul_zero, zero_add, Fintype.card_fin] using
        expect_exp_mul_norm_sum_labelSign_smul_pi_le z (le_max_right V 0)
          (fun a ↦ (hV a).trans (le_max_left V 0)) hl
  refine h.trans_eq (congrArg _ ?_)
  have hlog : log (max (A.width 0 : ℝ) 1) = log (A.width 0) := by
    rcases Nat.eq_zero_or_pos (A.width 0) with hd | hd
    · simp [hd]
    · rw [max_eq_left (by exact_mod_cast hd)]
  have hc : 0 ≤ (L + 1) * log 2 + log (A.width 0) :=
    add_nonneg (by positivity) (log_natCast_nonneg _)
  have hV' : √(2 * max V 0 * ((L + 1) * log 2 + log (A.width 0))) =
      √(2 * V * ((L + 1) * log 2 + log (A.width 0))) := by
    rcases le_total 0 V with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, mul_zero, zero_mul, Real.sqrt_zero,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hc)]
  rw [zero_add, log_mul two_ne_zero (by positivity), hlog, ← hV']
  ring_nf

end Network

/-- **A bound by a multiple of `√(log d)` is false for inputs of dimension `d = 1`.** The class of
the functions `x ↦ w * x` with `|w| ≤ 1` has the empirical Rademacher complexity `1` on the sample
which consists of the point `1`, while `log 1 = 0`. -/
theorem empiricalRademacherComplexity_mul_unitInterval_eq_one :
    empiricalRademacherComplexity (fun (w : Set.Icc (-1 : ℝ) 1) x ↦ w * x) (fun _ : Fin 1 ↦ 1) =
      1 := by
  have h (b : Bool) : ⨆ w : Set.Icc (-1 : ℝ) 1, ((labelSign b * w : ℝ) : EReal) = 1 := by
    refine le_antisymm (iSup_le fun w ↦ ?_) ?_
    · rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      cases b
      · simpa using neg_le.1 w.property.1
      · simpa using w.property.2
    · refine le_iSup_of_le (⟨labelSign b, abs_le.1 (abs_labelSign b).le⟩ : Set.Icc (-1 : ℝ) 1) ?_
      cases b <;> simp
  rw [empiricalRademacherComplexity_def]
  simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, mul_one, h, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_one]
  rw [two_nsmul, ← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_mul]
  norm_num

end NeuralNetwork
