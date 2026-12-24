/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.InducedLaw

/-!
# Deep linear networks at initialization

A deep linear network is a network `S : MLPShape m n` with the identity as activation.
Its parameters have the Gaussian law `S.gaussianInit`. Every layer `l` may have its own bias
variance and its own weight variance `(p l).biasVariance` and `(p l).weightVariance`, for a sequence
`p` of hyperparameters. A constant sequence without biases gives the usual deep linear network.

## Main definitions

* `NeuralNetwork.normalizedGram`: the Gram matrix of a batch, divided by the number of coordinates.
* `NeuralNetwork.MLPShape.layerwiseHyperparams`: the hyperparameters `p l` on layer `l`.
* `NeuralNetwork.MLPShape.hiddenWidths`: the list of the widths of the hidden layers.
* `NeuralNetwork.MLPShape.constantHiddenShape`: the shape with hidden layers of equal width.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NeuralNetwork

/-- The Gram matrix of a batch, normalized by the number of input coordinates. -/
def normalizedGram {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) : Matrix A A ℝ :=
  fun a b => (∑ i, x a i * x b i) / Fintype.card ι

theorem normalizedGram_def {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) :
    normalizedGram x = fun a b => (∑ i, x a i * x b i) / Fintype.card ι := rfl

theorem normalizedGram_apply {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) (a b : A) :
    normalizedGram x a b = (∑ i, x a i * x b i) / Fintype.card ι := rfl

/-- Each entry of the normalized Gram matrix is a measurable function of the features. -/
@[fun_prop]
theorem measurable_normalizedGram_apply {A ι : Type*} [Fintype ι] (a b : A) :
    Measurable fun x : A → ι → ℝ => normalizedGram x a b := by
  simp only [normalizedGram_apply]
  fun_prop

/-- The diagonal of the normalized Gram matrix contains the mean squared coordinates. -/
theorem normalizedGram_self {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) (a : A) :
    normalizedGram x a a = (∑ i, x a i ^ 2) / Fintype.card ι := by
  simp only [normalizedGram_apply, sq]

/-- The normalized Gram matrix is symmetric. -/
theorem normalizedGram_symm {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) :
    (normalizedGram x).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, normalizedGram_apply, mul_comm]

/-- The normalized Gram matrix is positive semidefinite. -/
theorem normalizedGram_posSemidef {A ι : Type*} [Fintype ι] (x : A → ι → ℝ) :
    (normalizedGram x).PosSemidef := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose (Matrix.of x)).smul
    (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)))
  convert h using 1
  ext a b
  simp [normalizedGram_apply, Matrix.mul_apply, div_eq_inv_mul]

/-- The covariance of one layer is the bias variance plus the weight variance times the normalized
Gram matrix of the inputs. -/
theorem layerCovariance_eq_bias_add_weight_mul_normalizedGram {A ι : Type*} [Fintype ι]
    (p : InitHyperparams) (x : A → ι → ℝ) :
    layerCovariance p x = fun a b =>
      (p.biasVariance : ℝ) + (p.weightVariance : ℝ) * normalizedGram x a b := by
  ext a b
  simp only [layerCovariance, normalizedGram_apply, scaledWeightVariance, NNReal.coe_div,
    NNReal.coe_natCast]
  ring

namespace MLPShape

/-- The hyperparameters `p l` on layer `l`, where layer `0` is the first layer. -/
def layerwiseHyperparams {m n : ℕ} : (S : MLPShape m n) → (ℕ → InitHyperparams) → S.Hyperparams
  | .output, p => p 0
  | .hidden tail, p => (p 0, tail.layerwiseHyperparams fun l => p (l + 1))

@[simp] theorem layerwiseHyperparams_output {m n : ℕ} (p : ℕ → InitHyperparams) :
    (output : MLPShape m n).layerwiseHyperparams p = p 0 := rfl

@[simp] theorem layerwiseHyperparams_hidden {m n k : ℕ} (tail : MLPShape k n)
    (p : ℕ → InitHyperparams) : (hidden tail : MLPShape m n).layerwiseHyperparams p =
      (p 0, tail.layerwiseHyperparams fun l => p (l + 1)) := rfl

/-- Every choice of hyperparameters for the layers of a shape comes from a sequence. -/
theorem layerwiseHyperparams_surjective {m n : ℕ} (S : MLPShape m n) :
    Function.Surjective S.layerwiseHyperparams := by
  induction S with
  | output => exact fun p => ⟨fun _ => p, rfl⟩
  | hidden tail ih =>
    intro p
    obtain ⟨q, hq⟩ := ih p.2
    exact ⟨fun | 0 => p.1 | l + 1 => q l, Prod.ext rfl hq⟩

/-- The widths of the hidden layers of a shape. -/
def hiddenWidths {m n : ℕ} : MLPShape m n → List ℕ
  | .output => []
  | .hidden (k := k) tail => k :: tail.hiddenWidths

@[simp] theorem hiddenWidths_output {m n : ℕ} : (output : MLPShape m n).hiddenWidths = [] := rfl

@[simp] theorem hiddenWidths_hidden {m n k : ℕ} (tail : MLPShape k n) :
    (hidden tail : MLPShape m n).hiddenWidths = k :: tail.hiddenWidths := rfl

/-- The widths of a shape are the input width, the hidden widths and the output width. -/
theorem widths_eq_cons_hiddenWidths_append {m n : ℕ} (S : MLPShape m n) :
    S.widths = m :: (S.hiddenWidths ++ [n]) := by
  induction S with
  | output => rfl
  | hidden tail ih => simp [widths, ih]

/-- The depth is the number of hidden layers plus one. -/
theorem depth_eq_length_hiddenWidths_add_one {m n : ℕ} (S : MLPShape m n) :
    S.depth = S.hiddenWidths.length + 1 := by
  induction S with
  | output => rfl
  | hidden tail ih => simp [depth, ih]

/-- A network of the shape `S` has the hidden widths of `S`. -/
@[simp] theorem hiddenWidths_instantiate {σ : ℝ → ℝ} {m n : ℕ} (S : MLPShape m n) (θ : S.Params) :
    (S.instantiate θ : MLP σ m n).hiddenWidths = S.hiddenWidths := by
  induction S with
  | output => rfl
  | hidden tail ih => exact congrArg (_ :: ·) (ih θ.2)

/-- A shape with `h` hidden layers of equal width. -/
def constantHiddenShape (m n width : ℕ) : (h : ℕ) → MLPShape m n
  | 0 => .output
  | h + 1 => .hidden (constantHiddenShape width n width h)

@[simp] theorem constantHiddenShape_zero (m n width : ℕ) :
    constantHiddenShape m n width 0 = .output := rfl

@[simp] theorem constantHiddenShape_succ (m n width h : ℕ) :
    constantHiddenShape m n width (h + 1) = .hidden (constantHiddenShape width n width h) := rfl

@[simp] theorem hiddenWidths_constantHiddenShape (m n width h : ℕ) :
    (constantHiddenShape m n width h).hiddenWidths = List.replicate h width := by
  induction h generalizing m with
  | zero => rfl
  | succ h ih => simp [ih, List.replicate_succ]

@[simp] theorem depth_constantHiddenShape (m n width h : ℕ) :
    (constantHiddenShape m n width h).depth = h + 1 := by
  simp [depth_eq_length_hiddenWidths_add_one]

/-- A linear network with one more layer applies the first layer and then the other layers. -/
theorem eval_id_hidden {m n k : ℕ} (tail : MLPShape k n)
    (θ : (hidden tail : MLPShape m n).Params) (x : Fin m → ℝ) :
    (hidden tail).eval id θ x =
      tail.eval id θ.2 ((DenseLayer.ofParams θ.1).preactivation x) := by
  rw [eval_hidden]
  rfl

/-- The law of a function of the outputs of a network without hidden layers on a batch. -/
theorem map_eval_linear_gaussianInit_output {A β : Type*} [MeasurableSpace β] {m n : ℕ}
    (p : ℕ → InitHyperparams) (D : A → Fin m → ℝ) (F : (A → Fin n → ℝ) → β) :
    ((output : MLPShape m n).gaussianInit (output.layerwiseHyperparams p)).map
        (fun θ => F fun a => output.eval id θ (D a)) =
      (layerGaussianInit (p 0) (Fin m) (Fin n)).map
        fun q => F fun a => (DenseLayer.ofParams q).preactivation (D a) := by
  refine congrArg (Measure.map · _) ?_
  funext θ
  refine congrArg F (funext fun a => ?_)
  rw [eval_output]

/-- The law of a function of the outputs on a batch, with the first layer and the other layers
separated. -/
theorem map_eval_linear_gaussianInit_hidden {A β : Type*} [MeasurableSpace β] {m n k : ℕ}
    (tail : MLPShape k n) (p : ℕ → InitHyperparams) (D : A → Fin m → ℝ)
    (F : (A → Fin n → ℝ) → β) :
    ((hidden tail : MLPShape m n).gaussianInit ((hidden tail).layerwiseHyperparams p)).map
        (fun θ => F fun a => (hidden tail).eval id θ (D a)) =
      ((layerGaussianInit (p 0) (Fin m) (Fin k)).prod
        (tail.gaussianInit (tail.layerwiseHyperparams fun l => p (l + 1)))).map
          fun q => F fun a =>
            tail.eval id q.2 ((DenseLayer.ofParams q.1).preactivation (D a)) := by
  refine congrArg (Measure.map · _) ?_
  funext θ
  refine congrArg F (funext fun a => ?_)
  rw [eval_id_hidden]

end MLPShape

end NeuralNetwork

end

end
