/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Activation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite dense layers and typed multilayer perceptrons

The core representation uses arbitrary finite index types.  Consequently, layer shapes are checked
by Lean's type system, while `Fin n` remains available for the usual width-based presentation.
The output layer is affine; the activation is applied only after hidden layers.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace NeuralNetwork

/-- Parameters of an affine map from coordinates `ι` to coordinates `κ`. -/
structure DenseLayer (ι κ : Type*) where
  /-- Matrix of affine weights, indexed by output and then input coordinates. -/
  weight : Matrix κ ι ℝ
  /-- Additive bias at each output coordinate. -/
  bias : κ → ℝ

/-- The raw product representation is useful for product measures and joint regularity statements.
Writing the weight array as an iterated function, rather than through the opaque `Matrix` synonym,
lets Lean use the canonical finite-product measurable space without a competing instance. -/
abbrev LayerParams (ι κ : Type*) := (κ → ι → ℝ) × (κ → ℝ)

namespace DenseLayer

variable {ι κ : Type*}

/-- Convert product-form parameters to a dense layer. -/
def ofParams (p : LayerParams ι κ) : DenseLayer ι κ := ⟨p.1, p.2⟩

/-- The defining formula of `ofParams`, for rewriting. -/
theorem ofParams_def (p : LayerParams ι κ) :
    ofParams p =
      ⟨p.1, p.2⟩ := rfl

/-- Affine preactivation `W x + b`. -/
def preactivation [Fintype ι] (L : DenseLayer ι κ) (x : ι → ℝ) : κ → ℝ :=
  L.weight.mulVec x + L.bias

/-- The defining formula of `preactivation`, for rewriting. -/
theorem preactivation_def [Fintype ι] (L : DenseLayer ι κ) (x : ι → ℝ) :
    preactivation L x =
      L.weight.mulVec x + L.bias := rfl

/-- Apply a scalar activation coordinatewise after the affine map. -/
def activate [Fintype ι] (σ : ℝ → ℝ) (L : DenseLayer ι κ) (x : ι → ℝ) : κ → ℝ :=
  σ ∘ L.preactivation x

@[simp] theorem preactivation_apply [Fintype ι] (L : DenseLayer ι κ) (x : ι → ℝ)
    (j : κ) : L.preactivation x j = L.bias j + ∑ i, L.weight j i * x i := by
  change (∑ i, L.weight j i * x i) + L.bias j = _
  rw [add_comm]

@[simp] theorem activate_apply [Fintype ι] (σ : ℝ → ℝ) (L : DenseLayer ι κ)
    (x : ι → ℝ) (j : κ) : L.activate σ x j = σ (L.preactivation x j) := rfl

/-- The affine preactivation is jointly continuous in the parameters and the input. -/
theorem continuous_preactivation [Fintype ι] :
    Continuous fun p : LayerParams ι κ × (ι → ℝ) => (ofParams p.1).preactivation p.2 := by
  simp only [preactivation_def, ofParams_def]
  fun_prop

/-- The affine preactivation is jointly measurable in the parameters and the input. -/
theorem measurable_preactivation [Fintype ι] [Finite κ] :
    Measurable fun p : LayerParams ι κ × (ι → ℝ) => (ofParams p.1).preactivation p.2 :=
  let _ := Fintype.ofFinite κ
  continuous_preactivation.measurable

/-- The activated output of a dense layer is jointly continuous in the parameters and the input. -/
theorem continuous_activate [Fintype ι] {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous fun p : LayerParams ι κ × (ι → ℝ) => (ofParams p.1).activate σ p.2 :=
  continuous_pi fun j => hσ.comp ((continuous_apply j).comp continuous_preactivation)

/-- The activated output of a dense layer is jointly measurable in the parameters and the input. -/
theorem measurable_activate [Fintype ι] [Finite κ] {σ : ℝ → ℝ} (hσ : Measurable σ) :
    Measurable fun p : LayerParams ι κ × (ι → ℝ) => (ofParams p.1).activate σ p.2 :=
  Measurable.of_eval fun j => hσ.comp ((measurable_pi_apply j).comp measurable_preactivation)

theorem continuous_preactivation_fixed [Fintype ι] (L : DenseLayer ι κ) :
    Continuous L.preactivation := by
  simp only [funext (preactivation_def L)]
  fun_prop

theorem measurable_preactivation_fixed [Fintype ι] [Finite κ] (L : DenseLayer ι κ) :
    Measurable L.preactivation := by
  let _ := Fintype.ofFinite κ
  exact L.continuous_preactivation_fixed.measurable

theorem continuous_activate_fixed [Fintype ι] (L : DenseLayer ι κ)
    {σ : ℝ → ℝ} (hσ : Continuous σ) : Continuous (L.activate σ) := by
  change Continuous (fun x j => σ (L.preactivation x j))
  exact continuous_pi fun j => hσ.comp ((continuous_apply j).comp L.continuous_preactivation_fixed)

theorem measurable_activate_fixed [Fintype ι] [Finite κ] (L : DenseLayer ι κ)
    {σ : ℝ → ℝ} (hσ : Measurable σ) : Measurable (L.activate σ) := by
  let _ := Fintype.ofFinite κ
  change Measurable (fun x j => σ (L.preactivation x j))
  exact Measurable.of_eval fun j =>
    hσ.comp ((measurable_pi_apply j).comp L.measurable_preactivation_fixed)

theorem preactivation_eq_of_row_eq [Fintype ι] (L : DenseLayer ι κ) {j j' : κ}
    (hW : L.weight j = L.weight j') (hb : L.bias j = L.bias j') (x : ι → ℝ) :
    L.preactivation x j = L.preactivation x j' := by
  simp only [preactivation_apply, hb]
  rw [hW]

theorem preactivation_zero_eq [Fintype ι] (x : ι → ℝ) (j j' : κ) :
    (DenseLayer.mk (0 : Matrix κ ι ℝ) 0).preactivation x j =
      (DenseLayer.mk (0 : Matrix κ ι ℝ) 0).preactivation x j' := by
  simp

/-- A threshold neuron fires exactly when its weighted evidence exceeds the negative bias, as
stated in the source. -/
theorem activate_threshold_eq_one_iff [Fintype ι] (L : DenseLayer ι κ)
    (x : ι → ℝ) (j : κ) :
    L.activate threshold x j = 1 ↔ -L.bias j ≤ ∑ i, L.weight j i * x i := by
  simp only [activate_apply, threshold, preactivation_apply]
  by_cases h : 0 ≤ L.bias j + ∑ i, L.weight j i * x i <;> simp [h] <;> linarith

/-- The complementary non-firing criterion for a threshold neuron. -/
theorem activate_threshold_eq_zero_iff [Fintype ι] (L : DenseLayer ι κ)
    (x : ι → ℝ) (j : κ) :
    L.activate threshold x j = 0 ↔ ∑ i, L.weight j i * x i < -L.bias j := by
  simp only [activate_apply, threshold]
  split_ifs with h
  · simp only [one_ne_zero, false_iff]
    rw [preactivation_apply] at h
    linarith
  · simp only [true_iff]
    rw [preactivation_apply] at h
    linarith

end DenseLayer

/-- A nonempty, shape-safe sequence of dense layers with numerical widths.
`DenseLayer` itself remains polymorphic over arbitrary finite index types; this
specialization gives MLPs a concise width-indexed public interface. -/
inductive MLP (σ : ℝ → ℝ) : ℕ → ℕ → Type where
  | output {m n : ℕ} : DenseLayer (Fin m) (Fin n) → MLP σ m n
  | hidden {m n k : ℕ} : DenseLayer (Fin m) (Fin k) → MLP σ k n → MLP σ m n

namespace MLP

/-- Evaluate a typed MLP. -/
def eval {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → (Fin m → ℝ) → (Fin n → ℝ)
  | .output L => L.preactivation
  | .hidden L N => fun x => N.eval (L.activate σ x)

/-- All activated hidden representations, in evaluation order, each paired with the width of its
layer, so that the activations of layers of different widths are never conflated.  The affine output
is absent because `MLP.eval` does not apply the hidden activation to it. -/
def hiddenTrace {σ : ℝ → ℝ} {m n : ℕ} :
    MLP σ m n → (Fin m → ℝ) → List (Σ k : ℕ, Fin k → ℝ)
  | .output _, _ => []
  | .hidden (k := k) L N, x =>
      ⟨k, L.activate σ x⟩ :: N.hiddenTrace (L.activate σ x)

/-- Full hidden-layer trace: for every hidden layer its width, its affine preactivation and its
activated representation. -/
def hiddenLayerTrace {σ : ℝ → ℝ} {m n : ℕ} :
    MLP σ m n → (Fin m → ℝ) → List (Σ k : ℕ, (Fin k → ℝ) × (Fin k → ℝ))
  | .output _, _ => []
  | .hidden (k := k) L N, x =>
      ⟨k, L.preactivation x, L.activate σ x⟩ :: N.hiddenLayerTrace (L.activate σ x)

@[simp] theorem hiddenTrace_output {σ : ℝ → ℝ} {m n : ℕ}
    (L : DenseLayer (Fin m) (Fin n)) (x : Fin m → ℝ) :
    (MLP.output L : MLP σ m n).hiddenTrace x = [] := rfl

@[simp] theorem hiddenTrace_hidden {σ : ℝ → ℝ} {m n k : ℕ}
    (L : DenseLayer (Fin m) (Fin k)) (N : MLP σ k n) (x : Fin m → ℝ) :
    (MLP.hidden L N).hiddenTrace x =
      ⟨k, L.activate σ x⟩ :: N.hiddenTrace (L.activate σ x) := rfl

@[simp] theorem hiddenLayerTrace_output {σ : ℝ → ℝ} {m n : ℕ}
    (L : DenseLayer (Fin m) (Fin n)) (x : Fin m → ℝ) :
    (MLP.output L : MLP σ m n).hiddenLayerTrace x = [] := rfl

@[simp] theorem hiddenLayerTrace_hidden {σ : ℝ → ℝ} {m n k : ℕ}
    (L : DenseLayer (Fin m) (Fin k)) (N : MLP σ k n) (x : Fin m → ℝ) :
    (MLP.hidden L N).hiddenLayerTrace x =
      ⟨k, L.preactivation x, L.activate σ x⟩ ::
        N.hiddenLayerTrace (L.activate σ x) := rfl

@[simp] theorem eval_output {σ : ℝ → ℝ} {m n : ℕ} (L : DenseLayer (Fin m) (Fin n)) :
    (MLP.output L : MLP σ m n).eval = L.preactivation := rfl

@[simp] theorem eval_hidden {σ : ℝ → ℝ} {m n k : ℕ}
    (L : DenseLayer (Fin m) (Fin k)) (N : MLP σ k n) (x : Fin m → ℝ) :
    (MLP.hidden L N).eval x = N.eval (L.activate σ x) := rfl

theorem continuous_eval {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) (hσ : Continuous σ) :
    Continuous N.eval := by
  induction N with
  | output L => exact L.continuous_preactivation_fixed
  | hidden L N ih => exact ih.comp (L.continuous_activate_fixed hσ)

theorem measurable_eval {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) (hσ : Measurable σ) :
    Measurable N.eval := by
  induction N with
  | output L => exact L.measurable_preactivation_fixed
  | hidden L N ih => exact ih.comp (L.measurable_activate_fixed hσ)

/-- Total number of scalar weights and biases in an MLP. -/
def paramCount {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → ℕ
  | .output _ => n * m + n
  | .hidden (k := k) _ N => k * m + k + N.paramCount

/-- Number of affine layers in an MLP. -/
def depth {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → ℕ
  | .output _ => 1
  | .hidden _ N => N.depth + 1

/-- A depth-`d` MLP has exactly `d - 1` activated hidden representations. -/
@[simp] theorem hiddenTrace_length {σ : ℝ → ℝ} {m n : ℕ}
    (N : MLP σ m n) (x : Fin m → ℝ) : (N.hiddenTrace x).length = N.depth - 1 := by
  induction N with
  | output L => simp [hiddenTrace, depth]
  | hidden L N ih =>
      simp only [hiddenTrace, List.length_cons, ih, depth]
      cases N <;> simp [depth]

/-- The full layer trace has one entry per hidden layer. -/
@[simp] theorem hiddenLayerTrace_length {σ : ℝ → ℝ} {m n : ℕ}
    (N : MLP σ m n) (x : Fin m → ℝ) : (N.hiddenLayerTrace x).length = N.depth - 1 := by
  induction N with
  | output L => simp [hiddenLayerTrace, depth]
  | hidden L N ih =>
      simp only [hiddenLayerTrace, List.length_cons, ih, depth]
      cases N <;> simp [depth]

/-- The input width followed by every successive layer width. -/
def widths {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → List ℕ
  | .output _ => [m, n]
  | .hidden _ N => m :: N.widths

@[simp] theorem widths_length {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) :
    N.widths.length = N.depth + 1 := by
  induction N with
  | output L => simp [widths, depth]
  | hidden L N ih => simp [widths, depth, ih, Nat.add_comm]

/-- The widths `m₁, …, m_L` of the hidden layers, from the input to the output. -/
def hiddenWidths {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → List ℕ
  | .output _ => []
  | .hidden (k := k) _ N => k :: N.hiddenWidths

@[simp] theorem hiddenWidths_output {σ : ℝ → ℝ} {m n : ℕ} (L : DenseLayer (Fin m) (Fin n)) :
    (MLP.output L : MLP σ m n).hiddenWidths = [] := rfl

@[simp] theorem hiddenWidths_hidden {σ : ℝ → ℝ} {m n k : ℕ} (L : DenseLayer (Fin m) (Fin k))
    (N : MLP σ k n) : (MLP.hidden L N).hiddenWidths = k :: N.hiddenWidths := rfl

/-- The widths of a network are the input width, the hidden widths and the output width. -/
theorem widths_eq_cons_hiddenWidths_append {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) :
    N.widths = m :: (N.hiddenWidths ++ [n]) := by
  induction N with
  | output L => rfl
  | hidden L N ih => simp [widths, ih]

/-- The depth of a network counts the hidden layers and the affine output layer. -/
theorem depth_eq_length_hiddenWidths_add_one {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) :
    N.depth = N.hiddenWidths.length + 1 := by
  induction N with
  | output L => rfl
  | hidden L N ih => simp [depth, ih]

/-- The source's convention that depth is one less than the number of listed widths. -/
theorem depth_eq_widths_length_sub_one {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) :
    N.depth = N.widths.length - 1 := by
  rw [N.widths_length]
  omega

/-- Parameter count computed directly from a nonempty list of widths. -/
def paramCountFromWidths : List ℕ → ℕ
  | a :: b :: rest => b * a + b + paramCountFromWidths (b :: rest)
  | _ => 0
termination_by widths => widths.length

theorem paramCount_eq_paramCountFromWidths {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) :
    N.paramCount = paramCountFromWidths N.widths := by
  induction N with
  | output L => simp [paramCount, widths, paramCountFromWidths]
  | hidden L N ih =>
      cases N with
      | output L' =>
          simp [paramCount, widths, paramCountFromWidths]
      | hidden L' N' =>
          simp [paramCount, widths, paramCountFromWidths] at ih ⊢
          omega

/-- The source's checked example of a parameter count: an MLP with the widths `4, 5, 5, 5, 1` has
`91` weights and biases. -/
theorem paramCount_eq_of_widths_eq {σ : ℝ → ℝ} {m n : ℕ} {N : MLP σ m n}
    (hN : N.widths = [4, 5, 5, 5, 1]) : N.paramCount = 91 := by
  simp [paramCount_eq_paramCountFromWidths, hN, paramCountFromWidths]

end MLP

end NeuralNetwork

end

end
