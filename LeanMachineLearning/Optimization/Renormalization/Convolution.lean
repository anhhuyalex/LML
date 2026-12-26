/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Network
public import Mathlib.Data.Int.Interval

/-!
# The convolutional-layer equation from Chapter 2

The source presents convolution only as an architectural comparison with an MLP.  This file
formalizes that displayed equation and makes its weight-sharing claim precise.  A convolution is
translation *equivariant*; invariance arises only after an invariant readout such as pooling.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NeuralNetwork

universe u v

/-- A two-dimensional convolutional affine layer.  Kernel weights depend on output channel, input
channel, and relative spatial offset, but not on absolute spatial position. -/
structure Conv2DLayer (ι : Type u) (κ : Type v) where
  /-- The convolution kernel, indexed by output channel, input channel, and two offsets. -/
  weight : κ → ι → ℤ → ℤ → ℝ
  /-- One bias per output channel, shared across spatial positions. -/
  bias : κ → ℝ

namespace Conv2DLayer

variable {ι : Type u} {κ : Type v}

/-- Integer offsets in a radius-`k` convolution window. -/
def window (k : ℕ) : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)

/-- The two-dimensional convolutional preactivation from the source, in the usual generality where
the kernel may depend on the relative offset. -/
def preactivation [Fintype ι] (L : Conv2DLayer ι κ) (k : ℕ)
    (x : ι → ℤ → ℤ → ℝ) : κ → ℤ → ℤ → ℝ :=
  fun o c d => L.bias o +
    ∑ i, ∑ dc ∈ window k, ∑ dd ∈ window k,
      L.weight o i dc dd * x i (c + dc) (d + dd)

/-- The defining formula of `preactivation`, for rewriting. -/
theorem preactivation_def [Fintype ι] (L : Conv2DLayer ι κ) (k : ℕ) (x : ι → ℤ → ℤ → ℝ) :
    preactivation L k x =
      fun o c d => L.bias o +
      ∑ i, ∑ dc ∈ window k, ∑ dd ∈ window k,
        L.weight o i dc dd * x i (c + dc) (d + dd) := rfl

@[simp] theorem preactivation_apply [Fintype ι] (L : Conv2DLayer ι κ) (k : ℕ)
    (x : ι → ℤ → ℤ → ℝ) (o : κ) (c d : ℤ) :
    L.preactivation k x o c d = L.bias o +
      ∑ i, ∑ dc ∈ window k, ∑ dd ∈ window k,
        L.weight o i dc dd * x i (c + dc) (d + dd) := rfl

/-- Convolution commutes with spatial translations.  This is translation equivariance, the precise
mathematical content behind the source's informal phrase "translational invariance". -/
theorem preactivation_shift [Fintype ι] (L : Conv2DLayer ι κ) (k : ℕ)
    (x : ι → ℤ → ℤ → ℝ) (a b : ℤ) :
    L.preactivation k (fun i c d => x i (c + a) (d + b)) =
      fun o c d => L.preactivation k x o (c + a) (d + b) := by
  funext o c d
  simp only [preactivation_apply, add_right_comm]

/-- The dense affine layer applied at every spatial location of a convolution.  Its input
coordinates are an input channel and the two offsets of the window. -/
def toLocalDenseLayer (L : Conv2DLayer ι κ) (k : ℕ) :
    DenseLayer (ι × window k × window k) κ where
  weight o p := L.weight o p.1 p.2.1 p.2.2
  bias := L.bias

/-- A convolutional preactivation is one fixed dense affine map applied to every local patch
`fun p => x p.1 (c + p.2.1) (d + p.2.2)`. This is the precise weight-tying statement from Chapter 2.

Informal proof: expand both preactivations. A sum over the finite set `window k` is the same as a
sum over the corresponding subtype; after this finite-sum reindexing, corresponding
summands are definitionally equal. See the standard sparse-matrix description of convolution:
<https://en.wikipedia.org/wiki/Toeplitz_matrix#Discrete_convolution>. -/
theorem preactivation_eq_toLocalDenseLayer [Fintype ι] (L : Conv2DLayer ι κ) (k : ℕ)
    (x : ι → ℤ → ℤ → ℝ) (o : κ) (c d : ℤ) :
    L.preactivation k x o c d =
      (L.toLocalDenseLayer k).preactivation
        (fun p => x p.1 (c + p.2.1) (d + p.2.2)) o := by
  simp only [preactivation_apply, DenseLayer.preactivation_apply, toLocalDenseLayer,
    Fintype.sum_prod_type]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun dc _ => (Finset.sum_coe_sort (window k) _).symm

/-- Embed the literal source formula, whose displayed weights do not carry offset indices, into the
more general convolutional representation. -/
def ofOffsetTiedDense (L : DenseLayer ι κ) : Conv2DLayer ι κ where
  weight o i _ _ := L.weight o i
  bias := L.bias

theorem preactivation_ofOffsetTiedDense [Fintype ι] (L : DenseLayer ι κ) (k : ℕ)
    (x : ι → ℤ → ℤ → ℝ) (o : κ) (c d : ℤ) :
    (ofOffsetTiedDense L).preactivation k x o c d = L.bias o +
      ∑ i, ∑ dc ∈ window k, ∑ dd ∈ window k,
        L.weight o i * x i (c + dc) (d + dd) := rfl

/-- Number of independent scalar parameters of a radius-`k` convolutional layer with input channels
`ι` and output channels `κ`. -/
def paramCount (ι κ : Type*) [Fintype ι] [Fintype κ] (k : ℕ) : ℕ :=
  Fintype.card κ + Fintype.card κ * Fintype.card ι * (2 * k + 1) ^ 2

/-- The defining formula of `paramCount`, for rewriting. -/
theorem paramCount_def (ι κ : Type*) [Fintype ι] [Fintype κ] (k : ℕ) :
    paramCount ι κ k =
      Fintype.card κ + Fintype.card κ * Fintype.card ι * (2 * k + 1) ^ 2 := rfl

end Conv2DLayer

end NeuralNetwork

end

end
