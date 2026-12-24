/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.ParameterizedMLP
public import Mathlib.Dynamics.FixedPoints.Basic

/-!
# Neuron-permutation symmetry and zero-initialization collapse

This file separates three claims that are often conflated:

1. relabeling a hidden layer and inversely relabeling the following layer does not change the
   represented function;
2. identical neurons produce an all-equal hidden representation; and
3. an equivariant update preserves parameters fixed by the symmetry.

The third statement is deliberately optimizer-agnostic.  Applying it to gradient descent requires
an invariant loss and a proof that the resulting update is equivariant.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NeuralNetwork

namespace DenseLayer

variable {ι κ κ' : Type*}

/-- Relabel the output neurons of a dense layer. -/
def permuteOutput (e : κ ≃ κ') (L : DenseLayer ι κ) : DenseLayer ι κ' where
  weight j i := L.weight (e.symm j) i
  bias j := L.bias (e.symm j)

/-- Relabel the input coordinates of a dense layer. -/
def permuteInput (e : ι ≃ κ) (L : DenseLayer ι κ') : DenseLayer κ κ' where
  weight j i := L.weight j (e.symm i)
  bias := L.bias

@[simp] theorem preactivation_permuteOutput [Fintype ι] (e : κ ≃ κ')
    (L : DenseLayer ι κ) (x : ι → ℝ) :
    (L.permuteOutput e).preactivation x = L.preactivation x ∘ e.symm := rfl

/-- Inversely relabeling the inputs of a dense layer cancels a coordinate relabeling.

Informal proof: expand the matrix-vector product and reindex the finite sum by `e`; bijectivity
ensures that every old input coordinate occurs exactly once.  This is the standard change-of-index
identity for a finite sum; see Mathlib's `Equiv.sum_comp` documentation at
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html>.
-/
theorem preactivation_permuteInput [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (L : DenseLayer ι κ') (x : ι → ℝ) :
    (L.permuteInput e).preactivation (x ∘ e.symm) = L.preactivation x := by
  funext j
  simp only [preactivation_apply, permuteInput, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp e.symm (fun i => L.weight j i * x i)

/-- All output neurons of a layer have the same affine parameters. -/
def IdenticalNeurons (L : DenseLayer ι κ) : Prop :=
  ∀ j j', L.weight j = L.weight j' ∧ L.bias j = L.bias j'

theorem IdenticalNeurons.preactivation [Fintype ι] {L : DenseLayer ι κ}
    (hL : L.IdenticalNeurons) (x : ι → ℝ) (j j' : κ) :
    L.preactivation x j = L.preactivation x j' :=
  L.preactivation_eq_of_row_eq (hL j j').1 (hL j j').2 x

theorem IdenticalNeurons.activate [Fintype ι] {L : DenseLayer ι κ}
    (hL : L.IdenticalNeurons) (σ : ℝ → ℝ) (x : ι → ℝ) (j j' : κ) :
    L.activate σ x j = L.activate σ x j' := by
  simp only [activate_apply]
  rw [hL.preactivation x j j']

/-- Collapse a layer's input axis to one coordinate by summing every weight row. -/
def collapseInputToOne [Fintype ι] (L : DenseLayer ι κ) : DenseLayer (Fin 1) κ where
  weight j _ := ∑ i, L.weight j i
  bias := L.bias

/-- If all input coordinates agree, a dense layer is exactly equivalent to a one-input layer.
Thus a collapsed width supplies no independent hidden features; its only remaining effect is the
sum of the outgoing weights. -/
theorem preactivation_eq_collapseInputToOne [Fintype ι] [Nonempty ι]
    (L : DenseLayer ι κ) (x : ι → ℝ) (hx : ∀ i j, x i = x j) :
    L.preactivation x =
      (L.collapseInputToOne).preactivation
        (fun _ : Fin 1 => x (Classical.choice inferInstance)) := by
  let i₀ : ι := Classical.choice inferInstance
  funext j
  simp only [preactivation_apply, collapseInputToOne]
  have hxi : ∀ i, x i = x i₀ := fun i => hx i i₀
  simp_rw [hxi]
  simp [Finset.sum_mul]

theorem identicalNeurons_zero :
    (DenseLayer.mk (0 : Matrix κ ι ℝ) 0).IdenticalNeurons := by
  intro j j'
  constructor
  · funext i
    simp
  · simp

end DenseLayer

namespace MLP

/-- Relabel only the input coordinates of the first affine layer. -/
def permuteInput {σ : ℝ → ℝ} {m m' n : ℕ} (e : Fin m ≃ Fin m') :
    MLP σ m n → MLP σ m' n
  | .output L => .output (L.permuteInput e)
  | .hidden L N => .hidden (L.permuteInput e) N

theorem eval_permuteInput {σ : ℝ → ℝ} {m m' n : ℕ} (e : Fin m ≃ Fin m')
    (N : MLP σ m n) (x : Fin m → ℝ) :
    (N.permuteInput e).eval (x ∘ e.symm) = N.eval x := by
  cases N with
  | output L => exact L.preactivation_permuteInput e x
  | hidden L N =>
      simp only [permuteInput, eval_hidden]
      apply congrArg N.eval
      funext j
      simp only [DenseLayer.activate_apply]
      rw [L.preactivation_permuteInput e x]

/-- Relabeling the neurons of the first hidden layer and inversely relabeling the input of the
remaining layers does not change the represented function. -/
theorem eval_hidden_permuteOutput_permuteInput {σ : ℝ → ℝ} {m k n : ℕ} (e : Equiv.Perm (Fin k))
    (L : DenseLayer (Fin m) (Fin k)) (N : MLP σ k n) (x : Fin m → ℝ) :
    (MLP.hidden (L.permuteOutput e) (N.permuteInput e)).eval x = (MLP.hidden L N).eval x :=
  N.eval_permuteInput e (L.activate σ x)

/-- Every hidden affine layer has identical output neurons. -/
def HiddenLayersIdentical {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → Prop
  | .output _ => True
  | .hidden L N => L.IdenticalNeurons ∧ N.HiddenLayersIdentical

/-- If every hidden layer has identical neurons, then all coordinates of every hidden
representation agree. -/
theorem HiddenLayersIdentical.hiddenTrace_apply_eq {σ : ℝ → ℝ} {m n : ℕ}
    {N : MLP σ m n} (hN : N.HiddenLayersIdentical) (x : Fin m → ℝ) :
    ∀ state ∈ N.hiddenTrace x, ∀ i j, state.2 i = state.2 j := by
  induction N with
  | output L => simp [hiddenTrace]
  | hidden L N ih =>
      intro state hstate
      simp only [hiddenTrace, List.mem_cons] at hstate
      rcases hstate with rfl | htail
      · exact hN.1.activate σ x
      · exact ih hN.2 (L.activate σ x) state htail

/-- Replace every affine layer by zero parameters while preserving the architecture. -/
def zeroLike {σ : ℝ → ℝ} {m n : ℕ} : MLP σ m n → MLP σ m n
  | .output _ => .output ⟨0, 0⟩
  | .hidden _ N => .hidden ⟨0, 0⟩ N.zeroLike

theorem hiddenLayersIdentical_zeroLike {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) :
    N.zeroLike.HiddenLayersIdentical := by
  induction N with
  | output L => simp [zeroLike, HiddenLayersIdentical]
  | hidden L N ih =>
      simp only [zeroLike, HiddenLayersIdentical]
      exact ⟨DenseLayer.identicalNeurons_zero, ih⟩

/-- Zero initialization makes every hidden representation constant across its neuron axis. -/
theorem hiddenTrace_zeroLike_apply_eq {σ : ℝ → ℝ} {m n : ℕ} (N : MLP σ m n) (x : Fin m → ℝ) :
    ∀ state ∈ N.zeroLike.hiddenTrace x, ∀ i j, state.2 i = state.2 j :=
  (hiddenLayersIdentical_zeroLike N).hiddenTrace_apply_eq x

end MLP

/-- Every iterate of an equivariant update preserves symmetric initialization: if the update `step`
commutes with every transformation `act g` and each `act g` fixes `θ`, then each `act g` fixes
`step^[n] θ`.

This is the formal optimizer-independent content of zero-initialization collapse: if zero/identical
parameters are fixed by all neuron permutations and the learning update is equivariant, every
training iterate remains in that fixed-point locus.  Concluding equality of particular weight rows
then uses the concrete permutation action; concluding poor task loss needs an additional problem. -/
theorem isFixedPt_iterate_of_commute {G Θ : Type*} {act : G → Θ → Θ} {step : Θ → Θ}
    (hstep : ∀ g, Function.Commute step (act g)) {θ : Θ}
    (hθ : ∀ g, Function.IsFixedPt (act g) θ) (n : ℕ) (g : G) :
    Function.IsFixedPt (act g) (step^[n] θ) :=
  (hθ g).map ((hstep g).iterate_left n)

end NeuralNetwork

end

end
