/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Combinatorics.SetFamily.VCDimSet
public import TauCeti.Geometry.Neuromanifold.MLP.Parameters
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimComposition

/-!
# The VC dimension of multilayer perceptrons with threshold activations

Consider a multilayer perceptron with `p` parameters, weights and biases, whose hidden units have
the activation `1_{t ≥ 0}`. On a sample of size `n` there are at most `(n + 1) ^ p` activation
patterns of all neurons. So the VC dimension of the sets on which an output is nonnegative is at
most `6 * p * log p`. In contrast to networks with the activation `max t 0`, the bound does not
depend on the number of layers.

The weights and inputs are in any linearly ordered field.

## Main results

* `NeuralNetwork.encard_range_activationPattern_threshold_le`: the number of activation patterns.
* `NeuralNetwork.encard_image_preimage_realize_threshold_le`: the shatter coefficient.
* `NeuralNetwork.vcDimSet_setOf_nonneg_realize_threshold_le`: the VC dimension.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorem 17.3.
-/

public section

open Finset Matrix Set TauCeti TauCeti.Neuromanifold

namespace NeuralNetwork

variable {K : Type*} [Field K] [LinearOrder K] {L : ℕ}

/-- The inputs for which the neuron `k.2` after the affine map `k.1` is active. -/
private def activeSet (A : MLPSpec K L) (θ : A.Parameters)
    (k : Σ i : Fin L, Fin (A.width i.succ)) : Set (Fin (A.width 0) → K) :=
  {x | 0 ≤ ((θ k.1).1 *ᵥ A.evalPrefix θ x k.1.castSucc) k.2 + (θ k.1).2 k.2}

open Classical in
/-- The outputs of a layer of a threshold network, computed from the input and the activation
pattern. -/
private noncomputable def layerOutput (A : MLPSpec K L)
    (q : (Fin (A.width 0) → K) × ((Σ i : Fin L, Fin (A.width i.succ)) → Prop)) (i : Fin (L + 1)) :
    Fin (A.width i) → K :=
  Fin.cases (motive := fun i ↦ Fin (A.width i) → K) q.1
    (fun i o ↦ if q.2 ⟨i, o⟩ then 1 else 0) i

/-- The output of a layer depends only on the activation pattern of the earlier layers. -/
private theorem evalPrefix_eq_layerOutput {A : MLPSpec K L}
    (hA : ∀ j t, A.activation j t = if 0 ≤ t then 1 else 0) (θ : A.Parameters)
    (x : Fin (A.width 0) → K) (i : Fin L) :
    A.evalPrefix θ x i.castSucc =
      layerOutput A (x, fun k ↦ k.1 < i ∧ x ∈ activeSet A θ k) i.castSucc := by
  have h (j : Fin (L + 1)) (hj : j.val = i.val) :
      A.evalPrefix θ x j = layerOutput A (x, fun k ↦ k.1 < i ∧ x ∈ activeSet A θ k) j := by
    cases j using Fin.cases with
    | zero => simp [layerOutput]
    | succ k =>
      have hk : k.val + 1 = i.val := by simpa using hj
      have hki : k < i := Fin.lt_def.2 (by omega)
      ext o
      rw [A.evalPrefix_succ, A.layerActivation_of_lt k (by omega)]
      simp [layerOutput, hA, hki, activeSet]
  exact h _ rfl

/-- The weights of a neuron, with the bias as the weight of the constant feature. -/
private def neuronWeights (A : MLPSpec K L) (θ : A.Parameters)
    (k : Σ i : Fin L, Fin (A.width i.succ)) : Fin (A.width k.1.castSucc) ⊕ Unit → K :=
  Sum.elim ((θ k.1).1 k.2) fun _ ↦ (θ k.1).2 k.2

/-- The features of a neuron: the outputs of the previous layer and the constant `1`. -/
private noncomputable def neuronFeatures (A : MLPSpec K L) (k : Σ i : Fin L, Fin (A.width i.succ))
    (q : (Fin (A.width 0) → K) × ((Σ i : Fin L, Fin (A.width i.succ)) → Prop)) :
    Fin (A.width k.1.castSucc) ⊕ Unit → K :=
  Sum.elim (layerOutput A q k.1.castSucc) 1

private theorem mem_activeSet_iff {A : MLPSpec K L}
    (hA : ∀ j t, A.activation j t = if 0 ≤ t then 1 else 0) (θ : A.Parameters)
    (k : Σ i : Fin L, Fin (A.width i.succ)) (x : Fin (A.width 0) → K) :
    x ∈ activeSet A θ k ↔ 0 ≤ ∑ a, neuronWeights A θ k a *
      neuronFeatures A k (x, fun i ↦ i.1 < k.1 ∧ x ∈ activeSet A θ i) a := by
  rw [activeSet, mem_ofPred_eq, evalPrefix_eq_layerOutput hA]
  simp [neuronWeights, neuronFeatures, mulVec, dotProduct]

omit [Field K] [LinearOrder K] in
private theorem sum_card_neuronWeights (A : MLPSpec K L) :
    ∑ k : Σ i : Fin L, Fin (A.width i.succ), Fintype.card (Fin (A.width k.1.castSucc) ⊕ Unit) =
      Fintype.card A.ParameterIndex := by
  simp [Fintype.sum_sigma, mul_add]

variable [IsStrictOrderedRing K] {κ : Type*} [Fintype κ]

/-- **Activation patterns of threshold networks.** Consider a multilayer perceptron with `p`
parameters whose hidden activations are `1_{t ≥ 0}`. For all parameters together, the sets of the
points of a sample of size `n` for which the inputs of the neurons are nonnegative, also of the
output neurons, have at most `(n + 1) ^ p` different values. -/
theorem encard_range_activationPattern_threshold_le {A : MLPSpec K L}
    (hA : ∀ j t, A.activation j t = if 0 ≤ t then 1 else 0) (z : κ → Fin (A.width 0) → K) :
    (range fun (θ : A.Parameters) (k : Σ i : Fin L, Fin (A.width i.succ)) ↦ {a : κ |
      0 ≤ ((θ k.1).1 *ᵥ A.evalPrefix θ (z a) k.1.castSucc) k.2 + (θ k.1).2 k.2}).encard ≤
      (((Fintype.card κ + 1) ^ Fintype.card A.ParameterIndex : ℕ) : ℕ∞) := by
  rw [← sum_card_neuronWeights A]
  exact ThresholdNetwork.encard_range_activation_le (ℓ := Sigma.fst) (mem_activeSet_iff hA) z

omit [IsStrictOrderedRing K] in
private theorem setOf_nonneg_realize_eq (A : MLPSpec K (L + 1))
    (o : Fin (A.width (Fin.last (L + 1)))) :
    (fun θ : A.Parameters ↦ {x | 0 ≤ A.realize θ x o}) =
      fun θ ↦ activeSet A θ ⟨Fin.last L, o⟩ := by
  ext θ x
  rw [mem_ofPred_eq, A.realize_succ]
  rfl

/-- **The shatter coefficient of threshold networks.** Consider a multilayer perceptron with `p`
parameters whose hidden activations are `1_{t ≥ 0}`. The sets on which an output of the network is
nonnegative have at most `(n + 1) ^ p` traces on a sample of size `n`. -/
theorem encard_image_preimage_realize_threshold_le {A : MLPSpec K (L + 1)}
    (hA : ∀ j t, A.activation j t = if 0 ≤ t then 1 else 0) (z : κ → Fin (A.width 0) → K)
    (o : Fin (A.width (Fin.last (L + 1)))) :
    ((fun B ↦ z ⁻¹' B) '' range fun θ : A.Parameters ↦ {x | 0 ≤ A.realize θ x o}).encard ≤
      (((Fintype.card κ + 1) ^ Fintype.card A.ParameterIndex : ℕ) : ℕ∞) := by
  rw [setOf_nonneg_realize_eq, ← sum_card_neuronWeights A]
  exact ThresholdNetwork.encard_image_preimage_range_le (ℓ := Sigma.fst) (mem_activeSet_iff hA) z _

/-- **The VC dimension of threshold networks.** Consider a multilayer perceptron with `p ≥ 2`
parameters whose hidden activations are `1_{t ≥ 0}`. The sets on which an output of the network is
nonnegative have VC dimension at most `6 * p * log p`. -/
theorem vcDimSet_setOf_nonneg_realize_threshold_le {A : MLPSpec K (L + 1)}
    (hA : ∀ j t, A.activation j t = if 0 ≤ t then 1 else 0)
    (hp : 2 ≤ Fintype.card A.ParameterIndex) (o : Fin (A.width (Fin.last (L + 1)))) :
    (range fun θ : A.Parameters ↦ {x | 0 ≤ A.realize θ x o}).vcDimSet ≤
      ⌊6 * Fintype.card A.ParameterIndex * Real.log (Fintype.card A.ParameterIndex)⌋₊ := by
  rw [setOf_nonneg_realize_eq]
  exact ThresholdNetwork.vcDimSet_le (ℓ := Sigma.fst) (mem_activeSet_iff hA) hp
    (sum_card_neuronWeights A).le _

end NeuralNetwork
