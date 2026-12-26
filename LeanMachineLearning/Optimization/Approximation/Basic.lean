/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import LeanMachineLearning.Optimization.Renormalization.Activation

/-!
# Neural network function classes and activations

This file defines the basic building blocks for neural network approximation theory,
corresponding to Section 2 of the deep learning theory notes.

## Main definitions

* `NeuralNetwork.threshold` : the Heaviside threshold function σ(z) = 1[z ≥ 0]
* `NeuralNetwork.relu` : the ReLU function σ(z) = max(z, 0)
* `Sigmoidal` : predicate for sigmoidal activations (continuous, limits 0 and 1)
* `OneHiddenLayer.FunctionClass σ E m` : functions on the real inner product space `E` given by
  networks with one hidden layer, activation σ, and width m
* `OneHiddenLayer.UnboundedClass σ E` : union over all widths m
* `OneHiddenLayer.Network.append`, `OneHiddenLayer.Network.smul` : network
  concatenation and output scaling, giving closure of `UnboundedClass σ E`
  under addition, negation, and scalar multiplication
* `OneHiddenLayer.UnboundedClass.continuous` : every network function with
  continuous activation is continuous

-/

@[expose] public section

open Real

namespace Approximation

/-! ### Activation functions -/

/-- A sigmoidal activation is continuous with limits 0 at -∞ and 1 at +∞. -/
structure Sigmoidal (σ : ℝ → ℝ) : Prop where
  continuous : Continuous σ
  tendsto_atBot : Filter.Tendsto σ Filter.atBot (nhds 0)
  tendsto_atTop : Filter.Tendsto σ Filter.atTop (nhds 1)

/-- The threshold activation is not `Sigmoidal`: that predicate requires continuity. -/
lemma thresholdActivation_not_sigmoidal : ¬ Sigmoidal NeuralNetwork.threshold := by
  intro h
  exact NeuralNetwork.not_continuousAt_threshold_zero h.continuous.continuousAt

/-! ### Single-hidden-layer networks -/

namespace OneHiddenLayer

variable {E : Type*}

/-- The parameters of a network with one hidden layer of width `m` on the input space `E`. With an
activation `σ` it computes `f(x) = ∑ᵢ aᵢ σ(⟪wᵢ, x⟫ + bᵢ)`, see `Network.eval`. The lecture notes
have `E = EuclideanSpace ℝ (Fin d)`. Tau Ceti's `TauCeti.ShallowNet` has one more parameter, a bias
of the output. -/
structure Network (E : Type*) (m : ℕ) where
  /-- Weight vectors: `weights i` is the weight vector of neuron `i`. -/
  weights : Fin m → E
  /-- Bias vector: `biases i` is the bias of neuron `i`. -/
  biases  : Fin m → ℝ
  /-- Output coefficients: `coeffs i` is the coefficient of neuron `i`. -/
  coeffs  : Fin m → ℝ

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine preactivation `x ↦ ⟪w, x⟫ + b` of one neuron. -/
noncomputable def affineMap (w : E) (b : ℝ) (x : E) : ℝ :=
  inner ℝ w x + b

/-- The defining formula of `affineMap`, for rewriting. -/
theorem affineMap_def (w : E) (b : ℝ) (x : E) : affineMap w b x = inner ℝ w x + b := rfl

/-- The affine preactivation `x ↦ ⟪w, x⟫ + b` is continuous. -/
lemma continuous_affineMap (w : E) (b : ℝ) : Continuous (affineMap w b) := by
  simp only [funext (affineMap_def _ _)]
  fun_prop

/-- Evaluate a single-hidden-layer network at a point. -/
noncomputable def Network.eval (σ : ℝ → ℝ) {m : ℕ} (net : Network E m) (x : E) : ℝ :=
  ∑ i : Fin m, net.coeffs i * σ (affineMap (net.weights i) (net.biases i) x)

/-- The defining formula of `Network.eval`, for rewriting. -/
theorem Network.eval_def (σ : ℝ → ℝ) {m : ℕ} (net : Network E m) (x : E) :
    Network.eval σ net x =
      ∑ i : Fin m, net.coeffs i * σ (affineMap (net.weights i) (net.biases i) x) := rfl

/-- The set of functions realized by single-hidden-layer networks of width m. -/
def FunctionClass (σ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) : Set (E → ℝ) :=
  { f | ∃ net : Network E m, f = net.eval σ }

/-- The unbounded-width class: union over all widths. -/
def UnboundedClass (σ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (E → ℝ) :=
  ⋃ m : ℕ, FunctionClass σ E m

lemma mem_FunctionClass_iff {σ : ℝ → ℝ} {m : ℕ} {f : E → ℝ} :
    f ∈ FunctionClass σ E m ↔ ∃ net : Network E m, f = net.eval σ :=
  Iff.rfl

lemma mem_UnboundedClass_iff {σ : ℝ → ℝ} {f : E → ℝ} :
    f ∈ UnboundedClass σ E ↔ ∃ m : ℕ, ∃ net : Network E m, f = net.eval σ := by
  simp [UnboundedClass, FunctionClass]

/-! ### Algebraic closure properties of the function class -/

/-- The zero function is realized by a width-zero network. -/
lemma UnboundedClass.zero_mem {σ : ℝ → ℝ} : (0 : E → ℝ) ∈ UnboundedClass σ E := by
  rw [mem_UnboundedClass_iff]
  exact ⟨0, { weights := Fin.elim0, biases := Fin.elim0, coeffs := Fin.elim0 }, by
    funext x; simp [Network.eval]⟩

/-- Concatenate the hidden layers of two networks, giving a network that computes the
sum of the two network functions. -/
def Network.append {m₁ m₂ : ℕ} (net₁ : Network E m₁) (net₂ : Network E m₂) :
    Network E (m₁ + m₂) where
  weights := Fin.append net₁.weights net₂.weights
  biases := Fin.append net₁.biases net₂.biases
  coeffs := Fin.append net₁.coeffs net₂.coeffs

/-- The appended network computes the sum of the two network functions. -/
lemma Network.eval_append {σ : ℝ → ℝ} {m₁ m₂ : ℕ}
    (net₁ : Network E m₁) (net₂ : Network E m₂) (x : E) :
    (net₁.append net₂).eval σ x = net₁.eval σ x + net₂.eval σ x := by
  simp [Network.eval, Network.append, Fin.sum_univ_add]

/-- F_{σ,E} is closed under addition: concatenate the hidden layers. -/
lemma UnboundedClass.add_mem {σ : ℝ → ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : f₁ ∈ UnboundedClass σ E) (hf₂ : f₂ ∈ UnboundedClass σ E) :
    (fun x => f₁ x + f₂ x) ∈ UnboundedClass σ E := by
  rw [mem_UnboundedClass_iff] at hf₁ hf₂ ⊢
  obtain ⟨m₁, net₁, rfl⟩ := hf₁
  obtain ⟨m₂, net₂, rfl⟩ := hf₂
  exact ⟨m₁ + m₂, net₁.append net₂, by
    funext x; rw [Network.eval_append]⟩

/-- Scale the output coefficients of a network by a constant. -/
def Network.smul {m : ℕ} (r : ℝ) (net : Network E m) : Network E m where
  weights := net.weights
  biases := net.biases
  coeffs := fun i => r * net.coeffs i

/-- Scaling a network scales its output function. -/
lemma Network.eval_smul {σ : ℝ → ℝ} {m : ℕ} (r : ℝ) (net : Network E m) (x : E) :
    (net.smul r).eval σ x = r * net.eval σ x := by
  simp only [Network.eval, Network.smul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- F_{σ,E} is closed under scalar multiplication: scale the output coefficients. -/
lemma UnboundedClass.smul_mem {σ : ℝ → ℝ} (r : ℝ) {f : E → ℝ}
    (hf : f ∈ UnboundedClass σ E) :
    (fun x => r * f x) ∈ UnboundedClass σ E := by
  rw [mem_UnboundedClass_iff] at hf ⊢
  obtain ⟨m, net, rfl⟩ := hf
  exact ⟨m, net.smul r, by funext x; rw [Network.eval_smul]⟩

/-- F_{σ,E} is closed under finite sums. -/
lemma UnboundedClass.sum_mem {σ : ℝ → ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, f i ∈ UnboundedClass σ E) :
    (fun x => ∑ i ∈ s, f i x) ∈ UnboundedClass σ E := by
  induction s using Finset.cons_induction with
  | empty => exact UnboundedClass.zero_mem
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact UnboundedClass.add_mem (hf i (s.mem_cons_self i))
      (ih fun j hj => hf j (Finset.mem_cons_of_mem hj))

/-- A single neuron belongs to F_{σ,E}. -/
lemma UnboundedClass.neuron_mem (σ : ℝ → ℝ) (w : E) (b : ℝ) :
    (fun x => σ (affineMap w b x)) ∈ UnboundedClass σ E := by
  rw [mem_UnboundedClass_iff]
  exact ⟨1, ⟨fun _ => w, fun _ => b, fun _ => 1⟩, by ext x; simp [Network.eval_def]⟩

/-- F_{σ,E} is closed under negation. -/
lemma UnboundedClass.neg_mem {σ : ℝ → ℝ} {f : E → ℝ} (hf : f ∈ UnboundedClass σ E) :
    (fun x => -f x) ∈ UnboundedClass σ E := by
  simpa using UnboundedClass.smul_mem (-1) hf

/-- Every network function with continuous activation is continuous. -/
lemma Network.continuous_eval {σ : ℝ → ℝ} (hσ : Continuous σ) {m : ℕ}
    (net : Network E m) : Continuous (net.eval σ) := by
  simp only [funext (Network.eval_def _ _)]
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hσ.comp (continuous_affineMap _ _))

/-- Every function in F_{σ,E} is continuous when σ is continuous. -/
lemma UnboundedClass.continuous {σ : ℝ → ℝ} (hσ : Continuous σ) {f : E → ℝ}
    (hf : f ∈ UnboundedClass σ E) : Continuous f := by
  rw [mem_UnboundedClass_iff] at hf
  obtain ⟨m, net, rfl⟩ := hf
  exact net.continuous_eval hσ

end OneHiddenLayer

/-! ### Two-hidden-layer networks -/

namespace TwoHiddenLayer

variable {E : Type*}

/-- The parameters of a network with two hidden layers of widths `m₁`, `m₂` on the input space
`E`. -/
structure Network (E : Type*) (m₁ m₂ : ℕ) where
  /-- Weight vectors of the first layer. -/
  weights₁ : Fin m₁ → E
  /-- First-layer bias vector. -/
  biases₁  : Fin m₁ → ℝ
  /-- Second-layer weight matrix. -/
  weights₂ : Fin m₂ → Fin m₁ → ℝ
  /-- Second-layer bias vector. -/
  biases₂  : Fin m₂ → ℝ
  /-- Output coefficients. -/
  coeffs   : Fin m₂ → ℝ

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open OneHiddenLayer (affineMap)

/-- Evaluate a two-hidden-layer network at a point. -/
noncomputable def Network.eval (σ : ℝ → ℝ) {m₁ m₂ : ℕ} (net : Network E m₁ m₂) (x : E) :
    ℝ :=
  ∑ j : Fin m₂,
    net.coeffs j * σ (∑ i : Fin m₁,
      net.weights₂ j i * σ (affineMap (net.weights₁ i) (net.biases₁ i) x)
      + net.biases₂ j)

/-- The defining formula of `Network.eval`, for rewriting. -/
theorem Network.eval_def (σ : ℝ → ℝ) {m₁ m₂ : ℕ} (net : Network E m₁ m₂) (x : E) :
    Network.eval σ net x =
      ∑ j : Fin m₂,
      net.coeffs j * σ (∑ i : Fin m₁,
        net.weights₂ j i * σ (affineMap (net.weights₁ i) (net.biases₁ i) x)
        + net.biases₂ j) := rfl

/-- The set of functions realized by two-hidden-layer networks of widths m₁, m₂. -/
def FunctionClass (σ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m₁ m₂ : ℕ) : Set (E → ℝ) :=
  { f | ∃ net : Network E m₁ m₂, f = net.eval σ }

/-- A function given by a two-hidden-layer formula whose neurons are indexed by finite types is
realized by a network whose widths are the numbers of indices. -/
lemma mem_FunctionClass_of_fintype {ι κ : Type*} [Fintype ι] [Fintype κ] (σ : ℝ → ℝ)
    (w : ι → E) (b : ι → ℝ) (v : κ → ι → ℝ) (c a : κ → ℝ) :
    (fun x => ∑ j, a j * σ (∑ i, v j i * σ (affineMap (w i) (b i) x) + c j)) ∈
      FunctionClass σ E (Fintype.card ι) (Fintype.card κ) := by
  let e := (Fintype.equivFin ι).symm
  let e' := (Fintype.equivFin κ).symm
  refine ⟨⟨w ∘ e, b ∘ e, fun j i => v (e' j) (e i), c ∘ e', a ∘ e'⟩, funext fun x => ?_⟩
  rw [Network.eval_def, ← e'.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp]
  rfl

end TwoHiddenLayer

end Approximation

end
