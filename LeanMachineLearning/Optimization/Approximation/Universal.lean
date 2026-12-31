/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.NeuralNetwork.Shallow.Basic
public import TauCeti.Topology.ContinuousMap.CompactConvergence.Dense
import TauCeti.Analysis.NeuralNetwork.Shallow.Polynomial
import TauCeti.Analysis.NeuralNetwork.Shallow.Ridge.Basic
import TauCeti.Analysis.NeuralNetwork.Shallow.Universal

/-!
# Universal approximation by networks with one hidden layer

This file contains the universal approximation theorems of Section 2.2 of Telgarsky's *Deep learning
theory lecture notes*. The notes state them on `ℝᵈ`; here the input space is any real inner product
space `E`, possibly of infinite dimension. The proofs are those of Tau Ceti. Its networks have an
output bias, and `unboundedClass_eq_shallowNetFunctions` shows that this does not change the class
of functions, unless the activation is the zero function.

The lecture notes prove the theorems with the product formula of the cosine and the
Stone-Weierstrass theorem. That argument was formalized here before; its statements are listed in
`LeanMachineLearning.Optimization.Approximation.LectureNotesUniversalApproximation`.

## Main definitions

* `IsUniversal` : a class of functions approximates every continuous function on every compact set.

## Main results

* `isUniversal_iff_denseOnCompacts` : this is density on compact sets in the sense of Tau Ceti.
* `unboundedClass_eq_shallowNetFunctions` : the comparison with the networks of Tau Ceti.
* `cos_isUniversal`, `exp_isUniversal`, `sigmoidal_isUniversal`, `relu_isUniversal` : networks with
  the activation `cos`, `exp`, any sigmoidal function or `relu` are universal.
* `leshno_isUniversal_iff_not_polynomial` : on `E ≠ 0` the networks with a continuous activation are
  universal if and only if the activation is not a polynomial.

## References

* M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27, Section 2.2.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica 8 (1999),
  143–195, Section 3.
-/

@[expose] public section

open Filter Topology

namespace Approximation.Universal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Universal approximation predicate -/

/-- A class ℱ of real functions on a topological space `X` is a universal approximator over compact
sets if for every compact `S ⊆ X`, every function `g` that is continuous on `S`, and every `ε > 0`
there is `f ∈ ℱ` with `|f x - g x| ≤ ε` for all `x ∈ S`. The notes have `X = ℝᵈ`. -/
def IsUniversal {X : Type*} [TopologicalSpace X] (ℱ : Set (X → ℝ)) : Prop :=
  ∀ (S : Set X), IsCompact S → ∀ (g : X → ℝ), ContinuousOn g S →
    ∀ ε > 0, ∃ f ∈ ℱ, ∀ x ∈ S, |f x - g x| ≤ ε

/-! ### Comparison with the networks of Tau Ceti -/

/-- Universality is density on compact sets in the sense of Tau Ceti. -/
theorem isUniversal_iff_denseOnCompacts {X : Type*} [TopologicalSpace X] {ℱ : Set (X → ℝ)} :
    IsUniversal ℱ ↔ TauCeti.DenseOnCompacts ℱ := by
  rw [TauCeti.denseOnCompacts_iff]
  constructor
  · intro h K hK g hg ε hε
    obtain ⟨f, hf, hfg⟩ := h K hK g hg (ε / 2) (half_pos hε)
    refine ⟨f, hf, fun x hx => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (hfg x hx).trans_lt (half_lt_self hε)
  · intro h K hK g hg ε hε
    obtain ⟨f, hf, hfg⟩ := h hK hg hε
    refine ⟨f, hf, fun x hx => ?_⟩
    rw [← Real.dist_eq, dist_comm]
    exact (hfg x hx).le

/-- The networks without an output bias are among the networks with an output bias. -/
theorem unboundedClass_subset_shallowNetFunctions (σ : ℝ → ℝ) :
    OneHiddenLayer.UnboundedClass σ E ⊆ TauCeti.shallowNetFunctions σ E := by
  intro f hf
  obtain ⟨m, net, rfl⟩ := OneHiddenLayer.mem_UnboundedClass_iff.1 hf
  refine TauCeti.mem_shallowNetFunctions.2 ⟨m, ⟨net.weights, net.biases, net.coeffs, 0⟩, ?_⟩
  funext x
  simp only [TauCeti.ShallowNet.eval_apply, add_zero, OneHiddenLayer.Network.eval_def,
    OneHiddenLayer.affineMap_def]

/-- If `σ` is not the zero function, an output bias does not enlarge the class of networks: the
constant `c` is the neuron `(c / σ b) * σ (⟪0, x⟫ + b)` for any `b` with `σ b ≠ 0`. -/
theorem unboundedClass_eq_shallowNetFunctions {σ : ℝ → ℝ} (hσ : ∃ b, σ b ≠ 0) :
    OneHiddenLayer.UnboundedClass σ E = TauCeti.shallowNetFunctions σ E := by
  refine (unboundedClass_subset_shallowNetFunctions σ).antisymm fun f hf => ?_
  obtain ⟨b, hb⟩ := hσ
  obtain ⟨m, N, rfl⟩ := TauCeti.mem_shallowNetFunctions.1 hf
  have hnet : (OneHiddenLayer.Network.eval σ ⟨N.weight, N.bias, N.coeff⟩) ∈
      OneHiddenLayer.UnboundedClass σ E := OneHiddenLayer.mem_UnboundedClass_iff.2 ⟨m, _, rfl⟩
  convert OneHiddenLayer.UnboundedClass.add_mem hnet (OneHiddenLayer.UnboundedClass.smul_mem
    (N.outBias / σ b) (OneHiddenLayer.UnboundedClass.neuron_mem σ 0 b)) using 1
  funext x
  simp only [TauCeti.ShallowNet.eval_apply, OneHiddenLayer.Network.eval_def,
    OneHiddenLayer.affineMap_def, inner_zero_left, zero_add, div_mul_cancel₀ _ hb]

/-! ### Universality for given activations -/

/-- Networks with the cosine activation are universal (Lemma 2.2 of the notes). The cosine is
bounded, continuous and not constant, so this is a case of Hornik's theorem. -/
theorem cos_isUniversal : IsUniversal (OneHiddenLayer.UnboundedClass Real.cos E) := by
  rw [isUniversal_iff_denseOnCompacts, unboundedClass_eq_shallowNetFunctions ⟨0, by simp⟩]
  exact TauCeti.denseOnCompacts_shallowNetFunctions_of_bounded Real.continuous_cos
    ⟨1, Real.abs_cos_le_one⟩ ⟨0, Real.pi, by norm_num⟩

/-- Networks with the exponential activation are universal (Lemma 2.3 of the notes): already the
functions `x ↦ exp ⟪a, x⟫` span a space that is dense on compact sets. -/
theorem exp_isUniversal : IsUniversal (OneHiddenLayer.UnboundedClass Real.exp E) := by
  rw [isUniversal_iff_denseOnCompacts, unboundedClass_eq_shallowNetFunctions ⟨0, by simp⟩,
    ← TauCeti.coe_shallowNetSubmodule]
  refine TauCeti.denseOnCompacts_span_exp_inner.of_approx (subset_trans
    (SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)) (TauCeti.subset_closureOnCompacts _))
  rintro _ ⟨a, rfl⟩
  simpa using TauCeti.single_mem_shallowNetFunctions (σ := Real.exp) a 0

/-- Networks with a sigmoidal activation are universal (Theorem 2.3 of the notes). This is a case of
Cybenko's theorem, which allows any two distinct limits of the activation at `-∞` and `+∞`. -/
theorem sigmoidal_isUniversal (σ : ℝ → ℝ) (hσ : Sigmoidal σ) :
    IsUniversal (OneHiddenLayer.UnboundedClass σ E) := by
  rw [isUniversal_iff_denseOnCompacts, unboundedClass_eq_shallowNetFunctions
    (hσ.tendsto_atTop.eventually_ne one_ne_zero).exists]
  exact TauCeti.denseOnCompacts_shallowNetFunctions_of_tendsto hσ.continuous zero_ne_one
    hσ.tendsto_atBot hσ.tendsto_atTop

/-- Networks with the ReLU activation are universal (Remark 2.6 of the notes). The ReLU function is
not a polynomial, because it vanishes on a half-line and is not zero. -/
theorem relu_isUniversal : IsUniversal (OneHiddenLayer.UnboundedClass NeuralNetwork.relu E) := by
  rw [isUniversal_iff_denseOnCompacts, unboundedClass_eq_shallowNetFunctions ⟨1, by simp⟩]
  rcases subsingleton_or_nontrivial E with _ | _
  · exact TauCeti.denseOnCompacts_shallowNetFunctions_of_subsingleton _
  refine (TauCeti.denseOnCompacts_shallowNetFunctions_iff (by fun_prop)).2 ?_
  rintro ⟨p, hp⟩
  have h0 : p = 0 := p.eq_zero_of_infinite_isRoot <| (Set.Iic_infinite (0 : ℝ)).mono fun t ht => by
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, ← hp]
    exact max_eq_right ht
  simpa [h0] using hp 1

/-! ### Leshno's theorem -/

/-- **Leshno's theorem** (Leshno, Lin, Pinkus and Schocken 1993), as quoted in Remark 2.6 of the
notes: on a real inner product space `E ≠ 0` the networks with a continuous activation `σ` are
universal if and only if `σ` is not a polynomial. The notes have `E = ℝᵈ` with `d ≥ 1`. For `E = 0`
the constant activation `σ = 1` is universal. The proof is the one of Tau Ceti,
`TauCeti.denseOnCompacts_shallowNetFunctions_iff`. -/
theorem leshno_isUniversal_iff_not_polynomial [Nontrivial E] (σ : ℝ → ℝ) (h_cont : Continuous σ) :
    IsUniversal (OneHiddenLayer.UnboundedClass σ E) ↔
      ¬ ∃ (p : Polynomial ℝ), ∀ x, σ x = Polynomial.eval x p := by
  rw [isUniversal_iff_denseOnCompacts,
    ← TauCeti.denseOnCompacts_shallowNetFunctions_iff (E := E) h_cont]
  refine ⟨fun h => h.of_approx ((unboundedClass_subset_shallowNetFunctions σ).trans
    (TauCeti.subset_closureOnCompacts _)), fun h => ?_⟩
  have hσ : ∃ b, σ b ≠ 0 := by
    by_contra! h0
    exact (TauCeti.denseOnCompacts_shallowNetFunctions_iff h_cont).1 h ⟨0, by simpa using h0⟩
  rwa [unboundedClass_eq_shallowNetFunctions hσ]

end Approximation.Universal

end
