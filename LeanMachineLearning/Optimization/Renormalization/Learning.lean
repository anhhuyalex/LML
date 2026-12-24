/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Iterate
public import LeanMachineLearning.Optimization.Renormalization.InducedLaw

/-!
# Approximation and learning vocabulary for parameterized models

This file makes the source's distinction between a target, a parameterized family and approximation
explicit.  The set of functions that a model `F` represents exactly is `Set.range F.eval`.  A
deterministic learning rule is a map `step : Θ → Θ`, and the parameters after `n` updates are
`step^[n] θ₀`; that a risk which no step increases does not increase along the updates is
`Function.antitone_comp_iterate`.  The file intentionally asserts no universal-approximation or
optimizer-convergence theorem: those require hypotheses absent from the source chapter.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NeuralNetwork

universe uΘ uX uY

namespace ParamModel

variable {Θ : Type uΘ} {X : Type uX} {Y : Type uY}
  [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]

/-- Pointwise approximation on a specified domain.  This formulation avoids assuming compactness
or the existence of a supremum norm. -/
def ApproximatesOn [PseudoMetricSpace Y] (F : ParamModel Θ X Y) (target : X → Y)
    (s : Set X) (ε : ℝ) : Prop :=
  ∃ θ, ∀ x ∈ s, dist (F.eval θ x) (target x) ≤ ε

/-- An exactly represented target is approximated within every nonnegative tolerance. -/
theorem approximatesOn_of_mem_range [PseudoMetricSpace Y] {F : ParamModel Θ X Y}
    {target : X → Y} (h : target ∈ Set.range F.eval) (s : Set X) {ε : ℝ} (hε : 0 ≤ ε) :
    F.ApproximatesOn target s ε := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ, fun x _ => ?_⟩
  rw [hθ]
  simpa using hε

/-- An embedding of one parameter space into another that preserves evaluation. -/
structure EmbedsInto {Θ' : Type*} [MeasurableSpace Θ']
    (F : ParamModel Θ X Y) (G : ParamModel Θ' X Y) where
  /-- Embed source parameters into target parameters. -/
  param : Θ → Θ'
  /-- Embedded parameters compute the same function. -/
  eval_eq : ∀ θ x, G.eval (param θ) x = F.eval θ x

/-- A parameter embedding can only enlarge the set of functions that are represented exactly. -/
theorem EmbedsInto.range_eval_subset {Θ' : Type*} [MeasurableSpace Θ']
    {F : ParamModel Θ X Y} {G : ParamModel Θ' X Y} (h : F.EmbedsInto G) :
    Set.range F.eval ⊆ Set.range G.eval :=
  Set.range_subset_iff.2 fun θ => ⟨h.param θ, funext (h.eval_eq θ)⟩

/-- Approximation is monotone under a parameter embedding. -/
theorem EmbedsInto.approximatesOn {Θ' : Type*} [MeasurableSpace Θ'] [PseudoMetricSpace Y]
    {F : ParamModel Θ X Y} {G : ParamModel Θ' X Y} (h : F.EmbedsInto G)
    {target : X → Y} {s : Set X} {ε : ℝ} (ht : F.ApproximatesOn target s ε) :
    G.ApproximatesOn target s ε := by
  obtain ⟨θ, hθ⟩ := ht
  exact ⟨h.param θ, fun x hx => by rw [h.eval_eq]; exact hθ x hx⟩

end ParamModel

end NeuralNetwork

end

end
