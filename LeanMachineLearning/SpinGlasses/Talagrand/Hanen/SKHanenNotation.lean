/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Notation for the statements of Section 1.11

The rectangle of overlaps occurs in most statements on the way to Hanen's theorem. It is given by a
macro, not by a definition, so a statement is syntactically the expanded one after elaboration.
`skRectOverlap% N σ a b c d` is `R(a, c) - R(b, c) - R(a, d) + R(b, d)`, where `R` is the overlap of
two replicas of the configuration `σ` of `N + 1` spins. For the difference labels `u` and `v` the
book writes this rectangle as `U_{u,v}` (the full sum over the `N + 1` sites).
-/

@[expose] public section

/-- `skRectOverlap% N σ a b c d` is the rectangle `R(a, c) - R(b, c) - R(a, d) + R(b, d)` of the
overlaps `R(a, c) = (N + 1)⁻¹ ∑ᵢ σ a i * σ c i` of the replicas `a, b, c, d`. -/
macro "skRectOverlap% " N:term:max ppSpace σ:term:max ppSpace a:term:max ppSpace b:term:max
    ppSpace c:term:max ppSpace d:term:max : term =>
  `((($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $a i : ℝ) * ($σ $c i : ℝ)) -
      ($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $b i : ℝ) * ($σ $c i : ℝ)) -
      ($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $a i : ℝ) * ($σ $d i : ℝ)) +
      ($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $b i : ℝ) * ($σ $d i : ℝ))))
