/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Notation for the statements of Section 1.11

Two expressions occur in most statements on the way to Hanen's theorem. They are given by macros,
not by definitions, so a statement is syntactically the expanded one after elaboration.

* `skOverlapVariance% β h q` is the limiting variance `A²` of the pair component of the overlap
  (Theorem 1.10.1), that is, `skPairLimitVariance β q q̂` with `q̂ = 𝔼 th⁴(β√q z + h)` written out.
* `skRectOverlap% N σ a b c d` is `R(a, c) - R(b, c) - R(a, d) + R(b, d)`, where `R` is the overlap
  of two replicas of the configuration `σ` of `N + 1` spins. For the difference labels `u` and `v`
  the book writes this rectangle as `U_{u,v}` (the full sum over the `N + 1` sites).
-/

@[expose] public section

/-- `skOverlapVariance% β h q` is `skPairLimitVariance β q q̂`, where `q̂ = 𝔼 th⁴(β√q z + h)` and
`z` is a standard Gaussian. -/
macro "skOverlapVariance% " β:term:max ppSpace h:term:max ppSpace q:term:max : term =>
  `((SpinGlasses.skPairLimitVariance $β $q (∫ z : ℝ, Real.tanh ($β * Real.sqrt ($q) * z + $h) ^ 4
      ∂ProbabilityTheory.gaussianReal 0 1)))

/-- `skRectOverlap% N σ a b c d` is the rectangle `R(a, c) - R(b, c) - R(a, d) + R(b, d)` of the
overlaps `R(a, c) = (N + 1)⁻¹ ∑ᵢ σ a i * σ c i` of the replicas `a, b, c, d`. -/
macro "skRectOverlap% " N:term:max ppSpace σ:term:max ppSpace a:term:max ppSpace b:term:max
    ppSpace c:term:max ppSpace d:term:max : term =>
  `((($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $a i : ℝ) * ($σ $c i : ℝ)) -
      ($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $b i : ℝ) * ($σ $c i : ℝ)) -
      ($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $a i : ℝ) * ($σ $d i : ℝ)) +
      ($N + 1 : ℝ)⁻¹ * (∑ i : Fin ($N + 1), ($σ $b i : ℝ) * ($σ $d i : ℝ))))
