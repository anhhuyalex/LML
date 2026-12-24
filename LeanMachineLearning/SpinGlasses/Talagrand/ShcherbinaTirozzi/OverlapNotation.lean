/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Notations for the Shcherbina–Tirozzi model with one potential for each constraint

These notations are used by the files that treat a family of constraint potentials. They are active
after `open scoped SpinGlasses.ConstraintOverlaps`. They use the disorder `Dis[N, M]` and its law,
so `open scoped SpinGlasses.DisorderNotation` is also needed.

* `gibbs[κ, h, u, d]`: the Gibbs measure at the disorder `d`.
* `logZ[κ, h, u, d]` and `free[N, M, κ, h, u]`: the log-partition function and the mean free energy.
* `selfOverlap[N, M, κ, h, u]` and `overlap[N, M, κ, h, u]`: the mean overlaps.
* `rowFree[u, q, v]`, `rowR[u, q, v]` and `rowRBar[u, q, v]`: the one-dimensional problem of one
  constraint with the potential `u` and the variances `q` and `v`.
* `rsFunctional[N, κ, h, u, ρ, q]`: the replica-symmetric functional.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses.ConstraintOverlaps

/-- The Gibbs measure at the disorder `d`. -/
scoped notation "gibbs[" κ ", " h ", " u ", " d "]" =>
  Measure.tilted volume fun σ => -shcherbinaTirozziHamiltonian κ h u (Prod.fst d) (Prod.snd d) σ

/-- The log-partition function at the disorder `d`. -/
scoped notation "logZ[" κ ", " h ", " u ", " d "]" =>
  Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u (Prod.fst d) (Prod.snd d) σ))

/-- The mean free energy. -/
scoped notation "free[" N ", " M ", " κ ", " h ", " u "]" =>
  (N : ℝ)⁻¹ * ∫ d : Dis[N, M], logZ[κ, h, u, d] ∂law[N, M]

/-- The mean self-overlap `𝔼⟨R₁₁⟩`. -/
scoped notation "selfOverlap[" N ", " M ", " κ ", " h ", " u "]" =>
  ∫ d : Dis[N, M], ∫ σ : ℝ^N, (N : ℝ)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, u, d] ∂law[N, M]

/-- The mean overlap `𝔼⟨R₁₂⟩`. -/
scoped notation "overlap[" N ", " M ", " κ ", " h ", " u "]" =>
  ∫ d : Dis[N, M], ∫ p : ℝ^N × ℝ^N, (N : ℝ)⁻¹ * ⟪Prod.fst p, Prod.snd p⟫
    ∂(Measure.prod gibbs[κ, h, u, d] gibbs[κ, h, u, d]) ∂law[N, M]

/-- The free energy `𝔼_z log 𝔼_ξ exp u (√q z + √v ξ)` of one constraint. -/
scoped notation "rowFree[" u ", " q ", " v "]" =>
  ∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt v * ξ)) ∂(gaussianReal 0 1))
    ∂(gaussianReal 0 1)

/-- The parameter `r` of one constraint. -/
scoped notation "rowR[" u ", " q ", " v "]" =>
  ∫ z, ((∫ ξ, deriv u (Real.sqrt q * z + Real.sqrt v * ξ) *
      Real.exp (u (Real.sqrt q * z + Real.sqrt v * ξ)) ∂(gaussianReal 0 1)) /
    ∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt v * ξ)) ∂(gaussianReal 0 1)) ^ 2
    ∂(gaussianReal 0 1)

/-- The parameter `r̄` of one constraint. -/
scoped notation "rowRBar[" u ", " q ", " v "]" =>
  ∫ z, (∫ ξ, (deriv (deriv u) (Real.sqrt q * z + Real.sqrt v * ξ) +
      deriv u (Real.sqrt q * z + Real.sqrt v * ξ) ^ 2) *
      Real.exp (u (Real.sqrt q * z + Real.sqrt v * ξ)) ∂(gaussianReal 0 1)) /
    ∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt v * ξ)) ∂(gaussianReal 0 1)
    ∂(gaussianReal 0 1)

/-- The replica-symmetric functional without the additive constant `log (2 π e) / 2`. -/
scoped notation "rsFunctional[" N ", " κ ", " h ", " u ", " ρ ", " q "]" =>
  (N : ℝ)⁻¹ * ∑ k, rowFree[u k, q, (ρ - q)] + q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ +
    h ^ 2 * (ρ - q) / 2

end SpinGlasses.ConstraintOverlaps
