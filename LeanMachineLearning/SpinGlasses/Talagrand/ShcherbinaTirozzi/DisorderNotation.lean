/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Notations for the disorder of the Shcherbina–Tirozzi model

These notations are active after `open scoped SpinGlasses.DisorderNotation`. All laws have
independent standard Gaussian entries, except where a variance `r` is given.

* `ℝ^n`: the space of configurations.
* `Dis[N, M]` and `law[N, M]`: the disorder `(g, g₀)` of the model and its law.
* `CavDis[N, M]` and `cavLaw[N, M, r]`: the disorder `(y, (g, g₀))` of the cavity path with `N + 1`
  coordinates, and its law, where `y` has variance `r`.
* `AuxDis[N, M]` and `auxLaw[N, M, r]`: the disorder `((y, (g, g₀)), z)` of the auxiliary cavity
  system with `M + 1` constraints, and its law.
* `PathDis[N, M]` and `pathLaw[N, M]`: the disorder `(g, v, g₀)` of the adaptive path and its law.
* `cfield[N, t, g, k, σ]`: the field of the constraint `k` on the cavity path at time `t`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses.DisorderNotation

@[inherit_doc EuclideanSpace]
scoped notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The disorder: the constraint matrix and the external field. -/
scoped notation "Dis[" N ", " M "]" => ((Fin M → Fin N → ℝ) × (Fin N → ℝ))

/-- The law of the disorder, with independent standard Gaussian entries. -/
scoped notation "law[" N ", " M "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- The disorder `(y, (g, g₀))` of the cavity path with `N + 1` coordinates. -/
scoped notation "CavDis[" N ", " M "]" => (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))

/-- The law of `(y, (g, g₀))`, where `y` has variance `r`. -/
scoped notation "cavLaw[" N ", " M ", " r "]" =>
  Measure.prod (gaussianReal 0 r)
    (Measure.prod
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

/-- The disorder `((y, (g, g₀)), z)` of the auxiliary cavity system with `M + 1` constraints. -/
scoped notation "AuxDis[" N ", " M "]" => (CavDis[N, M + 1] × ℝ)

/-- The law of `((y, (g, g₀)), z)`, where `y` has variance `r`. -/
scoped notation "auxLaw[" N ", " M ", " r "]" =>
  Measure.prod cavLaw[N, M + 1, r] (gaussianReal 0 1)

/-- The disorder `(g, v, g₀)` of the adaptive path. -/
scoped notation "PathDis[" N ", " M "]" => ((Fin M → Fin N → ℝ) × (Fin M → ℝ) × (Fin N → ℝ))

/-- The law of the disorder `(g, v, g₀)`, with independent standard Gaussian entries. -/
scoped notation "pathLaw[" N ", " M "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (Measure.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1))

/-- The field of the constraint `k` on the cavity path: the last coordinate has the factor `√t`. -/
scoped notation "cfield[" N ", " t ", " g ", " k ", " σ "]" =>
  (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k (Fin.castSucc i) * σ (Fin.castSucc i)) +
    Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))

end SpinGlasses.DisorderNotation
