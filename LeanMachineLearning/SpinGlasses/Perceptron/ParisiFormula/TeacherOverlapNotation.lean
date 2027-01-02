/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Notation for an activation function at a fixed overlap with the teacher

The pattern has a type `θ` and the field `z` of the teacher. At the overlap `s` with the teacher the
field of a configuration is `s z + √(1 - s²) y`, where `y` is an independent standard Gaussian
variable. This file declares notation for the activation function of `y` and for the law of
`((θ, z), y)`. The notation is scoped in `SpinGlasses.IsingPerturbation`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses.IsingPerturbation

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
scoped notation "atOverlap[" f ", " s "]" => fun (θ : _ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-- The law of the type, the field of the teacher and an independent standard Gaussian variable. -/
scoped notation "teacherLaw[" ν "]" =>
  Measure.prod (Measure.prod ν (gaussianReal 0 1)) (gaussianReal 0 1)

end SpinGlasses.IsingPerturbation
