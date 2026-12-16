/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian marks for Poisson–Dirichlet invariance

A Poisson process with the intensity `ζ x ^ (-1 - ζ) dx ⊗ N(0, 1)` keeps its law when each point
`(u, g)` is replaced by `(u exp (t (g - tζ/2)), g - tζ)`. By
`ProbabilityTheory.identDistrib_poissonDirichlet_mark_map`, this is the identity for the mark law
that is proved in this file: a standard Gaussian law with the density `exp (t (g - tζ/2)) ^ ζ` is
the law of a Gaussian variable with mean `tζ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

/-- The `ζ`-th power of the Cameron–Martin multiplier `exp (t (g - tζ/2))` is a constant times
the density `exp (tζ g)` of the exponential tilting. -/
theorem ofReal_exp_cameronMartin_rpow (ζ t g : ℝ) :
    ENNReal.ofReal (Real.exp (t * (g - t * ζ / 2))) ^ ζ =
      ENNReal.ofReal (Real.exp (-(t * ζ) ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp ((t * ζ) * g)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 1
  ring_nf

/-- **The mark law in Lemma 2.3.** Give a standard Gaussian variable `g` the density
`exp (t (g - tζ/2)) ^ ζ`. Under this law, `g - tζ` is a standard Gaussian variable. -/
theorem gaussianReal_withDensity_cameronMartin_map_sub (ζ t : ℝ) :
    ((gaussianReal 0 1).withDensity
      fun g => ENNReal.ofReal (Real.exp (t * (g - t * ζ / 2))) ^ ζ).map (fun g => g - t * ζ) =
        gaussianReal 0 1 := by
  simp_rw [ofReal_exp_cameronMartin_rpow]
  rw [show (fun g : ℝ => ENNReal.ofReal (Real.exp (-(t * ζ) ^ 2 / 2)) *
      ENNReal.ofReal (Real.exp (t * ζ * g))) = ENNReal.ofReal (Real.exp (-(t * ζ) ^ 2 / 2)) •
      (fun g : ℝ => ENNReal.ofReal (Real.exp (t * ζ * g))) from rfl,
    withDensity_smul _ (by fun_prop), gaussianReal_withDensity_exp_mul, smul_smul,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  simp [neg_div, gaussianReal_map_sub_const]

/-- The same identity when the Gaussian variable is paired with a further independent mark of any
s-finite law `κ`, which is not changed. -/
theorem gaussianReal_prod_withDensity_cameronMartin_map_sub {S : Type*} [MeasurableSpace S]
    (ζ t : ℝ) (κ : Measure S) [SFinite κ] :
    (((gaussianReal 0 1).prod κ).withDensity
      fun m => ENNReal.ofReal (Real.exp (t * (m.1 - t * ζ / 2))) ^ ζ).map
        (fun m : ℝ × S => (m.1 - t * ζ, m.2)) = (gaussianReal 0 1).prod κ := by
  rw [← prod_withDensity_left (f := fun g => ENNReal.ofReal (Real.exp (t * (g - t * ζ / 2))) ^ ζ)
      (by fun_prop),
    show (fun m : ℝ × S => (m.1 - t * ζ, m.2)) = Prod.map (fun g => g - t * ζ) id from rfl,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
    gaussianReal_withDensity_cameronMartin_map_sub]

end ProbabilityTheory
