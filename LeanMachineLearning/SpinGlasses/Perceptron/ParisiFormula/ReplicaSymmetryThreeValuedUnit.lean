/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogAddMulCosh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetrySymmetricUnit
import TauCeti.Probability.Distributions.Rademacher.Basic
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# Replica symmetry for hidden units with the values `-1`, `0`, `1`

Let the hidden units of a restricted Boltzmann machine have the values `-1`, `0`, `1` with the
probabilities `q / 2`, `p`, `q / 2`. The activation of the Ising perceptron is then
`f x = log (p + q cosh (β x))`. For `p ≤ 2 / 3` a constant path attains the infimum in the
variational formula if and only if

  `α (β² q exp (β² / 2) / (p + q exp (β² / 2)))² ≤ 1`.

For `p > 2 / 3` the second derivative of the cumulant generating function is not monotone on
`[0, ∞)` (`Real.antitoneOn_deriv_deriv_log_add_mul_cosh_iff`), and the condition is not sufficient
in general: `SpinGlasses.exists_convex_almeidaThouless_le_and_lt_const` has a
counterexample with `p` close to `1`.

## Main results

* `SpinGlasses.exists_const_minimizer_log_add_mul_cosh_iff`: the exact condition.
* `SpinGlasses.perceptronParisiValue_log_add_mul_cosh`: the annealed value.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {α β p q : ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- The measure with the masses `q / 2`, `p`, `q / 2` at the points `-1`, `0`, `1`. -/
local notation "𝔱[" p ", " q "]" => Real.toNNReal p • Measure.dirac (0 : ℝ) +
  Real.toNNReal q • TauCeti.Probability.rademacherMeasure

private theorem integral_threeValued (hp : 0 ≤ p) (hq : 0 ≤ q) (g : ℝ → ℝ) :
    ∫ x, g x ∂𝔱[p, q] = p * g 0 + q * ((g (-1) + g 1) / 2) := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
    ((TauCeti.Probability.integrable_rademacherMeasure g).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rw [integral_dirac, TauCeti.Probability.integral_rademacherMeasure]
  rw [NNReal.smul_def, NNReal.smul_def, Real.coe_toNNReal p hp, Real.coe_toNNReal q hq]
  simp only [smul_eq_mul]
  ring

private theorem cgf_threeValued (hp : 0 ≤ p) (hq : 0 ≤ q) :
    cgf id 𝔱[p, q] = fun x => Real.log (p + q * Real.cosh x) := funext fun x => by
  rw [cgf, mgf, integral_threeValued hp hq, Real.cosh_eq]
  simp only [id_eq, mul_zero, Real.exp_zero, mul_one, mul_neg]
  ring_nf

private theorem identDistrib_threeValued (p q : ℝ) :
    IdentDistrib id (fun x => -id x) 𝔱[p, q] 𝔱[p, q] where
  aemeasurable_fst := aemeasurable_id
  aemeasurable_snd := by fun_prop
  map_eq := by
    simp only [id_eq]
    rw [Measure.map_id, Measure.map_add _ _ measurable_neg]
    rw [Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable]
    rw [TauCeti.Probability.rademacherMeasure_map_neg, Measure.map_dirac' measurable_neg, neg_zero]

private theorem ae_threeValued (p q : ℝ) : ∀ᵐ x ∂𝔱[p, q], |id x| ≤ 1 := by
  refine ae_add_measure_iff.2 ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure ?_ _⟩
  exact (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    Measure.map_id).mono fun _ hx => by rcases hx with h | h <;> rw [h] <;> simp

private theorem neZero_threeValued (hp : 0 ≤ p) (hq : 0 < q) : NeZero 𝔱[p, q] := ⟨fun h => by
  have h1 := integral_threeValued hp hq.le fun _ => 1
  rw [h, integral_zero_measure] at h1
  linarith⟩

private theorem integral_tilted_threeValued (hp : 0 ≤ p) (hq : 0 ≤ q) (c : ℝ) :
    ∫ x, id x ^ 2 ∂Measure.tilted 𝔱[p, q] (fun x => c * id x ^ 2) =
      q * Real.exp c / (p + q * Real.exp c) := by
  rw [integral_tilted_eq_div, integral_threeValued hp hq, integral_threeValued hp hq]
  norm_num

/-- **The exact condition for the values `-1`, `0`, `1`.** Let `p ≥ 0`, `q > 0` and `p ≤ 2 q`. A
constant path attains the infimum in the variational formula of the Ising perceptron with the
activation `log (p + q cosh (β x))` if and only if
`α (β² q exp (β² / 2) / (p + q exp (β² / 2)))² ≤ 1`. For `p + q = 1` the activation belongs to
hidden units with the values `-1`, `0`, `1` and the probabilities `q / 2`, `p`, `q / 2`, and the
hypothesis is `p ≤ 2 / 3`. -/
theorem exists_const_minimizer_log_add_mul_cosh_iff (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ 2 * q)
    (hα : 0 ≤ α) :
    (∃ c ∈ Icc (0 : ℝ) 1,
      (perceptronParisiValue (fun x => Real.log (p + q * Real.cosh (β * x))) α : EReal) =
        ((α * stepPathRecursion (fun x => Real.log (p + q * Real.cosh (β * x))) 1 1 (fun p => p)
          κ[c] : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c])) ↔
      α * (β ^ 2 * (q * Real.exp (β ^ 2 / 2) / (p + q * Real.exp (β ^ 2 / 2)))) ^ 2 ≤ 1 := by
  have := neZero_threeValued hp hq
  have h := exists_const_minimizer_cgf_iff_of_antitoneOn (β := β) aemeasurable_id
    (ae_threeValued p q) (identDistrib_threeValued p q) (by
      rw [cgf_threeValued hp hq.le]
      exact (Real.antitoneOn_deriv_deriv_log_add_mul_cosh_iff hp hq).2 hpq) hα
  rwa [integral_tilted_threeValued hp hq.le, cgf_threeValued hp hq.le] at h

/-- **The annealed value for the values `-1`, `0`, `1`:** if `0 ≤ p ≤ 2 q`, `q > 0` and
`α (β² q exp (β² / 2) / (p + q exp (β² / 2)))² ≤ 1`, then the variational value of the Ising
perceptron with the activation `log (p + q cosh (β x))` is `α log (p + q exp (β² / 2))`. -/
theorem perceptronParisiValue_log_add_mul_cosh (hp : 0 ≤ p) (hq : 0 < q) (hpq : p ≤ 2 * q)
    (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 * (q * Real.exp (β ^ 2 / 2) / (p + q * Real.exp (β ^ 2 / 2)))) ^ 2 ≤ 1) :
    perceptronParisiValue (fun x => Real.log (p + q * Real.cosh (β * x))) α =
      α * Real.log (p + q * Real.exp (β ^ 2 / 2)) := by
  have := neZero_threeValued hp hq
  have h := perceptronParisiValue_cgf_of_antitoneOn (β := β) aemeasurable_id
    (ae_threeValued p q) (identDistrib_threeValued p q) (by
      rw [cgf_threeValued hp hq.le]
      exact (Real.antitoneOn_deriv_deriv_log_add_mul_cosh_iff hp hq).2 hpq) hα
    (by rwa [integral_tilted_threeValued hp hq.le])
  rw [cgf_threeValued hp hq.le, integral_threeValued hp hq.le] at h
  rw [h]
  norm_num

end SpinGlasses
