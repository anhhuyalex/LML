/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.ForMathlib.Probability.Moments.CGFVarianceAntitone
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetrySymmetricUnit

/-!
# Replica symmetry for hidden units that are uniform on an interval

Let the hidden units of a restricted Boltzmann machine be uniform on `[-1, 1]`. Up to the constant
`log 2`, the activation of the Ising perceptron is the cumulant generating function of Lebesgue
measure on `[-1, 1]` at `β x`, which is `log (2 sinh (β x) / (β x))`. With

  `m = ∫ y in [-1, 1], y² exp (β² y² / 2) / ∫ y in [-1, 1], exp (β² y² / 2)`,

a constant path attains the infimum in the variational formula if and only if `α (β² m)² ≤ 1`.

## Main results

* `SpinGlasses.exists_const_minimizer_cgf_volume_restrict_Icc_iff`: the exact condition.
* `SpinGlasses.perceptronParisiValue_cgf_volume_restrict_Icc`: the annealed value.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {α β : ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- Lebesgue measure on `[-1, 1]`. -/
local notation "λ₁" => Measure.restrict volume (Icc (-1 : ℝ) 1)

/-- The cumulant generating function of Lebesgue measure on `[-1, 1]`, at `β x`. -/
local notation "𝔲[" β "]" => fun x => cgf id λ₁ (β * x)

private theorem ae_abs_id_le_one : ∀ᵐ x ∂λ₁, |id x| ≤ 1 :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ h => abs_le.2 h

private theorem identDistrib_id_neg : IdentDistrib id (fun x => -id x) λ₁ λ₁ where
  aemeasurable_fst := aemeasurable_id
  aemeasurable_snd := by fun_prop
  map_eq := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Icc (-1) 1) measurableSet_Icc
    have e : Neg.neg ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1) 1 := by simp
    rw [e] at h
    exact Measure.map_id.trans h.map_eq.symm

private theorem neZero_volume_restrict_Icc : NeZero λ₁ :=
  ⟨fun h => by
    have h1 := congrArg (fun μ : Measure ℝ => μ univ) h
    norm_num at h1⟩

/-- **The exact condition for hidden units that are uniform on `[-1, 1]`.** Let `α ≥ 0`, and let `m`
be the mean of `y²` for the law on `[-1, 1]` with density proportional to `exp (β² y² / 2)`. A
constant path attains the infimum in the variational formula of the Ising perceptron with the
activation `log (2 sinh (β x) / (β x))` if and only if `α (β² m)² ≤ 1`. -/
theorem exists_const_minimizer_cgf_volume_restrict_Icc_iff (hα : 0 ≤ α) :
    (∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue 𝔲[β] α : EReal) =
      ((α * stepPathRecursion 𝔲[β] 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) ↔
      α * (β ^ 2 * ∫ y, y ^ 2 ∂Measure.tilted λ₁ fun y => β ^ 2 / 2 * y ^ 2) ^ 2 ≤ 1 := by
  have := neZero_volume_restrict_Icc
  exact exists_const_minimizer_cgf_iff_of_antitoneOn aemeasurable_id ae_abs_id_le_one
    identDistrib_id_neg antitoneOn_deriv_deriv_cgf_id_volume_restrict_Icc hα

/-- **The annealed value for hidden units that are uniform on `[-1, 1]`.** Let `α ≥ 0`, and let `m`
be the mean of `y²` for the law on `[-1, 1]` with density proportional to `exp (β² y² / 2)`. If
`α (β² m)² ≤ 1`, then the variational value for the activation `log (2 sinh (β x) / (β x))` is
`α log ∫ y in [-1, 1], exp (β² y² / 2)`. -/
theorem perceptronParisiValue_cgf_volume_restrict_Icc (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 * ∫ y, y ^ 2 ∂Measure.tilted λ₁ fun y => β ^ 2 / 2 * y ^ 2) ^ 2 ≤ 1) :
    perceptronParisiValue 𝔲[β] α =
      α * Real.log (∫ y in Icc (-1) 1, Real.exp (β ^ 2 / 2 * y ^ 2)) := by
  have := neZero_volume_restrict_Icc
  exact perceptronParisiValue_cgf_of_antitoneOn aemeasurable_id ae_abs_id_le_one
    identDistrib_id_neg antitoneOn_deriv_deriv_cgf_id_volume_restrict_Icc hα hαβ

end SpinGlasses
