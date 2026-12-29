/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.ForMathlib.Probability.Moments.CGFVarianceAntitone
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetrySymmetricUnit
import TauCeti.MeasureTheory.Measure.Count.Basic
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# Replica symmetry for hidden units that are uniform on an interval or on equally spaced points

Let the hidden units of a restricted Boltzmann machine be uniform on `[-1, 1]`. Up to the constant
`log 2`, the activation of the Ising perceptron is the cumulant generating function of Lebesgue
measure on `[-1, 1]` at `β x`, which is `log (2 sinh (β x) / (β x))`. With

  `m = ∫ y in [-1, 1], y² exp (β² y² / 2) / ∫ y in [-1, 1], exp (β² y² / 2)`,

a constant path attains the infimum in the variational formula if and only if `α (β² m)² ≤ 1`.
The same holds for hidden units with the `n` equally spaced values `2 k + 1 - n`, `k < n`. Their
activation is `log (sinh (n β x) / sinh (β x))`, and the integrals are sums over these values.

## Main results

* `SpinGlasses.exists_const_minimizer_cgf_volume_restrict_Icc_iff`: the exact condition.
* `SpinGlasses.perceptronParisiValue_cgf_volume_restrict_Icc`: the annealed value.
* `SpinGlasses.exists_const_minimizer_cgf_count_equally_spaced_iff`,
  `SpinGlasses.perceptronParisiValue_cgf_count_equally_spaced`: the same for equally spaced values.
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

/-! ### Equally spaced values -/

/-- The points `2 k + 1 - n`, `k < n`. -/
local notation "𝔵[" n "]" => fun k : Fin n => (2 * (k : ℕ) + 1 - n : ℝ)

/-- The cumulant generating function of the counting measure on these points, at `β x`. -/
local notation "𝔢[" n ", " β "]" => fun x => cgf 𝔵[n] Measure.count (β * x)

private theorem abs_equally_spaced_le (n : ℕ) (k : Fin n) : |𝔵[n] k| ≤ n := by
  have h : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)], by linarith⟩

private theorem identDistrib_equally_spaced_neg (n : ℕ) :
    IdentDistrib 𝔵[n] (fun k => -𝔵[n] k) Measure.count Measure.count where
  aemeasurable_fst := by fun_prop
  aemeasurable_snd := by fun_prop
  map_eq := by
    have e : (fun k => -𝔵[n] k) ∘ Fin.rev = 𝔵[n] := by
      funext k
      simp only [Function.comp_apply, Fin.val_rev, Nat.cast_sub k.isLt, Nat.cast_succ]
      ring
    have h : MeasurePreserving (Fin.rev : Fin n → Fin n) Measure.count Measure.count :=
      Fin.revPerm.measurePreserving_count
    conv_rhs => rw [← h.map_eq, Measure.map_map .of_discrete .of_discrete, e]

/-- **The exact condition for hidden units with `n` equally spaced values.** Let `α ≥ 0`, and let
`m` be the mean of `y²` for the law on the points `2 k + 1 - n`, `k < n`, with weights proportional
to `exp (β² y² / 2)`. A constant path attains the infimum in the variational formula of the Ising
perceptron with the activation `log (sinh (n β x) / sinh (β x))` if and only if `α (β² m)² ≤ 1`. For
`n = 2` this is the condition `α β⁴ ≤ 1` for `log cosh (β x)`. -/
theorem exists_const_minimizer_cgf_count_equally_spaced_iff (n : ℕ) [NeZero n] (hα : 0 ≤ α) :
    (∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue 𝔢[n, β] α : EReal) =
      ((α * stepPathRecursion 𝔢[n, β] 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) ↔
      α * (β ^ 2 * ∫ k, 𝔵[n] k ^ 2 ∂Measure.count.tilted fun k => β ^ 2 / 2 * 𝔵[n] k ^ 2) ^ 2 ≤
        1 :=
  exists_const_minimizer_cgf_iff_of_antitoneOn .of_discrete
    (.of_forall (abs_equally_spaced_le n)) (identDistrib_equally_spaced_neg n)
    (antitoneOn_deriv_deriv_cgf_count_equally_spaced n) hα

/-- **The annealed value for hidden units with `n` equally spaced values.** Let `α ≥ 0`, and let `m`
be the mean of `y²` for the law on the points `2 k + 1 - n`, `k < n`, with weights proportional to
`exp (β² y² / 2)`. If `α (β² m)² ≤ 1`, then the variational value is
`α log ∑ exp (β² y² / 2)`, with the sum over these points. -/
theorem perceptronParisiValue_cgf_count_equally_spaced (n : ℕ) [NeZero n] (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 *
      ∫ k, 𝔵[n] k ^ 2 ∂Measure.count.tilted fun k => β ^ 2 / 2 * 𝔵[n] k ^ 2) ^ 2 ≤ 1) :
    perceptronParisiValue 𝔢[n, β] α =
      α * Real.log (∑ k, Real.exp (β ^ 2 / 2 * 𝔵[n] k ^ 2)) := by
  rw [perceptronParisiValue_cgf_of_antitoneOn .of_discrete
    (.of_forall (abs_equally_spaced_le n)) (identDistrib_equally_spaced_neg n)
    (antitoneOn_deriv_deriv_cgf_count_equally_spaced n) hα hαβ, integral_count]

end SpinGlasses
