/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two log-mean-exponentials with the same weight commute

For two probability measures `μ`, `ν` and a function `F` of two variables, the log-mean-exponential
with the weight `t` first over `ν` and then over `μ` is equal to the one in the other order, because
both are the log-mean-exponential for the product measure. If `ν` lives on a finite set, no
integrability on the product has to be checked.

## Main results

* `ProbabilityTheory.logMeanExp_comm`: the two orders give the same value.
* `ProbabilityTheory.logMeanExp_comm_of_finite`: the case of a finite set of parameters.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {t : ℝ} {F : Ω → Ω' → ℝ}

/-- **Two log-mean-exponentials with the same weight commute.** -/
theorem logMeanExp_comm (h0 : t = 0 → Integrable (Function.uncurry F) (μ.prod ν))
    (hF : Integrable (fun z => Real.exp (t * Function.uncurry F z)) (μ.prod ν)) :
    logMeanExp (fun x => logMeanExp (F x) ν t) μ t =
      logMeanExp (fun y => logMeanExp (fun x => F x y) μ t) ν t := by
  have h1 := logMeanExp_logMeanExp (F := Function.uncurry F) h0 hF
  have h2 := logMeanExp_logMeanExp (F := fun z : Ω' × Ω => F z.2 z.1) (t := t)
    (fun h => (h0 h).swap) hF.swap
  refine h1.trans (Eq.trans ?_ h2.symm)
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [logMeanExp_zero]
    exact (integral_prod_swap (Function.uncurry F)).symm
  · simp only [logMeanExp_of_ne_zero ht]
    exact congrArg (fun c => t⁻¹ * Real.log c)
      (integral_prod_swap (fun z => Real.exp (t * Function.uncurry F z))).symm

/-- A function of two variables, one of them in a finite set, is integrable for the product measure
if its sections are integrable. -/
theorem integrable_uncurry_of_finite {Λ E : Type*} [Finite Λ] [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] [NormedAddCommGroup E] {ρ : Measure Λ} [IsFiniteMeasure ρ]
    {G : Λ → Ω → E} (hG : ∀ i, Integrable (G i) μ) :
    Integrable (Function.uncurry G) (ρ.prod μ) := by
  refine (integrable_prod_iff ⟨Function.uncurry fun i => (hG i).1.mk (G i),
    stronglyMeasurable_uncurry_of_countable fun i => (hG i).1.stronglyMeasurable_mk, ?_⟩).2
      ⟨ae_of_all _ hG, .of_finite⟩
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_all_iff.2 fun i => (hG i).1.ae_eq_mk)] with z hz
  exact hz z.1

/-- Two log-mean-exponentials with the same weight commute if one of them is over a finite set. -/
theorem logMeanExp_comm_of_finite {Λ : Type*} [Finite Λ] [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] {ρ : Measure Λ} [IsProbabilityMeasure ρ] {G : Λ → Ω → ℝ}
    (h0 : t = 0 → ∀ i, Integrable (G i) μ)
    (hG : ∀ i, Integrable (fun ω => Real.exp (t * G i ω)) μ) :
    logMeanExp (fun i => logMeanExp (G i) μ t) ρ t =
      logMeanExp (fun ω => logMeanExp (fun i => G i ω) ρ t) μ t :=
  logMeanExp_comm (fun h => integrable_uncurry_of_finite (h0 h)) (integrable_uncurry_of_finite hG)

end ProbabilityTheory
