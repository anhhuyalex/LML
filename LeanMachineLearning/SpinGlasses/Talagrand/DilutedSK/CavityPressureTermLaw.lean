/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.TermsCavityAverage
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Compound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments

/-!
# The pressure term `E log ⟨Av ℰ_r⟩_X` of (6.105) for i.i.d. terms

For i.i.d. term data `(Θ_j, X_j) ~ κ`, `Θ_j : (Fin (q + 1) → ℤˣ) → ℝ` a clause parameter and
`X_j ∈ ℝ^q` the cavity means of its block, the expectation `h m = E log ⟨Av ℰ⟩_X` over `m` terms
does not depend on how the terms are indexed (`integral_log_termsCavityAverage_eq_fin`), is bounded
by `m` times the mean of `∑_x |Θ x|` (`abs_integral_log_termsCavityAverage_le`), and averaging over
the Poisson number of terms commutes with the total count of independent Poisson counts.

## Main declarations

* `SpinGlasses.integral_log_termsCavityAverage_eq_fin`: re-indexing of the terms.
* `SpinGlasses.abs_integral_log_termsCavityAverage_le`: `|h m| ≤ m · E ∑_x |Θ x|`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.4, (6.105).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace SpinGlasses

variable {q : ℕ}

/-- **The expectation of `log ⟨Av ℰ⟩_X` over i.i.d. terms does not depend on the indexing.** For
i.i.d. term data of law `κ` indexed by a finite type `F`, the expectation is that of `Fin |F|`. -/
theorem integral_log_termsCavityAverage_eq_fin {F : Type*} [Fintype F] [DecidableEq F]
    (κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))) [IsProbabilityMeasure κ] :
    ∫ z, Real.log (termsCavityAverage (F := F) (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : F => κ) =
      ∫ z, Real.log (termsCavityAverage (F := Fin (Fintype.card F)) (fun j => (z j).1)
        fun i => (z i.1).2 i.2) ∂Measure.pi (fun _ : Fin (Fintype.card F) => κ) := by
  set e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm with he
  have hΦ := measurePreserving_piCongrLeft (α := fun _ : F => ((Fin (q + 1) → ℤˣ) → ℝ) ×
    (Fin q → ℝ)) (fun _ => κ) e
  have hmeas : Measurable fun z : F → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
      Real.log (termsCavityAverage (F := F) (fun j => (z j).1) fun i => (z i.1).2 i.2) := by
    refine Real.measurable_log.comp (measurable_termsCavityAverage (fun j s => ?_) fun i => ?_)
    · exact (measurable_pi_apply s).comp (measurable_fst.comp (measurable_pi_apply j))
    · exact (measurable_pi_apply i.2).comp (measurable_snd.comp (measurable_pi_apply i.1))
  rw [← hΦ.integral_comp' (g := fun z => Real.log (termsCavityAverage (F := F)
    (fun j => (z j).1) fun i => (z i.1).2 i.2))]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  refine congrArg Real.log ?_
  rw [termsCavityAverage_comp_equiv e]
  have h1 : ∀ j, (MeasurableEquiv.piCongrLeft (fun _ : F => ((Fin (q + 1) → ℤˣ) → ℝ) ×
      (Fin q → ℝ)) e z (e j)) = z j := fun j => by
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only [h1]

/-- **`|E log ⟨Av ℰ⟩_X| ≤ m E ∑_x |Θ x|` for `m` i.i.d. terms.** The data have means in `[-1, 1]`
almost surely, and `|log ⟨Av ℰ⟩_X|` is at most the sum over the terms of `∑_x |Θ_j x|`. -/
theorem abs_integral_log_termsCavityAverage_le (m : ℕ)
    (κ : Measure (((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ))) [IsProbabilityMeasure κ]
    (hS : Integrable (fun z : ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => ∑ x, |z.1 x|) κ)
    (hκ : ∀ᵐ z ∂κ, ∀ k, |z.2 k| ≤ 1) :
    |∫ z, Real.log (termsCavityAverage (F := Fin m) (fun j => (z j).1) fun i => (z i.1).2 i.2)
        ∂Measure.pi (fun _ : Fin m => κ)| ≤ m * ∫ z, ∑ x, |z.1 x| ∂κ := by
  have hev := fun j : Fin m => measurePreserving_eval (fun _ : Fin m => κ) j
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin m => κ), ∀ j k, |(z j).2 k| ≤ 1 := by
    rw [ae_all_iff]
    intro j
    exact (hev j).quasiMeasurePreserving.ae (p := fun w => ∀ k, |w.2 k| ≤ 1) hκ
  have hdom : Integrable (fun z : Fin m → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
      ∑ j, ∑ x, |(z j).1 x|) (Measure.pi fun _ : Fin m => κ) :=
    integrable_finsetSum Finset.univ fun j _ => (hev j).integrable_comp_of_integrable hS
  have hmeas : Measurable fun z : Fin m → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) =>
      Real.log (termsCavityAverage (F := Fin m) (fun j => (z j).1) fun i => (z i.1).2 i.2) := by
    refine Real.measurable_log.comp (measurable_termsCavityAverage (fun j s => ?_) fun i => ?_)
    · exact (measurable_pi_apply s).comp (measurable_fst.comp (measurable_pi_apply j))
    · exact (measurable_pi_apply i.2).comp (measurable_snd.comp (measurable_pi_apply i.1))
  have hpt : ∀ᵐ z ∂(Measure.pi fun _ : Fin m => κ), ‖Real.log (termsCavityAverage (F := Fin m)
      (fun j => (z j).1) fun i => (z i.1).2 i.2)‖ ≤ ∑ j, ∑ x, |(z j).1 x| := by
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs]
    exact abs_log_termsCavityAverage_le (F := Fin m) (fun j => (z j).1)
      (fun j => ∑ x, |(z j).1 x|) (fun j x => Finset.single_le_sum (f := fun x => |(z j).1 x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) (fun i => hz i.1 i.2)
  have h1 := norm_integral_le_of_norm_le hdom hpt
  have h2 : ∫ z, ∑ j, ∑ x, |(z j).1 x| ∂Measure.pi (fun _ : Fin m => κ) =
      m * ∫ z, ∑ x, |z.1 x| ∂κ := by
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)), Integrable (fun z : Fin m →
        ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => ∑ x, |(z j).1 x|)
        (Measure.pi fun _ : Fin m => κ) := fun j _ =>
      (hev j).integrable_comp_of_integrable hS
    rw [integral_finsetSum _ hint]
    have hj : ∀ j : Fin m, ∫ z : Fin m → ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ),
        ∑ x, |(z j).1 x| ∂Measure.pi (fun _ : Fin m => κ) = ∫ z, ∑ x, |z.1 x| ∂κ := fun j => by
      have := integral_map (μ := Measure.pi fun _ : Fin m => κ) (hev j).measurable.aemeasurable
        (f := fun z : ((Fin (q + 1) → ℤˣ) → ℝ) × (Fin q → ℝ) => ∑ x, |z.1 x|)
        (by rw [(hev j).map_eq]; exact hS.aestronglyMeasurable)
      rw [(hev j).map_eq] at this
      exact this.symm
    simp [hj]
  rw [← h2]
  exact h1

end SpinGlasses
