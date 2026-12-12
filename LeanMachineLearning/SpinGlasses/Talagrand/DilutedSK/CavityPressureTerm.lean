/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLogAverageIntegral
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityObservableFibre
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityPressureTermLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEventRemovedSites
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesCountsMixture
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.RareEventTotalCount

/-!
# The cavity term of (6.114) against the pressure term of (6.105)

The cavity term `E ∫ log ⟨F⟩_y dμ^{⊗}(y)` (with `F = Av_ε ℰ(·, ε)` the cavity observable and
independent means `y_i ~ μ`) depends on the clauses meeting the removed site `a` only. Given their
counts `n` it is `E log ⟨Av ℰ_r⟩_X` of (6.105) for `r = ∑ n` terms with i.i.d. data, as soon as the
blocks of the terms are disjoint (off the rare event `Ω`), and the rare event costs
`O(N^{-1/2})`: `E[R 1_Ω] ≤ (t P(Ω) + E R² / t) / 2` for the total count `R`.

## Main declarations

* `SpinGlasses.cavityLogMean`: `E_y log ⟨F⟩_y` for the cavity observable of one disorder.
* `SpinGlasses.abs_integral_cavityLogMean_sub_pressureTerm_le`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.9, (6.105),
  (6.115).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **`E_y log ⟨F⟩_y` for the cavity observable of one disorder.** The expectation, over
independent means `y_i ~ μ` of the sites outside `a`, of the logarithm of the average of the
cavity observable `F` of the clauses meeting `a` under the product of the spin laws with means
`y`. -/
noncomputable def cavityLogMean (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) (a : ι) (μ : Measure ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) : ℝ :=
  ∫ y : {j // j ∉ ({a} : Finset ι)} → ℝ, log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ,
    (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) * cavityObservable p θ a (fun I => (ω I).1)
      (fun I => (ω I).2) ρ) ∂Measure.pi (fun _ => μ)

section CavityLogMean

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ} {a : ι}

/-- `cavityLogMean` is measurable in the disorder. -/
theorem measurable_cavityLogMean (hθm : Measurable (Function.uncurry θ)) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Measurable (cavityLogMean (q + 1) θ a μ) :=
  ((measurable_log_average_cavityObservable hθm a).stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ)).measurable

omit [MeasurableSpace T] in
/-- `cavityLogMean` only depends on the counts and parameters of the clauses meeting `a`. -/
theorem cavityLogMean_congr (μ : Measure ℝ)
    {ω ω' : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)}
    (h : ∀ I : {I : Finset ι // I.card = q + 1}, ¬ Disjoint I.1 ({a} : Finset ι) →
      ω I = ω' I) : cavityLogMean (q + 1) θ a μ ω = cavityLogMean (q + 1) θ a μ ω' := by
  have := cavityObservable_congr_data (q + 1) θ a (r := fun I => (ω I).1) (r' := fun I => (ω' I).1)
    (t := fun I => (ω I).2) (t' := fun I => (ω' I).2)
    (fun I hI => by rw [h I hI]) (fun I hI k _ => by rw [h I hI])
  simp only [cavityLogMean, this]

omit [MeasurableSpace T] in
/-- **`|E_y log ⟨F⟩_y| ≤ s`** for means carried by `[-1, 1]`. -/
theorem abs_cavityLogMean_le (hθ : ∀ t x, |θ t x| ≤ Sθ t) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) :
    |cavityLogMean (q + 1) θ a μ ω| ≤
      cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) := by
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : {j // j ∉ ({a} : Finset ι)} => μ), ∀ i, |y i| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : {j // j ∉ ({a} : Finset ι)} => μ) i
      ).quasiMeasurePreserving.ae (p := fun x : ℝ => |x| ≤ 1) this
  have hs0 : 0 ≤ cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2) :=
    sum_nonneg fun j _ => (abs_nonneg _).trans (hθ _ fun _ => 1)
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ :
    {j // j ∉ ({a} : Finset ι)} => μ) (f := fun y : {j // j ∉ ({a} : Finset ι)} → ℝ =>
    log (∑ ρ : {j // j ∉ ({a} : Finset ι)} → ℤˣ, (∏ i, (1 + y i * ((ρ i : ℤ) : ℝ)) / 2) *
      cavityObservable (q + 1) θ a (fun I => (ω I).1) (fun I => (ω I).2) ρ))
    (C := cavityBound (q + 1) Sθ a (fun I => (ω I).1) (fun I => (ω I).2))
    (hbox.mono fun y hy => by
      rw [Real.norm_eq_abs]
      exact abs_log_average_cavityObservable_le hθ a _ _ hy)
  rw [← Real.norm_eq_abs]
  refine this.trans (le_of_eq ?_)
  simp [Measure.real]

end CavityLogMean

end SpinGlasses
