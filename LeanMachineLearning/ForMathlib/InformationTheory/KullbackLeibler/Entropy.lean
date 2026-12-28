/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

/-!
# The relative entropy of a probability density

For a probability density `g` with respect to a probability measure `μ`, the relative entropy
`D(g μ ‖ μ)` is the entropy `Ent_μ g`. This is Tau Ceti's
`MeasureTheory.Measure.entropy_eq_mul_toReal_klDiv` for a normalized function, as an identity of
extended nonnegative numbers.

## Main results

* `MeasureTheory.Measure.klDiv_withDensity_ofReal_eq_ofReal_entropy`: the identity.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 3.17.
-/

open InformationTheory

public section

/-- **The relative entropy of a probability density is its entropy.** -/
theorem MeasureTheory.Measure.klDiv_withDensity_ofReal_eq_ofReal_entropy {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (hg : 0 ≤ᵐ[μ] g)
    (h1 : ∫ x, g x ∂μ = 1) (hlog : Integrable (fun x ↦ g x * Real.log (g x)) μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) μ = ENNReal.ofReal (μ.entropy g) := by
  have hint : Integrable g μ := .of_integral_ne_zero (h1 ▸ one_ne_zero)
  have h := μ.entropy_eq_mul_toReal_klDiv hg hint hlog
  simp only [h1, one_mul, div_one] at h
  rw [h, ENNReal.ofReal_toReal (klDiv_withDensity_ofReal_ne_top hint.aemeasurable hlog)]

end
