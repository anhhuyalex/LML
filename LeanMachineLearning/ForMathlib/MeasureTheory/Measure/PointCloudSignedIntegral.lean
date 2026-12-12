/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Signed integrals against finite point clouds, as functions of the measure

For a measurable real function `f`, the map `m ↦ ∫⁻ f⁺ ∂m - ∫⁻ f⁻ ∂m` (in `ℝ`, by `toReal`) is
measurable for the Giry σ-algebra (`measurable_toReal_lintegral_sub`), and on a finite point cloud
`∑_c ∑_{l < n c} δ_{x c l}` it is the finite sum of the values of `f`
(`toReal_lintegral_sub_sum_sum_dirac`).  Together they transport an identity in law between random
point clouds to an identity in law between additive functionals of them.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- The positive-part minus negative-part integral `∫ f⁺ - ∫ f⁻` of a measurable real function
is a measurable function of the measure, for the Giry σ-algebra.  It equals `∫ f ∂m` whenever `f`
is `m`-integrable. -/
theorem measurable_toReal_lintegral_sub {f : α → ℝ} (hf : Measurable f) :
    Measurable fun m : Measure α =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂m).toReal - (∫⁻ x, ENNReal.ofReal (-f x) ∂m).toReal :=
  ((Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal).sub
    ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal)

/-- For a finite point cloud `∑_c ∑_{l < n c} δ_{x c l}` the difference of the positive-part and
negative-part integrals of a measurable `f` is the finite sum of the values of `f`. -/
theorem toReal_lintegral_sub_sum_sum_dirac {κ : Type*} [Fintype κ] {f : α → ℝ}
    (hf : Measurable f) (n : κ → ℕ) (x : κ → ℕ → α) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂∑ c, ∑ l ∈ range (n c), dirac (x c l)).toReal -
      (∫⁻ y, ENNReal.ofReal (-f y) ∂∑ c, ∑ l ∈ range (n c), dirac (x c l)).toReal =
      ∑ c, ∑ l ∈ range (n c), f (x c l) := by
  have h : ∀ g : α → ℝ, Measurable g →
      (∫⁻ y, ENNReal.ofReal (g y) ∂∑ c, ∑ l ∈ range (n c), dirac (x c l)).toReal =
        ∑ c, ∑ l ∈ range (n c), (ENNReal.ofReal (g (x c l))).toReal := by
    intro g hg
    have hl : ∫⁻ y, ENNReal.ofReal (g y) ∂∑ c, ∑ l ∈ range (n c), dirac (x c l) =
        ∑ c, ∑ l ∈ range (n c), ENNReal.ofReal (g (x c l)) := by
      simp [lintegral_dirac' _ hg.ennreal_ofReal]
    rw [hl, ENNReal.toReal_sum (fun c _ => ?_)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [ENNReal.toReal_sum (fun l _ => ENNReal.ofReal_ne_top)]
    · exact (ENNReal.sum_lt_top.2 fun l _ => ENNReal.ofReal_lt_top).ne
  rw [h f hf, h (fun y => -f y) hf.neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 (f (x c l)) with h0 | h0 <;> simp [h0]

end MeasureTheory.Measure
