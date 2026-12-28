/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The image of an exponentially tilted counting measure

* `MeasureTheory.Measure.map_count_tilted_eq_inv_smul_sum_smul_dirac`: for a finite type `α`, the
  image under a measurable map `m` of `count.tilted f` is the normalized finite sum of weighted
  Dirac masses `(∑ b, exp (f b))⁻¹ • ∑ a, exp (f a) • δ_{m a}`.
-/

@[expose] public section

open ProbabilityTheory Finset

namespace MeasureTheory

variable {α F : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace F]

/-- **Image of a tilted counting measure.** The image of `Measure.count.tilted f` under a
measurable `m` is `(∑ b, exp (f b))⁻¹ • ∑ a, exp (f a) • δ_{m a}`. -/
theorem Measure.map_count_tilted_eq_inv_smul_sum_smul_dirac {m : α → F}
    (f : α → ℝ) :
    (Measure.count.tilted f).map m =
      (ENNReal.ofReal (∑ b, Real.exp (f b)))⁻¹ •
        ∑ a, ENNReal.ofReal (Real.exp (f a)) • Measure.dirac (m a) := by
  have hm : Measurable m := measurable_of_finite _
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  have hZ : ∫ x, Real.exp (f x) ∂(Measure.count : Measure α) = ∑ b, Real.exp (f b) :=
    integral_count _
  rw [lintegral_map hφ hm, lintegral_tilted, hZ, lintegral_count_fintype]
  simp only [lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_dirac' _ hφ,
    smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpos : 0 < ∑ b, Real.exp (f b) := Finset.sum_pos (fun b _ => Real.exp_pos _)
    ⟨a, Finset.mem_univ a⟩
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hpos.le),
    ENNReal.ofReal_inv_of_pos hpos, mul_assoc]

end MeasureTheory
