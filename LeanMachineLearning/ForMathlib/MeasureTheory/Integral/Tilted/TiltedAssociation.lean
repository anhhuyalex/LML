/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Association inequality for exponentially tilted measures

If `A` and `G - F` are similarly ordered, then the mean of `A` under the measure tilted by `G` is at
least its mean under the measure tilted by `F`. This is Chebyshev's association inequality for `A`
and the density `exp (G - F)`.

## Main declarations

* `MeasureTheory.integral_le_integral_tilted`: the case `F = 0`.
* `MeasureTheory.integral_tilted_le_integral_tilted`: the general case.
-/

@[expose] public section

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A F G : Ω → ℝ}

/-- **Tilting by a similarly ordered function increases the mean,** for a probability measure. -/
theorem integral_le_integral_tilted [IsProbabilityMeasure μ] (hA : Integrable A μ)
    (hG : Integrable (fun ω => Real.exp (G ω)) μ) (hAG : Integrable A (μ.tilted G))
    (h : ∀ x y, 0 ≤ (A x - A y) * (G x - G y)) : ∫ ω, A ω ∂μ ≤ ∫ ω, A ω ∂μ.tilted G := by
  have hi : Integrable (fun ω => A ω * Real.exp (G ω)) μ := by
    simpa only [smul_eq_mul, mul_comm] using (integrable_tilted_iff hG A).1 hAG
  have hc := integral_mul_integral_le_integral_mul hA hG hi fun x y => by
    rcases le_total (G x) (G y) with hxy | hxy
    · rcases hxy.eq_or_lt with he | hlt
      · simp [he]
      · exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left (h x y) (sub_neg.2 hlt))
          (sub_nonpos.2 (Real.exp_le_exp.2 hxy))
    · rcases hxy.eq_or_lt with he | hlt
      · simp [he]
      · exact mul_nonneg (nonneg_of_mul_nonneg_left (h x y) (sub_pos.2 hlt))
          (sub_nonneg.2 (Real.exp_le_exp.2 hxy))
  calc ∫ ω, A ω ∂μ ≤ (∫ ω, A ω * Real.exp (G ω) ∂μ) / ∫ ω, Real.exp (G ω) ∂μ :=
        (le_div_iff₀ (integral_exp_pos hG)).2 hc
    _ = ∫ ω, A ω ∂μ.tilted G := by
        rw [integral_tilted, ← integral_div]
        exact integral_congr_ae (.of_forall fun ω => by simp only [smul_eq_mul]; ring)

/-- **Association inequality for two tilted measures:** if `A` and `G - F` are similarly ordered,
then the mean of `A` under `μ.tilted F` is at most its mean under `μ.tilted G`. The measure `μ` is
arbitrary. -/
theorem integral_tilted_le_integral_tilted (hF : Integrable (fun ω => Real.exp (F ω)) μ)
    (hG : Integrable (fun ω => Real.exp (G ω)) μ) (hAF : Integrable A (μ.tilted F))
    (hAG : Integrable A (μ.tilted G))
    (h : ∀ x y, 0 ≤ (A x - A y) * ((G x - F x) - (G y - F y))) :
    ∫ ω, A ω ∂μ.tilted F ≤ ∫ ω, A ω ∂μ.tilted G := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hp := isProbabilityMeasure_tilted hF
  have e : (μ.tilted F).tilted (fun ω => G ω - F ω) = μ.tilted G := by
    rw [tilted_tilted hF]
    congr 1
    ext ω
    simp
  rw [← e] at hAG ⊢
  refine integral_le_integral_tilted hAF ((integrable_tilted_iff hF _).2 ?_) hAG h
  simpa only [smul_eq_mul, ← Real.exp_add, add_sub_cancel] using hG

end MeasureTheory
