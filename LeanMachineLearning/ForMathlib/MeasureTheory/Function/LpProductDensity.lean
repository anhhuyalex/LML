/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductDensityL1

/-!
# Products of probability densities in L¹
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]

/-- The `L¹` class of the product of a finite family of integrable functions. -/
noncomputable def lpPiProduct (f : ∀ i, Lp ℝ 1 (μ i)) : Lp ℝ 1 (Measure.pi μ) :=
  (Integrable.fintype_prod fun i => L1.integrable_coeFn (f i)).toL1
    (fun x => ∏ i, f i (x i))

/-- The class of the product has the pointwise product as a representative. -/
theorem coeFn_lpPiProduct (f : ∀ i, Lp ℝ 1 (μ i)) :
    lpPiProduct μ f =ᵐ[Measure.pi μ] fun x => ∏ i, f i (x i) :=
  (Integrable.fintype_prod fun i => L1.integrable_coeFn (f i)).coeFn_toL1

/-- The product of probability densities has integral one and is nonnegative. -/
theorem lpPiProduct_mem (f : ∀ i, Lp ℝ 1 (μ i))
    (hf : ∀ i, 0 ≤ᵐ[μ i] f i ∧ ∫ x, f i x ∂μ i = 1) :
    (0 ≤ᵐ[Measure.pi μ] lpPiProduct μ f) ∧ ∫ x, lpPiProduct μ f x ∂Measure.pi μ = 1 := by
  constructor
  · have h := ae_all_iff.2 fun i => Measure.tendsto_eval_ae_ae ((hf i).1)
    filter_upwards [coeFn_lpPiProduct μ f, h] with x hx hfx
    rw [hx]
    exact prod_nonneg fun i _ => hfx i
  · rw [integral_congr_ae (coeFn_lpPiProduct μ f), integral_fintype_prod_eq_prod]
    simp only [fun i => (hf i).2, prod_const_one]

/-- The `L¹` distance of two products of probability densities is bounded by the sum of
the distances of their factors. -/
theorem norm_lpPiProduct_sub_le (f g : ∀ i, Lp ℝ 1 (μ i))
    (hf : ∀ i, 0 ≤ᵐ[μ i] f i ∧ ∫ x, f i x ∂μ i = 1)
    (hg : ∀ i, 0 ≤ᵐ[μ i] g i ∧ ∫ x, g i x ∂μ i = 1) :
    ‖lpPiProduct μ f - lpPiProduct μ g‖ ≤ ∑ i, ‖f i - g i‖ := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hAbs (u : ∀ i, Lp ℝ 1 (μ i)) (hu : ∀ i, 0 ≤ᵐ[μ i] u i) (i : ι) :
      (fun x => |u i x|) =ᵐ[μ i] u i := (hu i).mono fun x hx => abs_of_nonneg hx
  have hF := ae_all_iff.2 fun i =>
    Measure.tendsto_eval_ae_ae (hAbs f (fun j => (hf j).1) i)
  have hG := ae_all_iff.2 fun i =>
    Measure.tendsto_eval_ae_ae (hAbs g (fun j => (hg j).1) i)
  have hfg : (fun x => |lpPiProduct μ f x - lpPiProduct μ g x|) =ᵐ[Measure.pi μ]
      fun x => |(∏ i, |f i (x i)|) - ∏ i, |g i (x i)|| := by
    filter_upwards [coeFn_lpPiProduct μ f, coeFn_lpPiProduct μ g, hF, hG]
      with x hx hy hxf hxg
    simp only [hx, hy, hxf, hxg]
  rw [norm_sub_eq_integral_abs_sub, integral_congr_ae hfg]
  refine (integral_abs_prod_sub_prod_le_sum (μ := μ)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    (fun i => (L1.integrable_coeFn (f i)).abs) (fun i => (L1.integrable_coeFn (g i)).abs)
    (fun i => (integral_congr_ae (hAbs f (fun j => (hf j).1) i)).trans (hf i).2)
    (fun i => (integral_congr_ae (hAbs g (fun j => (hg j).1) i)).trans (hg i).2)).trans_eq ?_
  refine sum_congr rfl fun i _ => ?_
  rw [norm_sub_eq_integral_abs_sub]
  apply integral_congr_ae
  filter_upwards [(hf i).1, (hg i).1] with x hx hy
  rw [abs_of_nonneg hx, abs_of_nonneg hy]

/-- The tensor product varies continuously on tuples of probability densities. -/
theorem continuousOn_lpPiProduct :
    ContinuousOn (lpPiProduct μ)
      {f | ∀ i, (0 ≤ᵐ[μ i] f i) ∧ ∫ x, f i x ∂μ i = 1} := by
  refine ((lipschitzOnWith_iff_dist_le_mul (K := (Fintype.card ι : ℝ≥0))).2
    (fun f hf g hg => ?_)).continuousOn
  rw [dist_eq_norm]
  refine (norm_lpPiProduct_sub_le μ f g hf hg).trans ((sum_le_sum fun i _ => ?_).trans_eq ?_)
  · rw [← dist_eq_norm]
    exact dist_le_pi_dist f g i
  · simp [nsmul_eq_mul]

end MeasureTheory
