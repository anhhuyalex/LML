/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpDensityProductAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProbabilityDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.ProductDensityL1
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMarginal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi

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
  (Integrable.fintype_prod_dep fun i => L1.integrable_coeFn (f i)).toL1
    (fun x => ∏ i, f i (x i))

/-- The class of the product has the pointwise product as a representative. -/
theorem coeFn_lpPiProduct (f : ∀ i, Lp ℝ 1 (μ i)) :
    lpPiProduct μ f =ᵐ[Measure.pi μ] fun x => ∏ i, f i (x i) :=
  (Integrable.fintype_prod_dep fun i => L1.integrable_coeFn (f i)).coeFn_toL1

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
      fun x => |(∏ i, |f i (x i)|) - (∏ i, |g i (x i)|)| := by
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

/-- The `L¹` distance from the class of an integrable function `F` to a tensor product is the
integral of `|F(x) - ∏ᵢ fᵢ(xᵢ)|`. -/
theorem edist_toL1_lpPiProduct {F : (∀ i, α i) → ℝ} (hF : Integrable F (Measure.pi μ))
    (f : ∀ i, Lp ℝ 1 (μ i)) :
    edist (hF.toL1 F) (lpPiProduct μ f) =
      ENNReal.ofReal (∫ x, |F x - ∏ i, f i (x i)| ∂Measure.pi μ) := by
  rw [edist_dist, dist_eq_norm, norm_sub_eq_integral_abs_sub]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toL1, coeFn_lpPiProduct μ f] with x hx hy
  rw [hx, hy]

/-- The tensor product varies continuously on tuples of probability densities. -/
theorem continuousOn_lpPiProduct :
    ContinuousOn (lpPiProduct μ)
      {f | ∀ i, (0 ≤ᵐ[μ i] f i) ∧ ∫ x, f i x ∂μ i = 1} := by
  apply LipschitzOnWith.continuousOn (K := (Fintype.card ι : ℝ≥0))
  apply lipschitzOnWith_iff_dist_le_mul.2
  intro f hf g hg
  rw [dist_eq_norm]
  calc
    _ ≤ ∑ i, ‖f i - g i‖ := norm_lpPiProduct_sub_le μ f g hf hg
    _ ≤ ∑ _i : ι, dist f g := sum_le_sum fun i _ => by
      rw [← dist_eq_norm]
      exact dist_le_pi_dist f g i
    _ = _ := by simp [nsmul_eq_mul]

/-- The tensor product of a measurable family of tuples of probability densities is
measurable. -/
theorem measurable_lpPiProduct_comp {Ω : Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (Lp ℝ 1 (μ i))] [∀ i, BorelSpace (Lp ℝ 1 (μ i))]
    [∀ i, SecondCountableTopology (Lp ℝ 1 (μ i))]
    [MeasurableSpace (Lp ℝ 1 (Measure.pi μ))] [BorelSpace (Lp ℝ 1 (Measure.pi μ))]
    {M : Ω → ∀ i, Lp ℝ 1 (μ i)} (hM : Measurable M)
    (hMmem : ∀ ω i, 0 ≤ᵐ[μ i] M ω i ∧ ∫ x, M ω i x ∂μ i = 1) :
    Measurable fun ω => lpPiProduct μ (M ω) :=
  (continuousOn_iff_continuous_domRestrict.1 (continuousOn_lpPiProduct μ)).measurable.comp
    (hM.subtype_mk (h := hMmem))

/-- Lift a coupling of marginal density vectors to the original experiment, then add the
error between the joint density and the product of its marginals. The bound applies to any
measurable family of joint densities and any finite family of coordinate measures. -/
theorem exists_coupling_lpPiProduct_le_add {Ω : Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (Lp ℝ 1 (μ i))] [∀ i, BorelSpace (Lp ℝ 1 (μ i))]
    [∀ i, SecondCountableTopology (Lp ℝ 1 (μ i))]
    [MeasurableSpace (Lp ℝ 1 (Measure.pi μ))] [BorelSpace (Lp ℝ 1 (Measure.pi μ))]
    [SecondCountableTopology (Lp ℝ 1 (Measure.pi μ))]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Lp ℝ 1 (Measure.pi μ)} (hD : Measurable D)
    {M : Ω → ∀ i, Lp ℝ 1 (μ i)} (hM : Measurable M)
    (hMmem : ∀ ω i, 0 ≤ᵐ[μ i] M ω i ∧ ∫ x, M ω i x ∂μ i = 1)
    {Q : Measure (∀ i, Lp ℝ 1 (μ i))}
    (hQ : ∀ᵐ f ∂Q, ∀ i, 0 ≤ᵐ[μ i] f i ∧ ∫ x, f i x ∂μ i = 1)
    {κ : Measure ((∀ i, Lp ℝ 1 (μ i)) × (∀ i, Lp ℝ 1 (μ i)))}
    (hκ1 : κ.fst = P.map M) (hκ2 : κ.snd = Q) :
    ∃ ρ : Measure (Ω × (∀ i, Lp ℝ 1 (μ i))), ρ.fst = P ∧ ρ.snd = Q ∧
      (∫⁻ z, edist (D z.1) (lpPiProduct μ z.2) ∂ρ) ≤
        (∫⁻ ω, edist (D ω) (lpPiProduct μ (M ω)) ∂P) +
          ∫⁻ z, ∑ i, edist (z.1 i) (z.2 i) ∂κ := by
  obtain ⟨ρ, hρ1, hρκ⟩ := exists_coupling_lift_fst hM hκ1
  have hρ2 : ρ.snd = Q := by
    rw [← hκ2, ← hρκ, Measure.snd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
    rfl
  let C : Set (∀ i, Lp ℝ 1 (μ i)) := {f | ∀ i, 0 ≤ᵐ[μ i] f i ∧ ∫ x, f i x ∂μ i = 1}
  have hCm : MeasurableSet C := by
    rw [show C = ⋂ i, (fun f : ∀ i, Lp ℝ 1 (μ i) => f i) ⁻¹'
        {g : Lp ℝ 1 (μ i) | 0 ≤ᵐ[μ i] g ∧ ∫ x, g x ∂μ i = 1} by ext f; simp [C]]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_setOf_ae_nonneg_integral_eq_one (μ i)).preimage (measurable_pi_apply i)
  have hY : ∀ᵐ z ∂ρ, z.2 ∈ C := by
    refine (ae_map_iff measurable_snd.aemeasurable hCm).1 ?_
    rw [← Measure.snd, hρ2]
    exact hQ
  have hprod := measurable_lpPiProduct_comp μ hM hMmem
  have hcost : Measurable fun ω => edist (D ω) (lpPiProduct μ (M ω)) :=
    measurable_edist.comp (hD.prodMk hprod)
  have hsum : Measurable fun z : (∀ i, Lp ℝ 1 (μ i)) × (∀ i, Lp ℝ 1 (μ i)) =>
      ∑ i, edist (z.1 i) (z.2 i) := by
    exact Finset.measurable_sum _ fun i _ => measurable_edist.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨ρ, hρ1, hρ2, ?_⟩
  calc
    _ ≤ ∫⁻ z, edist (D z.1) (lpPiProduct μ (M z.1)) +
          (∑ i, edist (M z.1 i) (z.2 i)) ∂ρ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hY] with z hz
      refine (edist_triangle _ (lpPiProduct μ (M z.1)) _).trans (add_le_add le_rfl ?_)
      simp only [edist_dist, dist_eq_norm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_lpPiProduct_sub_le μ _ _ (hMmem z.1) hz)
    _ = _ := by
      have hcostρ : Measurable fun z : Ω × (∀ i, Lp ℝ 1 (μ i)) =>
          edist (D z.1) (lpPiProduct μ (M z.1)) := hcost.comp measurable_fst
      have h₁ := lintegral_map (μ := ρ) hcost measurable_fst
      have h₂ := lintegral_map (μ := ρ) hsum (hM.comp measurable_fst |>.prodMk measurable_snd)
      rw [← Measure.fst, hρ1] at h₁
      change (∫⁻ z, ∑ i, edist (z.1 i) (z.2 i)
        ∂ρ.map (fun p => (M p.1, p.2))) = _ at h₂
      rw [hρκ] at h₂
      rw [lintegral_add_left hcostρ]
      exact congrArg₂ (· + ·) h₁.symm h₂.symm

end MeasureTheory
