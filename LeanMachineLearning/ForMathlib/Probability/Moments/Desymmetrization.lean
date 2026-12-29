/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup

/-!
# Desymmetrization

Symmetrization bounds the supremum of a centered empirical process by the supremum of the process
with random signs. This file proves the converse for centered functions: independent centered
terms may be omitted without increasing the expected supremum, so inserting signs costs at most a
factor `2`.

## Main results

* `ProbabilityTheory.integral_iSup_sum_filter_le`: omitting independent centered terms does not
  increase the expected supremum.
* `ProbabilityTheory.integral_iSup_abs_sum_labelSign_mul_le`: inserting signs increases the expected
  supremum of the absolute values by at most a factor `2`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.2(b).
-/

public section

open MeasureTheory TauCeti Finset

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] [MeasurableSpace Z] (μ : ι → Measure Z)
  [∀ i, IsProbabilityMeasure (μ i)] [Countable T] [Nonempty T] {h : T → ι → Z → ℝ} {F : ι → Z → ℝ}

/-- **Independent centered terms may be omitted**: if `𝔼 h t i (x i) = 0` for all `t` and `i`, then
`𝔼 ⨆ t, ∑ i ∈ {i | δ i}, h t i (x i) ≤ 𝔼 ⨆ t, ∑ i, h t i (x i)`. -/
theorem integral_iSup_sum_filter_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (δ : ι → Bool) :
    ∫ z, ⨆ t, ∑ i with δ i, h t i (z i) ∂Measure.pi μ ≤
      ∫ z, ⨆ t, ∑ i, h t i (z i) ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hall : ∀ᵐ z ∂P, ∀ i t, |h t i (z i)| ≤ F i (z i) :=
    Filter.eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hb i)
  have hFi : Integrable (fun z : ι → Z => ∑ i, F i (z i)) P :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval (hF i)
  have hle (s : Finset ι) {z : ι → Z} (hz : ∀ i t, |h t i (z i)| ≤ F i (z i)) (t : T) :
      |∑ i ∈ s, h t i (z i)| ≤ ∑ i, F i (z i) :=
    (abs_sum_le_sum_of_abs_le _ fun i _ => hz i t).trans <|
      sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => (abs_nonneg _).trans
        (hz i (Classical.arbitrary T))
  have hint (s : Finset ι) : Integrable (fun z : ι → Z => ⨆ t, ∑ i ∈ s, h t i (z i)) P :=
    integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hm t; fun_prop)) hFi
      (hall.mono fun _ hz t => hle s hz t)
  have hhi (t : T) (i : ι) : Integrable (fun w : ι → Z => h t i (w i)) P :=
    integrable_comp_eval (μ := μ) (i := i) (f := h t i) <|
      (hF i).mono' (hm t i).aestronglyMeasurable
        ((hb i).mono fun _ hx => (Real.norm_eq_abs _).le.trans (hx t))
  -- a sample that agrees with the first sample where `δ` holds
  set G : (ι → Z) × (ι → Z) → ℝ := fun p => ⨆ t, ∑ i, h t i ((swapCoords δ p).1 i) with hG
  have hGi : Integrable G (P.prod P) := by
    have h1 := (measurePreserving_swapCoordsEquiv μ δ).integrable_comp_of_integrable
      ((hint univ).comp_fst P)
    simpa only [coe_swapCoordsEquiv, Function.comp_def] using h1
  have hsplit (t : T) (p : (ι → Z) × (ι → Z)) : ∑ i, h t i ((swapCoords δ p).1 i) =
      ∑ i with δ i, h t i (p.1 i) + ∑ i with ¬ δ i, h t i (p.2 i) := by
    rw [← sum_filter_add_sum_filter_not univ fun i => (δ i : Prop)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
    · simp [(mem_filter.1 hi).2]
    · simp [(mem_filter.1 hi).2]
  have hkey : ∀ᵐ z ∂P, (⨆ t, ∑ i with δ i, h t i (z i)) ≤ ∫ w, G (z, w) ∂P := by
    filter_upwards [hall, hGi.prod_right_ae] with z hz hzi
    refine ciSup_le fun t => ?_
    have h1 : ∑ i with δ i, h t i (z i) = ∫ w, ∑ i, h t i ((swapCoords δ (z, w)).1 i) ∂P := by
      simp only [hsplit]
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hhi t i),
        integral_finsetSum _ fun i _ => hhi t i]
      have h2 (i : ι) : ∫ w, h t i (w i) ∂P = 0 :=
        (integral_comp_eval (μ := μ) (hm t i).aestronglyMeasurable).trans (h0 t i)
      simp [h2]
    rw [h1]
    refine integral_mono_ae ?_ hzi ?_
    · simp only [hsplit]
      exact (integrable_const _).add (integrable_finsetSum _ fun i _ => hhi t i)
    · filter_upwards [hall] with w hw
      refine le_ciSup (f := fun t => ∑ i, h t i ((swapCoords δ (z, w)).1 i))
        ⟨∑ i, F i ((swapCoords δ (z, w)).1 i), ?_⟩ t
      rintro _ ⟨s, rfl⟩
      refine (le_abs_self _).trans (hle univ (fun i t => ?_) s)
      cases hδ : δ i <;> simp [hδ, hz i t, hw i t]
  calc ∫ z, ⨆ t, ∑ i with δ i, h t i (z i) ∂P ≤ ∫ z, ∫ w, G (z, w) ∂P ∂P :=
        integral_mono_ae (hint _) hGi.integral_prod_left hkey
    _ = ∫ p, G p ∂P.prod P := (integral_prod _ hGi).symm
    _ = ∫ p : (ι → Z) × (ι → Z), ⨆ t, ∑ i, h t i (p.1 i) ∂P.prod P := by
        simpa only [coe_swapCoordsEquiv] using
          (measurePreserving_swapCoordsEquiv μ δ).integral_comp'
            fun p => ⨆ t, ∑ i, h t i (p.1 i)
    _ = ∫ z, ⨆ t, ∑ i, h t i (z i) ∂P := by
        rw [integral_fun_fst (μ := P) (ν := P) fun z => ⨆ t, ∑ i, h t i (z i)]
        simp [P]

/-- **Independent centered terms may be omitted**, for the supremum of the absolute values. -/
theorem integral_iSup_abs_sum_filter_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (δ : ι → Bool) :
    ∫ z, ⨆ t, |∑ i with δ i, h t i (z i)| ∂Measure.pi μ ≤
      ∫ z, ⨆ t, |∑ i, h t i (z i)| ∂Measure.pi μ := by
  have hall : ∀ᵐ z ∂Measure.pi μ, ∀ i t, |h t i (z i)| ≤ F i (z i) :=
    Filter.eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hb i)
  have hsup (s : Finset ι) : ∀ᵐ z ∂Measure.pi μ, ⨆ p : T × Bool, ∑ i ∈ s,
      labelSign p.2 * h p.1 i (z i) = ⨆ t, |∑ i ∈ s, h t i (z i)| := by
    filter_upwards [hall] with z hz
    simp only [← mul_sum]
    refine iSup_labelSign_mul_eq_iSup_abs (S := fun t => ∑ i ∈ s, h t i (z i))
      ⟨∑ i ∈ s, F i (z i), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact abs_sum_le_sum_of_abs_le _ fun i _ => hz i t
  rw [← integral_congr_ae (hsup _), ← integral_congr_ae (hsup _)]
  refine integral_iSup_sum_filter_le μ (h := fun (p : T × Bool) i x => labelSign p.2 * h p.1 i x)
    (fun p i => (hm p.1 i).const_mul _) hF (fun i => ?_) (fun p i => ?_) δ
  · filter_upwards [hb i] with x hx p
    simpa [abs_mul] using hx p.1
  · rw [integral_const_mul, h0, mul_zero]

/-- **Desymmetrization**: for independent centered terms, inserting signs increases the expected
supremum of the absolute values of the sums by at most a factor `2`. -/
theorem integral_iSup_abs_sum_labelSign_mul_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (σ : ι → Bool) :
    ∫ z, ⨆ t, |∑ i, labelSign (σ i) * h t i (z i)| ∂Measure.pi μ ≤
      2 * ∫ z, ⨆ t, |∑ i, h t i (z i)| ∂Measure.pi μ := by
  have hall : ∀ᵐ z ∂Measure.pi μ, ∀ i t, |h t i (z i)| ≤ F i (z i) :=
    Filter.eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hb i)
  have hFi : Integrable (fun z : ι → Z => ∑ i, F i (z i)) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval (hF i)
  have hle (s : Finset ι) {z : ι → Z} (hz : ∀ i t, |h t i (z i)| ≤ F i (z i)) (t : T) :
      |∑ i ∈ s, h t i (z i)| ≤ ∑ i, F i (z i) :=
    (abs_sum_le_sum_of_abs_le _ fun i _ => hz i t).trans <|
      sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => (abs_nonneg _).trans
        (hz i (Classical.arbitrary T))
  have hint (s : Finset ι) :
      Integrable (fun z : ι → Z => ⨆ t, |∑ i ∈ s, h t i (z i)|) (Measure.pi μ) :=
    integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hm t; fun_prop)) hFi
      (hall.mono fun _ hz t => (abs_abs _).trans_le (hle s hz t))
  have h1 := integral_iSup_abs_sum_filter_le μ hm hF hb h0 σ
  have h2 := integral_iSup_abs_sum_filter_le μ hm hF hb h0 fun i => !σ i
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (two_mul _).symm)
  rw [← integral_add (hint _) (hint _)]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => Real.iSup_nonneg fun t => abs_nonneg _)
    ((hint _).add (hint _)) ?_
  filter_upwards [hall] with z hz
  refine ciSup_le fun t => ?_
  have hb (s : Finset ι) : BddAbove (Set.range fun t => |∑ i ∈ s, h t i (z i)|) :=
    ⟨∑ i, F i (z i), by rintro _ ⟨t, rfl⟩; exact hle s hz t⟩
  have h3 : ∑ i, labelSign (σ i) * h t i (z i) =
      ∑ i with σ i, h t i (z i) - ∑ i with !σ i, h t i (z i) := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by cases σ i <;> simp
  rw [h3]
  exact (abs_sub _ _).trans (add_le_add (le_ciSup (hb _) t) (le_ciSup (hb _) t))

end ProbabilityTheory
