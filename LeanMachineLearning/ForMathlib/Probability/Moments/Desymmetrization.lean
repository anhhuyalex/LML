/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConvexIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Desymmetrization

Symmetrization bounds the supremum of a centered empirical process by the supremum of the process
with random signs. This file proves the converse for centered functions: independent centered
terms may be omitted without increasing the expected supremum, so inserting signs costs at most a
factor `2`.

## Main results

* `ProbabilityTheory.integrable_and_integral_comp_iSup_sum_filter_le`: omitting independent centered
  terms does not increase the mean of a convex increasing function of the supremum.
* `ProbabilityTheory.integral_comp_iSup_abs_sum_labelSign_mul_le`: desymmetrization for a convex
  increasing function of the supremum of the absolute values.
* `ProbabilityTheory.integral_iSup_abs_sum_labelSign_mul_le`: inserting signs increases the expected
  supremum of the absolute values by at most a factor `2`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.2(b).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 11.5.
-/

public section

open MeasureTheory TauCeti Finset

namespace ProbabilityTheory

variable {T ι Z : Type*} [Fintype ι] [MeasurableSpace Z] (μ : ι → Measure Z)
  [∀ i, IsProbabilityMeasure (μ i)] [Countable T] [Nonempty T] {h : T → ι → Z → ℝ} {F : ι → Z → ℝ}
  {Φ : ℝ → ℝ}

omit [MeasurableSpace Z] [Countable T] in
/-- A partial sum, bounded by the sum of the envelopes. -/
private theorem abs_sum_le_sum_envelope {z : ι → Z}
    (hz : ∀ i t, |h t i (z i)| ≤ F i (z i)) (s : Finset ι) (t : T) :
    |∑ i ∈ s, h t i (z i)| ≤ ∑ i, F i (z i) :=
  (abs_sum_le_sum_of_abs_le _ fun i _ => hz i t).trans <|
    sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => (abs_nonneg _).trans
      (hz i (Classical.arbitrary T))

omit [MeasurableSpace Z] [Countable T] [Nonempty T] in
/-- A sum over a sample that agrees with the first sample where `δ` holds. -/
private theorem sum_swapCoords_fst (δ : ι → Bool) (t : T) (p : (ι → Z) × (ι → Z)) :
    ∑ i, h t i ((swapCoords δ p).1 i) =
      ∑ i with δ i, h t i (p.1 i) + ∑ i with ¬ δ i, h t i (p.2 i) := by
  rw [← sum_filter_add_sum_filter_not univ fun i => (δ i : Prop)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp [(mem_filter.1 hi).2]
  · simp [(mem_filter.1 hi).2]

/-- The supremum of the partial sums is integrable. -/
private theorem integrable_iSup_sum (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (s : Finset ι) : Integrable (fun z : ι → Z => ⨆ t, ∑ i ∈ s, h t i (z i)) (Measure.pi μ) :=
  integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := hm t; fun_prop))
    (integrable_finsetSum univ fun i _ => integrable_comp_eval (hF i))
    ((Measure.ae_pi_of_ae hb).mono fun _ hz t => abs_sum_le_sum_envelope hz s t)

/-- A function of a sample that agrees with the first sample where `δ` holds. -/
private theorem integrable_comp_swapCoords_fst {g : (ι → Z) → ℝ} (hg : Integrable g (Measure.pi μ))
    (δ : ι → Bool) : Integrable (fun p : (ι → Z) × (ι → Z) => g (swapCoords δ p).1)
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  have h1 := (measurePreserving_swapCoordsEquiv μ δ).integrable_comp_of_integrable
    (hg.comp_fst (Measure.pi μ))
  simpa only [coe_swapCoordsEquiv, Function.comp_def] using h1

/-- The supremum of the partial sums is at most the mean of the supremum of the full sums over the
samples that agree with the given one where `δ` holds. -/
private theorem ae_iSup_sum_filter_le_integral (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (δ : ι → Bool) :
    ∀ᵐ z ∂Measure.pi μ, (⨆ t, ∑ i with δ i, h t i (z i)) ≤
      ∫ w, ⨆ t, ∑ i, h t i ((swapCoords δ (z, w)).1 i) ∂Measure.pi μ := by
  have hall := Measure.ae_pi_of_ae hb
  have hhi (t : T) (i : ι) : Integrable (fun w : ι → Z => h t i (w i)) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := h t i) <|
      (hF i).mono' (hm t i).aestronglyMeasurable
        ((hb i).mono fun _ hx => (Real.norm_eq_abs _).le.trans (hx t))
  filter_upwards [hall, (integrable_comp_swapCoords_fst μ
    (integrable_iSup_sum μ hm hF hb univ) δ).prod_right_ae] with z hz hzi
  refine ciSup_le fun t => ?_
  have h1 : ∑ i with δ i, h t i (z i) =
      ∫ w, ∑ i, h t i ((swapCoords δ (z, w)).1 i) ∂Measure.pi μ := by
    simp only [sum_swapCoords_fst]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hhi t i),
      integral_finsetSum _ fun i _ => hhi t i]
    have h2 (i : ι) : ∫ w, h t i (w i) ∂Measure.pi μ = 0 :=
      (integral_comp_eval (μ := μ) (hm t i).aestronglyMeasurable).trans (h0 t i)
    simp [h2]
  rw [h1]
  refine integral_mono_ae ?_ hzi ?_
  · simp only [sum_swapCoords_fst]
    exact (integrable_const _).add (integrable_finsetSum _ fun i _ => hhi t i)
  · filter_upwards [hall] with w hw
    refine le_ciSup (f := fun t => ∑ i, h t i ((swapCoords δ (z, w)).1 i))
      ⟨∑ i, F i ((swapCoords δ (z, w)).1 i), ?_⟩ t
    rintro _ ⟨s, rfl⟩
    refine (le_abs_self _).trans (abs_sum_le_sum_envelope (fun i t => ?_) univ s)
    cases hδ : δ i <;> simp [hδ, hz i t, hw i t]

/-- **Independent centered terms may be omitted**: if `𝔼 h t i (x i) = 0` for all `t` and `i`, and
`Φ` is convex and increasing, then `𝔼 Φ (⨆ t, ∑ i ∈ {i | δ i}, h t i (x i))` is at most
`𝔼 Φ (⨆ t, ∑ i, h t i (x i))`. -/
theorem integrable_and_integral_comp_iSup_sum_filter_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : Integrable (fun z => Φ (⨆ t, ∑ i, h t i (z i))) (Measure.pi μ)) (δ : ι → Bool) :
    Integrable (fun z => Φ (⨆ t, ∑ i with δ i, h t i (z i))) (Measure.pi μ) ∧
      ∫ z, Φ (⨆ t, ∑ i with δ i, h t i (z i)) ∂Measure.pi μ ≤
        ∫ z, Φ (⨆ t, ∑ i, h t i (z i)) ∂Measure.pi μ := by
  have hΦ : Continuous Φ := continuousOn_univ.1 (hΦc.continuousOn isOpen_univ)
  set P := Measure.pi μ
  set G : (ι → Z) × (ι → Z) → ℝ := fun p => ⨆ t, ∑ i, h t i ((swapCoords δ p).1 i) with hG
  have hint := integrable_iSup_sum μ hm hF hb
  have hGi : Integrable G (P.prod P) := integrable_comp_swapCoords_fst μ (hint univ) δ
  have hΦG : Integrable (fun p => Φ (G p)) (P.prod P) := integrable_comp_swapCoords_fst μ hΦi δ
  have hΦkey : ∀ᵐ z ∂P, Φ (⨆ t, ∑ i with δ i, h t i (z i)) ≤ ∫ w, Φ (G (z, w)) ∂P := by
    filter_upwards [ae_iSup_sum_filter_le_integral μ hm hF hb h0 δ, hGi.prod_right_ae,
      hΦG.prod_right_ae] with z hz hz1 hz2
    exact (hΦm hz).trans (hΦc.map_integral_le hΦ.continuousOn isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hz1 hz2)
  have hi := hΦc.integrable_comp_of_le hΦ (hint _) hΦG.integral_prod_left hΦkey
  refine ⟨hi, ?_⟩
  calc ∫ z, Φ (⨆ t, ∑ i with δ i, h t i (z i)) ∂P ≤ ∫ z, ∫ w, Φ (G (z, w)) ∂P ∂P :=
        integral_mono_ae hi hΦG.integral_prod_left hΦkey
    _ = ∫ p, Φ (G p) ∂P.prod P := (integral_prod _ hΦG).symm
    _ = ∫ p : (ι → Z) × (ι → Z), Φ (⨆ t, ∑ i, h t i (p.1 i)) ∂P.prod P := by
        simpa only [coe_swapCoordsEquiv] using
          (measurePreserving_swapCoordsEquiv μ δ).integral_comp'
            fun p => Φ (⨆ t, ∑ i, h t i (p.1 i))
    _ = ∫ z, Φ (⨆ t, ∑ i, h t i (z i)) ∂P := by
        rw [integral_fun_fst (μ := P) (ν := P) fun z => Φ (⨆ t, ∑ i, h t i (z i))]
        simp [P]

omit [Countable T] [∀ i, IsProbabilityMeasure (μ i)] in
/-- The largest absolute value of a partial sum is the supremum over both signs. -/
private theorem ae_iSup_labelSign_mul_sum_eq
    (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x) (s : Finset ι) :
    ∀ᵐ z ∂Measure.pi μ, ⨆ p : T × Bool, ∑ i ∈ s, labelSign p.2 * h p.1 i (z i) =
      ⨆ t, |∑ i ∈ s, h t i (z i)| := by
  filter_upwards [Measure.ae_pi_of_ae hb] with z hz
  simp only [← mul_sum]
  exact iSup_labelSign_mul_eq_iSup_abs (S := fun t => ∑ i ∈ s, h t i (z i))
    ⟨∑ i ∈ s, F i (z i), Set.forall_mem_range.2 fun t => abs_sum_le_sum_of_abs_le _ fun i _ =>
      hz i t⟩

/-- **Independent centered terms may be omitted**, for a convex increasing function of the supremum
of the absolute values. -/
theorem integrable_and_integral_comp_iSup_abs_sum_filter_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : Integrable (fun z => Φ (⨆ t, |∑ i, h t i (z i)|)) (Measure.pi μ)) (δ : ι → Bool) :
    Integrable (fun z => Φ (⨆ t, |∑ i with δ i, h t i (z i)|)) (Measure.pi μ) ∧
      ∫ z, Φ (⨆ t, |∑ i with δ i, h t i (z i)|) ∂Measure.pi μ ≤
        ∫ z, Φ (⨆ t, |∑ i, h t i (z i)|) ∂Measure.pi μ := by
  have hsup (s : Finset ι) := (ae_iSup_labelSign_mul_sum_eq μ hb s).mono fun _ hz => congrArg Φ hz
  rw [← integral_congr_ae (hsup _), ← integral_congr_ae (hsup _), ← integrable_congr (hsup _)]
  refine integrable_and_integral_comp_iSup_sum_filter_le μ
    (h := fun (p : T × Bool) i x => labelSign p.2 * h p.1 i x)
    (fun p i => (hm p.1 i).const_mul _) hF (fun i => ?_) (fun p i => ?_) hΦc hΦm
    ((integrable_congr (hsup _)).2 hΦi) δ
  · filter_upwards [hb i] with x hx p
    simpa [abs_mul] using hx p.1
  · rw [integral_const_mul, h0, mul_zero]

omit [MeasurableSpace Z] [Countable T] in
/-- Half of a signed sum is the average of two partial sums. -/
private theorem comp_half_iSup_abs_sum_labelSign_mul_le (hΦc : ConvexOn ℝ Set.univ Φ)
    (hΦm : Monotone Φ) (σ : ι → Bool) {z : ι → Z} (hz : ∀ i t, |h t i (z i)| ≤ F i (z i)) :
    Φ (2⁻¹ * ⨆ t, |∑ i, labelSign (σ i) * h t i (z i)|) ≤
      2⁻¹ * Φ (⨆ t, |∑ i with σ i, h t i (z i)|) +
        2⁻¹ * Φ (⨆ t, |∑ i with !σ i, h t i (z i)|) := by
  have hbdd (s : Finset ι) : BddAbove (Set.range fun t => |∑ i ∈ s, h t i (z i)|) :=
    ⟨_, Set.forall_mem_range.2 fun t => abs_sum_le_sum_envelope hz s t⟩
  have hc := hΦc.2 (Set.mem_univ (⨆ t, |∑ i with σ i, h t i (z i)|))
    (Set.mem_univ (⨆ t, |∑ i with !σ i, h t i (z i)|)) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  refine (hΦm ?_).trans hc
  simp only [smul_eq_mul, ← mul_add]
  refine mul_le_mul_of_nonneg_left (ciSup_le fun t => ?_) (by norm_num)
  have h3 : ∑ i, labelSign (σ i) * h t i (z i) =
      ∑ i with σ i, h t i (z i) - ∑ i with !σ i, h t i (z i) := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by cases σ i <;> simp
  rw [h3]
  exact (abs_sub _ _).trans (add_le_add (le_ciSup (hbdd _) t) (le_ciSup (hbdd _) t))

/-- **Desymmetrization** for a convex increasing function `Φ`: for independent centered terms and
signs `σ i`, the mean of `Φ (2⁻¹ * ⨆ t, |∑ i, σ i * h t i (x i)|)` is at most the mean of
`Φ (⨆ t, |∑ i, h t i (x i)|)`. -/
theorem integral_comp_iSup_abs_sum_labelSign_mul_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (hΦc : ConvexOn ℝ Set.univ Φ) (hΦm : Monotone Φ)
    (hΦi : Integrable (fun z => Φ (⨆ t, |∑ i, h t i (z i)|)) (Measure.pi μ)) (σ : ι → Bool) :
    ∫ z, Φ (2⁻¹ * ⨆ t, |∑ i, labelSign (σ i) * h t i (z i)|) ∂Measure.pi μ ≤
      ∫ z, Φ (⨆ t, |∑ i, h t i (z i)|) ∂Measure.pi μ := by
  have hΦ : Continuous Φ := continuousOn_univ.1 (hΦc.continuousOn isOpen_univ)
  have h1 := integrable_and_integral_comp_iSup_abs_sum_filter_le μ hm hF hb h0 hΦc hΦm hΦi σ
  have h2 := integrable_and_integral_comp_iSup_abs_sum_filter_le μ hm hF hb h0 hΦc hΦm hΦi
    fun i => !σ i
  have hle : ∀ᵐ z ∂Measure.pi μ, Φ (2⁻¹ * ⨆ t, |∑ i, labelSign (σ i) * h t i (z i)|) ≤
      2⁻¹ * Φ (⨆ t, |∑ i with σ i, h t i (z i)|) +
        2⁻¹ * Φ (⨆ t, |∑ i with !σ i, h t i (z i)|) :=
    (Measure.ae_pi_of_ae hb).mono fun _ hz =>
      comp_half_iSup_abs_sum_labelSign_mul_le hΦc hΦm σ hz
  have hi := (h1.1.const_mul 2⁻¹).add (h2.1.const_mul 2⁻¹)
  have hsum : Integrable (fun z => 2⁻¹ * ⨆ t, |∑ i, labelSign (σ i) * h t i (z i)|)
      (Measure.pi μ) := by
    refine (integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable
      (by have := hm t; fun_prop)) (integrable_finsetSum univ fun i _ =>
        integrable_comp_eval (hF i)) ?_).const_mul _
    filter_upwards [Measure.ae_pi_of_ae hb] with z hz t
    rw [abs_abs]
    exact abs_sum_le_sum_of_abs_le _ fun i _ => by
      rw [abs_mul, abs_labelSign, one_mul]
      exact hz i t
  refine (integral_mono_ae (hΦc.integrable_comp_of_le hΦ hsum hi hle) hi hle).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (h1.1.const_mul _) (h2.1.const_mul _), integral_const_mul, integral_const_mul]
  linarith [h1.2, h2.2]

/-- **Desymmetrization**: for independent centered terms, inserting signs increases the expected
supremum of the absolute values of the sums by at most a factor `2`. -/
theorem integral_iSup_abs_sum_labelSign_mul_le (hm : ∀ t i, Measurable (h t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hb : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |h t i x| ≤ F i x)
    (h0 : ∀ t i, ∫ x, h t i x ∂μ i = 0) (σ : ι → Bool) :
    ∫ z, ⨆ t, |∑ i, labelSign (σ i) * h t i (z i)| ∂Measure.pi μ ≤
      2 * ∫ z, ⨆ t, |∑ i, h t i (z i)| ∂Measure.pi μ := by
  have hi : Integrable (fun z => ⨆ t, |∑ i, h t i (z i)|) (Measure.pi μ) := by
    refine integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable
      (by have := hm t; fun_prop)) (integrable_finsetSum univ fun i _ =>
        integrable_comp_eval (hF i)) ?_
    filter_upwards [Measure.ae_pi_of_ae hb] with z hz t
    rw [abs_abs]
    exact abs_sum_le_sum_envelope hz univ t
  have h1 := integral_comp_iSup_abs_sum_labelSign_mul_le μ hm hF hb h0
    (convexOn_id convex_univ) monotone_id hi σ
  simp only [id] at h1
  rw [integral_const_mul] at h1
  linarith

end ProbabilityTheory
