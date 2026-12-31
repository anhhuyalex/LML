/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DominatedFDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.GradientTensorization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Tensorization of an inequality with a derivative

Let `μ i` be probability measures on finite-dimensional normed spaces, and let `α` be a function of
one variable. Suppose that `α (∫ g ∂μ i) ≤ ∫ √(α (g) ^ 2 + ‖g'‖ ^ 2) ∂μ i` for the continuously
differentiable functions `g` on each space with values in `[0, 1]` and with a bounded derivative.
Then the same inequality holds for the product measure, with the Euclidean length of the vector of
the norms of the partial derivatives.

## Main results

* `MeasureTheory.apply_integral_pi_le_of_contDiff`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 10.6 and the proof of Theorem 10.13.
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {E : ι → Type v} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)]

/-- The derivative of an average of functions with values in `[0, 1]` and bounded derivatives. -/
private lemma contDiff_toReal_lintegral_and_eNorm_fderiv_le {V Ω : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] {K : ℝ} {F : Ω → V → ℝ≥0∞}
    (hF : Measurable (uncurry F))
    (hP : ∀ ω, ContDiff ℝ 1 (fun y => (F ω y).toReal) ∧
      (∀ y, ‖fderiv ℝ (fun y => (F ω y).toReal) y‖ ≤ K) ∧ ∀ y, F ω y ≤ 1) :
    (ContDiff ℝ 1 (fun y => (∫⁻ ω, F ω y ∂ν).toReal) ∧
      (∀ y, ‖fderiv ℝ (fun y => (∫⁻ ω, F ω y ∂ν).toReal) y‖ ≤ K) ∧ ∀ y, ∫⁻ ω, F ω y ∂ν ≤ 1) ∧
    ∀ y, ‖fderiv ℝ (fun y => (∫⁻ ω, F ω y ∂ν).toReal) y‖ₑ ≤
      ∫⁻ ω, ‖fderiv ℝ (fun y => (F ω y).toReal) y‖ₑ ∂ν := by
  have hm (y : V) : Measurable fun ω => F ω y := hF.of_uncurry_right
  have hi (y : V) : Integrable (fun ω => (F ω y).toReal) ν :=
    .of_bound (hm y).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (hP ω).2.2 y))
  have ht : (fun y => (∫⁻ ω, F ω y ∂ν).toReal) = fun y => ∫ ω, (F ω y).toReal ∂ν := funext fun y =>
    (integral_toReal (hm y).aemeasurable
      (.of_forall fun ω => ((hP ω).2.2 y).trans_lt ENNReal.one_lt_top)).symm
  have hd : ∀ᵐ ω ∂ν, ContDiff ℝ 1 fun y => (F ω y).toReal := .of_forall fun ω => (hP ω).1
  have hb : ∀ᵐ ω ∂ν, ∀ y, ‖fderiv ℝ (fun y => (F ω y).toReal) y‖ ≤ K :=
    .of_forall fun ω => (hP ω).2.1
  have hC := contDiff_one_integral_of_norm_fderiv_le ℝ hi hd (integrable_const K) hb
  have hD (y : V) := hasFDerivAt_integral_of_norm_fderiv_le ℝ hi
    (hd.mono fun _ h => h.differentiable one_ne_zero) (integrable_const K) hb y
  rw [ht]
  refine ⟨⟨hC, fun y => ?_, fun y => ?_⟩, fun y => ?_⟩
  · rw [(hD y).fderiv]
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun ω => (hP ω).2.1 y)
  · exact (lintegral_mono fun ω => (hP ω).2.2 y).trans_eq (by simp)
  · rw [(hD y).fderiv]
    exact eNorm_integral_le_lintegral_eNorm _

/-- The integral of the Euclidean length of a bounded vector of functions as a Lebesgue
integral. -/
private lemma ofReal_integral_sqrt_sq_add_sum_sq {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (ν : Measure Ω) [IsFiniteMeasure ν] {u : Ω → ℝ} {g : κ → Ω → ℝ} (hu : Measurable u)
    (hg : ∀ i, Measurable (g i)) {B K : ℝ} (huB : ∀ x, |u x| ≤ B) (hgK : ∀ i x, |g i x| ≤ K) :
    ENNReal.ofReal (∫ x, √(u x ^ 2 + ∑ i, g i x ^ 2) ∂ν) =
      ∫⁻ x, ENNReal.ofReal √(u x ^ 2 + ∑ i, g i x ^ 2) ∂ν := by
  refine ofReal_integral_eq_lintegral_ofReal (.of_bound (Measurable.aestronglyMeasurable
    (by fun_prop)) √(B ^ 2 + ∑ _i : κ, K ^ 2) (.of_forall fun x => ?_))
    (.of_forall fun x => Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 ((huB x).trans (le_abs_self B)))
    (Finset.sum_le_sum fun i _ => sq_le_sq.2 ((hgK i x).trans (le_abs_self K))))

/-- **Tensorization of an inequality with a derivative** (Boucheron, Lugosi and Massart, Lemma 10.6
and the proof of Theorem 10.13). Suppose that
`α (∫ g ∂μ i) ≤ ∫ √(α (g) ^ 2 + ‖g'‖ ^ 2) ∂μ i` for all continuously differentiable functions `g`
with values in `[0, 1]` and with a derivative bounded by `K`. Then
`α (∫ f ∂μ) ≤ ∫ √(α (f) ^ 2 + ∑ i, ‖∂ᵢ f‖ ^ 2) ∂μ` for the product measure `μ` and all continuously
differentiable functions `f` with values in `[0, 1]` whose partial derivatives are bounded by `K`.
The derivative in the direction of the coordinate `i` is the composition of the derivative with the
inclusion of the factor `i`. -/
theorem apply_integral_pi_le_of_contDiff {α : ℝ → ℝ} (hαm : Measurable α) (hα : ∀ x, 0 ≤ α x)
    {B : ℝ} (hαB : ∀ x ∈ Icc (0 : ℝ) 1, α x ≤ B) {K : ℝ}
    (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (h1 : ∀ i (g : E i → ℝ), ContDiff ℝ 1 g → (∀ y, g y ∈ Icc (0 : ℝ) 1) →
      (∀ y, ‖fderiv ℝ g y‖ ≤ K) →
        α (∫ y, g y ∂μ i) ≤ ∫ y, √(α (g y) ^ 2 + ‖fderiv ℝ g y‖ ^ 2) ∂μ i)
    {f : (∀ i, E i) → ℝ} (hf : ContDiff ℝ 1 f) (h01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hK : ∀ i x, ‖(fderiv ℝ f x).comp (.single ℝ E i)‖ ≤ K) :
    α (∫ x, f x ∂Measure.pi μ) ≤
      ∫ x, √(α (f x) ^ 2 + ∑ i, ‖(fderiv ℝ f x).comp (.single ℝ E i)‖ ^ 2) ∂Measure.pi μ := by
  have hd (i : ι) (x : ∀ i, E i) (y : E i) : HasFDerivAt (fun y => f (update x i y))
      ((fderiv ℝ f (update x i y)).comp (.single ℝ E i)) y :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp y ((hasFDerivAt_update x y).congr_fderiv (by
      ext v j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]))
  have hfm := hf.continuous.measurable
  have hcont (i : ι) : Continuous fun x => (fderiv ℝ f x).comp (.single ℝ E i) :=
    (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hm (i : ι) : Measurable fun x => ‖(fderiv ℝ f x).comp (.single ℝ E i)‖ :=
    (hcont i).norm.measurable
  have key := apply_lintegral_pi_le (μ := μ) (p := 2) (α := fun z => ENNReal.ofReal (α z.toReal))
    (P := fun i g => ContDiff ℝ 1 (fun y => (g y).toReal) ∧
      (∀ y, ‖fderiv ℝ (fun y => (g y).toReal) y‖ ≤ K) ∧ ∀ y, g y ≤ 1)
    (N := fun i g y => ‖fderiv ℝ (fun y => (g y).toReal) y‖ₑ)
    (f := fun x => ENNReal.ofReal (f x)) one_le_two (by fun_prop) (fun i g hg hP => ?_)
    (fun i Ω _ ν _ F hF hP => contDiff_toReal_lintegral_and_eNorm_fderiv_le ν hF hP)
    (by fun_prop) (fun i x => ?_) (fun i => ?_)
  · rw [← ofReal_integral_eq_lintegral_ofReal (.of_bound hfm.aestronglyMeasurable 1
        (.of_forall fun x => by rw [Real.norm_of_nonneg (h01 x).1]; exact (h01 x).2))
        (.of_forall fun x => (h01 x).1),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (h01 x).1)] at key
    simp only [ENNReal.toReal_ofReal (h01 _).1, (hd _ _ _).fderiv, update_eq_self,
      ← eNorm_norm ((fderiv ℝ f _).comp _), ENNReal.rpow_two_add_sum_enorm_rpow_two (hα _)] at key
    rwa [← ofReal_integral_sqrt_sq_add_sum_sq (Measure.pi μ) (u := fun x => α (f x))
        (hαm.comp hfm) hm
        (fun x => (abs_of_nonneg (hα _)).trans_le (hαB _ (h01 x)))
        (fun i x => (abs_norm _).trans_le (hK i x)),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => Real.sqrt_nonneg _)] at key
  · obtain ⟨hC, hb, hg1⟩ := hP
    have hg01 (y) : (g y).toReal ∈ Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hg1 y)⟩
    have h := h1 i _ hC hg01 hb
    rw [integral_toReal hg.aemeasurable
      (.of_forall fun y => (hg1 y).trans_lt ENNReal.one_lt_top)] at h
    have h2 := ofReal_integral_sqrt_sq_add_sum_sq (κ := Unit) (μ i)
      (g := fun _ y => ‖fderiv ℝ (fun y => (g y).toReal) y‖) (hαm.comp hg.ennreal_toReal)
      (fun _ => (hC.continuous_fderiv one_ne_zero).norm.measurable)
      (fun y => (abs_of_nonneg (hα _)).trans_le (hαB _ (hg01 y)))
      (fun _ y => (abs_norm _).trans_le (hb y))
    simp only [Finset.univ_unique, Finset.sum_singleton, comp_apply] at h2
    refine ((ENNReal.ofReal_le_ofReal h).trans_eq h2).trans_eq (lintegral_congr fun y => ?_)
    simpa using (ENNReal.rpow_two_add_sum_enorm_rpow_two (hα (g y).toReal) ({()} : Finset Unit)
      fun _ => ‖fderiv ℝ (fun y => (g y).toReal) y‖).symm
  · simp only [ENNReal.toReal_ofReal (h01 _).1, (hd _ _ _).fderiv]
    exact ⟨hf.comp (contDiff_update 1 x i), fun y => hK i _, fun y => by simpa using (h01 _).2⟩
  · simp only [ENNReal.toReal_ofReal (h01 _).1, (hd _ _ _).fderiv, update_eq_self]
    exact (hcont i).eNorm.measurable

end MeasureTheory
