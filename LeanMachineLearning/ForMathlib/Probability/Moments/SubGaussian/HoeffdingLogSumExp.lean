/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.RatioExpTilt
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax

/-!
# Sub-Gaussian log-sum-exp of sums of independent bounded coordinates

For i.i.d. bounded coordinates, a sum of single-coordinate functions is sub-Gaussian (Hoeffding),
and the expected log-sum-exp of finitely many such sums is bounded by the largest mean up to a
`log |κ| / t` term and a fluctuation term.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_sum_comp_pi`: Hoeffding for a sum over the coordinates of a
  product measure.
* `ProbabilityTheory.integral_log_sum_exp_sum_comp_le`: the expected log-sum-exp bound.
* `ProbabilityTheory.integrable_log_sum_exp_sum_comp`: integrability of that log-sum-exp.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal

namespace ProbabilityTheory

/-- **Sums of independent bounded coordinates are sub-Gaussian (Hoeffding).** -/
theorem hasSubgaussianMGF_sum_comp_pi {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {ψ : X → ℝ} (hψ : AEMeasurable ψ μ) {lo hi : ℝ}
    (hb : ∀ᵐ x ∂μ, ψ x ∈ Icc lo hi) :
    HasSubgaussianMGF (fun x : ι → X => ∑ i, ψ (x i) - Fintype.card ι * ∫ y, ψ y ∂μ)
      (Fintype.card ι * (‖hi - lo‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
  set m := ∫ y, ψ y ∂μ with hm
  have hind := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => ψ) (fun _ => hψ)).comp
    (fun _ y => y - m) fun _ => by fun_prop
  have hmean (i : ι) : ∫ x, ψ (x i) ∂Measure.pi (fun _ : ι => μ) = m :=
    (measurePreserving_eval (fun _ : ι => μ) i).integral_comp_of_aestronglyMeasurable
      (g := ψ) hψ.aestronglyMeasurable
  have hsub (i : ι) : HasSubgaussianMGF (fun x : ι → X => ψ (x i) - m)
      ((‖hi - lo‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : ι => μ)
      (X := fun x : ι → X => ψ (x i))
      (hψ.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving)
      ((measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hb)
    simpa only [hmean i] using h
  have := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind
    (c := fun _ => (‖hi - lo‖₊ / 2) ^ 2) fun i _ => hsub i
  simpa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this

/-- **Expected log-sum-exp of sums of bounded coordinates.** For finitely many bounded
single-coordinate functions `ψ b`, `∫ log ∑_b exp (∑_i ψ b (x i) + d b)` over the product measure
is at most the largest mean `B`, up to `log |κ| / t` and a Hoeffding fluctuation term. -/
theorem integral_log_sum_exp_sum_comp_le {ι κ X : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {ψ : κ → X → ℝ}
    (hψ : ∀ b, Measurable (ψ b))
    {lo hi : ℝ} (hb : ∀ b, ∀ᵐ x ∂μ, ψ b x ∈ Icc lo hi) (d : κ → ℝ) {B : ℝ}
    (hB : ∀ b, Fintype.card ι * ∫ y, ψ b y ∂μ + d b ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : ι → X, Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)) ∂Measure.pi (fun _ : ι => μ) ≤
      B + (Real.log (Fintype.card κ) / t +
        ((Fintype.card ι : ℝ≥0) * (‖hi - lo‖₊ / 2) ^ 2 : ℝ≥0) * t / 2) := by
  have hint (b : κ) (i : ι) : Integrable (fun x : ι → X => ψ b (x i))
      (Measure.pi fun _ : ι => μ) :=
    Integrable.of_mem_Icc lo hi ((hψ b).comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae (hb b))
  have hmean (b : κ) : ∫ x : ι → X, (∑ i, ψ b (x i) + d b) ∂Measure.pi (fun _ : ι => μ) =
      Fintype.card ι * ∫ y, ψ b y ∂μ + d b := by
    rw [integral_add (integrable_finsetSum _ fun i _ => hint b i) (integrable_const _),
      integral_finsetSum _ fun i _ => hint b i, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    congr 1
    rw [Finset.sum_congr rfl fun i _ =>
      (measurePreserving_eval (fun _ : ι => μ) i).integral_comp_of_aestronglyMeasurable
        (g := ψ b) (hψ b).aestronglyMeasurable]
    simp
  refine integral_log_sum_exp_le_of_hasSubgaussianMGF_sub_integral
    (Y := fun (b : κ) (x : ι → X) => ∑ i, ψ b (x i) + d b) (fun b => ?_) (fun b => ?_) ht0 ht1
  · refine
      (hasSubgaussianMGF_sum_comp_pi μ (hψ b).aemeasurable (hb b)).congr (ae_of_all _ fun x => ?_)
    simp only [hmean b]
    ring
  · rw [hmean b]
    exact hB b

/-- **Integrability of the log-sum-exp of sums of bounded coordinates.** If each `ψ b` is
integrable, then `x ↦ log ∑_b exp (∑_i ψ b (x i) + d b)` is integrable for the
product measure. -/
theorem integrable_log_sum_exp_sum_comp {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {ψ : κ → X → ℝ}
    (hψ : ∀ b, Integrable (ψ b) μ) (d : κ → ℝ) :
    Integrable (fun x : ι → X => Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)))
      (Measure.pi fun _ : ι => μ) := by
  cases isEmpty_or_nonempty κ
  · simp
  exact integrable_log_sum_exp fun b => (integrable_sum_comp_eval fun _ => hψ b).add
    (integrable_const _)

/-- **Expected log-sum-exp of sums of coordinates bounded in absolute value.** If `|ψ b| ≤ M`
almost everywhere, the Hoeffding fluctuation term of `integral_log_sum_exp_sum_comp_le` is
`|ι| M² t / 2`. -/
theorem integral_log_sum_exp_sum_comp_le_of_abs_le {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {ψ : κ → X → ℝ}
    (hψ : ∀ b, Measurable (ψ b)) {M : ℝ} (hb : ∀ b, ∀ᵐ x ∂μ, |ψ b x| ≤ M) (d : κ → ℝ) {B : ℝ}
    (hB : ∀ b, Fintype.card ι * ∫ y, ψ b y ∂μ + d b ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : ι → X, Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)) ∂Measure.pi (fun _ : ι => μ) ≤
      B + (Real.log (Fintype.card κ) / t + Fintype.card ι * M ^ 2 * t / 2) := by
  obtain ⟨b₀⟩ := ‹Nonempty κ›
  have hM0 := TauCeti.nonneg_of_ae_abs_le (hb b₀)
  have h := integral_log_sum_exp_sum_comp_le (ι := ι) μ hψ (lo := -M) (hi := M)
    (fun b => (hb b).mono fun x hx => abs_le.1 hx) d hB ht0 ht1
  have hnn : (‖M - (-M)‖₊ / 2 : ℝ≥0) = M.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal M hM0, sub_neg_eq_add,
      ← two_mul, abs_of_nonneg (by positivity)]
    simp
  rw [hnn] at h
  have hreal : ((Fintype.card ι : ℝ≥0) * M.toNNReal ^ 2 : ℝ≥0) * t / 2 =
      Fintype.card ι * M ^ 2 * t / 2 := by
    push_cast
    rw [Real.coe_toNNReal M hM0]
  rwa [hreal] at h

end ProbabilityTheory
