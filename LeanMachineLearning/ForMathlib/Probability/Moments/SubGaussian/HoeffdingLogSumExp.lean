/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.LogSumExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry

/-!
# Sub-Gaussian log-sum-exp of sums of independent bounded coordinates

For i.i.d. bounded coordinates, a sum of single-coordinate functions is sub-Gaussian (Hoeffding),
and the expected log-sum-exp of finitely many such sums is bounded by the largest mean up to a
`log |κ| / t` term and a fluctuation term.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_sum_comp_pi`: Hoeffding for a sum over the coordinates of a
  product measure.
* `ProbabilityTheory.integral_log_sum_exp_sum_comp_le`: the expected log-sum-exp bound.

## References

Krzakala and Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal

namespace ProbabilityTheory

/-- **Sums of independent bounded coordinates are sub-Gaussian (Hoeffding).** -/
theorem hasSubgaussianMGF_sum_comp_pi {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {ψ : ℝ → ℝ} (hψ : Measurable ψ) {lo hi : ℝ}
    (hb : ∀ᵐ x ∂μ, ψ x ∈ Icc lo hi) :
    HasSubgaussianMGF (fun x : ι → ℝ => ∑ i, ψ (x i) - Fintype.card ι * ∫ y, ψ y ∂μ)
      (Fintype.card ι * (‖hi - lo‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
  set m := ∫ y, ψ y ∂μ with hm
  have hind := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ => ψ)
    (fun _ => hψ.aemeasurable)).comp (fun _ y => y - m) fun _ => by fun_prop
  have hmean (i : ι) : ∫ x, ψ (x i) ∂Measure.pi (fun _ : ι => μ) = m :=
    (measurePreserving_eval (fun _ : ι => μ) i).integral_comp_of_aestronglyMeasurable
      (g := ψ) hψ.aestronglyMeasurable
  have hsub (i : ι) : HasSubgaussianMGF (fun x : ι → ℝ => ψ (x i) - m)
      ((‖hi - lo‖₊ / 2) ^ 2) (Measure.pi fun _ : ι => μ) := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Measure.pi fun _ : ι => μ)
      (X := fun x : ι → ℝ => ψ (x i)) (hψ.comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae hb)
    simpa only [hmean i] using h
  have := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hind
    (c := fun _ => (‖hi - lo‖₊ / 2) ^ 2) fun i _ => hsub i
  simpa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this

/-- **Expected log-sum-exp of sums of bounded coordinates.** For finitely many bounded
single-coordinate functions `ψ b`, `∫ log ∑_b exp (∑_i ψ b (x i) + d b)` over the product measure
is at most the largest mean `B`, up to `log |κ| / t` and a Hoeffding fluctuation term. -/
theorem integral_log_sum_exp_sum_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {ψ : κ → ℝ → ℝ} (hψ : ∀ b, Measurable (ψ b))
    {lo hi : ℝ} (hb : ∀ b, ∀ᵐ x ∂μ, ψ b x ∈ Icc lo hi) (d : κ → ℝ) {B : ℝ}
    (hB : ∀ b, Fintype.card ι * ∫ y, ψ b y ∂μ + d b ≤ B) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x : ι → ℝ, Real.log (∑ b, Real.exp (∑ i, ψ b (x i) + d b)) ∂Measure.pi (fun _ : ι => μ) ≤
      B + (Real.log (Fintype.card κ) / t +
        ((Fintype.card ι : ℝ≥0) * (‖hi - lo‖₊ / 2) ^ 2 : ℝ≥0) * t / 2) := by
  have hint (b : κ) (i : ι) : Integrable (fun x : ι → ℝ => ψ b (x i))
      (Measure.pi fun _ : ι => μ) :=
    Integrable.of_mem_Icc lo hi ((hψ b).comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae (hb b))
  have hmean (b : κ) : ∫ x : ι → ℝ, (∑ i, ψ b (x i) + d b) ∂Measure.pi (fun _ : ι => μ) =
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
    (Y := fun (b : κ) (x : ι → ℝ) => ∑ i, ψ b (x i) + d b) (fun b => ?_) (fun b => ?_) ht0 ht1
  · refine (hasSubgaussianMGF_sum_comp_pi μ (hψ b) (hb b)).congr (ae_of_all _ fun x => ?_)
    simp only [hmean b]
    ring
  · rw [hmean b]
    exact hB b

end ProbabilityTheory
