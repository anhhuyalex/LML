/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The mean free energy as a function of the energy in the mean

Let `g s` be random points with the same law `κ` for all `s`, and let `u` be a function with values
in `[-C, C]`. The mean free energy is `𝔼 log ∫ exp (u (g s)) dν(s)`. It is a Lipschitz function of
`u` for the norm of `L¹(κ)`, with a constant that depends only on `C`.

## Main results

* `MeasureTheory.abs_integral_log_integral_exp_comp_sub_le`: the Lipschitz bound.
* `MeasureTheory.tendsto_integral_log_integral_exp_comp_of_tendsto_integral_abs_sub`: convergent
  energies give the same limit of the mean free energies.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Topology

/-- **Uniformly bounded energies in the mean.** Let `g s` have the law `κ` at every point `s`. The
mean free energies of `u (g s)` and `v (g s)` differ by at most `exp (2 C)` times the `L¹` distance
of `u` and `v`. -/
theorem MeasureTheory.abs_integral_log_integral_exp_comp_sub_le {S Ω E : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E] {ν : Measure S}
    [IsProbabilityMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P] {κ : Measure E}
    {g : S → Ω → E} (hg : Measurable (uncurry g)) (hκ : ∀ s, MeasurePreserving (g s) P κ)
    {u v : E → ℝ} (hu : Measurable u) (hv : Measurable v) {C : ℝ} (huC : ∀ x, |u x| ≤ C)
    (hvC : ∀ x, |v x| ≤ C) :
    |∫ ω, Real.log (∫ s, Real.exp (u (g s ω)) ∂ν) ∂P -
      ∫ ω, Real.log (∫ s, Real.exp (v (g s ω)) ∂ν) ∂P| ≤
        Real.exp (2 * C) * ∫ x, |u x - v x| ∂κ := by
  have hI {w : E → ℝ} (hw : Measurable w) (hwC : ∀ x, |w x| ≤ C) :
      Integrable (fun ω => Real.log (∫ s, Real.exp (w (g s ω)) ∂ν)) P := by
    have hm := measurable_log_integral_exp_of_measurable_measure (G := fun _ : Unit => ν)
      (u := fun s ω => w (g s ω)) measurable_const (hw.comp hg)
    exact .of_bound (hm.comp (measurable_prodMk_left (x := ()))).aestronglyMeasurable C
      (ae_of_all _ fun ω => abs_log_integral_exp_le_of_ae_abs_le (by fun_prop)
        (ae_of_all _ fun s => hwC _))
  have hd : Integrable (fun p : Ω × S => |u (g p.2 p.1) - v (g p.2 p.1)|) (P.prod ν) :=
    .of_bound (by fun_prop) (C + C) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (huC _) (hvC _)))
  rw [← integral_sub (hI hu huC) (hI hv hvC), ← Real.norm_eq_abs]
  calc ‖∫ ω, (Real.log (∫ s, Real.exp (u (g s ω)) ∂ν) - Real.log (∫ s, Real.exp (v (g s ω)) ∂ν)) ∂P‖
      ≤ ∫ ω, Real.exp (2 * C) * ∫ s, |u (g s ω) - v (g s ω)| ∂ν ∂P :=
        norm_integral_le_of_norm_le (hd.integral_prod_left.const_mul (Real.exp (2 * C)))
          (ae_of_all _ fun ω => abs_log_integral_exp_sub_le_exp_mul_integral_abs_sub
            (f := fun s => u (g s ω)) (g := fun s => v (g s ω))
            (hu.comp hg.of_uncurry_right).aemeasurable (hv.comp hg.of_uncurry_right).aemeasurable
            (ae_of_all _ fun s => huC _) (ae_of_all _ fun s => hvC _))
    _ = Real.exp (2 * C) * ∫ x, |u x - v x| ∂κ := by
        rw [integral_const_mul, integral_integral_swap hd]
        simp only [fun s => (hκ s).integral_comp_of_aestronglyMeasurable
          (g := fun x => |u x - v x|) (by fun_prop), integral_const, probReal_univ, one_smul]

/-- **A convergent sequence of energies.** Let `g i s` have the law `κ` at every point `s`, and let
the uniformly bounded functions `u i` converge to `v` in `L¹(κ)`. Then the mean free energies of
`u i (g i s)` have the same limit as those of `v (g i s)`. -/
theorem MeasureTheory.tendsto_integral_log_integral_exp_comp_of_tendsto_integral_abs_sub
    {ι E : Type*} {l : Filter ι} {S A Ω : ι → Type*} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace E]
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {κ : Measure E} {g : ∀ i, S i → Ω i → E}
    (hg : ∀ i, Measurable (uncurry (g i))) (hκ : ∀ i s, MeasurePreserving (g i s) (P i) κ)
    {u : ι → E → ℝ} {v : E → ℝ} (hu : ∀ i, Measurable (u i)) (hv : Measurable v) {C : ℝ}
    (huC : ∀ i x, |u i x| ≤ C) (hvC : ∀ x, |v x| ≤ C)
    (huv : Tendsto (fun i => ∫ x, |u i x - v x| ∂κ) l (𝓝 0)) {V : ℝ}
    (hlim : Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.exp (v (g i s ω)) ∂G i a) ∂P i ∂μ i) l
      (𝓝 V)) :
    Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.exp (u i (g i s ω)) ∂G i a) ∂P i ∂μ i) l
      (𝓝 V) := by
  have hI (i : ι) {w : E → ℝ} (hw : Measurable w) (hwC : ∀ x, |w x| ≤ C) :
      Integrable (fun a => ∫ ω, Real.log (∫ s, Real.exp (w (g i s ω)) ∂G i a) ∂P i) (μ i) :=
    have hm : Measurable (uncurry fun s ω => w (g i s ω)) := hw.comp (hg i)
    .of_bound (measurable_integral_log_integral_exp (hG i) hm (P i)).aestronglyMeasurable C
      (ae_of_all _ fun a => abs_integral_log_integral_exp_le hm (G i a) (fun _ _ => hwC _) (P i))
  have hbound := huv.const_mul (Real.exp (2 * C))
  rw [mul_zero] at hbound
  have hdiff := squeeze_zero_norm (f := fun i =>
    (∫ a, ∫ ω, Real.log (∫ s, Real.exp (u i (g i s ω)) ∂G i a) ∂P i ∂μ i) -
      ∫ a, ∫ ω, Real.log (∫ s, Real.exp (v (g i s ω)) ∂G i a) ∂P i ∂μ i) (fun i => by
    rw [← integral_sub (hI i (hu i) (huC i)) (hI i hv hvC)]
    exact norm_integral_le_of_ae_norm_le (ae_of_all _ fun a =>
      abs_integral_log_integral_exp_comp_sub_le (hg i) (hκ i) (hu i) hv (huC i) hvC)) hbound
  simpa using hdiff.add hlim
