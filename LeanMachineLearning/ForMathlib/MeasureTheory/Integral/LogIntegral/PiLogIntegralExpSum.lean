/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The log of a product Gibbs partition function averages to a multiple of the single-site one

* `MeasureTheory.integral_log_integral_exp_sum_pi`: for a bounded measurable `f : α → β → ℝ`,
  averaging over a product measure `μ ^ ι` of the log partition function
  `log ∫ exp (∑ k, f (z k) (ξ k)) d ν ^ ι (ξ)` gives `|ι|` times the single-coordinate average
  `∫ log ∫ exp (f a b) dν(b) dμ(a)`.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

/-- **Product factorization of the average log partition function.** For a bounded measurable
`f : α → β → ℝ` and probability measures `μ`, `ν`, the average over `z ∼ μ ^ ι` of
`log ∫ exp (∑ k, f (z k) (ξ k)) d ν ^ ι (ξ)` is `|ι|` times
`∫ log ∫ exp (f a b) dν(b) dμ(a)`: the integral over `ξ` factorizes over the coordinates, the
logarithm turns the product into a sum, and each coordinate of `z` has law `μ`. -/
theorem integral_log_integral_exp_sum_pi {ι α β : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] {f : α → β → ℝ} (hf : Measurable (uncurry f)) {B : ℝ}
    (hB : ∀ a b, |f a b| ≤ B) :
    (∫ z : ι → α, Real.log (∫ ξ : ι → β, Real.exp (∑ k, f (z k) (ξ k)) ∂Measure.pi fun _ => ν)
      ∂Measure.pi fun _ => μ) =
      (Fintype.card ι : ℝ) * ∫ a, Real.log (∫ b, Real.exp (f a b) ∂ν) ∂μ := by
  have hfa (a : α) : Measurable (f a) := hf.comp measurable_prodMk_left
  have hpos (a : α) : 0 < ∫ b, Real.exp (f a b) ∂ν :=
    integral_exp_pos_of_ae_le (hfa a).aemeasurable (ae_of_all _ fun b => (le_abs_self _).trans
      (hB a b))
  have hLm : Measurable fun a => Real.log (∫ b, Real.exp (f a b) ∂ν) :=
    Real.measurable_log.comp hf.exp.stronglyMeasurable.integral_prod_right'.measurable
  have hLb (a : α) : |Real.log (∫ b, Real.exp (f a b) ∂ν)| ≤ B :=
    abs_log_integral_exp_le_of_ae_abs_le (hfa a).aemeasurable (ae_of_all _ fun b => hB a b)
  have hLi : Integrable (fun a => Real.log (∫ b, Real.exp (f a b) ∂ν)) μ :=
    Integrable.of_bound hLm.aestronglyMeasurable B (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs]; exact hLb a)
  have hfac (z : ι → α) :
      Real.log (∫ ξ : ι → β, Real.exp (∑ k, f (z k) (ξ k)) ∂Measure.pi fun _ => ν) =
        ∑ k, Real.log (∫ b, Real.exp (f (z k) b) ∂ν) := by
    simp_rw [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun k (b : β) => Real.exp (f (z k) b)),
      Real.log_prod fun k _ => (hpos (z k)).ne']
  simp_rw [hfac]
  have hk (k : ι) : Integrable (fun z : ι → α => Real.log (∫ b, Real.exp (f (z k) b) ∂ν))
      (Measure.pi fun _ => μ) :=
    integrable_comp_eval (μ := (fun _ : ι => μ)) (i := k) hLi
  rw [integral_finsetSum _ fun k _ => hk k]
  rw [Finset.sum_congr rfl fun k _ => integral_pi_eval μ k
    (fun a => Real.log (∫ b, Real.exp (f a b) ∂ν)) hLm.aestronglyMeasurable]
  simp

end MeasureTheory
