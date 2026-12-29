/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiSnoc
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The derivative of the mean free energy in one of the independent energy terms

Let `S` be a finite set of configurations, and let the energy of `s` be a sum `∑ a, u s (x a)` over
independent points `x a` with the same law. The derivative of the mean of `log ∑ s, exp (∑ a, ·)` in
the direction `w` is the mean of the Gibbs average of `∑ a, w s (x a)`. All terms of this sum have
the same mean. If one point is integrated separately, then the derivative is the number of points
times the mean of the average of `w s y` for the Gibbs measure of the other points, tilted by the
energy `u s y` of the fresh point `y`.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_log_sum_exp_iid`: the derivative.
* `ProbabilityTheory.convexOn_integral_log_sum_exp_iid`: convexity in the same parameter.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

variable {S X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {u w : S → X → ℝ} {B : ℝ}

/-- The mean of the Gibbs average of a sum over independent points is the number of the points times
the mean for one fresh point. -/
private theorem integral_integral_sum_tilted_eq [Finite S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (hu : ∀ s, Measurable (u s))
    (hw : ∀ s, Measurable (w s)) (hB : ∀ s x, |w s x| ≤ B) (M : ℕ) :
    ∫ x, ∫ s, ∑ a, w s (x a) ∂((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a))
        ∂(Measure.pi fun _ : Fin (M + 1) => μ) =
      (M + 1 : ℝ) * ∫ x, ∫ y, ∫ s, w s y
        ∂(((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)).tilted fun s => u s y)
          ∂μ ∂(Measure.pi fun _ : Fin M => μ) := by
  have hb (x : Fin (M + 1) → X) (y : X) : ‖∫ s, w s y ∂((Measure.count : Measure S).tilted
      fun s => ∑ a, u s (x a))‖ ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := (Measure.count : Measure S).tilted
      fun s => ∑ a, u s (x a)) (f := fun s => w s y) (ae_of_all _ fun s => hB s y)
  have hm {Y : Type _} [MeasurableSpace Y] {b : Y → Fin (M + 1) → X} {y : Y → X}
      (hbm : Measurable b) (hy : Measurable y) : Measurable fun z => ∫ s, w s (y z)
        ∂((Measure.count : Measure S).tilted fun s => ∑ a, u s (b z a)) :=
    measurable_integral_count_tilted_dep _ (fun s => Finset.measurable_fun_sum _ fun a _ =>
      (hu s).comp ((measurable_pi_apply a).comp hbm)) _ fun s => (hw s).comp hy
  have h1 (a : Fin (M + 1)) : ∫ x, ∫ s, w s (x a) ∂((Measure.count : Measure S).tilted
        fun s => ∑ a, u s (x a)) ∂(Measure.pi fun _ : Fin (M + 1) => μ) =
      ∫ x, ∫ s, w s (x (Fin.last M)) ∂((Measure.count : Measure S).tilted
        fun s => ∑ a, u s (x a)) ∂(Measure.pi fun _ : Fin (M + 1) => μ) := by
    obtain ⟨c, hc, hcp⟩ := exists_measurePreserving_comp_perm_pi μ (Equiv.swap a (Fin.last M))
    rw [← hcp.integral_comp' (g := fun x => ∫ s, w s (x (Fin.last M))
      ∂((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hc, Equiv.swap_apply_right]
    simp only [fun s => Equiv.sum_comp (Equiv.swap a (Fin.last M)) fun b => u s (x b)]
  have hint (a : Fin (M + 1)) : Integrable (fun x => ∫ s, w s (x a) ∂((Measure.count :
      Measure S).tilted fun s => ∑ a, u s (x a))) (Measure.pi fun _ : Fin (M + 1) => μ) :=
    .of_bound (hm measurable_id (measurable_pi_apply a)).aestronglyMeasurable B
      (ae_of_all _ fun x => hb x _)
  simp only [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  have h2 := Finset.sum_eq_card_nsmul (s := Finset.univ) fun a _ => h1 a
  rw [Finset.card_fin, nsmul_eq_mul, Nat.cast_add_one] at h2
  rw [integral_finsetSum _ fun a _ => hint a, h2, integral_pi_snoc]
  congr 1
  have hsn : Measurable fun p : X × (Fin M → X) =>
      (Fin.snoc (α := fun _ : Fin (M + 1) => X) p.2 p.1 : Fin (M + 1) → X) :=
    measurable_fin_snoc_pair.comp measurable_swap
  simp only [Fin.snoc_last]
  rw [integral_prod_symm _ (.of_bound (hm hsn measurable_fst).aestronglyMeasurable B
    (ae_of_all _ fun p => hb _ _))]
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
  dsimp only
  rw [tilted_tilted .of_finite]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

variable [Fintype S] [Nonempty S]

/-- **The derivative of the mean free energy for independent energy terms.** Let `u s` be integrable
and let `w s` be bounded. The derivative at `t = 0` of the mean of `log ∑ s, exp (∑ a, (u + t w))`
for `M + 1` independent points is `M + 1` times the mean of the average of `w s y` for the Gibbs
measure of `M` points, tilted by the energy `u s y` of a fresh point `y`. -/
theorem hasDerivAt_integral_log_sum_exp_iid [MeasurableSpace S] [MeasurableSingletonClass S]
    (hu : ∀ s, Measurable (u s)) (hui : ∀ s, Integrable (u s) μ) (hw : ∀ s, Measurable (w s))
    (hB : ∀ s x, |w s x| ≤ B) (M : ℕ) :
    HasDerivAt (fun t => ∫ x, Real.log (∑ s, Real.exp (∑ a, (u s (x a) + t * w s (x a))))
        ∂(Measure.pi fun _ : Fin (M + 1) => μ))
      ((M + 1 : ℝ) * ∫ x, ∫ y, ∫ s, w s y
        ∂(((Measure.count : Measure S).tilted fun s => ∑ a, u s (x a)).tilted fun s => u s y)
          ∂μ ∂(Measure.pi fun _ : Fin M => μ)) 0 := by
  rw [← integral_integral_sum_tilted_eq hu hw hB M]
  have h := hasDerivAt_integral_log_sum_exp_path (μ := Measure.pi fun _ : Fin (M + 1) => μ)
    (f := fun t x s => ∑ a, (u s (x a) + t * w s (x a))) (f' := fun _ x s => ∑ a, w s (x a))
    (t := 0) (S := Set.univ) (B := fun _ => ((M + 1 : ℕ) : ℝ) * B) univ_mem
    (fun t s => (Finset.measurable_fun_sum _ fun a _ => ((hu s).comp (measurable_pi_apply a)).add
      (((hw s).comp (measurable_pi_apply a)).const_mul t)).aemeasurable)
    (integrable_log_sum_exp fun s => by simpa using integrable_sum_comp_eval fun _ => hui s)
    (fun x t _ s => .fun_sum fun a _ => by
      simpa using ((hasDerivAt_id t).mul_const (w s (x a))).const_add (u s (x a)))
    (integrable_const _) fun x t _ s => ?_
  · simpa only [zero_mul, add_zero] using h
  · exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hB s _).trans_eq
      (by simp))

/-- **The mean free energy is convex** in the coefficient of the integrable energy term `w`. -/
theorem convexOn_integral_log_sum_exp_iid (hu : ∀ s, Integrable (u s) μ)
    (hw : ∀ s, Integrable (w s) μ) (M : ℕ) :
    ConvexOn ℝ Set.univ fun t => ∫ x, Real.log (∑ s, Real.exp (∑ a, (u s (x a) + t * w s (x a))))
      ∂(Measure.pi fun _ : Fin M => μ) := by
  refine convexOn_integral_log_sum_exp convex_univ (fun x s => ⟨convex_univ, ?_⟩) fun t _ s =>
    integrable_sum_comp_eval fun _ => (hu s).add ((hw s).const_mul t)
  intro t _ t' _ a b _ _ hab
  refine le_of_eq ?_
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (- u s (x i)) * hab

end ProbabilityTheory
