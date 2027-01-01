/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Softplus
import LeanMachineLearning.ForMathlib.Data.EReal.ToReal
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGeneralization
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Statistics.Learning.Rademacher.KernelBall

/-!
# Generalization of linear predictors with a Lipschitz loss

Let `v` be a random point of the ball of radius `r` in a separable inner product space. For a
Lipschitz function `ℓ`, the risk of the vector `w` is the mean of `ℓ ⟪w, v⟫`. For all `w` in a
ball of radius `B` at the same time, the risk is at most the average of `ℓ ⟪w, v i⟫` over `n`
independent samples plus a remainder of order `1 / √n`, which does not depend on the dimension.

In classification with a label `y = ±1` and an input `x`, one takes `v = y • x`. For the function
`ℓ u = log (1 + exp u)` this is logistic regression.

## Main results

* `ProbabilityTheory.measureReal_not_forall_integral_comp_inner_le`: Lipschitz losses.
* `ProbabilityTheory.measureReal_not_forall_integral_log_one_add_exp_inner_le`: logistic loss.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Corollary 13.1 and Example 13.2.
-/

public section

open MeasureTheory Metric Real Set TauCeti
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- **Generalization of linear predictors.** Let `P` be a probability measure on the ball of radius
`r`, and let `ℓ` be `L`-Lipschitz with values in `[a, b]` on the interval `[-(B * r), B * r]`, where
`a < b`. With probability at least `1 - δ` over `n > 0` independent points `z i` with the law `P`,
every vector `w` with `‖w‖ ≤ B` satisfies `∫ ℓ ⟪w, v⟫ ≤ n⁻¹ * ∑ i, ℓ ⟪w, z i⟫ + R + ε`, where
`R = 2 * L * B * √(∑ i, ‖z i‖ ^ 2) / n ≤ 2 * L * B * r / √n` and
`ε = 3 * (b - a) * √(log (1 / δ) / (2 * n))`. -/
theorem measureReal_not_forall_integral_comp_inner_le (P : Measure E) [IsProbabilityMeasure P]
    {r B a b : ℝ} (hP : ∀ᵐ v ∂P, ‖v‖ ≤ r) {ℓ : ℝ → ℝ} {L : ℝ≥0} (hℓ : LipschitzWith L ℓ)
    (hab : a < b) (hℓab : ∀ u, |u| ≤ B * r → ℓ u ∈ Icc a b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ¬∀ w : E, ‖w‖ ≤ B → ∫ v, ℓ ⟪w, v⟫ ∂P ≤
      (n : ℝ)⁻¹ * ∑ i, ℓ ⟪w, z i⟫ + 2 * (L * (B / n * √(∑ i, ‖z i‖ ^ 2))) +
        3 * (b - a) * √(log (1 / δ) / (2 * n))} ≤ δ := by
  rcases lt_or_ge B 0 with hB | hB
  · simpa [fun w : E ↦ (hB.trans_le (norm_nonneg w)).not_ge] using hδ.le
  have hr : 0 ≤ r := by
    obtain ⟨v, hv⟩ := hP.exists
    exact (norm_nonneg v).trans hv
  have hBr : -(B * r) ≤ B * r := neg_le_self (mul_nonneg hB hr)
  let φ (u : ℝ) : ℝ := ℓ (projIcc (-(B * r)) (B * r) hBr u)
  have hφ : LipschitzWith L φ := by
    have h := hℓ.comp ((LipschitzWith.subtypeVal _).comp (LipschitzWith.projIcc hBr))
    rwa [mul_one, mul_one] at h
  have hφab (u : ℝ) : φ u ∈ Icc a b := hℓab _ (abs_le.2 (projIcc _ _ hBr u).property)
  have hφℓ {w v : E} (hw : ‖w‖ ≤ B) (hv : ‖v‖ ≤ r) : φ ⟪w, v⟫ = ℓ ⟪w, v⟫ := by
    have h := abs_le.1 ((abs_real_inner_le_norm w v).trans
      (mul_le_mul hw hv (norm_nonneg v) hB))
    simp only [φ, projIcc_of_mem hBr h]
  have h := measureReal_not_forall_gap_le_le_of_continuous (fun _ : Fin n ↦ P)
    (f := fun (w : closedBall (0 : E) B) v ↦ φ ⟪w.val, v⟫)
    (fun w ↦ hφ.continuous.measurable.comp (by fun_prop))
    (fun v ↦ hφ.continuous.comp (by fun_prop)) (fun w v ↦ hφab _) hab hn hδ hδ1
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans h
  filter_upwards [Measure.ae_pi_of_ae fun _ : Fin n ↦ hP] with z hz hbad hgood
  refine hbad fun w hw ↦ ?_
  have hgap := hgood ⟨w, mem_closedBall_zero_iff.2 hw⟩
  have hint : ∫ v, φ ⟪w, v⟫ ∂P = ∫ v, ℓ ⟪w, v⟫ ∂P :=
    integral_congr_ae (hP.mono fun v hv ↦ hφℓ hw hv)
  have hsum : ∑ i, φ ⟪w, z i⟫ = ∑ i, ℓ ⟪w, z i⟫ :=
    Finset.sum_congr rfl fun i _ ↦ hφℓ hw (hz i)
  have hR : (empiricalRademacherComplexity
      (fun (w : closedBall (0 : E) B) v ↦ φ ⟪w.val, v⟫) z).toReal ≤
      L * (B / n * √(∑ i, ‖z i‖ ^ 2)) := by
    have h1 := (empiricalRademacherComplexity_comp_le
      (fun (w : closedBall (0 : E) B) v ↦ ⟪w.val, v⟫) (fun _ ↦ φ) L (fun _ ↦ hφ) z).trans
      (mul_le_mul_of_nonneg_left (empiricalRademacherComplexity_inner_le
        (fun w : closedBall (0 : E) B ↦ w.val) (fun w ↦ mem_closedBall_zero_iff.1 w.property)
        id z) (EReal.coe_nonneg.2 L.coe_nonneg))
    rw [← EReal.coe_mul] at h1
    exact EReal.toReal_le_of_le_coe (by positivity) h1
  simp only [Finset.sum_sub_distrib, mul_sub, hint, hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_pos.2 hn : (0 : ℝ) < n).ne']
    at hgap
  linarith

/-- **Generalization in logistic regression.** Let `P` be a probability measure on the ball of
radius `r`. With probability at least `1 - δ` over `n > 0` independent points `z i` with the law
`P`, every vector `w` with `‖w‖ ≤ B` has a mean logistic loss `∫ log (1 + exp ⟪w, v⟫)` of at most
its average on the sample plus
`2 * B * √(∑ i, ‖z i‖ ^ 2) / n + 3 * (log 2 + B * r) * √(log (1 / δ) / (2 * n))`. -/
theorem measureReal_not_forall_integral_log_one_add_exp_inner_le (P : Measure E)
    [IsProbabilityMeasure P] {r B : ℝ} (hB : 0 ≤ B) (hP : ∀ᵐ v ∂P, ‖v‖ ≤ r) (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ¬∀ w : E, ‖w‖ ≤ B →
      ∫ v, log (1 + exp ⟪w, v⟫) ∂P ≤ (n : ℝ)⁻¹ * ∑ i, log (1 + exp ⟪w, z i⟫) +
        2 * (B / n * √(∑ i, ‖z i‖ ^ 2)) + 3 * (log 2 + B * r) * √(log (1 / δ) / (2 * n))} ≤ δ := by
  have hr : 0 ≤ r := by
    obtain ⟨v, hv⟩ := hP.exists
    exact (norm_nonneg v).trans hv
  have hpos : 0 < log 2 + B * r := by
    have := log_pos one_lt_two
    positivity
  have h := measureReal_not_forall_integral_comp_inner_le P hP lipschitzWith_log_one_add_exp hpos
    (B := B) (fun u hu ↦ ⟨log_nonneg (by linarith [exp_pos u]), ?_⟩) hn hδ hδ1
  · simpa only [NNReal.coe_one, one_mul, sub_zero] using h
  · rw [log_le_iff_le_exp (by positivity), exp_add, exp_log two_pos]
    have h1 := one_le_exp (mul_nonneg hB hr)
    have h2 := exp_le_exp.2 ((le_abs_self u).trans hu)
    linarith

end ProbabilityTheory
