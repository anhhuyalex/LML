/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogPartitionUniversality
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Universality of the expected maximum

Let `H σ = ∑ₖ X k * a k σ` be a random energy on a finite set of configurations with
`|a k σ| ≤ A k`, where the `X k` are independent with mean zero and variance one.  The expected
ground state `𝔼 max_σ H σ` changes by at most `β⁻¹ log |S| + β² / 2 ∑ₖ A k ^ 3 𝔼 |X k|³`, for every
`β > 0`, if the `X k` are replaced by independent standard Gaussian variables.  This combines the
universality of the log-partition function (the Lindeberg method) with the sandwich
`max ≤ β⁻¹ log ∑ exp (β ·) ≤ max + β⁻¹ log |S|`.

For the Sherrington–Kirkpatrick model (`log |S| = N log 2` and `∑ A k ^ 3 = O(√N)`) the choice
`β = N ^ (1/6)` gives universality of the ground state energy per spin.

## Main results

* `ProbabilityTheory.abs_integral_max_sum_mul_sub_gaussian_le`: the comparison.
* `ProbabilityTheory.abs_integral_max_sum_mul_sub_gaussian_le_rpow`: the comparison with the best
  `β`.

## References

* [P. Carmona, Y. Hu, *Universality in Sherrington-Kirkpatrick's spin glass model*, Ann. Inst. H.
  Poincaré Probab. Statist. 42, 2006].
* [S. Chatterjee, *A simple invariance theorem*, arXiv:math/0508213, 2005].
* [S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021], Lecture 18.
* [R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 9.3].
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {S K Ω : Type*} [Fintype S] [Nonempty S] [Fintype K] [MeasurableSpace Ω]
  {P : Measure Ω} {a : K → S → ℝ} {A : K → ℝ} {X : K → Ω → ℝ}

/-- **Universality of the expected maximum** (Carmona–Hu; Chatterjee).  Replacing independent
variables `X k` with mean zero and variance one by standard Gaussian variables changes
`𝔼 max_σ ∑ₖ X k * a k σ` by at most `β⁻¹ log |S| + β² / 2 ∑ₖ A k ^ 3 𝔼 |X k|³`. -/
theorem abs_integral_max_sum_mul_sub_gaussian_le (hA : ∀ k σ, |a k σ| ≤ A k)
    (hX : iIndepFun X P) (hXm : ∀ k, AEMeasurable (X k) P)
    (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P) (h1 : ∀ k, ∫ ω, X k ω ∂P = 0)
    (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) {β : ℝ} (hβ : 0 < β) :
    |∫ ω, (fun σ => ∑ k, X k ω * a k σ).max ∂P -
        ∫ g, (fun σ => ∑ k, g k * a k σ).max ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      β⁻¹ * Real.log (Fintype.card S) + β ^ 2 / 2 * ∑ k, A k ^ 3 * ∫ ω, |X k ω| ^ 3 ∂P := by
  have := hX.isProbabilityMeasure
  let : MeasurableSpace S := ⊤
  have hbdd : ∀ k, ∀ᵐ σ ∂(Measure.count : Measure S), |β * a k σ| ≤ β * A k := fun k =>
    ae_of_all _ fun σ => by
      rw [abs_mul, abs_of_pos hβ]
      exact mul_le_mul_of_nonneg_left (hA k σ) hβ.le
  have hcomp := abs_integral_log_integral_exp_sum_mul_sub_gaussian_le
    (η := (Measure.count : Measure S)) (a := fun k σ => β * a k σ)
    (fun k => (measurable_from_top (f := fun σ => β * a k σ)).aemeasurable) hbdd hX hXm hX3 h1 h2
  have hsum : ∀ x : K → ℝ, ∫ σ, Real.exp (∑ k, x k * (β * a k σ)) ∂(Measure.count : Measure S) =
      ∑ σ, Real.exp (β * ∑ k, x k * a k σ) := fun x => by
    simp [integral_fintype, Finset.mul_sum, mul_left_comm]
  simp only [hsum] at hcomp
  have hXint : ∀ σ, Integrable (fun ω => ∑ k, X k ω * a k σ) P := fun σ =>
    integrable_finsetSum _ fun k _ => by
      refine (Integrable.mono' ((integrable_const 1).add (hX3 k))
        (hXm k).aestronglyMeasurable (ae_of_all _ fun ω => ?_)).mul_const _
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [abs_nonneg (X k ω), mul_nonneg (abs_nonneg (X k ω)) (sq_nonneg (|X k ω| - 1)),
        sq_nonneg (|X k ω| - 1)]
  have hgint : ∀ σ, Integrable (fun g : K → ℝ => ∑ k, g k * a k σ)
      (Measure.pi fun _ : K => gaussianReal 0 1) := fun σ =>
    integrable_finsetSum _ fun k _ => (integrable_comp_eval (μ := fun _ : K => gaussianReal 0 1)
      (i := k) (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)).mul_const
        (a k σ)
  have hlow := integral_max_le_inv_mul_integral_log_sum_exp hβ hXint
  have hup := inv_mul_integral_log_sum_exp_le hβ hXint
  have hglow := integral_max_le_inv_mul_integral_log_sum_exp hβ hgint
  have hgup := inv_mul_integral_log_sum_exp_le hβ hgint
  have hscale : β⁻¹ * ∑ k, (β * A k) ^ 3 / 6 * ((∫ ω, |X k ω| ^ 3 ∂P) + 2) ≤
      β ^ 2 / 2 * ∑ k, A k ^ 3 * ∫ ω, |X k ω| ^ 3 ∂P := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hA0 : 0 ≤ A k := (abs_nonneg _).trans (hA k (Classical.arbitrary S))
    have hM := one_le_integral_abs_pow_of_integral_sq_eq_one (by norm_num) (hX3 k) (h2 k)
    calc _ = β ^ 2 * A k ^ 3 / 6 * ((∫ ω, |X k ω| ^ 3 ∂P) + 2) := by field_simp
      _ ≤ β ^ 2 * A k ^ 3 / 6 * (3 * ∫ ω, |X k ω| ^ 3 ∂P) := by gcongr; linarith
      _ = _ := by ring
  have hdiff := (mul_le_mul_of_nonneg_left hcomp (inv_nonneg.2 hβ.le)).trans hscale
  rw [← abs_of_nonneg (inv_nonneg.2 hβ.le), ← abs_mul, mul_sub, abs_le] at hdiff
  rw [abs_le]
  exact ⟨by linarith [hdiff.1], by linarith [hdiff.2]⟩

/-- If `x ≤ β⁻¹ a + β² / 2 b` for every `β > 0`, then `x ≤ 3 / 2 a ^ (2/3) b ^ (1/3)`. -/
private lemma le_three_halves_mul_rpow_mul_rpow {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ β : ℝ, 0 < β → x ≤ β⁻¹ * a + β ^ 2 / 2 * b) :
    x ≤ 3 / 2 * (a ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ)) := by
  suffices h' : ∀ u v : ℝ, a ^ (1 / 3 : ℝ) < u → b ^ (1 / 3 : ℝ) < v → x ≤ 3 / 2 * (u ^ 2 * v) by
    have hc : Continuous fun ε : ℝ =>
        3 / 2 * ((a ^ (1 / 3 : ℝ) + ε) ^ 2 * (b ^ (1 / 3 : ℝ) + ε)) := by
      fun_prop
    have := ge_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun ε hε =>
      h' _ _ (lt_add_of_pos_right _ hε) (lt_add_of_pos_right _ hε))
    rwa [add_zero, add_zero, ← Real.rpow_mul_natCast ha,
      show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num] at this
  intro u v hu hv
  have hu0 : 0 < u := (Real.rpow_nonneg ha _).trans_lt hu
  have hv0 : 0 < v := (Real.rpow_nonneg hb _).trans_lt hv
  have cube : ∀ {c w : ℝ}, 0 ≤ c → c ^ (1 / 3 : ℝ) < w → c ≤ w ^ 3 := fun {c w} hc hw => by
    calc c = (c ^ (1 / 3 : ℝ)) ^ 3 := by rw [← Real.rpow_mul_natCast hc]; norm_num
      _ ≤ w ^ 3 := pow_le_pow_left₀ (Real.rpow_nonneg hc _) hw.le 3
  calc x ≤ (u / v)⁻¹ * a + (u / v) ^ 2 / 2 * b := h _ (by positivity)
    _ ≤ (u / v)⁻¹ * u ^ 3 + (u / v) ^ 2 / 2 * v ^ 3 := by gcongr <;> exact cube ‹_› ‹_›
    _ = _ := by field_simp; ring

/-- **Universality of the expected maximum, with the best `β`.** Replacing independent variables
`X k` with mean zero and variance one by standard Gaussian variables changes
`𝔼 max_σ ∑ₖ X k * a k σ` by at most `3 / 2 (log |S|) ^ (2/3) (∑ₖ A k ^ 3 𝔼 |X k|³) ^ (1/3)`. -/
theorem abs_integral_max_sum_mul_sub_gaussian_le_rpow (hA : ∀ k σ, |a k σ| ≤ A k)
    (hX : iIndepFun X P) (hXm : ∀ k, AEMeasurable (X k) P)
    (hX3 : ∀ k, Integrable (fun ω => |X k ω| ^ 3) P) (h1 : ∀ k, ∫ ω, X k ω ∂P = 0)
    (h2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1) :
    |∫ ω, (fun σ => ∑ k, X k ω * a k σ).max ∂P -
        ∫ g, (fun σ => ∑ k, g k * a k σ).max ∂(Measure.pi fun _ : K => gaussianReal 0 1)| ≤
      3 / 2 * (Real.log (Fintype.card S) ^ (2 / 3 : ℝ) *
        (∑ k, A k ^ 3 * ∫ ω, |X k ω| ^ 3 ∂P) ^ (1 / 3 : ℝ)) := by
  have hA0 : ∀ k, 0 ≤ A k := fun k => (abs_nonneg _).trans (hA k (Classical.arbitrary S))
  exact le_three_halves_mul_rpow_mul_rpow (Real.log_natCast_nonneg _)
    (Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (hA0 k) 3) (by positivity))
    fun β hβ => abs_integral_max_sum_mul_sub_gaussian_le hA hX hXm hX3 h1 h2 hβ

end ProbabilityTheory
