/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCountable
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.ForMathlib.Probability.UniformOn
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Replicas of independent signs in random fields

Attach independent uniform signs `δ i` to a random point `s` of a probability space, and tilt the
joint law by `∑ i, δ i * y s i`. The law of the point gets the density `∏ i, cosh (y s i)`, up to
the normalization, and given the point the signs are independent with the means `tanh (y s i)`. So
the averages of replicas of the signs are averages of `signMean[Ψ; m]`, the mean of `Ψ` for
independent signs with the means `m`.

## Main results

* `ProbabilityTheory.integral_pi_prod_uniformOn_tilted_sum_units_mul`: replicas of the signs.
* `ProbabilityTheory.integral_pi_tilted_eq_tsum_div`: replicas of a measure with a density on a
  countable space.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.4.
-/

@[expose] public section

open MeasureTheory Real

namespace ProbabilityTheory

/-- The mean of `Ψ` for independent signs with the means `m k i`. -/
scoped notation "signMean[" Ψ "; " m "]" =>
  ∑ e, (∏ k, ∏ i, (1 + ((e k i : ℤ) : ℝ) * m k i) / 2) * Ψ e


variable {S R κ : Type*} [MeasurableSpace S] [Fintype R] [Fintype κ]

/-- The probability of the signs `e` in independent fields `y`. -/
theorem prod_one_add_units_mul_tanh_div_two (y : κ → ℝ) (e : κ → ℤˣ) :
    ∏ i, (1 + ((e i : ℤ) : ℝ) * tanh (y i)) / 2 =
      (2 ^ Fintype.card κ)⁻¹ * exp (∑ i, ((e i : ℤ) : ℝ) * y i) /
        exp (∑ i, log (cosh (y i))) := by
  have h (i : κ) : (1 + ((e i : ℤ) : ℝ) * tanh (y i)) / 2 =
      2⁻¹ * exp (((e i : ℤ) : ℝ) * y i) / cosh (y i) := by
    rw [tanh_eq_sinh_div_cosh, eq_div_iff (cosh_pos _).ne']
    have := (cosh_pos (y i)).ne'
    rcases Int.units_eq_one_or (e i) with h | h <;> rw [h] <;> field_simp <;>
      simp [cosh_eq, sinh_eq] <;> ring
  simp only [h, Finset.prod_div_distrib, Finset.prod_mul_distrib, exp_sum, exp_log (cosh_pos _),
    Finset.prod_const, Finset.card_univ, inv_pow]

/-- The mean over independent uniform signs of `exp (∑ i, δ i * y i)`. -/
theorem integral_uniformOn_exp_sum_units_mul (y : κ → ℝ) :
    ∫ δ : κ → ℤˣ, exp (∑ i, ((δ i : ℤ) : ℝ) * y i) ∂uniformOn Set.univ =
      exp (∑ i, log (cosh (y i))) := by
  classical
  rw [TauCeti.Probability.integral_uniformOn_univ, Real.sum_exp_sum_units_mul_eq_exp_sum_log_cosh,
    smul_eq_mul, ← mul_assoc]
  simp

/-- The probabilities of signs in independent fields are at most one. -/
theorem abs_prod_one_add_units_mul_tanh_le_one (e : R → κ → ℤˣ) (y : R → κ → ℝ) :
    |∏ r, ∏ i, (1 + ((e r i : ℤ) : ℝ) * tanh (y r i)) / 2| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun r _ => ?_
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have h1 := (abs_lt.1 (abs_tanh_lt_one (y r i)))
  rcases Int.units_eq_one_or (e r i) with h | h <;> rw [h, abs_le] <;>
    constructor <;> push_cast <;> linarith [h1.1, h1.2]

/-- **Replica averages of signs in random fields.** Let a probability measure be the law of a point
`s` with independent uniform signs `δ`, tilted by `∑ i, δ i * y s i`. Then the points have the law
`μ` with the density `∏ i, cosh (y s i)`, up to the normalization, and given the points the signs
are independent with the means `tanh (y s i)`. -/
theorem integral_pi_prod_uniformOn_tilted_sum_units_mul [DecidableEq R] [DecidableEq κ]
    {μ : Measure S} [IsProbabilityMeasure μ] {y : S → κ → ℝ}
    (hi : Integrable (fun x : S × (κ → ℤˣ) =>
      exp (∑ i, ((x.2 i : ℤ) : ℝ) * y x.1 i)) (μ.prod (uniformOn Set.univ)))
    (hy : ∀ i, Measurable fun s => y s i) (Ψ : (R → κ → ℤˣ) → ℝ) :
    ∫ τ : R → S × (κ → ℤˣ), Ψ (fun r => (τ r).2) ∂(Measure.pi fun _ =>
        (μ.prod (uniformOn Set.univ)).tilted fun x : S × (κ → ℤˣ) =>
          ∑ i, ((x.2 i : ℤ) : ℝ) * y x.1 i) =
      ∫ ρ : R → S, signMean[Ψ; fun r i => tanh (y (ρ r) i)]
        ∂(Measure.pi fun _ => μ.tilted fun s => ∑ i, log (cosh (y s i))) := by
  let E : S × (κ → ℤˣ) → ℝ := fun x => ∑ i, ((x.2 i : ℤ) : ℝ) * y x.1 i
  let g : (R → κ → ℤˣ) → R → S × (κ → ℤˣ) → ℝ := fun e r x => if x.2 = e r then 1 else 0
  have hgm : ∀ e r, Measurable (g e r) := fun e r =>
    (measurable_of_finite fun δ : κ → ℤˣ => if δ = e r then (1 : ℝ) else 0).comp measurable_snd
  have hg1 : ∀ e r x, ‖g e r x‖ ≤ 1 := fun e r x => by simp only [g]; split_ifs <;> simp
  have := isProbabilityMeasure_tilted hi
  have hZ : ∀ s, ∫ δ : κ → ℤˣ, exp (∑ i, ((δ i : ℤ) : ℝ) * y s i) ∂uniformOn Set.univ =
      exp (∑ i, log (cosh (y s i))) := fun s => integral_uniformOn_exp_sum_units_mul (y s)
  have hΨ : ∀ τ : R → S × (κ → ℤˣ), Ψ (fun r => (τ r).2) = ∑ e, (∏ r, g e r (τ r)) * Ψ e :=
    fun τ => by
      rw [Finset.sum_eq_single (fun r => (τ r).2) (fun e _ he => ?_) (by simp)]
      · simp [g]
      · obtain ⟨r, hr⟩ := Function.ne_iff.1 he
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [g, Ne.symm hr]), zero_mul]
  have hterm : ∀ e, ∫ τ, ∏ r, g e r (τ r) ∂(Measure.pi fun _ : R =>
        (μ.prod (uniformOn Set.univ)).tilted E) =
      ∫ ρ : R → S, ∏ r, ∏ i, (1 + ((e r i : ℤ) : ℝ) * tanh (y (ρ r) i)) / 2
        ∂(Measure.pi fun _ => μ.tilted fun s => ∑ i, log (cosh (y s i))) := fun e => by
    have h := integral_pi_tilted_prod_mul_prod_eq_integral_fst hi (f := fun _ => (1 : ℝ))
      (g := g e) (by
        simp only [smul_eq_mul, mul_one]
        exact Integrable.fintype_prod fun r => hi.bdd_mul (c := 1) (hgm e r).aestronglyMeasurable
          (ae_of_all _ fun x => hg1 e r x))
    simp only [smul_eq_mul, mul_one, hZ, log_exp] at h
    refine h.trans (integral_congr_ae (ae_of_all _ fun ρ => Finset.prod_congr rfl fun r _ => ?_))
    rw [prod_one_add_units_mul_tanh_div_two, TauCeti.Probability.integral_uniformOn_univ]
    simp [g]
  simp only [hΨ]
  rw [integral_finsetSum _ fun e _ => ?_, integral_finsetSum _ fun e _ => ?_]
  · simp only [integral_mul_const, ← hterm]
    rfl
  · refine (Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by
      have := continuous_tanh.measurable; fun_prop))
      (ae_of_all _ fun ρ => abs_prod_one_add_units_mul_tanh_le_one e _)).mul_const _
  · refine (Integrable.of_bound (C := 1) (Finset.measurable_prod _ fun r _ =>
      (hgm e r).comp (measurable_pi_apply r)).aestronglyMeasurable
      (ae_of_all _ fun τ => ?_)).mul_const _
    rw [norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun r _ => hg1 e r _

/-- **Replica averages on a countable space** for a measure with a density. -/
theorem integral_pi_tilted_eq_tsum_div [Countable S] [MeasurableSingletonClass S] (μ : Measure S)
    [IsFiniteMeasure μ] (h : S → ℝ) (F : (R → S) → ℝ) :
    ∫ ρ, F ρ ∂(Measure.pi fun _ : R => μ.tilted h) =
      (∑' ρ : R → S, (∏ r, μ.real {ρ r} * exp (h (ρ r))) * F ρ) /
        (∑' s, μ.real {s} * exp (h s)) ^ Fintype.card R := by
  have h1 (s : S) : (μ.tilted h).real {s} =
      μ.real {s} * exp (h s) / ∑' s, μ.real {s} * exp (h s) := by
    have e : ∫ a, exp (h a) ∂μ = ∑' s, μ.real {s} * exp (h s) := by
      conv_lhs => rw [← Measure.sum_smul_dirac μ]
      exact integral_sum_dirac fun x => measure_ne_top _ _
    have h2 : μ.tilted h {s} =
        ENNReal.ofReal (exp (h s) / ∑' s, μ.real {s} * exp (h s)) * μ {s} := by
      rw [tilted_apply' _ _ (measurableSet_singleton s), lintegral_singleton, e]
    rw [measureReal_def, h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact div_mul_eq_mul_div₀ _ _ _ |>.trans (by rw [mul_comm, measureReal_def])
  rw [integral_pi_eq_tsum, ← tsum_div_const]
  simp only [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, smul_eq_mul,
    div_mul_eq_mul_div]
end ProbabilityTheory
