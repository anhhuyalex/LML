/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.PoincareApproximation
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstIteration
public import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Poincare

/-!
# Herbst's iteration for uniformly log-concave laws

The descending slope bound for an exponential of a Lipschitz test function supplies the
variance hypothesis in Herbst's iteration, including for observables defined on a convex domain.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

open scoped DescendingSlope

/-- The descending slope of the exponential is bounded by the Lipschitz constant of its
argument times its value at the point. -/
theorem LipschitzWith.limsup_max_exp_sub_div_dist_le
    {E : Type*} [PseudoMetricSpace E] {A : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith A f) (x : E) :
    limsup (fun y => max (Real.exp (f x) - Real.exp (f y)) 0 / dist y x) (𝓝 x) ≤
      (A : ℝ) * Real.exp (f x) := by
  have hc : IsCoboundedUnder (· ≤ ·) (𝓝 x)
      (fun y => max (Real.exp (f x) - Real.exp (f y)) 0 / dist y x) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ => div_nonneg (le_max_right _ _) dist_nonneg).frequently
  apply limsup_le_of_le hc
  refine Eventually.of_forall fun y => div_le_of_le_mul₀ dist_nonneg (by positivity) ?_
  have hd := hf.dist_le_mul x y
  rw [dist_comm x y, Real.dist_eq] at hd
  have hsub := (le_abs_self (f x - f y)).trans hd
  have h := (Real.exp_sub_exp_le_exp_mul_sub (f x) (f y)).trans
    (mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _))
  rw [mul_left_comm, ← mul_assoc] at h
  exact max_le h (by positivity)

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]
  {C : Set E} {H : E → ℝ} {κ : ℝ}

local notation "trunc(" n ", " f ", " x ")" => max (-(n : ℝ)) (min n (f x))

private theorem variance_exp_truncation_le_of_lipschitzWith_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith A f) (n : ℕ) (c : ℝ) :
    Var[fun x => Real.exp (c * trunc(n, f, x)); (μ₀.restrict C).tilted fun x => -H x] ≤
      ((A : ℝ) ^ 2 / (2 * κ)) * c ^ 2 *
        ∫ x, Real.exp (2 * c * trunc(n, f, x)) ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  let B : ℝ≥0 := ‖c‖₊ * A
  let u (x : E) : ℝ := c * trunc(n, f, x)
  let g (x : E) : ℝ := Real.exp (u x)
  have hT : LipschitzWith A (fun x : E => trunc(n, f, x)) := (hf.const_min _).const_max _
  have hum (x : E) : |u x| ≤ |c| * n := by
    rw [show u x = c * trunc(n, f, x) from rfl, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_max_neg_min_left_le n.cast_nonneg _) (abs_nonneg _)
  have hu : LipschitzWith B u := (lipschitzWith_smul c).comp hT
  let D : ℝ≥0 := ⟨Real.exp (|c| * n), Real.exp_nonneg _⟩
  have hg : LipschitzWith (D * B) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hu.dist_le_mul x y
    rw [Real.dist_eq] at h
    rw [Real.dist_eq, NNReal.coe_mul, mul_assoc]
    exact (Real.abs_exp_sub_exp_le (le_of_abs_le (hum x)) (le_of_abs_le (hum y))).trans
      (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
  have hgD (x : E) : ‖g x‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ g x from Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hum x))
  obtain ⟨hs, hv⟩ := variance_le_integral_limsup_sq_of_midpoint_gap (μ₀ := μ₀) hC hmid
    hκ hg (ae_of_all _ hgD)
  have hi : Integrable (fun x => g x ^ 2) G :=
    Integrable.of_bound (hg.continuous.measurable.pow_const 2).aestronglyMeasurable ((D : ℝ) ^ 2)
      (ae_of_all _ fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgD x) 2)
  have hle (x : E) : slope(g, x) ^ 2 ≤ (B : ℝ) ^ 2 * g x ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (hg.locallyLipschitz.limsup_max_sub_div_norm_nonneg x)
    simpa only [dist_eq_norm] using hu.limsup_max_exp_sub_div_dist_le x
  have hsq (x : E) : g x ^ 2 = Real.exp (2 * c * trunc(n, f, x)) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  refine hv.trans (le_trans (mul_le_mul_of_nonneg_left
    (integral_mono hs (hi.const_mul ((B : ℝ) ^ 2)) hle) (by positivity)) ?_)
  rw [integral_const_mul, show (B : ℝ) = |c| * A from rfl, mul_pow, sq_abs]
  simp_rw [hsq]
  ring_nf
  rfl

private theorem aemeasurable_and_variance_exp_truncation_le_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C) :
    AEMeasurable f ((μ₀.restrict C).tilted fun x => -H x) ∧ ∀ (n : ℕ) (c : ℝ),
      Var[fun x => Real.exp (c * trunc(n, f, x)); (μ₀.restrict C).tilted fun x => -H x] ≤
        ((A : ℝ) ^ 2 / (2 * κ)) * c ^ 2 *
          ∫ x, Real.exp (2 * c * trunc(n, f, x)) ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  have he : f =ᵐ[G] g :=
    (ae_mem_of_tilted_restrict (hC.nullMeasurableSet μ₀)).mono fun _ hx => hfg hx
  refine ⟨hg.continuous.measurable.aemeasurable.congr he.symm, fun n c => ?_⟩
  have hgvar := variance_exp_truncation_le_of_lipschitzWith_of_midpoint_gap
    (μ₀ := μ₀) hC hmid hκ hg n c
  have he₁ : (fun x => Real.exp (c * trunc(n, f, x))) =ᵐ[G]
      fun x => Real.exp (c * trunc(n, g, x)) :=
    he.mono fun x hx => congrArg (fun y => Real.exp (c * max (-(n : ℝ)) (min n y))) hx
  have he₂ : (fun x => Real.exp (2 * c * trunc(n, f, x))) =ᵐ[G]
      fun x => Real.exp (2 * c * trunc(n, g, x)) :=
    he.mono fun x hx => congrArg (fun y => Real.exp (2 * c * max (-(n : ℝ)) (min n y))) hx
  rwa [variance_congr he₁, integral_congr_ae he₂]

/-- **Herbst's bound** for observables Lipschitz on the convex support of a uniformly
log-concave law.
If `exp (-H)` is not integrable on `C`, or `C` is a null set, the statement holds trivially, because
Mathlib's tilted measure is then zero. -/
theorem integrable_and_integral_exp_mul_sub_integral_le_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C)
    {lam : ℝ} (hlam : lam ^ 2 * ((A : ℝ) ^ 2 / (2 * κ)) < 4)
    {G : Measure E} (hG : G = (μ₀.restrict C).tilted fun x => -H x) :
    Integrable f G ∧ Integrable (fun x => Real.exp (lam * (f x - ∫ y, f y ∂G))) G ∧
      (∫ x, Real.exp (lam * (f x - ∫ y, f y ∂G)) ∂G) ≤
        Real.exp (lam ^ 2 * ((A : ℝ) ^ 2 / (2 * κ)) /
          (2 - lam ^ 2 * ((A : ℝ) ^ 2 / (2 * κ)) / 2)) := by
  subst hG
  rcases eq_or_ne ((μ₀.restrict C).tilted fun x => -H x) 0 with h0 | h0
  · simp [h0, Real.exp_nonneg]
  obtain ⟨hC0, hZ⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero h0
  have := isProbabilityMeasure_tilted_restrict hC0 hZ
  obtain ⟨hm, hv⟩ := aemeasurable_and_variance_exp_truncation_le_of_lipschitzOnWith_of_midpoint_gap
    (μ₀ := μ₀) hC hmid hκ hf
  exact integrable_and_integral_exp_mul_sub_integral_le_of_variance_exp_truncation_le
    hm (fun n c _ => hv n c) hlam

/-- The centered Lipschitz observable has a subexponential MGF on the same convex domain. -/
theorem hasSubexponentialMGF_sub_integral_of_lipschitzOnWith_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith A f C) :
    HasSubexponentialMGF (fun x => f x - ∫ y, f y ∂((μ₀.restrict C).tilted fun x => -H x))
      (2 * ((A : ℝ) ^ 2 / (2 * κ))) (Real.sqrt ((A : ℝ) ^ 2 / (2 * κ) / 2))
      ((μ₀.restrict C).tilted fun x => -H x) := by
  rcases eq_or_ne ((μ₀.restrict C).tilted fun x => -H x) 0 with h0 | h0
  · rw [h0]
    exact ⟨fun _ _ => integrable_zero_measure, fun _ _ => by simp [mgf, Real.exp_nonneg]⟩
  obtain ⟨hC0, hZ⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero h0
  have := isProbabilityMeasure_tilted_restrict hC0 hZ
  obtain ⟨hm, hv⟩ := aemeasurable_and_variance_exp_truncation_le_of_lipschitzOnWith_of_midpoint_gap
    (μ₀ := μ₀) hC hmid hκ hf
  exact hasSubexponentialMGF_sub_integral_of_variance_exp_truncation_le hm fun n c _ => hv n c

end MeasureTheory
