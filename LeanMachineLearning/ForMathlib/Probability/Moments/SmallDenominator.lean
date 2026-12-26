/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.Algebra.Order.Field.ProdDivRegularization
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex

/-!
# Regularizing a small denominator

If a positive random variable satisfies `X ≥ exp (-Y)` with `E Y` bounded, then `E δ / (δ + X)`
is small for small `δ`, uniformly (`integral_div_add_le`). This is the Jensen and Markov
argument of Talagrand's Lemma 6.7.10: `X = ⟨Av ℰ⟩ ≥ exp ⟨-Av H⟩`, `Y = ⟨Av |H|⟩`; the lower bound
`X ≥ exp (-Y)` is Jensen's inequality `exp_neg_integral_le_integral_exp`.
-/

@[expose] public section

open MeasureTheory Real

namespace MeasureTheory

/-- The logarithm in the bounds of this file is positive. -/
private lemma log_one_div_sqrt_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < Real.log (1 / √δ) := by
  have hs1 : √δ < 1 := (Real.sqrt_lt_sqrt hδ0.le hδ1).trans_eq Real.sqrt_one
  exact Real.log_pos (by rwa [lt_div_iff₀ (Real.sqrt_pos.2 hδ0), one_mul])

/-- Pointwise form of the regularization: if `X ≥ exp (-Y)` then
`δ / (δ + X) ≤ √δ + Y / log (1 / √δ)`. -/
theorem div_add_le_sqrt_add_div_log {X Y δ : ℝ} (hY0 : 0 ≤ Y) (hXY : exp (-Y) ≤ X)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / (δ + X) ≤ √δ + Y / Real.log (1 / √δ) := by
  have hX : 0 < X := (exp_pos _).trans_le hXY
  have hL := log_one_div_sqrt_pos hδ0 hδ1
  have hd : 0 < δ + X := by linarith
  by_cases h : √δ < X
  · have h1 : δ / (δ + X) ≤ √δ := by
      rw [div_le_iff₀ hd]
      have : δ = √δ * √δ := (Real.mul_self_sqrt hδ0.le).symm
      nlinarith [Real.sqrt_nonneg δ]
    have : 0 ≤ Y / Real.log (1 / √δ) := div_nonneg hY0 hL.le
    linarith
  · push Not at h
    have h1 : δ / (δ + X) ≤ 1 := by rw [div_le_one hd]; linarith
    have h2 : Real.log (1 / √δ) ≤ Y := by
      have h3 := Real.log_le_log (exp_pos _) (hXY.trans h)
      rw [Real.log_exp] at h3
      rw [one_div, Real.log_inv]
      linarith
    have h4 : 1 ≤ Y / Real.log (1 / √δ) := by rwa [one_le_div hL]
    linarith [Real.sqrt_nonneg δ]

/-- **Pointwise form of Lemma 6.7.10.** If `|a| ≤ c x`, `x ≥ exp (-y)` and `y ≥ 0`, then for
`0 < δ < 1`, `|a / x - a / (δ + x)| ≤ c (√δ + y / log (1 / √δ))`. -/
theorem abs_div_sub_div_add_le {a x y c : ℝ} (ha : |a| ≤ c * x) (hy0 : 0 ≤ y)
    (hxy : exp (-y) ≤ x) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |a / x - a / (δ + x)| ≤ c * (√δ + y / Real.log (1 / √δ)) := by
  have hx : 0 < x := (exp_pos _).trans_le hxy
  have hd : 0 < δ + x := by linarith
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg a).trans ha) hx
  have e : a / x - a / (δ + x) = a * δ / (x * (δ + x)) := by
    field_simp
    ring
  rw [e, abs_div, abs_mul]
  rw [abs_of_pos hδ0, abs_of_pos (mul_pos hx hd)]
  calc |a| * δ / (x * (δ + x)) ≤ (c * x) * δ / (x * (δ + x)) := by gcongr
    _ = c * (δ / (δ + x)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_add_le_sqrt_add_div_log hy0 hxy hδ0 hδ1) hc

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The three bounds below integrate a pointwise bound of the same form. -/
private lemma integral_le_mul_sqrt_add_div_log {f Y : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω)
    (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {C : ℝ} (hC : 0 ≤ C) (hfY : ∀ ω, f ω ≤ C * (√δ + Y ω / Real.log (1 / √δ))) :
    ∫ ω, f ω ∂P ≤ C * (√δ + K / Real.log (1 / √δ)) := by
  have hint : Integrable (fun ω => C * (√δ + Y ω / Real.log (1 / √δ))) P :=
    ((integrable_const _).add (hY.div_const _)).const_mul C
  calc ∫ ω, f ω ∂P ≤ ∫ ω, C * (√δ + Y ω / Real.log (1 / √δ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ hf) hint (ae_of_all _ hfY)
    _ = C * (√δ + (∫ ω, Y ω ∂P) / Real.log (1 / √δ)) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hY.div_const _), integral_div]
        simp
    _ ≤ C * (√δ + K / Real.log (1 / √δ)) := by
        have := div_le_div_of_nonneg_right hK (log_one_div_sqrt_pos hδ0 hδ1).le
        exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- **Regularization of a small denominator (Talagrand, Lemma 6.7.10).** If `X ≥ exp (-Y)` with
`Y ≥ 0` integrable and `E Y ≤ K` (for `X = ⟨Av ℰ⟩` and `Y = ⟨Av |H|⟩`, by Jensen), then for
`0 < δ < 1`, `E δ / (δ + X) ≤ √δ + K / log (1 / √δ)`. -/
theorem integral_div_add_le {X Y : Ω → ℝ} (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, δ / (δ + X ω) ∂P ≤ √δ + K / Real.log (1 / √δ) := by
  simpa only [one_mul] using integral_le_mul_sqrt_add_div_log (C := 1)
    (fun ω => div_nonneg hδ0.le (add_nonneg hδ0.le ((exp_pos _).le.trans (hXY ω)))) hY hK hδ0 hδ1
    zero_le_one fun ω => by
      rw [one_mul]; exact div_add_le_sqrt_add_div_log (hY0 ω) (hXY ω) hδ0 hδ1

/-- **Lemma 6.7.10.** If `|A| ≤ C X`, `X ≥ exp (-Y)`, `Y ≥ 0` with `E Y ≤ K`, then for `0 < δ < 1`
`E |A / X - A / (δ + X)| ≤ C (√δ + K / log (1 / √δ))`, a bound that tends to `0` with `δ`
uniformly in everything but `C` and `K`. -/
theorem integral_abs_div_sub_div_add_le {A X Y : Ω → ℝ} {C : ℝ}
    (hA : ∀ ω, |A ω| ≤ C * X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, |A ω / X ω - A ω / (δ + X ω)| ∂P ≤ C * (√δ + K / Real.log (1 / √δ)) := by
  obtain ⟨ω₀⟩ := P.nonempty_of_neZero
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA ω₀))
    ((exp_pos _).trans_le (hXY ω₀))
  exact integral_le_mul_sqrt_add_div_log (fun ω => abs_nonneg _) hY hK hδ0 hδ1 hC fun ω =>
    abs_div_sub_div_add_le (hA ω) (hY0 ω) (hXY ω) hδ0 hδ1

/-- **Lemma 6.7.10 for a product of ratios (6.217).** If `|A_j| ≤ X` for every `j` in a finite
set `J`, `X ≥ exp (-Y)` and `E Y ≤ K`, then for `0 < δ < 1`
`E |∏_j A_j / X - ∏_j A_j / (δ + X)| ≤ |J| (√δ + K / log (1 / √δ))`. -/
theorem integral_abs_prod_div_sub_prod_div_add_le {J : Type*} [Fintype J] {A : J → Ω → ℝ}
    {X Y : Ω → ℝ} (hA : ∀ j ω, |A j ω| ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, |∏ j, A j ω / X ω - ∏ j, A j ω / (δ + X ω)| ∂P ≤
      Fintype.card J * (√δ + K / Real.log (1 / √δ)) := by
  refine integral_le_mul_sqrt_add_div_log (fun ω => abs_nonneg _) hY hK hδ0 hδ1
    (Nat.cast_nonneg _) fun ω => ?_
  have hX : 0 < X ω := (exp_pos _).trans_le (hXY ω)
  have h := abs_prod_div_add_abs_sub_prod_div_le hX.le hδ0 (hA · ω)
  rw [abs_of_pos hX, abs_sub_comm, one_sub_div (by positivity), add_sub_cancel_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (div_add_le_sqrt_add_div_log (hY0 ω) (hXY ω) hδ0 hδ1) (Nat.cast_nonneg _))

/-- **Jensen's lower bound on an exponential average.** If `g ≥ -B` for an integrable `B` and
`exp g` is integrable under a probability measure `P`, then `exp (-∫ B) ≤ ∫ exp g`. For the cavity
energy `g = -H` and `B = |H|` this is `⟨Av ℰ⟩ ≥ exp (-⟨Av |H|⟩)` (Talagrand, Lemma 6.7.10). -/
theorem exp_neg_integral_le_integral_exp {B g : Ω → ℝ} (hB : Integrable B P)
    (hg : Integrable (fun ω => exp (g ω)) P) (hBg : ∀ ω, -B ω ≤ g ω) :
    exp (-∫ ω, B ω ∂P) ≤ ∫ ω, exp (g ω) ∂P := by
  have hle : ∀ ω, exp (-B ω) ≤ exp (g ω) := fun ω => Real.exp_le_exp.2 (hBg ω)
  have hi : Integrable (fun ω => exp (-B ω)) P :=
    hg.mono' (Real.continuous_exp.comp_aestronglyMeasurable hB.neg.1) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle ω)
  rw [← integral_neg]
  exact ((Real.le_log_iff_exp_le (integral_exp_pos hi)).1
    (integral_le_log_integral_exp hB.neg hi)).trans (integral_mono hi hg hle)

end MeasureTheory
