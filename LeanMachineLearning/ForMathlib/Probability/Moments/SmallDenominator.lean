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
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductPerturbation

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

/-- Pointwise form of the regularization: if `X ≥ exp (-Y)` then
`δ / (δ + X) ≤ √δ + Y / log (1 / √δ)`. -/
theorem div_add_le_sqrt_add_div_log {X Y δ : ℝ} (hX : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hXY : exp (-Y) ≤ X) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / (δ + X) ≤ √δ + Y / Real.log (1 / √δ) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hd : 0 < δ + X := by linarith
  by_cases h : √δ < X
  · have h1 : δ / (δ + X) ≤ √δ := by
      rw [div_le_iff₀ hd]
      have : δ = √δ * √δ := (Real.mul_self_sqrt hδ0.le).symm
      nlinarith
    have : 0 ≤ Y / Real.log (1 / √δ) := div_nonneg hY0 hL.le
    linarith
  · push Not at h
    have h1 : δ / (δ + X) ≤ 1 := by rw [div_le_one hd]; linarith
    have h2 : Real.log (1 / √δ) ≤ Y := by
      have : exp (-Y) ≤ √δ := hXY.trans h
      have h3 := Real.log_le_log (exp_pos _) this
      rw [Real.log_exp] at h3
      rw [one_div, Real.log_inv]
      linarith
    have h4 : 1 ≤ Y / Real.log (1 / √δ) := by rw [le_div_iff₀ hL]; linarith
    linarith [hs.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Regularization of a small denominator (Talagrand, Lemma 6.7.10).** If `X ≥ exp (-Y)` with
`Y ≥ 0` integrable and `E Y ≤ K` (for `X = ⟨Av ℰ⟩` and `Y = ⟨Av |H|⟩`, by Jensen), then for
`0 < δ < 1`, `E δ / (δ + X) ≤ √δ + K / log (1 / √δ)`. -/
theorem integral_div_add_le {X Y : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, δ / (δ + X ω) ∂P ≤ √δ + K / Real.log (1 / √δ) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hpt : ∀ ω, δ / (δ + X ω) ≤ √δ + Y ω / Real.log (1 / √δ) := fun ω =>
    div_add_le_sqrt_add_div_log (hX ω) (hY0 ω) (hXY ω) hδ0 hδ1
  have hint : Integrable (fun ω => √δ + Y ω / Real.log (1 / √δ)) P :=
    (integrable_const _).add (hY.div_const _)
  calc ∫ ω, δ / (δ + X ω) ∂P ≤ ∫ ω, (√δ + Y ω / Real.log (1 / √δ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => div_nonneg hδ0.le (by linarith [hX ω]))
          hint (ae_of_all _ hpt)
    _ = √δ + (∫ ω, Y ω ∂P) / Real.log (1 / √δ) := by
        rw [integral_add (integrable_const _) (hY.div_const _), integral_div]
        simp
    _ ≤ √δ + K / Real.log (1 / √δ) := by
        have := div_le_div_of_nonneg_right hK hL.le
        linarith

/-- **Pointwise form of Lemma 6.7.10.** If `|a| ≤ c x`, `x ≥ exp (-y)` and `y ≥ 0`, then for
`0 < δ < 1`, `|a / x - a / (δ + x)| ≤ c (√δ + y / log (1 / √δ))`. -/
theorem abs_div_sub_div_add_le {a x y c : ℝ} (hc : 0 ≤ c) (ha : |a| ≤ c * x) (hx : 0 ≤ x)
    (hy0 : 0 ≤ y) (hxy : exp (-y) ≤ x) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |a / x - a / (δ + x)| ≤ c * (√δ + y / Real.log (1 / √δ)) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have h1 := div_add_le_sqrt_add_div_log hx hy0 hxy hδ0 hδ1
  have hd : 0 < δ + x := by linarith
  by_cases h0 : x = 0
  · have : a = 0 := by
      rw [h0, mul_zero] at ha
      exact abs_nonpos_iff.1 ha
    simp only [this, zero_div, sub_self, abs_zero]
    exact mul_nonneg hc (add_nonneg hs.le (div_nonneg hy0 hL.le))
  · have hXp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have e : a / x - a / (δ + x) = a * δ / (x * (δ + x)) := by
      field_simp
      ring
    rw [e, abs_div, abs_mul, abs_of_pos hδ0, abs_of_pos (mul_pos hXp hd)]
    calc |a| * δ / (x * (δ + x)) ≤ (c * x) * δ / (x * (δ + x)) := by gcongr
      _ = c * (δ / (δ + x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hc

/-- **Lemma 6.7.10.** If `|A| ≤ C X`, `X ≥ exp (-Y)`, `Y ≥ 0` with `E Y ≤ K`, then for `0 < δ < 1`
`E |A / X - A / (δ + X)| ≤ C (√δ + K / log (1 / √δ))`, a bound that tends to `0` with `δ`
uniformly in everything but `C` and `K`. -/
theorem integral_abs_div_sub_div_add_le {A X Y : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ ω, |A ω| ≤ C * X ω) (hX : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, |A ω / X ω - A ω / (δ + X ω)| ∂P ≤ C * (√δ + K / Real.log (1 / √δ)) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hint : Integrable (fun ω => C * (√δ + Y ω / Real.log (1 / √δ))) P :=
    ((integrable_const _).add (hY.div_const _)).const_mul C
  have hpt : ∀ ω, |A ω / X ω - A ω / (δ + X ω)| ≤ C * (√δ + Y ω / Real.log (1 / √δ)) := fun ω =>
    abs_div_sub_div_add_le hC (hA ω) (hX ω) (hY0 ω) (hXY ω) hδ0 hδ1
  calc ∫ ω, |A ω / X ω - A ω / (δ + X ω)| ∂P ≤
      ∫ ω, C * (√δ + Y ω / Real.log (1 / √δ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = C * (√δ + (∫ ω, Y ω ∂P) / Real.log (1 / √δ)) := by
        rw [integral_const_mul, integral_add (integrable_const _) (hY.div_const _), integral_div]
        simp
    _ ≤ C * (√δ + K / Real.log (1 / √δ)) := by
        have := div_le_div_of_nonneg_right hK hL.le
        exact mul_le_mul_of_nonneg_left (by linarith) hC

/-- **Lemma 6.7.10 for a product of ratios (6.217).** If `|A_j| ≤ X` for every `j` in a finite
set `J`, `X ≥ exp (-Y)` and `E Y ≤ K`, then for `0 < δ < 1`
`E |∏_j A_j / X - ∏_j A_j / (δ + X)| ≤ |J| (√δ + K / log (1 / √δ))`. -/
theorem integral_abs_prod_div_sub_prod_div_add_le {J : Type*} [Fintype J] {A : J → Ω → ℝ}
    {X Y : Ω → ℝ} (hA : ∀ j ω, |A j ω| ≤ X ω) (hX : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hXY : ∀ ω, exp (-Y ω) ≤ X ω) (hY : Integrable Y P) {K : ℝ} (hK : ∫ ω, Y ω ∂P ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ ω, |∏ j, A j ω / X ω - ∏ j, A j ω / (δ + X ω)| ∂P ≤
      Fintype.card J * (√δ + K / Real.log (1 / √δ)) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ0
  have hs1 : √δ < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hδ0.le hδ1
  have hL : 0 < Real.log (1 / √δ) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
  have hint : Integrable (fun ω => ∑ _j : J, (√δ + Y ω / Real.log (1 / √δ))) P :=
    integrable_finsetSum _ fun _ _ => (integrable_const _).add (hY.div_const _)
  have hpt : ∀ ω, |∏ j, A j ω / X ω - ∏ j, A j ω / (δ + X ω)| ≤
      ∑ _j : J, (√δ + Y ω / Real.log (1 / √δ)) := fun ω => by
    have h1 : ∀ j, |A j ω / X ω| ≤ 1 := fun j => by
      rcases (hX ω).eq_or_lt with h0 | hp
      · have : A j ω = 0 := abs_nonpos_iff.1 (by simpa [← h0] using hA j ω)
        simp [this]
      · rw [abs_div, abs_of_pos hp]; exact div_le_one_of_le₀ (hA j ω) hp.le
    have hd : 0 < δ + X ω := by linarith [hX ω]
    have h2 : ∀ j, |A j ω / (δ + X ω)| ≤ 1 := fun j => by
      rw [abs_div, abs_of_pos hd]
      exact div_le_one_of_le₀ ((hA j ω).trans (by linarith)) hd.le
    have := Finset.abs_prod_sub_prod_le_pow_mul_sum (s := Finset.univ) (D := 1)
      (a := fun j => A j ω / X ω) (b := fun j => A j ω / (δ + X ω)) (fun j _ => h1 j)
      (fun j _ => h2 j)
    rw [one_pow, one_mul] at this
    refine this.trans (Finset.sum_le_sum fun j _ => ?_)
    have := abs_div_sub_div_add_le (c := 1) zero_le_one (by simpa using hA j ω) (hX ω) (hY0 ω)
      (hXY ω) hδ0 hδ1
    simpa using this
  calc ∫ ω, |∏ j, A j ω / X ω - ∏ j, A j ω / (δ + X ω)| ∂P ≤
      ∫ ω, ∑ _j : J, (√δ + Y ω / Real.log (1 / √δ)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hint (ae_of_all _ hpt)
    _ = Fintype.card J * (√δ + (∫ ω, Y ω ∂P) / Real.log (1 / √δ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [integral_const_mul, integral_add (integrable_const _) (hY.div_const _), integral_div]
        simp
    _ ≤ Fintype.card J * (√δ + K / Real.log (1 / √δ)) := by
        have := div_le_div_of_nonneg_right hK hL.le
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- **Jensen's lower bound on an exponential average.** If `g ≥ -B` for an integrable `B` and
`exp g` is integrable under a probability measure `P`, then `exp (-∫ B) ≤ ∫ exp g`. For the cavity
energy `g = -H` and `B = |H|` this is `⟨Av ℰ⟩ ≥ exp (-⟨Av |H|⟩)` (Talagrand, Lemma 6.7.10). -/
theorem exp_neg_integral_le_integral_exp {B g : Ω → ℝ} (hB : Integrable B P)
    (hg : Integrable (fun ω => exp (g ω)) P) (hBg : ∀ ω, -B ω ≤ g ω) :
    exp (-∫ ω, B ω ∂P) ≤ ∫ ω, exp (g ω) ∂P := by
  have hBm : AEStronglyMeasurable (fun ω => exp (-B ω)) P :=
    (Real.continuous_exp.comp_aestronglyMeasurable hB.neg.1)
  have hle : ∀ ω, exp (-B ω) ≤ exp (g ω) := fun ω => Real.exp_le_exp.2 (hBg ω)
  have hi : Integrable (fun ω => exp (-B ω)) P :=
    hg.mono' hBm (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hle ω)
  have hJ := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (μ := P) (f := fun ω => -B ω) (ae_of_all _ fun _ => Set.mem_univ _) hB.neg
    (by simpa [Function.comp_def] using hi)
  rw [integral_neg] at hJ
  exact (by simpa [Function.comp_def] using hJ : exp (-∫ ω, B ω ∂P) ≤ ∫ ω, exp (-B ω) ∂P).trans
    (integral_mono hi hg hle)

end MeasureTheory
