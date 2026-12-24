/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.JensenLog

/-!
# Regularizing the common denominator of a product of ratios

If `|y_s| ≤ x` with `x > 0`, replacing the denominator `x` of every ratio `y_s / x` by `δ + x`
multiplies the product by `R^n`, `R = x / (δ + x) ∈ (0, 1]`, so the product changes by at most
`n (1 - R)`. This is the pointwise step behind (6.217)--(6.218) in Talagrand's proof of
Lemma 6.7.11.

## Main declarations

* `one_sub_abs_div_add_abs_mem_Icc`, `abs_prod_div_add_abs_sub_prod_div_le`
* `MeasureTheory.abs_integral_prod_div_add_abs_sub_integral_prod_div_le`: the integrated form.
* `MeasureTheory.integral_pos_and_abs_integral_le`: the hypotheses survive integration.
* `tendsto_prod_div_sub_of_regularization`: removing the regularization in a limit.
* `tendsto_sqrt_add_div_log_nhdsGT_zero`: the error `√δ + K / log (1 / √δ)` of Lemma 6.7.10
  tends to `0`.
-/

@[expose] public section

open Finset Filter Topology

/-- A product of ratios with numerators bounded by a positive denominator is bounded by `1`. -/
theorem abs_prod_div_le_one {K S : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype S] {y : S → K} {x : K} (hx : 0 < x) (hy : ∀ s, |y s| ≤ x) :
    |∏ s, y s / x| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun s _ => abs_nonneg _) fun s _ => by
    rw [abs_div, abs_of_pos hx]; exact (div_le_one hx).2 (hy s)

/-- The defect `1 - |x| / (δ + |x|)` of a regularized ratio lies in `[0, 1]`. -/
theorem one_sub_abs_div_add_abs_mem_Icc {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {δ : K} (hδ : 0 < δ) (x : K) :
    1 - |x| / (δ + |x|) ∈ Set.Icc (0 : K) 1 := by
  have hd : 0 < δ + |x| := add_pos_of_pos_of_nonneg hδ (abs_nonneg x)
  exact ⟨sub_nonneg.2 ((div_le_one hd).2 (le_add_of_nonneg_left hδ.le)),
    sub_le_self _ (div_nonneg (abs_nonneg x) hd.le)⟩

/-- **Product of regularized ratios.** If `0 ≤ x`, `0 < δ` and `|y_s| ≤ x` for all `s`, then
`|∏_s y_s / (δ + |x|) - ∏_s y_s / x| ≤ n (1 - |x| / (δ + |x|))`, `n` the number of factors,
in any linearly ordered field (for `x = 0` all `y_s` vanish). -/
theorem abs_prod_div_add_abs_sub_prod_div_le {K S : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype S] {y : S → K} {x δ : K}
    (hx : 0 ≤ x) (hδ : 0 < δ) (hy : ∀ s, |y s| ≤ x) :
    |∏ s, y s / (δ + |x|) - ∏ s, y s / x| ≤ Fintype.card S * (1 - |x| / (δ + |x|)) := by
  rcases hx.eq_or_lt with rfl | hx
  · have hy0 : ∀ s, y s = 0 := fun s => abs_nonpos_iff.1 (hy s)
    simp only [hy0, zero_div, sub_self, abs_zero, abs_zero, div_zero]
    simp
  rw [abs_of_pos hx]
  set R := x / (δ + x) with hR
  have hd : 0 < δ + x := by linarith
  have hR0 : 0 ≤ R := div_nonneg hx.le hd.le
  have hR1 : R ≤ 1 := (div_le_one hd).2 (by linarith)
  have hfac : ∀ s, y s / (δ + x) = y s / x * R := fun s => by
    rw [hR]; field_simp
  have hP : |∏ s, y s / x| ≤ 1 := abs_prod_div_le_one hx hy
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    show (∏ s, y s / x) * R ^ Fintype.card S - ∏ s, y s / x =
      -((∏ s, y s / x) * (1 - R ^ Fintype.card S)) by ring, abs_neg, abs_mul,
    abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ hR0 hR1))]
  have hB := one_add_mul_le_pow (a := R - 1) (by linarith) (Fintype.card S)
  rw [add_sub_cancel] at hB
  calc |∏ s, y s / x| * (1 - R ^ Fintype.card S) ≤ 1 * (1 - R ^ Fintype.card S) :=
        mul_le_mul_of_nonneg_right hP (sub_nonneg.2 (pow_le_one₀ hR0 hR1))
    _ ≤ Fintype.card S * (1 - R) := by linarith

namespace MeasureTheory

/-- **Bounded ratios survive integration.** If `0 < F_∅ ≤ C` and `|F_j| ≤ F_∅` pointwise, then
`0 < ∫ F_∅` and `|∫ F_j| ≤ ∫ F_∅` for a probability measure. -/
theorem integral_pos_and_abs_integral_le {X J : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : Option J → X → ℝ} (hF : ∀ j, AEStronglyMeasurable (F j) μ)
    (hpos : ∀ x, 0 < F none x) (hle : ∀ j x, |F (some j) x| ≤ F none x) {C : ℝ}
    (hC : ∀ x, F none x ≤ C) :
    0 < ∫ x, F none x ∂μ ∧ ∀ j, |∫ x, F (some j) x ∂μ| ≤ ∫ x, F none x ∂μ := by
  have hint : ∀ j, Integrable (F j) μ := fun j => Integrable.of_bound (hF j) C
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      cases j with
      | none => rw [abs_of_pos (hpos x)]; exact hC x
      | some j => exact (hle j x).trans (hC x))
  exact ⟨integral_pos_of_ae_pos (ae_of_all _ hpos) (hint none),
    fun j => abs_integral_le_integral_abs.trans
      (integral_mono (hint (some j)).abs (hint none) (hle j))⟩

/-- **Product of regularized ratios, integrated.** For a probability measure and measurable
`y : Option J → Ω → ℝ` with `0 < y_∅` and `|y_j| ≤ y_∅`,
`|E ∏_j y_j / (δ + |y_∅|) - E ∏_j y_j / y_∅| ≤ |J| E (1 - |y_∅| / (δ + |y_∅|))`. -/
theorem abs_integral_prod_div_add_abs_sub_integral_prod_div_le {Ω J : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype J] {y : Option J → Ω → ℝ}
    (hy : ∀ j, Measurable (y j)) (hpos : ∀ ω, 0 < y none ω)
    (hle : ∀ j ω, |y (some j) ω| ≤ y none ω) {δ : ℝ} (hδ : 0 < δ) :
    |∫ ω, ∏ j, y (some j) ω / (δ + |y none ω|) ∂P - ∫ ω, ∏ j, y (some j) ω / y none ω ∂P| ≤
      Fintype.card J * ∫ ω, 1 - |y none ω| / (δ + |y none ω|) ∂P := by
  have hd : ∀ ω, 0 < δ + |y none ω| := fun ω => by positivity
  have hR := fun ω => one_sub_abs_div_add_abs_mem_Icc hδ (y none ω)
  have habs : Measurable fun ω => |y none ω| := continuous_abs.measurable.comp (hy none)
  have h1 : ∀ ω, |∏ j, y (some j) ω / y none ω| ≤ 1 := fun ω =>
    abs_prod_div_le_one (hpos ω) (hle · ω)
  have h2 : ∀ ω, |∏ j, y (some j) ω / (δ + |y none ω|)| ≤ 1 := fun ω =>
    abs_prod_div_le_one (hd ω) fun j => by rw [abs_of_pos (hpos ω)]; linarith [hle j ω]
  have hIδ : Integrable (fun ω => ∏ j, y (some j) ω / (δ + |y none ω|)) P :=
    Integrable.of_bound (Finset.measurable_prod _ fun j _ => (hy (some j)).div
      (measurable_const.add habs)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (h2 ω))
  have hI0 : Integrable (fun ω => ∏ j, y (some j) ω / y none ω) P :=
    Integrable.of_bound (Finset.measurable_prod _ fun j _ => (hy (some j)).div
      (hy none)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (h1 ω))
  have hI' : Integrable (fun ω => 1 - |y none ω| / (δ + |y none ω|)) P :=
    Integrable.of_bound (measurable_const.sub (habs.div (measurable_const.add habs))
      ).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hR ω).1]; exact (hR ω).2)
  rw [← integral_sub hIδ hI0, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono (hIδ.sub hI0).abs
    (hI'.const_mul _) fun ω => abs_prod_div_add_abs_sub_prod_div_le (hpos ω).le hδ (hle · ω))

end MeasureTheory

/-- **Removing the regularization in a limit.** Let `C N V` and `D N V` be two families of means
of functions `V` of `y : Option R → ℝ` whose difference tends to `0` for every continuous `V`. If
regularizing the denominator of `V₀(y) = ∏_s y_s / y_∅` changes `C N V₀` and `D N V₀` by at most
`|R|` times `C N V'_δ`, resp. `D N V'_δ`, where `V'_δ(y) = 1 - |y_∅| / (δ + |y_∅|)`, and
`C N V'_δ ≤ e δ → 0` as `δ → 0`, then `C N V₀ - D N V₀ → 0`. -/
theorem tendsto_prod_div_sub_of_regularization {α R : Type*} [Fintype R] {l : Filter α}
    (C D : α → ((Option R → ℝ) → ℝ) → ℝ) {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (hC : ∀ δ > 0, ∀ N, |C N (fun y => ∏ s, y (some s) / (δ + |y none|)) -
      C N (fun y => ∏ s, y (some s) / y none)| ≤
      Fintype.card R * C N (fun y => 1 - |y none| / (δ + |y none|)))
    (hD : ∀ δ > 0, ∀ N, |D N (fun y => ∏ s, y (some s) / (δ + |y none|)) -
      D N (fun y => ∏ s, y (some s) / y none)| ≤
      Fintype.card R * D N (fun y => 1 - |y none| / (δ + |y none|)))
    (hCe : ∀ᶠ δ in 𝓝[>] 0, ∀ N, C N (fun y => 1 - |y none| / (δ + |y none|)) ≤ e δ)
    (hlim : ∀ V : (Option R → ℝ) → ℝ, Continuous V → Tendsto (fun N => C N V - D N V) l (𝓝 0)) :
    Tendsto (fun N => C N (fun y => ∏ s, y (some s) / y none) -
      D N (fun y => ∏ s, y (some s) / y none)) l (𝓝 0) := by
  set n : ℝ := (Fintype.card R : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hden : ∀ δ > 0, ∀ y : Option R → ℝ, δ + |y none| ≠ 0 := fun δ hδ y => by positivity
  have hcδ : ∀ δ > 0, Continuous fun y : Option R → ℝ => ∏ s, y (some s) / (δ + |y none|) :=
    fun δ hδ => continuous_finsetProd _ fun s _ => (continuous_apply _).div
      (continuous_const.add (continuous_apply none).abs) (hden δ hδ)
  have hc' : ∀ δ > 0, Continuous fun y : Option R → ℝ => 1 - |y none| / (δ + |y none|) :=
    fun δ hδ => continuous_const.sub ((continuous_apply none).abs.div
      (continuous_const.add (continuous_apply none).abs) (hden δ hδ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he' : Tendsto (fun δ => 2 * (n * e δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (he.const_mul n).const_mul 2
  obtain ⟨δ, hδe, hδC, hδ⟩ := ((he'.eventually (gt_mem_nhds (half_pos hε))).and
    (hCe.and self_mem_nhdsWithin)).exists
  have h1 := Metric.tendsto_nhds.1 (hlim _ (hcδ δ hδ)) (ε / 4) (by positivity)
  have h2 := Metric.tendsto_nhds.1 ((hlim _ (hc' δ hδ)).const_mul n) (ε / 4) (by positivity)
  filter_upwards [h1, h2] with N k3 k4
  rw [Real.dist_eq, sub_zero] at k3 ⊢
  rw [mul_zero, Real.dist_eq, sub_zero, mul_sub] at k4
  obtain ⟨k1a, k1b⟩ := abs_le.1 (hC δ hδ N)
  obtain ⟨k2a, k2b⟩ := abs_le.1 (hD δ hδ N)
  obtain ⟨k3a, k3b⟩ := abs_lt.1 k3
  obtain ⟨k4a, k4b⟩ := abs_lt.1 k4
  have k5 := mul_le_mul_of_nonneg_left (hδC N) hn
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith

/-- The error `√δ + K / log (1 / √δ)` of Lemma 6.7.10 tends to `0` as `δ → 0⁺`. -/
theorem tendsto_sqrt_add_div_log_nhdsGT_zero (K : ℝ) :
    Tendsto (fun δ : ℝ => √δ + K / Real.log (1 / √δ)) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun δ : ℝ => √δ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun δ hδ => Real.sqrt_pos.2 hδ⟩
  have hl : Tendsto (fun δ : ℝ => Real.log (1 / √δ)) (𝓝[>] 0) atTop := by
    simp_rw [one_div]
    exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hs)
  simpa using (hs.mono_right nhdsWithin_le_nhds).add (tendsto_const_nhds.div_atTop hl)
