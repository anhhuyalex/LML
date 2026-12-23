/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth concave cutoff potentials

This file constructs smooth (`C^∞`) concave nonpositive functions `u : ℝ → ℝ` vanishing on
`[τ, ∞)`, bounded away from `0` at `τ - ε` (`exp (u (τ - ε)) ≤ ε`), and having bounded iterated
derivatives of orders `1 ≤ j ≤ n`. They serve as smooth approximations to the hard indicator
potential `-∞ · 1_{x < τ}` in Talagrand's Shcherbina--Tirozzi model (Section 3.3, Theorem 3.3.1
and Eqs. (3.124)--(3.126)).

It also proves a general linear lower bound from `u τ = 0` and `|u'| ≤ D`.

## Main declarations

* `neg_mul_one_add_abs_le_of_eq_zero_of_abs_deriv_le`: `-(D * (1 + |τ|)) * (1 + |x|) ≤ u x` from
  `u τ = 0` and `|u'| ≤ D`.
* `exists_contDiff_concaveOn_nonpos_eq_zero_of_ge`: existence of a `C^∞` concave nonpositive
  function vanishing on `[τ, ∞)` with `exp (u (τ - ε)) ≤ ε` and bounded iterated derivatives
  of orders `1 ≤ j ≤ n`.
* `exists_forall_exists_contDiff_concaveOn_nonpos_steep`: such functions for all `τ`, with one bound
  for the derivatives and with `τ - y ≤ ε (1 - u y)`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

/-- If `u` is differentiable with `u τ = 0` and `|deriv u| ≤ D`, then
`-(D * (1 + |τ|)) * (1 + |x|) ≤ u x` for all `x`. -/
theorem neg_mul_one_add_abs_le_of_eq_zero_of_abs_deriv_le {u : ℝ → ℝ} {τ D : ℝ}
    (hu : Differentiable ℝ u) (huτ : u τ = 0) (hD : ∀ x, |deriv u x| ≤ D) (x : ℝ) :
    -(D * (1 + |τ|)) * (1 + |x|) ≤ u x := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hdiff := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hu z) (fun z _ => by simpa only [Real.norm_eq_abs] using hD z)
    (mem_univ τ) (mem_univ x)
  rw [huτ, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
  have h1 : |x - τ| ≤ (1 + |τ|) * (1 + |x|) := by
    have h2 : |x - τ| ≤ |x| + |τ| := abs_sub x τ
    nlinarith [abs_nonneg x, abs_nonneg τ]
  have h3 : |u x| ≤ D * (1 + |τ|) * (1 + |x|) :=
    hdiff.trans ((mul_le_mul_of_nonneg_left h1 hD0).trans_eq (by ring))
  linarith [neg_abs_le (u x)]

/-- The smooth concave ramp `x ↦ ∫ t in 1..x, (1 - smoothTransition t)`: it vanishes on
`[1, ∞)`, is nonpositive, is negative at `0`, and its derivatives of positive order are
bounded. -/
private lemma exists_smooth_concave_ramp :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ConcaveOn ℝ univ g ∧ (∀ x, g x ≤ 0) ∧
      (∀ x, 1 ≤ x → g x = 0) ∧ g 0 < 0 ∧
      ∀ j, 1 ≤ j → ∃ C : ℝ, ∀ x, |iteratedDeriv j g x| ≤ C := by
  set ψ : ℝ → ℝ := fun t => 1 - Real.smoothTransition t with hψ
  set g : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, ψ t with hg
  have hψc : Continuous ψ := continuous_const.sub Real.smoothTransition.continuous
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.sub Real.smoothTransition.contDiff
  have hgd : ∀ x, HasDerivAt g (ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable 1 x)
      hψc.aestronglyMeasurable.stronglyMeasurableAtFilter hψc.continuousAt
  have hder : deriv g = ψ := funext fun x => (hgd x).deriv
  have hgs : ContDiff ℝ ∞ g := contDiff_infty_iff_deriv.2
    ⟨fun x => (hgd x).differentiableAt, hder ▸ hψs⟩
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => sub_nonneg.2 (Real.smoothTransition.le_one t)
  have hzero : ∀ x, 1 ≤ x → g x = 0 := fun x hx => by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le hx] at ht
    simp [hψ, Real.smoothTransition.one_of_one_le ht.1]
  have hcs : HasCompactSupport (deriv ψ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · have : ψ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds h] with t ht
        simp [hψ, Real.smoothTransition.zero_of_nonpos ht.le]
      rw [this.deriv_eq, deriv_const]
    · have : ψ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h] with t ht
        simp [hψ, Real.smoothTransition.one_of_one_le ht.le]
      rw [this.deriv_eq, deriv_const]
  refine ⟨g, hgs, ?_, fun x => ?_, hzero, ?_, fun j hj => ?_⟩
  · refine Antitone.concaveOn_univ_of_deriv (fun x => (hgd x).differentiableAt) ?_
    rw [hder]
    exact fun a b hab => sub_le_sub_left (Real.smoothTransition.monotone hab) 1
  · rcases le_or_gt 1 x with hx | hx
    · exact (hzero x hx).le
    · simp only [hg]
      rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hx.le fun t _ => hψ0 t
  · simp only [hg]
    rw [intervalIntegral.integral_symm, neg_lt_zero]
    refine intervalIntegral.integral_pos one_pos hψc.continuousOn (fun t _ => hψ0 t)
      ⟨0, by simp, ?_⟩
    simp [hψ, Real.smoothTransition.zero_of_nonpos le_rfl]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [iteratedDeriv_succ', hder]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨1, fun x => ?_⟩
      rw [iteratedDeriv_zero, abs_of_nonneg (hψ0 x)]
      exact sub_le_self _ (Real.smoothTransition.nonneg x)
    · simpa only [Real.norm_eq_abs] using
        exists_norm_iteratedDeriv_le_of_hasCompactSupport_deriv (f := ψ) (j := k)
          (hψs.of_le (by exact_mod_cast le_top)) hcs hk

/-- **Existence of smooth concave cutoff potentials** (Talagrand Eqs. (3.124)--(3.126)): for any
`τ : ℝ`, `ε > 0`, and `n : ℕ`, there exists a `C^∞` concave function `u ≤ 0` vanishing on
`[τ, ∞)` with `exp (u (τ - ε)) ≤ ε` and `|iteratedDeriv j u x| ≤ D` for all `1 ≤ j ≤ n` and
all `x : ℝ`. -/
theorem exists_contDiff_concaveOn_nonpos_eq_zero_of_ge
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ (u : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ u ∧ ConcaveOn ℝ Set.univ u ∧
      (∀ x, u x ≤ 0) ∧ (∀ x, τ ≤ x → u x = 0) ∧ Real.exp (u (τ - ε)) ≤ ε ∧
      0 ≤ D ∧ ∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D := by
  obtain ⟨g, hgs, hgc, hg0, hgz, hgneg, hgb⟩ := exists_smooth_concave_ramp
  have hsingle : ∀ j, ∃ C : ℝ, 1 ≤ j → ∀ x, |iteratedDeriv j g x| ≤ C := fun j => by
    by_cases hj : 1 ≤ j
    · exact (hgb j hj).imp fun _ h _ => h
    · exact ⟨0, fun h => absurd h hj⟩
  choose C hC using hsingle
  set D₀ : ℝ := ∑ j ∈ Finset.range (n + 1), |C j|
  -- rescale and shift the ramp to `[τ - ε, τ]`
  have hg0_neg : 0 < -g 0 := neg_pos.2 hgneg
  set A : ℝ := max 1 (-Real.log ε / (-g 0))
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c : ℝ := ε⁻¹
  set d : ℝ := 1 - τ / ε
  have hc0 : 0 < c := inv_pos.2 hε
  have harg : ∀ x, c * x + d = 1 + ε⁻¹ * (x - τ) := fun x => by
    simp only [c, d]; field_simp; ring
  set u : ℝ → ℝ := fun x => A * g (c * x + d) with hu
  have hus : ContDiff ℝ ∞ u :=
    contDiff_const.mul (hgs.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  refine ⟨u, A * (max 1 c) ^ n * D₀, hus, ?_, fun x => ?_, fun x hx => ?_, ?_,
    by positivity, fun j hj1 hjn x => ?_⟩
  · have h := (hgc.comp_affineMap (AffineMap.lineMap d (c + d))).smul hA0.le
    rw [preimage_univ] at h
    refine h.congr fun x _ => ?_
    simp [hu, AffineMap.lineMap_apply_module', smul_eq_mul, mul_comm c x]
  · exact mul_nonpos_of_nonneg_of_nonpos hA0.le (hg0 _)
  · have h1 : 1 ≤ c * x + d := by
      rw [harg]
      linarith [mul_nonneg hc0.le (sub_nonneg.2 hx)]
    simp only [hu, hgz _ h1, mul_zero]
  · have h0 : c * (τ - ε) + d = 0 := by rw [harg]; field_simp; ring
    have hle : u (τ - ε) ≤ Real.log ε := by
      have h2 : -Real.log ε ≤ A * (-g 0) := (div_le_iff₀ hg0_neg).1 (le_max_right _ _)
      simp only [hu, h0]
      linarith
    exact (Real.exp_le_exp.2 hle).trans_eq (Real.exp_log hε)
  · have hgj : ContDiff ℝ j g := hgs.of_le (by exact_mod_cast le_top)
    have hs : ContDiff ℝ j fun z => g (z + d) := hgj.comp (contDiff_id.add contDiff_const)
    have heq : iteratedDeriv j u x = A * (c ^ j * iteratedDeriv j g (c * x + d)) := by
      rw [hu, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hs c]
      simp only [iteratedDeriv_comp_add_const]
    have hpow : c ^ j ≤ (max 1 c) ^ n :=
      (pow_le_pow_left₀ hc0.le (le_max_right _ _) j).trans
        (pow_le_pow_right₀ (le_max_left _ _) hjn)
    have hgbd : |iteratedDeriv j g (c * x + d)| ≤ D₀ :=
      ((hC j hj1 _).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega)))
    rw [heq, abs_mul, abs_mul, abs_of_pos hA0, abs_pow, abs_of_pos hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hpow hgbd (abs_nonneg _) (by positivity)) hA0.le

/-- A concave penalty that vanishes above `τ` and is at most `log δ` at `τ - δ` grows at least
linearly below `τ - δ`. -/
private theorem sub_le_sub_div_neg_log_mul {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u) {τ δ : ℝ}
    (hu0 : ∀ y, u y ≤ 0) (huτ : u τ = 0) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hcut : Real.exp (u (τ - δ)) ≤ δ) (y : ℝ) :
    τ - y ≤ δ - δ / -Real.log δ * u y := by
  have hlog : 0 < -Real.log δ := neg_pos.2 (Real.log_neg hδ hδ1)
  have hcut' : u (τ - δ) ≤ Real.log δ := (Real.le_log_iff_exp_le hδ).2 hcut
  rcases le_or_gt (τ - δ) y with hy | hy
  · have := mul_nonneg (div_pos hδ hlog).le (neg_nonneg.2 (hu0 y))
    linarith only [hy, this]
  · have hd : 0 < τ - y := by linarith only [hy, hδ]
    have h1 := hu.2 (mem_univ y) (mem_univ τ) (div_pos hδ hd).le
      (sub_nonneg.2 ((div_le_one hd).2 (by linarith only [hy]))) (add_sub_cancel _ _)
    have h2 : (δ / (τ - y)) • y + (1 - δ / (τ - y)) • τ = τ - δ := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [h2, huτ, smul_zero, add_zero, smul_eq_mul] at h1
    have h3 : δ * u y ≤ (τ - y) * Real.log δ := by
      have := mul_le_mul_of_nonneg_left (h1.trans hcut') hd.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hd.ne'] at this
    have h4 : τ - y ≤ δ / -Real.log δ * -u y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
      linarith only [h3]
    linarith only [h4, hδ]

/-- **Steep smooth penalties for all thresholds at once.** For every `ε > 0` and `n` there is a
bound `D` such that every threshold `τ` has a `C^∞` concave nondecreasing function `u ≤ 0` that
vanishes on `[τ, ∞)`, satisfies `exp (u (τ - ε)) ≤ ε` and `τ - y ≤ ε (1 - u y)` for all `y`, and
whose derivatives of the orders `1 ≤ j ≤ n` are at most `D`. -/
theorem exists_forall_exists_contDiff_concaveOn_nonpos_steep {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ D : ℝ, ∀ τ : ℝ, ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ConcaveOn ℝ univ u ∧ Monotone u ∧
      (∀ y, u y ≤ 0) ∧ (∀ y, τ ≤ y → u y = 0) ∧ Real.exp (u (τ - ε)) ≤ ε ∧
      (∀ y, τ - y ≤ ε * (1 - u y)) ∧ ∀ j, 1 ≤ j → j ≤ n → ∀ y, |iteratedDeriv j u y| ≤ D := by
  set δ : ℝ := min ε (Real.exp (-1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : δ ≤ Real.exp (-1) := min_le_right _ _
  have hδ1 : δ < 1 := hδe.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
  have hlogδ : 1 ≤ -Real.log δ := by
    have := Real.log_le_log hδ0 hδe
    rw [Real.log_exp] at this
    linarith only [this]
  obtain ⟨w, D, hs, hconc, hw0, hwz, hlow, -, hD⟩ :=
    exists_contDiff_concaveOn_nonpos_eq_zero_of_ge 0 hδ0 n
  have hwm : Monotone w := hconc.monotone_of_forall_ge_eq hwz
  refine ⟨D, fun τ => ⟨fun y => w (y - τ), hs.comp (contDiff_id.sub contDiff_const), ?_,
    fun x y hxy => hwm (sub_le_sub_right hxy τ), fun y => hw0 _,
    fun y hy => hwz _ (sub_nonneg.2 hy),
    ?_, fun y => ?_, fun j hj hjn y => ?_⟩⟩
  · simpa only [sub_eq_add_neg, preimage_univ, Function.comp_def, add_comm] using
      hconc.translate_right (-τ)
  · refine (Real.exp_le_exp.2 (hwm ?_)).trans (hlow.trans (min_le_left _ _))
    linarith only [min_le_left ε (Real.exp (-1))]
  · have h1 := sub_le_sub_div_neg_log_mul hconc hw0 (hwz 0 le_rfl) hδ0 hδ1 hlow (y - τ)
    have h2 := mul_le_mul_of_nonneg_right ((div_le_self hδ0.le hlogδ).trans (min_le_left _ _))
      (neg_nonneg.2 (hw0 (y - τ)))
    linarith only [h1, h2, min_le_left ε (Real.exp (-1))]
  · rw [iteratedDeriv_comp_sub_const]
    exact hD j hj hjn _
