/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DescendingSlope
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.Concentration
import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.WeightedPrekopaLeindler
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization

/-!
# Brascamp--Lieb Poincaré inequality

For a uniformly log-concave probability measure, a bounded Lipschitz function has variance bounded
by the integral of its squared descending slope. The proof applies Prékopa--Leindler to
exponentials of the test function, with a penalty given by a finite-radius slope. The general
criterion behind it, `MeasureTheory.variance_le_integral_of_frequently_midpoint_gap`, has no
derivatives and allows any penalty; the version with the inverse Hessian in
`ForMathlib/Probability/Moments/LogConcave/BrascampLieb.lean` uses it too. The slope, its
finite-radius approximations and their measurability are in
`ForMathlib/Analysis/Calculus/DescendingSlope.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

private theorem variance_mul_sq_le_exp_mul_integral_mul_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : MemLp g 2 μ) (t : ℝ)
    (hp : Integrable (fun x => Real.exp (t * g x)) μ)
    (hm : Integrable (fun x => Real.exp (-(t * g x))) μ) :
    t ^ 2 * Var[g; μ] ≤
      (∫ x, Real.exp (t * g x) ∂μ) * (∫ x, Real.exp (-(t * g x)) ∂μ) - 1 := by
  have hd : MemLp (fun z : Ω × Ω => g z.1 - g z.2) 2 (μ.prod μ) :=
    (hg.comp_fst μ).sub (hg.comp_snd μ)
  have hpoint (z : Ω × Ω) : t ^ 2 * (g z.1 - g z.2) ^ 2 ≤
      Real.exp (t * g z.1) * Real.exp (-(t * g z.2)) +
        Real.exp (-(t * g z.1)) * Real.exp (t * g z.2) - 2 := by
    rw [← mul_pow, ← Real.exp_add, ← Real.exp_add,
      show t * g z.1 + -(t * g z.2) = t * (g z.1 - g z.2) by ring,
      show -(t * g z.1) + t * g z.2 = -(t * (g z.1 - g z.2)) by ring]
    exact sq_le_exp_add_exp_neg_sub_two _
  have h := integral_mono (hd.integrable_sq.const_mul (t ^ 2))
    (((hp.mul_prod hm).add (hm.mul_prod hp)).sub (integrable_const (2 : ℝ))) hpoint
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hs := integral_sub ((hp.mul_prod hm).add (hm.mul_prod hp)) (integrable_const (2 : ℝ))
  simp only [Pi.add_apply] at hs
  rw [integral_const_mul, integral_prod_sq_sub_eq_two_mul_variance hg, hs,
    integral_add (hp.mul_prod hm) (hm.mul_prod hp),
    integral_prod_mul (μ := μ) (ν := μ)
      (fun x => Real.exp (t * g x)) (fun x => Real.exp (-(t * g x))),
    integral_prod_mul (μ := μ) (ν := μ)
      (fun x => Real.exp (-(t * g x))) (fun x => Real.exp (t * g x))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith

private theorem variance_le_mul_integral_of_integral_exp_sub_mul_le_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g k : Ω → ℝ} (hg : AEStronglyMeasurable g μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖g x‖ ≤ B) (hk : Integrable k μ) (hk₀ : 0 ≤ᵐ[μ] k)
    {t : ℝ} (ht : 0 < t)
    (hprod : (∫ x, Real.exp (t * g x - t ^ 2 * k x) ∂μ) *
      (∫ x, Real.exp (-(t * g x)) ∂μ) ≤ 1) :
    Var[g; μ] ≤ Real.exp (2 * t * B) * ∫ x, k x ∂μ := by
  have hab (x : Ω) (hx : ‖g x‖ ≤ B) : t * g x ≤ t * B ∧ -(t * g x) ≤ t * B := by
    rw [← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) ht.le,
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hx) ht.le⟩
  have hp' := integrable_exp_of_ae_le (hg.aemeasurable.const_mul t)
    (hB.mono fun x hx => (hab x hx).1)
  have hm' : Integrable (fun x => Real.exp (-(t * g x))) μ :=
    integrable_exp_of_ae_le (hg.aemeasurable.const_mul t).neg (hB.mono fun x hx => (hab x hx).2)
  have hpen : Integrable (fun x => Real.exp (t * g x - t ^ 2 * k x)) μ := by
    simpa only [Pi.sub_apply] using integrable_exp_of_ae_le
      ((hg.aemeasurable.const_mul t).sub (hk.aemeasurable.const_mul (t ^ 2))) (C := t * B) (by
        filter_upwards [hB, hk₀] with x hx hx₀
        exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hx₀)).trans (hab x hx).1)
  have hloss : (∫ x, Real.exp (t * g x) ∂μ) -
      (∫ x, Real.exp (t * g x - t ^ 2 * k x) ∂μ) ≤
        (t ^ 2 * Real.exp (t * B)) * ∫ x, k x ∂μ := by
    rw [← integral_sub hp' hpen, ← integral_const_mul]
    apply integral_mono_ae (hp'.sub hpen) (hk.const_mul _)
    filter_upwards [hB, hk₀] with x hx hx₀
    calc
      _ ≤ Real.exp (t * g x) * (t ^ 2 * k x) :=
        (Real.exp_sub_exp_le_exp_mul_sub _ _).trans_eq (by rw [sub_sub_cancel])
      _ ≤ Real.exp (t * B) * (t ^ 2 * k x) := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (hab x hx).1) (mul_nonneg (sq_nonneg t) hx₀)
      _ = _ := by ring
  have hmb : (∫ x, Real.exp (-(t * g x)) ∂μ) ≤ Real.exp (t * B) := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hm' (integrable_const (Real.exp (t * B)))
        (hB.mono fun x hx => Real.exp_le_exp.2 (hab x hx).2)
  have hk₁ : 0 ≤ ∫ x, k x ∂μ := integral_nonneg_of_ae hk₀
  apply le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
  calc
    t ^ 2 * Var[g; μ] ≤ _ :=
      variance_mul_sq_le_exp_mul_integral_mul_sub_one (MemLp.of_bound hg B hB) t hp' hm'
    _ ≤ ((∫ x, Real.exp (t * g x) ∂μ) - (∫ x, Real.exp (t * g x - t ^ 2 * k x) ∂μ)) *
        (∫ x, Real.exp (-(t * g x)) ∂μ) := by linarith only [hprod]
    _ ≤ ((t ^ 2 * Real.exp (t * B)) * ∫ x, k x ∂μ) * Real.exp (t * B) :=
      mul_le_mul hloss hmb (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
    _ = t ^ 2 * (Real.exp (2 * t * B) * ∫ x, k x ∂μ) := by
      rw [mul_assoc 2, two_mul, Real.exp_add]; ring

section MidpointGap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {C : Set E} {H : E → ℝ}

/-- **Two exponential moments under a potential with a convexity defect.** For the probability
measure with density proportional to `exp (-H)` on the convex set `C`: if `U x + V y` is at most the
convexity defect `H x + H y - 2 H ((x + y) / 2)` for `x, y ∈ C`, then
`(∫ exp U) * (∫ exp V) ≤ 1`. Neither `U` nor `V` needs to be measurable. -/
theorem lintegral_exp_mul_lintegral_exp_le_one_of_midpoint_gap (hCn : NullMeasurableSet C μ₀)
    (hC : Convex ℝ C) {U V : E → ℝ}
    (hUV : ∀ x ∈ C, ∀ y ∈ C, U x + V y ≤ H x + H y - 2 * H ((1 / 2 : ℝ) • (x + y))) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂(μ₀.restrict C).tilted fun x => -H x) *
      (∫⁻ y, ENNReal.ofReal (Real.exp (V y)) ∂(μ₀.restrict C).tilted fun x => -H x) ≤ 1 := by
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hexp (a b : ℝ) : ENNReal.ofReal (Real.exp a) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (Real.exp b) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.exp ((a + b) / 2)) := by
    simp only [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  have key := lintegral_tilted_rpow_mul_lintegral_tilted_rpow_le_of_gap (μ₀ := μ₀) (C := C) (H := H)
    (G := fun x y => (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y))) (s := 1 / 2)
    (u := fun x => ENNReal.ofReal (Real.exp (U x))) (v := fun y => ENNReal.ofReal (Real.exp (V y)))
    (w := 1) (by norm_num) (by norm_num) hCn hC
    (fun x _ y _ => by rw [h2, smul_add]; exact le_of_eq (by ring)) aemeasurable_const
    (fun x hx y hy => by
      rw [h2, hexp, Pi.one_apply, mul_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hUV x hx y hy])))
  rw [h2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at key
  have h1 : ∫⁻ x, (1 : E → ℝ≥0∞) x ∂((μ₀.restrict C).tilted fun x => -H x) ≤ 1 := by
    simpa using prob_le_one
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.one_rpow]
  exact key.trans h1

/-- **The Brascamp--Lieb inequality without derivatives.** Let `g` be bounded and `k` integrable
for the probability measure with density proportional to `exp (-H)` on the convex set `C`. If for
arbitrarily small `t > 0` the convexity defect `H x + H y - 2 H ((x + y) / 2)` is at least
`t (g x - g y) - t² k x` for all `x, y ∈ C`, then the variance of `g` is at most `∫ k`. For smooth
functions the best `k` is `∇g · (∇² H)⁻¹ ∇g`; see
`MeasureTheory.memLp_and_variance_le_integral_of_sq_fderiv_le_mul_hessian`.
If `exp (-H)` is not integrable on `C`, then the measure is zero and the claim is trivial. -/
theorem variance_le_integral_of_frequently_midpoint_gap (hCn : NullMeasurableSet C μ₀)
    (hC : Convex ℝ C) {g k : E → ℝ}
    (hg : AEStronglyMeasurable g ((μ₀.restrict C).tilted fun x => -H x)) {B : ℝ}
    (hB : ∀ᵐ x ∂(μ₀.restrict C).tilted (fun x => -H x), ‖g x‖ ≤ B)
    (hk : Integrable k ((μ₀.restrict C).tilted fun x => -H x))
    (hgk : ∃ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ C, ∀ y ∈ C,
      t * (g x - g y) - t ^ 2 * k x ≤ H x + H y - 2 * H ((1 / 2 : ℝ) • (x + y))) :
    Var[g; (μ₀.restrict C).tilted fun x => -H x] ≤
      ∫ x, k x ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x with hGdef
  rcases eq_or_ne G 0 with h0 | h0
  · simp [h0]
  have hint : Integrable (fun x => Real.exp (-H x)) (μ₀.restrict C) :=
    by_contra fun h => h0 (tilted_of_not_integrable h)
  have : NeZero (μ₀.restrict C) := ⟨fun h => h0 (by rw [hGdef, h, tilted_zero_measure])⟩
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted hint
  have hk₀ : 0 ≤ᵐ[G] k := by
    obtain ⟨t, ht, ht0⟩ := (hgk.and_eventually self_mem_nhdsWithin).exists
    filter_upwards [ae_mem_of_tilted_restrict hCn] with x hx
    have h := ht x hx x hx
    rw [show (1 / 2 : ℝ) • (x + x) = x by module] at h
    exact (mul_nonneg_iff_of_pos_left (pow_pos (mem_Ioi.1 ht0) 2)).1 (by linarith)
  have hvar : ∃ᶠ t : ℝ in 𝓝[>] 0, Var[g; G] ≤ Real.exp (2 * t * B) * ∫ x, k x ∂G := by
    refine (hgk.and_eventually self_mem_nhdsWithin).mono fun t ⟨ht, ht0⟩ => ?_
    refine variance_le_mul_integral_of_integral_exp_sub_mul_le_one hg hB hk hk₀ ht0 ?_
    have h := ENNReal.toReal_mono ENNReal.one_ne_top
      (lintegral_exp_mul_lintegral_exp_le_one_of_midpoint_gap (μ₀ := μ₀) hCn hC
        (U := fun x => t * g x - t ^ 2 * k x) (V := fun y => -(t * g y))
        fun x hx y hy => le_trans (le_of_eq (by ring)) (ht x hx y hy))
    have hm : AEMeasurable (fun x => t * g x - t ^ 2 * k x) G :=
      (hg.aemeasurable.const_mul t).sub (hk.aemeasurable.const_mul (t ^ 2))
    have hm' : AEMeasurable (fun x => -(t * g x)) G := (hg.aemeasurable.const_mul t).neg
    rwa [ENNReal.toReal_mul, ENNReal.toReal_one,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        hm.exp.aestronglyMeasurable,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        hm'.exp.aestronglyMeasurable] at h
  have hlim : Tendsto (fun t : ℝ => Real.exp (2 * t * B) * ∫ x, k x ∂G)
      (𝓝[>] 0) (𝓝 (∫ x, k x ∂G)) := by
    have hc : Continuous fun t : ℝ => Real.exp (2 * t * B) * ∫ x, k x ∂G := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto_of_frequently hlim hvar

end MidpointGap

local notation "descentSup(" E ", " g ", " x ", " r ")" =>
  ⨆ h : {h : E // ‖h‖ ≤ r}, max (g x - g (x + (Subtype.val h))) 0 / ‖(Subtype.val h)‖
local notation "radius(" n ")" => (1 / ((n : ℝ) + 1))

open scoped DescendingSlope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure]
  {C : Set E} {H : E → ℝ} {κ : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The increment of an `A`-Lipschitz function, penalized by the square of its descending slope over
steps of length at most `r`, is at most a quadratic when the factor `t` satisfies `t A < κ r / 2`:
beyond the radius `r` the quadratic bounds the global Lipschitz estimate. -/
private theorem mul_sub_sub_sq_mul_descentSup_le (hκ : 0 < κ) {A : ℝ≥0} {g : E → ℝ}
    (hg : LipschitzWith A g) {r t : ℝ} (ht : 0 < t) (htA : t * (A : ℝ) < κ * r / 2)
    (x y : E) :
    t * (g x - g y) - t ^ 2 * (descentSup(E, g, x, r) ^ 2 / (2 * κ)) ≤ κ / 2 * ‖y - x‖ ^ 2 := by
  by_cases hxy : ‖y - x‖ ≤ r
  · have hlocal : g x - g y ≤ descentSup(E, g, x, r) * ‖y - x‖ := by
      rcases eq_or_ne y x with rfl | hne
      · simp
      have h := le_ciSup (hg.bddAbove_range_max_sub_div_norm x r)
        (⟨y - x, hxy⟩ : {h : E // ‖h‖ ≤ r})
      simp only [add_sub_cancel] at h
      exact (le_max_left _ _).trans ((div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hne))).1 h)
    refine (sub_le_sub_right (mul_le_mul_of_nonneg_left hlocal ht.le) _).trans ?_
    generalize descentSup(E, g, x, r) = L
    field_simp
    nlinarith [sq_nonneg (t * L - κ * ‖y - x‖)]
  · have hbound : g x - g y ≤ (A : ℝ) * ‖y - x‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hg.dist_le_mul x y)
    have hh : t * (A : ℝ) ≤ κ / 2 * ‖y - x‖ := by
      have := mul_le_mul_of_nonneg_left (lt_of_not_ge hxy).le (half_pos hκ).le
      linarith only [htA, this]
    calc
      _ ≤ t * ((A : ℝ) * ‖y - x‖) := (sub_le_self _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left hbound ht.le)
      _ = (t * (A : ℝ)) * ‖y - x‖ := by ring
      _ ≤ _ := by simpa only [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_right hh (norm_nonneg _)

private theorem variance_le_integral_descentSup_sq
    (hC : Convex ℝ C) (hZ : IntegrableOn (fun x => Real.exp (-H x)) C μ₀) (hC0 : μ₀ C ≠ 0)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith A g)
    {B : ℝ} (hB : ∀ᵐ x ∂(μ₀.restrict C).tilted (fun x => -H x), ‖g x‖ ≤ B) {r : ℝ} (hr : 0 < r) :
    Var[g; (μ₀.restrict C).tilted fun x => -H x] ≤
      (2 * κ)⁻¹ * ∫ x, descentSup(E, g, x, r) ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  let k : E → ℝ := fun x => descentSup(E, g, x, r) ^ 2 / (2 * κ)
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted_restrict hC0 hZ
  have hkm : Measurable k := ((hg.measurable_iSup_max_sub_div_norm r).pow_const 2).div_const _
  have hk₀ (x : E) : 0 ≤ k x := div_nonneg (sq_nonneg _) (by positivity)
  have hk : Integrable k G := by
    refine Integrable.of_bound hkm.aestronglyMeasurable ((A : ℝ) ^ 2 / (2 * κ)) ?_
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hk₀ x)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hg.iSup_max_sub_div_norm_nonneg x hr.le)
        (hg.iSup_max_sub_div_norm_le x hr.le) 2) (by positivity)
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (A : ℝ) < κ * r / 2 := by
    have hcont : Continuous fun t : ℝ => t * (A : ℝ) := continuous_id.mul continuous_const
    exact (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using mul_pos hκ hr)
      ).filter_mono nhdsWithin_le_nhds
  have h := variance_le_integral_of_frequently_midpoint_gap (hC.nullMeasurableSet μ₀) hC
    hg.continuous.measurable.aestronglyMeasurable hB hk
    ((hevent.and self_mem_nhdsWithin).mono fun t ht x hx y hy =>
      (mul_sub_sub_sq_mul_descentSup_le hκ hg ht.2 ht.1 x y).trans (by
        have h := hmid x hx y hy
        rw [norm_smul, norm_sub_rev, mul_pow, Real.norm_of_nonneg (by norm_num)] at h
        linarith)).frequently
  simp only [k, div_eq_mul_inv, integral_mul_const] at h
  rwa [mul_comm] at h

/-- **Brascamp--Lieb Poincaré inequality** (Talagrand, Vol. I, (3.157)).
For the probability measure with density proportional to `exp (-H)` on a convex set,
an essentially bounded Lipschitz function has variance at most `(2 * κ)⁻¹` times the
integral of its squared descending slope. The midpoint gap of `H` on the set is
at least `κ * ‖(x - y) / 2‖ ^ 2`.
If `exp (-H)` is not integrable on `C`, or `C` is a null set, the statement holds trivially, because
Mathlib's tilted measure is then zero. -/
theorem variance_le_integral_limsup_sq_of_midpoint_gap
    (hC : Convex ℝ C)
    (hmid : ∀ x ∈ C, ∀ y ∈ C,
      κ * ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2 ≤ (H x + H y) / 2 - H ((1 / 2 : ℝ) • (x + y)))
    (hκ : 0 < κ) {A : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith A g)
    {B : ℝ} (hB : ∀ᵐ x ∂(μ₀.restrict C).tilted (fun x => -H x), ‖g x‖ ≤ B) :
    Integrable (fun x => slope(g, x) ^ 2) ((μ₀.restrict C).tilted fun x => -H x) ∧
      Var[g; (μ₀.restrict C).tilted fun x => -H x] ≤
        (2 * κ)⁻¹ * ∫ x, slope(g, x) ^ 2 ∂((μ₀.restrict C).tilted fun x => -H x) := by
  set G := (μ₀.restrict C).tilted fun x => -H x
  have hm (n : ℕ) : Measurable (fun x => descentSup(E, g, x, radius(n)) ^ 2) :=
    (hg.measurable_iSup_max_sub_div_norm _).pow_const 2
  have hlim (x : E) : Tendsto (fun n : ℕ => descentSup(E, g, x, radius(n)) ^ 2) atTop
      (𝓝 (slope(g, x) ^ 2)) :=
    (hg.tendsto_iSup_max_sub_div_norm x).pow 2
  have hb (n : ℕ) (x : E) : ‖descentSup(E, g, x, radius(n)) ^ 2‖ ≤ (A : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hg.iSup_max_sub_div_norm_nonneg x (by positivity))
      (hg.iSup_max_sub_div_norm_le x (by positivity)) 2
  refine ⟨hg.integrable_limsup_max_sub_div_norm_sq, ?_⟩
  rcases eq_or_ne G 0 with h0 | h0
  · simp [h0]
  obtain ⟨hC0, hZ⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero h0
  have hi := tendsto_integral_of_dominated_convergence (μ := G) (fun _ => (A : ℝ) ^ 2)
    (fun n => (hm n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ hlim)
  apply ge_of_tendsto (hi.const_mul (2 * κ)⁻¹)
  exact Eventually.of_forall fun n =>
    variance_le_integral_descentSup_sq hC hZ hC0 hmid hκ hg hB
      (show 0 < radius(n) by positivity)

end MeasureTheory
