/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstIteration
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic

/-!
# Exponential moments from a Poincaré inequality

Let `μ` be a law on a finite-dimensional normed space that satisfies the Poincaré inequality with
constant `C`. Then a `K`-Lipschitz function `f` has exponential moments:
`∫ exp (s (f - ∫ f)) dμ ≤ (1 - s² C K² / 4)⁻²` for `s² C K² < 4`. In particular every Lipschitz
function is integrable. No regularity of `μ` is needed, and the constant does not depend on the
dimension. The exponential law shows that Gaussian tails do not follow.

The Poincaré inequality for `exp (s f / 2)` bounds the variance of this function by its second
moment. The Herbst iteration turns this into the bound. The function `f` is first truncated and
then approximated by smooth functions with the same Lipschitz constant.

## Main results

* `MeasureTheory.Measure.PoincareInequality.variance_exp_le_of_lipschitzWith`
* `MeasureTheory.Measure.PoincareInequality.integrable_and_integral_exp_mul_sub_integral_le`

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 3.6, where the Efron-Stein inequality is used in place of the Poincaré
  inequality.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff NNReal Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} {C : ℝ} {K : ℝ≥0} {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The Poincaré inequality for the exponential of a bounded smooth Lipschitz function. -/
private theorem PoincareInequality.variance_exp_le_of_contDiff [IsFiniteMeasure μ]
    (hP : PoincareInequality μ C) (hC : 0 ≤ C) (hf : LipschitzWith K f) (hs : ContDiff ℝ ∞ f)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Var[fun x ↦ Real.exp (f x); μ] ≤ C * K ^ 2 * ∫ x, Real.exp (f x) ^ 2 ∂μ := by
  have hexp (x : E) : ‖Real.exp (f x)‖ ≤ Real.exp M := by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hM x))
  have hgrad (x : E) : ‖fderiv ℝ (fun x ↦ Real.exp (f x)) x‖ ≤ K * Real.exp (f x) := by
    rw [fderiv_exp (hs.differentiable (by simp) x), norm_smul, mul_comm]
    rw [Real.norm_eq_abs, Real.abs_exp]
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ hf
  have hL : MemLp (fun x ↦ Real.exp (f x)) 2 μ :=
    .of_bound hs.exp.continuous.aestronglyMeasurable _ (.of_forall hexp)
  have hgradL : MemLp (fun x ↦ ‖fderiv ℝ (fun x ↦ Real.exp (f x)) x‖) 2 μ := by
    refine .of_bound (hs.exp.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (K * Real.exp M) (.of_forall fun x ↦ ?_)
    rw [norm_norm]
    refine (hgrad x).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hM x))
  refine (hP.apply _ hs.exp hL hgradL).trans ?_
  rw [mul_assoc, ← integral_const_mul ((K : ℝ) ^ 2)]
  refine mul_le_mul_of_nonneg_left (integral_mono hgradL.integrable_sq
    (hL.integrable_sq.const_mul _) fun x ↦ ?_) hC
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2

/-- **The Poincaré inequality for the exponential of a bounded Lipschitz function**:
`Var (exp f) ≤ C K² ∫ exp (2 f)`. -/
theorem PoincareInequality.variance_exp_le_of_lipschitzWith [IsProbabilityMeasure μ]
    (hP : PoincareInequality μ C) (hC : 0 ≤ C) (hf : LipschitzWith K f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    Var[fun x ↦ Real.exp (f x); μ] ≤ C * K ^ 2 * ∫ x, Real.exp (f x) ^ 2 ∂μ := by
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose g hgs hgK hgf using fun n ↦ hf.exists_contDiff_lipschitzWith_dist_lt (hε n)
  have hgM (n : ℕ) (x : E) : |g n x| ≤ M + 1 := by
    have h1 : |g n x - f x| ≤ 1 := (hgf n x).le.trans (by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left n.cast_nonneg)
    linarith [abs_le.1 h1, hM x, abs_sub_abs_le_abs_sub (g n x) (f x)]
  have hlim (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hgf n x).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hexp {u : E → ℝ} {B : ℝ} (hB : ∀ x, |u x| ≤ B) (x : E) :
      ‖Real.exp (u x)‖ ≤ Real.exp B := by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x))
  have hL {u : E → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
      MemLp (fun x ↦ Real.exp (u x)) 2 μ :=
    .of_bound (Real.continuous_exp.comp hu).aestronglyMeasurable _ (.of_forall (hexp hB))
  -- The first two moments of the exponentials converge.
  have hpow (p : ℕ) : Tendsto (fun n ↦ ∫ x, Real.exp (g n x) ^ p ∂μ) atTop
      (𝓝 (∫ x, Real.exp (f x) ^ p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (M + 1) ^ p)
      (fun n ↦ ((Real.continuous_exp.comp (hgs n).continuous).pow p).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hexp (hgM n) x) p
    · exact ((Real.continuous_exp.tendsto _).comp (hlim x)).pow p
  have hvar {u : E → ℝ} (hu : MemLp (fun x ↦ Real.exp (u x)) 2 μ) :
      Var[fun x ↦ Real.exp (u x); μ] =
        ∫ x, Real.exp (u x) ^ 2 ∂μ - (∫ x, Real.exp (u x) ^ 1 ∂μ) ^ 2 := by
    simpa only [pow_one, Pi.pow_apply] using variance_eq_sub hu
  rw [hvar (hL hf.continuous hM)]
  refine le_of_tendsto_of_tendsto' ((hpow 2).sub ((hpow 1).pow 2)) ((hpow 2).const_mul _)
    fun n ↦ ?_
  rw [← hvar (hL (hgs n).continuous (hgM n))]
  exact hP.variance_exp_le_of_contDiff hC (hgK n) (hgs n) (hgM n)

/-- **Exponential moments from a Poincaré inequality.** If `μ` satisfies the Poincaré inequality
with constant `C`, then every `K`-Lipschitz function `f` is integrable, and
`∫ exp (s (f - ∫ f)) dμ ≤ (1 - s² C K² / 4)⁻²` whenever `s² C K² < 4`. -/
theorem PoincareInequality.integrable_and_integral_exp_mul_sub_integral_le
    [IsProbabilityMeasure μ] (hP : PoincareInequality μ C) (hC : 0 ≤ C) (hf : LipschitzWith K f)
    {s : ℝ} (hs : s ^ 2 * (C * K ^ 2) < 4) :
    Integrable f μ ∧ Integrable (fun x ↦ Real.exp (s * (f x - ∫ y, f y ∂μ))) μ ∧
      ∫ x, Real.exp (s * (f x - ∫ y, f y ∂μ)) ∂μ ≤ ((1 - s ^ 2 * (C * K ^ 2) / 4) ^ 2)⁻¹ := by
  refine integrable_and_integral_exp_mul_sub_integral_le_inv_of_variance_exp_truncation_le
    hf.continuous.aemeasurable (fun n c _ ↦ ?_) hs
  have hT : LipschitzWith (‖c‖₊ * K) fun x ↦ c * max (-(n : ℝ)) (min n (f x)) :=
    (lipschitzWith_smul c).comp ((hf.const_min _).const_max _)
  have hb (x : E) : |c * max (-(n : ℝ)) (min n (f x))| ≤ |c| * n := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_max_neg_min_left_le n.cast_nonneg _) (abs_nonneg _)
  refine (hP.variance_exp_le_of_lipschitzWith hC hT hb).trans_eq ?_
  simp only [← Real.exp_natCast_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_pow, sq_abs,
    Nat.cast_ofNat, ← mul_assoc]
  ring

end MeasureTheory.Measure
