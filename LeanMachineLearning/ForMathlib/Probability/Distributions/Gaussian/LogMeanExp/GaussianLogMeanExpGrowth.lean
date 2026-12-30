/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# The log-mean-exponential over Gaussian noise for functions of linear growth

A measurable function `U : ℝ → ℝ` with `U = O(1 + |x|)` on the whole line has all exponential
moments under a Gaussian law. This class contains the bounded measurable functions and the Lipschitz
functions, and it is closed under the operator `x ↦ logMeanExp (U (x + δ y))` with a standard
Gaussian `y`. Hence the operator can be iterated without further hypotheses.

The growth hypothesis is written `U =O[⊤] fun x => 1 + |x|`.

## Main declarations

* `isBigO_one_add_abs_of_forall_abs_le_mul`: the class from the bound `|U x| ≤ C (1 + |x|)`.
* `LipschitzWith.isBigO_one_add_abs`, `isBigO_one_add_abs_of_forall_abs_le`,
  `isBigO_of_oscillation`: Lipschitz functions, bounded functions, and functions of bounded
  oscillation.
* `ProbabilityTheory.integrable_exp_mul_comp_gaussianReal_of_isBigO`: all exponential moments.
* `ProbabilityTheory.logMeanExp_comp_add_linear_gaussianReal`: a linear term shifts the starting
  point.
* `ProbabilityTheory.measurable_logMeanExp_prod_right`: measurability in a parameter.
* `ProbabilityTheory.measurable_logMeanExp_comp_gaussianReal`,
  `ProbabilityTheory.isBigO_logMeanExp_comp_gaussianReal`: the class is closed under the operator.
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics
open scoped NNReal

/-- A Lipschitz function has linear growth. -/
theorem LipschitzWith.isBigO_one_add_abs {U : ℝ → ℝ} {K : ℝ≥0} (hU : LipschitzWith K U) :
    U =O[⊤] fun x => 1 + |x| := by
  refine isBigO_top.2 ⟨max K ‖U 0‖, fun x => ?_⟩
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)]
  exact hU.norm_le_max_mul_one_add_norm x

/-- A function with `|U x| ≤ C (1 + |x|)` has linear growth. -/
theorem isBigO_one_add_abs_of_forall_abs_le_mul {U : ℝ → ℝ} {C : ℝ}
    (hU : ∀ x, |U x| ≤ C * (1 + |x|)) : U =O[⊤] fun x => 1 + |x| :=
  isBigO_top.2 ⟨C, fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)] using hU x⟩

/-- The composition of a function of linear growth with a multiple has linear growth. -/
theorem isBigO_one_add_abs_comp_mul {f : ℝ → ℝ} (hfO : f =O[⊤] fun x => 1 + |x|) (t : ℝ) :
    (fun y => f (t * y)) =O[⊤] fun x => 1 + |x| := by
  refine (hfO.comp_tendsto (k := fun y => t * y) tendsto_top).trans ?_
  refine isBigO_top.2 ⟨max 1 |t|, fun y => ?_⟩
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |t| * |y|), abs_of_nonneg
    (by positivity : 0 ≤ 1 + |y|), mul_add, mul_one]
  exact add_le_add (le_max_left _ _)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- A bounded function has linear growth. -/
theorem isBigO_one_add_abs_of_forall_abs_le {U : ℝ → ℝ} {C : ℝ} (hU : ∀ x, |U x| ≤ C) :
    U =O[⊤] fun x => 1 + |x| :=
  isBigO_one_add_abs_of_forall_abs_le_mul fun x => (hU x).trans
    (le_mul_of_one_le_right ((abs_nonneg _).trans (hU 0)) (by linarith [abs_nonneg x]))

/-- A function of bounded oscillation has linear growth. -/
theorem isBigO_of_oscillation {U : ℝ → ℝ} {C : ℝ} (hC : ∀ x y, |U x - U y| ≤ C * (1 + |x - y|)) :
    U =O[⊤] fun x => 1 + |x| :=
  isBigO_one_add_abs_of_forall_abs_le_mul (C := |U 0| + |C|) fun x => by
    have h1 := (hC x 0).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 := abs_sub_abs_le_abs_sub (U x) (U 0)
    rw [sub_zero] at h1
    nlinarith [mul_nonneg (abs_nonneg (U 0)) (abs_nonneg x)]

/-- A function of linear growth satisfies `|U x| ≤ C (1 + |x|)` for a constant `C ≥ 0`. -/
theorem Asymptotics.IsBigO.exists_abs_le_one_add_abs {U : ℝ → ℝ}
    (hU : U =O[⊤] fun x => 1 + |x|) : ∃ C, 0 ≤ C ∧ ∀ x, |U x| ≤ C * (1 + |x|) := by
  obtain ⟨C, hC, h⟩ := hU.exists_nonneg
  refine ⟨C, hC, fun x => ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg x))] using
    isBigOWith_top.1 h x

namespace ProbabilityTheory

variable {U : ℝ → ℝ}

/-- **A measurable function of linear growth has all exponential moments** under a Gaussian law. -/
theorem integrable_exp_mul_comp_gaussianReal_of_isBigO (hU : Measurable U)
    (hO : U =O[⊤] fun x => 1 + |x|) (t x δ : ℝ) :
    Integrable (fun y => Real.exp (t * U (x + δ * y))) (gaussianReal 0 1) := by
  obtain ⟨C, hC, h⟩ := hO.exists_abs_le_one_add_abs
  refine ((integrable_exp_mul_abs_gaussianReal (|t| * (C * |δ|))).const_mul
    (Real.exp (|t| * (C * (1 + |x|))))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
  calc t * U (x + δ * y) ≤ |t| * |U (x + δ * y)| := (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |t| * (C * (1 + (|x| + |δ| * |y|))) := by
        gcongr; exact (h _).trans (by gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul]))
    _ = _ := by ring

/-- A measurable function of linear growth is integrable under a Gaussian law. -/
theorem integrable_comp_gaussianReal_of_isBigO (hU : Measurable U)
    (hO : U =O[⊤] fun x => 1 + |x|) (x δ : ℝ) :
    Integrable (fun y => U (x + δ * y)) (gaussianReal 0 1) := by
  obtain ⟨C, -, h⟩ := hO.exists_abs_le_one_add_abs
  exact (((integrable_const 1).add
    (LipschitzWith.id.integrable_comp_add_mul_gaussianReal x δ).abs).const_mul C).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => h _)

/-- **A linear term in a Gaussian log-mean-exponential** shifts the starting point. This is the
change of the mean of a Gaussian variable under an exponential tilt. -/
theorem logMeanExp_comp_add_linear_gaussianReal (hU : Measurable U)
    (hO : U =O[⊤] fun x => 1 + |x|) (t x δ b c : ℝ) :
    logMeanExp (fun y => U (x + δ * y) + (b * y + c)) (gaussianReal 0 1) t =
      logMeanExp (fun y => U (x + δ * (t * b) + δ * y)) (gaussianReal 0 1) t +
        (t * b ^ 2 / 2 + c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hy : Integrable (fun y : ℝ => b * y) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul b
    simp only [logMeanExp_zero, zero_mul, mul_zero, add_zero, zero_div, zero_add]
    have h1 : ∫ y, (b * y + c) ∂gaussianReal 0 1 = c := by
      rw [integral_add hy (integrable_const c), integral_const_mul, integral_id_gaussianReal]
      simp
    exact (integral_add (integrable_comp_gaussianReal_of_isBigO hU hO x δ)
      (hy.add (integrable_const c))).trans (congrArg _ h1)
  · have h1 (y : ℝ) : Real.exp (t * (U (x + δ * y) + (b * y + c))) =
        Real.exp (t * (t * b ^ 2 / 2 + c)) *
          (Real.exp (t * U (x + δ * y)) * Real.exp (t * b * y - (t * b) ^ 2 / 2)) := by
      simp only [← Real.exp_add]
      ring_nf
    have h2 := integral_gaussianReal_add_const_eq (fun u => Real.exp (t * U (x + δ * u))) (t * b)
    have h3 (y : ℝ) : x + δ * (y + t * b) = x + δ * (t * b) + δ * y := by ring
    simp only [h3] at h2
    simp only [logMeanExp_of_ne_zero ht, h1]
    rw [integral_const_mul, ← h2, Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hU hO t _ δ)).ne', Real.log_exp]
    field_simp
    ring

/-- **A linear term in the density of a tilted Gaussian mean** shifts the variable. This is the
change of the mean of a Gaussian variable under an exponential tilt. No measurability is needed. -/
theorem integral_tilted_add_linear_gaussianReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : ℝ → ℝ) (Y : ℝ → F) (b c : ℝ) :
    ∫ y, Y y ∂(gaussianReal 0 1).tilted (fun y => U y + (b * y + c)) =
      ∫ y, Y (y + b) ∂(gaussianReal 0 1).tilted fun y => U (y + b) := by
  have h1 := integral_gaussianReal_add_const_eq_smul (fun u => Real.exp (U u) • Y u) b
  have h2 := integral_gaussianReal_add_const_eq (fun u => Real.exp (U u)) b
  have h3 (y : ℝ) : Real.exp (U y + (b * y + c)) =
      Real.exp (c + b ^ 2 / 2) * (Real.exp (U y) * Real.exp (b * y - b ^ 2 / 2)) := by
    simp only [← Real.exp_add]
    ring_nf
  rw [integral_tilted_eq_inv_smul, integral_tilted_eq_inv_smul, h1, h2]
  simp only [h3, mul_smul, integral_const_mul, integral_smul, mul_inv]
  rw [smul_comm (∫ y, _ ∂_)⁻¹, inv_smul_smul₀ (Real.exp_pos _).ne']
  simp only [smul_comm (Real.exp (U _))]

/-- **The vector space of measurable functions of linear growth** on the line. It contains the
bounded measurable functions and the Lipschitz functions. -/
def measurableLinearGrowth : Submodule ℝ (ℝ → ℝ) where
  carrier := {U | Measurable U ∧ U =O[⊤] fun x => 1 + |x|}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨measurable_zero, isBigO_zero _ _⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.const_smul_left c⟩

theorem mem_measurableLinearGrowth :
    U ∈ measurableLinearGrowth ↔ Measurable U ∧ U =O[⊤] fun x => 1 + |x| := .rfl

/-- The log-mean-exponential of a jointly measurable function over one of the two variables is a
measurable function of the other variable. -/
theorem measurable_logMeanExp_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure β} [SFinite μ] {F : α → β → ℝ} (hF : Measurable (Function.uncurry F)) (t : ℝ) :
    Measurable fun a => logMeanExp (F a) μ t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa only [logMeanExp_zero] using hF.stronglyMeasurable.integral_prod_right.measurable
  · simp only [logMeanExp_of_ne_zero ht]
    exact ((hF.const_mul t).exp.stronglyMeasurable.integral_prod_right (f := fun a y =>
      Real.exp (t * F a y))).measurable.log.const_mul t⁻¹

/-- The log-mean-exponential over Gaussian noise of a measurable function is measurable in the
starting point. -/
theorem measurable_logMeanExp_comp_gaussianReal (hU : Measurable U) (t δ : ℝ) :
    Measurable fun x => logMeanExp (fun y => U (x + δ * y)) (gaussianReal 0 1) t :=
  measurable_logMeanExp_prod_right (F := fun x y => U (x + δ * y))
    (hU.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + δ * p.2)) t

/-- The log-mean-exponential over Gaussian noise preserves linear growth. -/
theorem isBigO_logMeanExp_comp_gaussianReal (hU : Measurable U) (hO : U =O[⊤] fun x => 1 + |x|)
    (t δ : ℝ) :
    (fun x => logMeanExp (fun y => U (x + δ * y)) (gaussianReal 0 1) t) =O[⊤]
      fun x => 1 + |x| := by
  obtain ⟨C, hC, h⟩ := hO.exists_abs_le_one_add_abs
  have hle : ∀ x y, |U (x + δ * y)| ≤ C * |x| + C * (1 + |δ * y|) := fun x y =>
    calc _ ≤ C * (1 + |x + δ * y|) := h _
      _ ≤ C * (1 + (|x| + |δ * y|)) := by gcongr; exact abs_add_le _ _
      _ = _ := by ring
  have hV : LipschitzWith (C * |δ|).toNNReal fun y : ℝ => C * (1 + |δ * y|) :=
    .of_dist_le_mul fun y z => by
      rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq, ← mul_sub,
        add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hC]
      calc C * |(|δ * y| - |δ * z|)| ≤ C * |δ * y - δ * z| := by
            exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le (δ * y) (δ * z)) hC
        _ = C * |δ| * |y - z| := by rw [← mul_sub, abs_mul, mul_assoc]
  have hV' : LipschitzWith (C * |δ|).toNNReal fun y : ℝ => -(C * (1 + |δ * y|)) := hV.neg
  have hi : ∀ {V : ℝ → ℝ} {K : ℝ≥0}, LipschitzWith K V → Integrable V (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (t * V y)) (gaussianReal 0 1) := fun hV =>
    ⟨by simpa using hV.integrable_comp_add_mul_gaussianReal 0 1,
      by simpa using hV.integrable_exp_mul_gaussianReal (m := 0) (v := 1) t 0 1⟩
  set A := logMeanExp (fun y => C * (1 + |δ * y|)) (gaussianReal 0 1) t
  set A' := logMeanExp (fun y => -(C * (1 + |δ * y|))) (gaussianReal 0 1) t
  have hUi := integrable_comp_gaussianReal_of_isBigO hU hO
  have hUe := integrable_exp_mul_comp_gaussianReal_of_isBigO hU hO t
  have hc : ∀ {V : ℝ → ℝ} {K : ℝ≥0}, LipschitzWith K V → ∀ c, LipschitzWith K fun y => V y + c :=
    fun hV c => .of_dist_le_mul fun y z => by simpa using hV.dist_le_mul y z
  refine isBigO_top.2 ⟨C + |A| + |A'|, fun x => ?_⟩
  have h1 : logMeanExp (fun y => U (x + δ * y)) (gaussianReal 0 1) t ≤ A + C * |x| := by
    rw [← logMeanExp_add_const (fun _ => (hi hV).1) (hi hV).2]
    exact logMeanExp_le_logMeanExp (fun _ => hUi x δ) (hUe x δ) (fun _ => (hi (hc hV _)).1)
      (hi (hc hV _)).2 (ae_of_all _ fun y => by linarith [le_abs_self (U (x + δ * y)), hle x y])
  have h2 : A' + -(C * |x|) ≤ logMeanExp (fun y => U (x + δ * y)) (gaussianReal 0 1) t := by
    rw [← logMeanExp_add_const (fun _ => (hi hV').1) (hi hV').2]
    exact logMeanExp_le_logMeanExp (fun _ => (hi (hc hV' _)).1) (hi (hc hV' _)).2
      (fun _ => hUi x δ) (hUe x δ)
      (ae_of_all _ fun y => by linarith [neg_abs_le (U (x + δ * y)), hle x y])
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_le]
  have h3 : |A| ≤ |A| * (1 + |x|) := le_mul_of_one_le_right (abs_nonneg _) (by simp)
  have h4 : |A'| ≤ |A'| * (1 + |x|) := le_mul_of_one_le_right (abs_nonneg _) (by simp)
  constructor <;> linarith [le_abs_self A, neg_abs_le A', abs_nonneg A, abs_nonneg A']

end ProbabilityTheory
