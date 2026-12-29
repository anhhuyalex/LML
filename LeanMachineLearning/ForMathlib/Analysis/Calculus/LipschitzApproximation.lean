/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Group.EvenFunction
import LeanMachineLearning.ForMathlib.Analysis.Calculus.NegQuadraticBound
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.SecondOrderTangentBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approximation by Lipschitz functions with the same bounds of the second derivative

Let `f` be twice differentiable with `-A ≤ f'' ≤ B`, where `A` and `B` are nonnegative. Then `f` is
the pointwise limit of functions `g n` with bounded derivatives and with `-A ≤ (g n)'' ≤ B` for the
same constants. The derivative of `g n` is the truncation `(n + 1) tanh (f' / (n + 1))` of `f'`. The
functions `g n` are even if `f` is even, and all of them are between the same two functions of
quadratic growth. So a statement about Lipschitz functions whose constants depend on `A` and `B`
only, and not on the Lipschitz constant, passes to functions of quadratic growth.

## Main results

* `mem_Icc_of_deriv_deriv_mem_Icc`: the two bounds of `f`.
* `exists_lipschitz_approximation_of_deriv_deriv_mem_Icc`: the approximation.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

variable {f : ℝ → ℝ} {A B : ℝ}

/-- **The bounds of a function with `-A ≤ f'' ≤ B`:** the function is between
`-(a + b |x| + A x² / 2)` and `a + b |x| + B x² / 2`, if `|f 0| ≤ a` and `|f' 0| ≤ b`. -/
theorem mem_Icc_of_deriv_deriv_mem_Icc {a b : ℝ} (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hAB : ∀ x, deriv (deriv f) x ∈ Icc (-A) B)
    (ha : |f 0| ≤ a) (hb : |deriv f 0| ≤ b) (x : ℝ) :
    f x ∈ Icc (-(a + b * |x| + A / 2 * x ^ 2)) (a + b * |x| + B / 2 * x ^ 2) := by
  have h1 := le_tangent_add_of_deriv2_le (z := x) ordConnected_univ (mem_univ 0)
    (fun z _ => (hf z).hasDerivAt) (fun z _ => (hf' z).hasDerivAt) (fun z _ => (hAB z).2)
    (mem_univ _)
  have h2 := add_mul_sub_add_mul_sq_le_of_le_deriv_deriv (x := x) (y := 0)
    (fun z _ => (hf z).hasDerivAt) (fun z _ => (hf' z).hasDerivAt) (fun z _ => (hAB z).1)
  simp only [sub_zero] at h1 h2
  have h3 : |deriv f 0 * x| ≤ b * |x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg x)
  have h4 := abs_le.1 ha
  have h5 := abs_le.1 h3
  exact ⟨by linarith, by linarith⟩

/-- The truncation of a number by `tanh` converges to the number. -/
private theorem tendsto_natCast_mul_tanh_div (y : ℝ) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) * Real.tanh (y / (n + 1))) atTop (𝓝 y) := by
  have h : HasDerivAt (fun s => Real.tanh (s * y)) y 0 :=
    ((Real.hasDerivAt_tanh_one_sub_sq (0 * y)).comp 0
      ((hasDerivAt_id 0).mul_const y)).congr_deriv (by simp)
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (Nat.one_div_pos_of_nat (α := ℝ)).ne'⟩
  refine (h.tendsto_slope_zero.comp h1).congr fun n => ?_
  simp [div_eq_inv_mul]

/-- The function with the value `f 0` at `0` and the derivative `(n + 1) tanh (f' / (n + 1))` has
bounded derivatives, its derivative at `0` is at most `|f' 0|` in absolute value, and its second
derivative has the bounds of `f''`. -/
private theorem derivative_bounds_integral_tanh {g : ℝ → ℝ} (hf' : Differentiable ℝ (deriv f))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : ∀ x, deriv (deriv f) x ∈ Icc (-A) B) (n : ℕ)
    (hg : g = fun x => f 0 + ∫ t in (0 : ℝ)..x, (n + 1) * Real.tanh (deriv f t / (n + 1))) :
    Differentiable ℝ g ∧ (∀ x, |deriv g x| ≤ n + 1) ∧ Differentiable ℝ (deriv g) ∧
      (∀ x, deriv (deriv g) x ∈ Icc (-A) B) ∧ |deriv g 0| ≤ |deriv f 0| := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hc : Continuous fun t => (n + 1 : ℝ) * Real.tanh (deriv f t / (n + 1)) :=
    continuous_const.mul (Real.continuous_tanh.comp (hf'.continuous.div_const _))
  have h1 (x : ℝ) : HasDerivAt (fun x => f 0 + ∫ t in (0 : ℝ)..x,
      (n + 1) * Real.tanh (deriv f t / (n + 1))) ((n + 1) * Real.tanh (deriv f x / (n + 1))) x :=
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _
  have h2 (x : ℝ) : HasDerivAt (fun x => (n + 1 : ℝ) * Real.tanh (deriv f x / (n + 1)))
      ((1 - Real.tanh (deriv f x / (n + 1)) ^ 2) * deriv (deriv f) x) x :=
    (((Real.hasDerivAt_tanh_one_sub_sq _).comp x
      ((hf' x).hasDerivAt.div_const _)).const_mul _).congr_deriv (by field_simp)
  subst hg
  have e : deriv (fun x => f 0 + ∫ t in (0 : ℝ)..x,
      (n + 1) * Real.tanh (deriv f t / (n + 1))) = _ := funext fun x => (h1 x).deriv
  refine ⟨fun x => (h1 x).differentiableAt, fun x => ?_,
    by rw [e]; exact fun x => (h2 x).differentiableAt, fun x => ?_, ?_⟩
  · rw [e, abs_mul, abs_of_pos hn]
    exact mul_le_of_le_one_right hn.le (Real.abs_tanh_lt_one _).le
  · rw [e, (h2 x).deriv]
    have h3 : 0 ≤ 1 - Real.tanh (deriv f x / (n + 1)) ^ 2 := sub_nonneg.2 (Real.tanh_sq_lt_one _).le
    have h4 : 1 - Real.tanh (deriv f x / (n + 1)) ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left (hAB x).1 h3
    have h6 := mul_le_mul_of_nonneg_left (hAB x).2 h3
    exact ⟨by linarith [mul_le_of_le_one_left hA h4], h6.trans (mul_le_of_le_one_left hB h4)⟩
  · rw [e, abs_mul, abs_of_pos hn]
    refine (mul_le_mul_of_nonneg_left (Real.abs_tanh_le_abs _) hn.le).trans_eq ?_
    rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']

/-- **Approximation by Lipschitz functions.** Let `f` be twice differentiable with `-A ≤ f'' ≤ B`,
where `A` and `B` are nonnegative. Then there are functions `g n` with bounded derivatives and
`-A ≤ (g n)'' ≤ B`, which converge to `f` at every point. They are even if `f` is even, and they
are between the bounds of `f` in `mem_Icc_of_deriv_deriv_mem_Icc`. -/
theorem exists_lipschitz_approximation_of_deriv_deriv_mem_Icc (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : ∀ x, deriv (deriv f) x ∈ Icc (-A) B) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, (f.Even → (g n).Even) ∧ Differentiable ℝ (g n) ∧
      (∀ x, |deriv (g n) x| ≤ n + 1) ∧ Differentiable ℝ (deriv (g n)) ∧
      (∀ x, deriv (deriv (g n)) x ∈ Icc (-A) B) ∧
      ∀ x, g n x ∈ Icc (-(|f 0| + |deriv f 0| * |x| + A / 2 * x ^ 2))
        (|f 0| + |deriv f 0| * |x| + B / 2 * x ^ 2)) ∧
        ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hc (n : ℕ) : Continuous fun t => (n + 1 : ℝ) * Real.tanh (deriv f t / (n + 1)) :=
    continuous_const.mul (Real.continuous_tanh.comp (hf'.continuous.div_const _))
  refine ⟨fun n x => f 0 + ∫ t in (0 : ℝ)..x, (n + 1) * Real.tanh (deriv f t / (n + 1)),
    fun n => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := derivative_bounds_integral_tanh hf' hA hB hAB n rfl
    refine ⟨fun he x => ?_, h1, h2, h3, h4,
      mem_Icc_of_deriv_deriv_mem_Icc h1 h3 h4 (by simp) h5⟩
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
      fun t => (n + 1 : ℝ) * Real.tanh (deriv f t / (n + 1))
    simp only [he.deriv.eq, neg_div, Real.tanh_neg, mul_neg, intervalIntegral.integral_neg,
      neg_zero] at h
    dsimp only
    rw [intervalIntegral.integral_symm, ← h, neg_neg]
  · have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := x) (l := atTop)
      (F := fun (n : ℕ) t => (n + 1 : ℝ) * Real.tanh (deriv f t / (n + 1))) (f := deriv f)
      (fun t => |deriv f t|) (.of_forall fun n => (hc n).aestronglyMeasurable)
      (.of_forall fun n => ae_of_all _ fun t _ => ?_)
      (hf'.continuous.abs.intervalIntegrable _ _)
      (ae_of_all _ fun t _ => tendsto_natCast_mul_tanh_div _)
    · rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hf t)
        (hf'.continuous.intervalIntegrable _ _)] at h
      simpa using h.const_add (f 0)
    · have hn : (0 : ℝ) < n + 1 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
      refine (mul_le_mul_of_nonneg_left (Real.abs_tanh_le_abs _) hn.le).trans_eq ?_
      rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
