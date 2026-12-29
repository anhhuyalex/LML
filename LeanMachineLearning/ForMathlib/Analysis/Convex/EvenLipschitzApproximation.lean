/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Group.EvenFunction
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lipschitz approximation of an even convex function from below

Let `f` be even and twice differentiable with `0 ≤ f'' ≤ L`. Then `f 0 ≤ f x ≤ f 0 + L x² / 2`, and
`f` is the pointwise limit of functions `g n ≤ f` which are Lipschitz, even, and satisfy
`0 ≤ (g n)'' ≤ L` with the same constant. The derivative of `g n` is the truncation
`(n + 1) tanh (f' / (n + 1))` of `f'`. So a statement about Lipschitz functions whose constants
depend on `L` only, and not on the Lipschitz constant, passes to functions of quadratic growth.

## Main results

* `Function.Even.mem_Icc_of_deriv_deriv_mem_Icc`: the two bounds of `f`.
* `Function.Even.exists_lipschitz_approximation_of_deriv_deriv_mem_Icc`: the approximation.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

variable {f : ℝ → ℝ} {L : ℝ}

/-- **The bounds of an even function with `0 ≤ f'' ≤ L`:** `f 0 ≤ f x ≤ f 0 + L x² / 2`. -/
theorem Function.Even.mem_Icc_of_deriv_deriv_mem_Icc (he : f.Even) (hf : Differentiable ℝ f)
    (hf' : Differentiable ℝ (deriv f)) (hL : ∀ x, deriv (deriv f) x ∈ Icc 0 L) (x : ℝ) :
    f x ∈ Icc (f 0) (f 0 + L / 2 * x ^ 2) := by
  have h0 : |(0 : ℝ)| ≤ |x| := by simp
  refine ⟨(convexOn_univ_of_deriv2_nonneg hf hf' fun x => (hL x).1).le_of_abs_le_of_even he h0, ?_⟩
  have h1 (x : ℝ) : HasDerivAt (fun x => L / 2 * x ^ 2 - f x) (L * x - deriv f x) x :=
    ((((hasDerivAt_id x).pow 2).const_mul (L / 2)).sub (hf x).hasDerivAt).congr_deriv (by
      simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring)
  have e1 : deriv (fun x => L / 2 * x ^ 2 - f x) = fun x => L * x - deriv f x :=
    funext fun x => (h1 x).deriv
  have h2 (x : ℝ) : HasDerivAt (fun x => L * x - deriv f x) (L - deriv (deriv f) x) x :=
    (((hasDerivAt_id x).const_mul L).sub (hf' x).hasDerivAt).congr_deriv (by rw [mul_one])
  have hc := convexOn_univ_of_deriv2_nonneg (fun x => (h1 x).differentiableAt)
    (e1 ▸ fun x => (h2 x).differentiableAt) fun x => by
      rw [Function.iterate_succ_apply, Function.iterate_one, e1, (h2 x).deriv]
      exact sub_nonneg.2 (hL x).2
  have h3 := hc.le_of_abs_le_of_even (fun x => by simp only [neg_sq, he.eq]) h0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub] at h3
  linarith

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
bounded derivatives, and its second derivative is between `0` and `f''`. -/
private theorem derivative_bounds_integral_tanh {g : ℝ → ℝ} (hf' : Differentiable ℝ (deriv f))
    (hL : ∀ x, 0 ≤ deriv (deriv f) x) (n : ℕ)
    (hg : g = fun x => f 0 + ∫ t in (0 : ℝ)..x, (n + 1) * Real.tanh (deriv f t / (n + 1))) :
    Differentiable ℝ g ∧ (∀ x, |deriv g x| ≤ n + 1) ∧ Differentiable ℝ (deriv g) ∧
      ∀ x, deriv (deriv g) x ∈ Icc 0 (deriv (deriv f) x) := by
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
    by rw [e]; exact fun x => (h2 x).differentiableAt, fun x => ?_⟩
  · rw [e, abs_mul, abs_of_pos hn]
    exact mul_le_of_le_one_right hn.le (Real.abs_tanh_lt_one _).le
  · rw [e, (h2 x).deriv]
    exact ⟨mul_nonneg (sub_nonneg.2 (Real.tanh_sq_lt_one _).le) (hL x),
      mul_le_of_le_one_left (hL x) (sub_le_self _ (sq_nonneg _))⟩

/-- **Lipschitz approximation of an even convex function.** Let `f` be even with `0 ≤ f'' ≤ L`. Then
there are even functions `g n` with bounded derivatives, with `0 ≤ (g n)'' ≤ L` and
`f 0 ≤ g n ≤ f`, which converge to `f` at every point. -/
theorem Function.Even.exists_lipschitz_approximation_of_deriv_deriv_mem_Icc (he : f.Even)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hL : ∀ x, deriv (deriv f) x ∈ Icc 0 L) :
    ∃ g : ℕ → ℝ → ℝ, (∀ n, (g n).Even ∧ Differentiable ℝ (g n) ∧
      (∀ x, |deriv (g n) x| ≤ n + 1) ∧ Differentiable ℝ (deriv (g n)) ∧
      (∀ x, deriv (deriv (g n)) x ∈ Icc 0 L) ∧ ∀ x, g n x ∈ Icc (f 0) (f x)) ∧
        ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hc (n : ℕ) : Continuous fun t => (n + 1 : ℝ) * Real.tanh (deriv f t / (n + 1)) :=
    continuous_const.mul (Real.continuous_tanh.comp (hf'.continuous.div_const _))
  refine ⟨fun n x => f 0 + ∫ t in (0 : ℝ)..x, (n + 1) * Real.tanh (deriv f t / (n + 1)),
    fun n => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := derivative_bounds_integral_tanh hf' (fun x => (hL x).1) n rfl
    have heven : Function.Even fun x =>
        f 0 + ∫ t in (0 : ℝ)..x, (n + 1) * Real.tanh (deriv f t / (n + 1)) := fun x => by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
        fun t => (n + 1 : ℝ) * Real.tanh (deriv f t / (n + 1))
      simp only [he.deriv.eq, neg_div, Real.tanh_neg, mul_neg, intervalIntegral.integral_neg,
        neg_zero] at h
      dsimp only
      rw [intervalIntegral.integral_symm, ← h, neg_neg]
    have hL' (x : ℝ) := Icc_subset_Icc_right (hL x).2 (h4 x)
    refine ⟨heven, h1, h2, h3, hL', fun x => ⟨?_, ?_⟩⟩
    · simpa using (heven.mem_Icc_of_deriv_deriv_mem_Icc h1 h3 hL' x).1
    · -- the difference `f - g n` is even and convex, and it is `0` at `0`
      have e : deriv (f - fun x => f 0 + ∫ t in (0 : ℝ)..x,
          (n + 1) * Real.tanh (deriv f t / (n + 1))) = deriv f - deriv fun x =>
            f 0 + ∫ t in (0 : ℝ)..x, (n + 1) * Real.tanh (deriv f t / (n + 1)) :=
        funext fun x => deriv_sub (hf x) (h1 x)
      have h := (convexOn_univ_of_deriv2_nonneg (hf.sub h1) (e ▸ hf'.sub h3) fun x => by
        rw [Function.iterate_succ_apply, Function.iterate_one, e, deriv_sub (hf' x) (h3 x)]
        exact sub_nonneg.2 (h4 x).2).le_of_abs_le_of_even (x := 0) (y := x) (fun x => by
          simp only [Pi.sub_apply, he.eq, heven.eq]) (by simp)
      simpa using h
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
