/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Fluctuations of the derivative at zero of a random convex function

Talagrand, *Spin Glasses*, Lemma 4.5.2. A random function `φ` on `[0, λ₀]` whose derivative moves
by at most `C₁ x` (convexity and `φ'' ≤ C₁`), whose mean `φ̄` has the same property, and whose
values fluctuate by `C₂^{1/2}` around `φ̄`, has a derivative at `0` that fluctuates by about
`(C₁ C₂^{1/2})^{1/2}` around `φ̄' 0`. The proof compares each derivative with a secant slope.

* `abs_sub_slope_le_of_abs_deriv_sub_le`: the deterministic comparison of `f' 0` with the slope.
* `add_add_pow_le`: the three-term power bound `(a + b + c)^n ≤ 3^(n-1) (a^n + b^n + c^n)`.
-/

@[expose] public section

open Set MeasureTheory

namespace ProbabilityTheory

/-- **Derivative at `0` versus the secant slope.** If `f` has derivative `f'` on `[0, t]` and
`|f' x - f' 0| ≤ C x` there, then `|f' 0 - (f t - f 0) / t| ≤ C t / 2`. -/
theorem abs_sub_slope_le_of_abs_deriv_sub_le {f f' : ℝ → ℝ} {t C : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivWithinAt f (f' x) (Icc 0 t) x)
    (h : ∀ x ∈ Icc 0 t, |f' x - f' 0| ≤ C * x) :
    |f' 0 - (f t - f 0) / t| ≤ C * t / 2 := by
  have hcont : ContinuousOn f (Icc 0 t) := fun x hx => (hf x hx).continuousWithinAt
  have hder : ∀ x ∈ interior (Icc 0 t), HasDerivAt f (f' x) x := fun x hx => by
    rw [interior_Icc] at hx
    exact (hf x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  set g : ℝ → ℝ := fun x => f x - f 0 - x * f' 0 - C * x ^ 2 / 2 with hg
  set g' : ℝ → ℝ := fun x => f x - f 0 - x * f' 0 + C * x ^ 2 / 2 with hg'
  have hgd : ∀ x ∈ interior (Icc 0 t), HasDerivAt g (f' x - f' 0 - C * x) x := fun x hx => by
    have := (((hder x hx).sub_const (f 0)).sub ((hasDerivAt_id x).mul_const (f' 0))).sub
      (((hasDerivAt_pow 2 x).const_mul C).div_const 2)
    exact HasDerivAt.congr_deriv this (by simp; ring)
  have hgd' : ∀ x ∈ interior (Icc 0 t), HasDerivAt g' (f' x - f' 0 + C * x) x := fun x hx => by
    have := (((hder x hx).sub_const (f 0)).sub ((hasDerivAt_id x).mul_const (f' 0))).add
      (((hasDerivAt_pow 2 x).const_mul C).div_const 2)
    exact HasDerivAt.congr_deriv this (by simp; ring)
  have hgc : ContinuousOn g (Icc 0 t) := by
    simp only [hg]; fun_prop (disch := exact hcont)
  have hgc' : ContinuousOn g' (Icc 0 t) := by
    simp only [hg']; fun_prop (disch := exact hcont)
  have hanti : AntitoneOn g (Icc 0 t) := antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hgc
    (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hgd x hx).deriv]
      have hx' : x ∈ Icc 0 t := interior_subset hx
      have := (le_abs_self _).trans (h x hx')
      linarith)
  have hmono : MonotoneOn g' (Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hgc'
    (fun x hx => (hgd' x hx).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [(hgd' x hx).deriv]
      have hx' : x ∈ Icc 0 t := interior_subset hx
      have := (abs_le.1 (h x hx')).1
      linarith)
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have h1 : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have e1 := hanti h0 h1 ht.le
  have e2 := hmono h0 h1 ht.le
  simp only [hg, hg'] at e1 e2
  rw [abs_le]
  constructor
  · have : f' 0 - (f t - f 0) / t + C * t / 2 = (-(f t - f 0 - t * f' 0 - C * t ^ 2 / 2)) / t := by
      field_simp; ring
    have h2 : 0 ≤ (-(f t - f 0 - t * f' 0 - C * t ^ 2 / 2)) / t :=
      div_nonneg (by simp at e1; nlinarith) ht.le
    linarith
  · have : (f t - f 0 - t * f' 0 + C * t ^ 2 / 2) / t = (f t - f 0) / t - f' 0 + C * t / 2 := by
      field_simp
    have h2 : 0 ≤ (f t - f 0 - t * f' 0 + C * t ^ 2 / 2) / t :=
      div_nonneg (by simp at e2; nlinarith) ht.le
    linarith

/-- **A three-term power bound.** For nonnegative `a, b, c` and `n ≥ 1`,
`(a + b + c)^n ≤ 3^(n-1) (a^n + b^n + c^n)`. -/
theorem add_add_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (a + b + c) ^ n ≤ 3 ^ (n - 1) * (a ^ n + b ^ n + c ^ n) := by
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : Fin 3 => (1 / 3 : ℝ))
    ![a, b, c] (fun _ _ => by norm_num) (by simp [Finset.sum_const])
    (fun i _ => by fin_cases i <;> simpa) n
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h
  have e : (a + b + c) ^ n = 3 ^ n * (1 / 3 * a + 1 / 3 * b + 1 / 3 * c) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have e2 : (3 : ℝ) ^ n = 3 * 3 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc (a + b + c) ^ n = 3 ^ n * (1 / 3 * a + 1 / 3 * b + 1 / 3 * c) ^ n := e
    _ ≤ 3 ^ n * (1 / 3 * a ^ n + 1 / 3 * b ^ n + 1 / 3 * c ^ n) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 3 ^ (n - 1) * (a ^ n + b ^ n + c ^ n) := by rw [e2]; ring

end ProbabilityTheory
