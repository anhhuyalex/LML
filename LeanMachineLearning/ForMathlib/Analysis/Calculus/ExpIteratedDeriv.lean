/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Relative bounds for the iterated derivatives of an exponential

The derivatives of `exp ∘ u`, divided by `exp ∘ u`, are polynomials in the derivatives of `u`.

## Main declarations

* `iteratedDeriv_exp_comp_one_two_div`: the first two such ratios are `u'` and `u'' + u'²`.
* `prod_iteratedDeriv_one_exp_comp_div`, `prod_iteratedDeriv_two_exp_comp_div`: products of such
  ratios with two first derivatives or one second derivative.
* `exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le`: if the derivatives of orders
  `1, …, n` of `u` are bounded by `D`, then `|(exp ∘ u)⁽ʲ⁾| ≤ C exp ∘ u` for `j ≤ n`, with `C`
  depending only on `n` and `D`.
* `exists_norm_iteratedDeriv_exp_comp_le_of_forall_le`: if moreover `u ≤ U`, the derivatives of
  `exp ∘ u` are bounded by `C exp U`.
-/

@[expose] public section

open scoped ContDiff

/-- The ratios of the first two derivatives of `exp ∘ u` to `exp ∘ u` are `u'` and `u'' + u'²`. -/
theorem iteratedDeriv_exp_comp_one_two_div {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (x : ℝ) :
    iteratedDeriv 1 (fun y => Real.exp (u y)) x / Real.exp (u x) = deriv u x ∧
      iteratedDeriv 2 (fun y => Real.exp (u y)) x / Real.exp (u x) =
        deriv (deriv u) x + deriv u x ^ 2 := by
  have h1 : deriv (fun y => Real.exp (u y)) = fun y => Real.exp (u y) * deriv u y :=
    funext fun y => ((hu y).hasDerivAt.exp).deriv
  have h2 : deriv (deriv fun y => Real.exp (u y)) x =
      Real.exp (u x) * deriv u x * deriv u x + Real.exp (u x) * deriv (deriv u) x := by
    rw [h1]
    exact (((hu x).hasDerivAt.exp).mul (hu' x).hasDerivAt).deriv
  have he := (Real.exp_pos (u x)).ne'
  constructor
  · rw [iteratedDeriv_one, h1]
    exact mul_div_cancel_left₀ _ he
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
    field_simp
    ring

/-- A product of ratios of derivatives of `exp ∘ u` to `exp ∘ u`, of order one at two indices and
of order zero at the others, is the product of the two values of `u'`. -/
theorem prod_iteratedDeriv_one_exp_comp_div {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) {i j : ι} (hij : i ≠ j) (x : ι → ℝ) :
    ∏ k, iteratedDeriv (if k = i ∨ k = j then 1 else 0) (fun y => Real.exp (u y)) (x k) /
      Real.exp (u (x k)) = deriv u (x i) * deriv u (x j) := by
  have h1 (y : ℝ) : iteratedDeriv 1 (fun y => Real.exp (u y)) y / Real.exp (u y) = deriv u y := by
    rw [iteratedDeriv_one, ((hu y).hasDerivAt.exp).deriv]
    exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
  rw [Fintype.prod_eq_mul i j hij fun k hk => by
    rw [ite_eq_right (not_or.2 hk), iteratedDeriv_zero, div_self (Real.exp_pos _).ne']]
  simp only [true_or, or_true, ite_true, h1]

/-- A product of ratios of derivatives of `exp ∘ u` to `exp ∘ u`, of order two at one index and of
order zero at the others, is `u'' + u'²` at that index. -/
theorem prod_iteratedDeriv_two_exp_comp_div {ι : Type*} [Fintype ι] [DecidableEq ι] {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (i : ι) (x : ι → ℝ) :
    ∏ k, iteratedDeriv (if k = i then 2 else 0) (fun y => Real.exp (u y)) (x k) /
      Real.exp (u (x k)) = deriv (deriv u) (x i) + deriv u (x i) ^ 2 := by
  rw [Fintype.prod_eq_single i fun k hk => by
    rw [ite_eq_right hk, iteratedDeriv_zero, div_self (Real.exp_pos _).ne']]
  simp only [ite_true, (iteratedDeriv_exp_comp_one_two_div hu hu' _).2]

/-- Bounded positive-order derivatives of a real function give relative bounds on the
derivatives of its exponential. The highest derivative can be discontinuous. -/
theorem exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le (n : ℕ) (D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ → ℝ,
      (∀ j < n, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D) →
      (∀ j < n, Differentiable ℝ (iteratedDeriv j (Real.exp ∘ u))) ∧
      ∀ j ≤ n, ∀ x, |iteratedDeriv j (Real.exp ∘ u) x| ≤ C * Real.exp (u x) := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun u _ _ => ⟨fun j hj => (Nat.not_lt_zero j hj).elim,
      fun j hj x => ?_⟩⟩
    rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, one_mul]
    exact (abs_of_pos (Real.exp_pos (u x))).le
  | succ n ih =>
    obtain ⟨C, hC, hAll⟩ := ih
    set B : ℝ := match n with
      | 0 => max D 0
      | k + 1 => (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (2 * max D 0 * C) with hBdef
    have hB₀ : 0 ≤ B := by
      rw [hBdef]
      cases n <;> positivity
    refine ⟨C + B, by linarith, fun u hd hD => ?_⟩
    let W := Real.exp ∘ u
    change (∀ j < n + 1, Differentiable ℝ (iteratedDeriv j W)) ∧
      ∀ j ≤ n + 1, ∀ x, |iteratedDeriv j W x| ≤ (C + B) * W x
    have hW (x : ℝ) : 0 < W x := Real.exp_pos _
    obtain ⟨hprev, hB⟩ := hAll u (fun j hj => hd j (by omega))
      (fun j hj hj' x => hD j hj (by omega) x)
    have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hd 0 (by omega)
    have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 1 le_rfl (by omega) 0)
    have hfirst : deriv W = fun x => deriv u x * W x := by
      funext x
      exact ((hu x).hasDerivAt.exp.deriv).trans (mul_comm _ _)
    have htop : Differentiable ℝ (iteratedDeriv n W) ∧
        ∀ x, |iteratedDeriv (n + 1) W x| ≤ B * W x := by
      cases n with
      | zero =>
        refine ⟨by
          rw [iteratedDeriv_zero]
          change Differentiable ℝ (fun x => Real.exp (u x))
          exact hu.exp, fun x => ?_⟩
        rw [iteratedDeriv_one, hfirst, abs_mul, abs_of_pos (hW x)]
        simp only [hBdef, max_eq_left hD₀]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [iteratedDeriv_one] using hD 1 le_rfl le_rfl x) (hW x).le
      | succ k =>
        have hcu : ContDiff ℝ k (deriv u) :=
          contDiff_of_differentiable_iteratedDeriv (n := (k : ℕ∞)) fun j hj => by
            rw [← iteratedDeriv_succ']
            exact hd _ (by have : j ≤ k := by exact_mod_cast hj
                           omega)
        have hcW : ContDiff ℝ k W :=
          contDiff_of_differentiable_iteratedDeriv (n := (k : ℕ∞)) fun j hj =>
            hprev j (by have : j ≤ k := by exact_mod_cast hj
                        omega)
        have hprod (x : ℝ) : iteratedDeriv (k + 1) W x =
            ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℝ) * (iteratedDeriv (i + 1) u x * iteratedDeriv (k - i) W x) := by
          rw [iteratedDeriv_succ', hfirst,
            iteratedDeriv_fun_mul hcu.contDiffAt hcW.contDiffAt]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [iteratedDeriv_succ', mul_assoc]
        let p (i : ℕ) (x : ℝ) := (k.choose i : ℝ) *
          (iteratedDeriv (i + 2) u x * iteratedDeriv (k - i) W x +
            iteratedDeriv (i + 1) u x * iteratedDeriv (k - i + 1) W x)
        have hder (x : ℝ) : HasDerivAt (iteratedDeriv (k + 1) W)
            (∑ i ∈ Finset.range (k + 1), p i x) x := by
          rw [show iteratedDeriv (k + 1) W = _ from funext hprod]
          refine HasDerivAt.fun_sum fun i hi => ?_
          have hir : i ≤ k := by have := Finset.mem_range.mp hi; omega
          have hdi := ((hd (i + 1) (by omega)) x).hasDerivAt
          have hdw := ((hprev (k - i) (by omega)) x).hasDerivAt
          have hi_order : 1 + (i + 1) = i + 2 := by omega
          simpa only [p, ← iteratedDeriv_succ, add_comm, Pi.mul_apply, hi_order] using
            (hdi.mul hdw).const_mul (k.choose i : ℝ)
        refine ⟨fun x => (hder x).differentiableAt, fun x => ?_⟩
        rw [iteratedDeriv_succ, (hder x).deriv]
        calc
          |∑ i ∈ Finset.range (k + 1), p i x|
              ≤ ∑ i ∈ Finset.range (k + 1), |p i x| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * D * C * W x) := by
            apply Finset.sum_le_sum
            intro i hi
            have hir : i ≤ k := by have := Finset.mem_range.mp hi; omega
            dsimp only [p]
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have hu1 := hD (i + 2) (by omega) (by omega) x
            have hu2 := hD (i + 1) (by omega) (by omega) x
            have hw1 : |iteratedDeriv (k - i) W x| ≤ C * W x := hB _ (by omega) x
            have hw2 : |iteratedDeriv (k - i + 1) W x| ≤ C * W x := hB _ (by omega) x
            have ha := mul_le_mul hu1 hw1 (abs_nonneg _) hD₀
            have hb := mul_le_mul hu2 hw2 (abs_nonneg _) hD₀
            exact (add_le_add ha hb).trans_eq (by ring)
          _ = B * W x := by
            rw [← Finset.sum_mul]
            simp only [hBdef, max_eq_left hD₀]
            ring
    obtain ⟨hDiff, hh⟩ := htop
    refine ⟨fun j hj => ?_, fun j hj x => ?_⟩
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hprev j h
      · exact hDiff
    · rcases lt_or_eq_of_le hj with h | rfl
      · exact (hB j (by omega) x).trans
          (mul_le_mul_of_nonneg_right (by linarith) (hW x).le)
      · exact (hh x).trans (mul_le_mul_of_nonneg_right (by linarith) (hW x).le)

/-- For a real function bounded above, the derivatives of its exponential are bounded by a
constant which depends only on the order and on the bounds of the derivatives of the function,
times the exponential of the upper bound. -/
theorem exists_norm_iteratedDeriv_exp_comp_le_of_forall_le (n : ℕ) (D : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → ℝ) (U : ℝ), (∀ x, u x ≤ U) →
      (∀ j < n, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D) →
      (∀ j < n, Differentiable ℝ (iteratedDeriv j (Real.exp ∘ u))) ∧
        ∀ j ≤ n, ∀ x, ‖iteratedDeriv j (Real.exp ∘ u) x‖ ≤ C * Real.exp U := by
  obtain ⟨C, hC, h⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le n D
  refine ⟨C, hC, fun u U hU hd hD => ?_⟩
  obtain ⟨hdf, hb⟩ := h u hd hD
  exact ⟨hdf, fun j hj x => (hb j hj x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (hU x)) (zero_le_one.trans hC))⟩
