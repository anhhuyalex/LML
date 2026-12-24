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
* `hasDerivAt_iteratedDeriv_succ_exp_comp`: the derivative of the Leibniz formula for `exp ∘ u`.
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

/-- **The derivative of the Leibniz formula for `exp ∘ u`.** If the derivatives of `u` of orders
below `k + 2` and those of `exp ∘ u` of orders below `k + 1` are differentiable, then the derivative
of order `k + 1` of `exp ∘ u` is differentiable, although the derivative of order `k + 2` of `u` can
be discontinuous. -/
theorem hasDerivAt_iteratedDeriv_succ_exp_comp {k : ℕ} {u : ℝ → ℝ}
    (hd : ∀ j < k + 2, Differentiable ℝ (iteratedDeriv j u))
    (hW : ∀ j < k + 1, Differentiable ℝ (iteratedDeriv j (Real.exp ∘ u))) (x : ℝ) :
    HasDerivAt (iteratedDeriv (k + 1) (Real.exp ∘ u))
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (iteratedDeriv (i + 2) u x * iteratedDeriv (k - i) (Real.exp ∘ u) x +
          iteratedDeriv (i + 1) u x * iteratedDeriv (k - i + 1) (Real.exp ∘ u) x)) x := by
  have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hd 0 (by omega)
  have hfirst : deriv (Real.exp ∘ u) = fun x => deriv u x * (Real.exp ∘ u) x :=
    funext fun x => ((hu x).hasDerivAt.exp.deriv).trans (mul_comm _ _)
  have hcu : ContDiff ℝ k (deriv u) :=
    contDiff_of_differentiable_iteratedDeriv (n := (k : ℕ∞)) fun j hj => by
      have hjk : j ≤ k := by exact_mod_cast hj
      rw [← iteratedDeriv_succ']
      exact hd _ (by omega)
  have hcW : ContDiff ℝ k (Real.exp ∘ u) :=
    contDiff_of_differentiable_iteratedDeriv (n := (k : ℕ∞)) fun j hj =>
      hW j (Nat.lt_succ_of_le (by exact_mod_cast hj))
  have hprod : iteratedDeriv (k + 1) (Real.exp ∘ u) = fun x => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (iteratedDeriv (i + 1) u x * iteratedDeriv (k - i) (Real.exp ∘ u) x) := by
    funext x
    rw [iteratedDeriv_succ', hfirst, iteratedDeriv_fun_mul hcu.contDiffAt hcW.contDiffAt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_succ', mul_assoc]
  rw [hprod]
  refine HasDerivAt.fun_sum fun i hi => ?_
  have hir : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hdi := ((hd (i + 1) (by omega)) x).hasDerivAt
  have hdw := ((hW (k - i) (by omega)) x).hasDerivAt
  have hi_order : 1 + (i + 1) = i + 2 := by omega
  simpa only [← iteratedDeriv_succ, add_comm, Pi.mul_apply, hi_order] using
    (hdi.mul hdw).const_mul (k.choose i : ℝ)

/-- The derivative of order `n + 1` of `exp ∘ u` is bounded relative to `exp ∘ u` if the derivatives
of `u` are bounded by `D` and the lower derivatives of `exp ∘ u` have the relative bound `C`. The
constant comes from the `2 ^ k` terms of the Leibniz formula, each of which is at most `2 D C`. -/
private theorem abs_iteratedDeriv_succ_exp_comp_le {n : ℕ} {u : ℝ → ℝ} {C D : ℝ} (hC : 1 ≤ C)
    (hd : ∀ j < n + 1, Differentiable ℝ (iteratedDeriv j u))
    (hD : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ x, |iteratedDeriv j u x| ≤ D)
    (hW : ∀ j < n, Differentiable ℝ (iteratedDeriv j (Real.exp ∘ u)))
    (hB : ∀ j ≤ n, ∀ x, |iteratedDeriv j (Real.exp ∘ u) x| ≤ C * Real.exp (u x)) :
    Differentiable ℝ (iteratedDeriv n (Real.exp ∘ u)) ∧ ∀ x,
      |iteratedDeriv (n + 1) (Real.exp ∘ u) x| ≤ 2 ^ n * (2 * D * C) * Real.exp (u x) := by
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 1 le_rfl (by omega) 0)
  cases n with
  | zero =>
    have hu : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hd 0 (by omega)
    have he (x : ℝ) : HasDerivAt (Real.exp ∘ u) (Real.exp (u x) * deriv u x) x :=
      (hu x).hasDerivAt.exp
    refine ⟨iteratedDeriv_zero (f := Real.exp ∘ u) ▸ fun x => (he x).differentiableAt, fun x => ?_⟩
    have h1 : |deriv u x| ≤ D := by simpa only [iteratedDeriv_one] using hD 1 le_rfl le_rfl x
    simp only [zero_add, iteratedDeriv_one, (he x).deriv, abs_mul, Real.abs_exp]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (h1.trans ?_) (Real.exp_pos _).le
    nlinarith
  | succ k =>
    have hder := hasDerivAt_iteratedDeriv_succ_exp_comp hd hW
    refine ⟨fun x => (hder x).differentiableAt, fun x => ?_⟩
    rw [iteratedDeriv_succ, (hder x).deriv]
    have hterm (i : ℕ) (hi : i ∈ Finset.range (k + 1)) : |(k.choose i : ℝ) *
        (iteratedDeriv (i + 2) u x * iteratedDeriv (k - i) (Real.exp ∘ u) x +
          iteratedDeriv (i + 1) u x * iteratedDeriv (k - i + 1) (Real.exp ∘ u) x)| ≤
        (k.choose i : ℝ) * (2 * D * C * Real.exp (u x)) := by
      have hir : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
      rw [abs_mul, abs_mul]
      have ha := mul_le_mul (hD (i + 2) (by omega) (by omega) x) (hB (k - i) (by omega) x)
        (abs_nonneg _) hD₀
      have hb := mul_le_mul (hD (i + 1) (by omega) (by omega) x) (hB (k - i + 1) (by omega) x)
        (abs_nonneg _) hD₀
      exact (add_le_add ha hb).trans_eq (by ring)
    have hsum : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.sum_mul, hsum, ← mul_assoc]
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ k)
    gcongr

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
    refine ⟨C + 2 ^ n * (2 * max D 0 * C), by
      have : 0 ≤ 2 ^ n * (2 * max D 0 * C) := by positivity
      linarith, fun u hd hD => ?_⟩
    obtain ⟨hprev, hB⟩ := hAll u (fun j hj => hd j (by omega))
      (fun j hj hj' x => hD j hj (by omega) x)
    obtain ⟨hDiff, htop⟩ := abs_iteratedDeriv_succ_exp_comp_le hC hd
      (fun j hj hj' x => (hD j hj hj' x).trans (le_max_left D 0)) hprev hB
    have hsum {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (x : ℝ) : A * Real.exp (u x) ≤
        (A + B) * Real.exp (u x) ∧ B * Real.exp (u x) ≤ (A + B) * Real.exp (u x) :=
      ⟨by gcongr; exact le_add_of_nonneg_right hB, by gcongr; exact le_add_of_nonneg_left hA⟩
    refine ⟨fun j hj => ?_, fun j hj x => ?_⟩
    · rcases (Nat.le_of_lt_succ hj).lt_or_eq with h | rfl
      exacts [hprev j h, hDiff]
    · have h1 := hsum (zero_le_one.trans hC) (by positivity : 0 ≤ 2 ^ n * (2 * max D 0 * C)) x
      rcases hj.lt_or_eq with h | rfl
      exacts [(hB j (by omega) x).trans h1.1, (htop x).trans h1.2]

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
