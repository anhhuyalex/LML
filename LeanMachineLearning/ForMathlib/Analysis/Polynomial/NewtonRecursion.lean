/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Analytic.PowerSeriesZero
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentSeries
public import LeanMachineLearning.ForMathlib.Algebra.Polynomial.RootMultiplicityComp
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Newton's recursion for polynomials and divisibility of their coefficients

A polynomial `F (w) = ∑_A t^|A| (1 - w)^(j A)` with `j A ≤ |A|` is the form taken by a
high-temperature expansion. If `log F` is a moment series, Newton's recursion expresses the
moments through the coefficients of `F`, and the `n`-th moment then carries the factor `tⁿ`.

## Main results

* `Polynomial.natCast_mul_coeff_eq_sum_of_log_eval`: Newton's recursion from `log F`.
* `Polynomial.exists_eval_eq_pow_mul_of_recursion`: the `n`-th term of the recursion is `tⁿ`
  times a polynomial in `t`.
* `Polynomial.X_sub_one_pow_dvd_comp_X_sq_of_tanh_identity`: an identity in `t = tanh K` gives
  divisibility by `(y - 1)ⁿ` at `y = a²`, `a = exp (-2 K)`.

## References

* I. Newton's identities relating power sums and coefficients.
-/

public section

open Finset Filter Real
open scoped Topology

namespace Polynomial

/-- The moment series `∑ₖ aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

/-- A recursion whose `i`-th coefficient carries `tⁱ` has solutions which carry `tⁿ`, with
polynomial cofactors that do not depend on `t`. -/
theorem exists_eval_eq_pow_mul_of_recursion (F0 : Polynomial ℝ) (f : ℕ → Polynomial ℝ) (n : ℕ) :
    ∃ q : Polynomial ℝ, ∀ (t : ℝ) (g : ℕ → ℝ), g 0 = 0 →
      (∀ k, F0.eval t * g k = k * (t ^ k * (f k).eval t) -
        ∑ i ∈ Icc 1 k, t ^ i * (f i).eval t * g (k - i)) →
      F0.eval t ^ n * g n = t ^ n * q.eval t := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨0, fun t g h0 _ ↦ by simp [h0]⟩
    choose! q hq using ih
    refine ⟨n * f n * F0 ^ (n - 1) - ∑ i ∈ Icc 1 n, f i * q (n - i) * F0 ^ (i - 1),
      fun t g h0 hg ↦ ?_⟩
    have h1 : F0.eval t ^ n * g n = F0.eval t ^ (n - 1) * (F0.eval t * g n) := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    have h2 (i : ℕ) (hi : i ∈ Icc 1 n) : F0.eval t ^ (n - 1) * (t ^ i * (f i).eval t * g (n - i)) =
        t ^ n * ((f i).eval t * (q (n - i)).eval t * F0.eval t ^ (i - 1)) := by
      obtain ⟨hi1, hin⟩ := mem_Icc.1 hi
      have h3 := hq (n - i) (by lia) t g h0 hg
      rw [show n - 1 = (n - i) + (i - 1) by lia, pow_add,
        show t ^ n = t ^ i * t ^ (n - i) by rw [← pow_add]; congr 1; lia]
      linear_combination (F0.eval t ^ (i - 1) * t ^ i * (f i).eval t) * h3
    rw [h1, hg n, mul_sub, mul_sum, sum_congr rfl h2, ← mul_sum]
    simp only [eval_sub, eval_mul, eval_pow,
      eval_natCast, eval_finsetSum]
    ring

/-- If `(X - 1)ⁿ` divides `P (X²)` it divides `P`. -/
theorem X_sub_one_pow_dvd_of_dvd_comp_X_sq {P : Polynomial ℝ} {n : ℕ}
    (h : (X - C 1) ^ n ∣ P.comp (X ^ 2)) :
    (X - C 1) ^ n ∣ P := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact dvd_zero _
  have hq : (X ^ 2 - C ((X ^ 2 : Polynomial ℝ).eval 1)
      ).rootMultiplicity 1 = 1 := by
    have h1 : (X - C (1 : ℝ)) * (X - C (-1)) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    rw [show (X ^ 2 - C ((X ^ 2 : Polynomial ℝ).eval 1)) =
      (X - C 1) * (X - C (-1)) by
      simp only [eval_pow, eval_X, one_pow, map_neg, C_1]; ring,
      rootMultiplicity_mul h1, rootMultiplicity_X_sub_C,
      rootMultiplicity_X_sub_C]
    norm_num
  have hne : P.comp (X ^ 2) ≠ 0 := fun h0 ↦
    hP (expand_eq_zero (R := ℝ) two_pos |>.1
      (by rwa [expand_eq_comp_X_pow]))
  have h2 := (le_rootMultiplicity_iff hne).2 h
  rw [rootMultiplicity_comp_of_rootMultiplicity_eq_one hq, eval_pow,
    eval_X, one_pow] at h2
  exact (pow_dvd_pow _ h2).trans (P.pow_rootMultiplicity_dvd 1)

/-- The high-temperature polynomial is positive on `(0, 1)`. -/
theorem eval_sum_C_pow_mul_one_sub_X_pow_pos {β : Type*} (E : Finset β)
    (j : Finset β → ℕ) {t : ℝ} (ht : 0 ≤ t) (w : ℝ) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (∑ A ∈ E.powerset, C (t ^ #A) * (1 - X) ^ j A).eval w := by
  have h1 : 0 < 1 - w := by linarith [hw.2]
  simp only [eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_sub, eval_one, eval_X]
  exact sum_pos' (fun A _ ↦ mul_nonneg (pow_nonneg ht _) (pow_nonneg h1.le _))
    ⟨∅, empty_mem_powerset E, by simpa using pow_pos h1 _⟩

/-- The coefficients of the high-temperature polynomial `∑_A t^|A| (1 - w)^(j A)`. -/
theorem coeff_sum_C_mul_one_sub_X_pow {β : Type*} (s : Finset β) (c : β → ℝ) (j : β → ℕ) (i : ℕ) :
    (∑ A ∈ s, C (c A) * (1 - X) ^ j A).coeff i =
      ∑ A ∈ s, c A * ((-1) ^ i * ((j A).choose i : ℝ)) := by
  have h (d : ℕ) : ((1 - X : Polynomial ℝ) ^ d).coeff i = (-1) ^ i * d.choose i := by
    rw [show (1 - X : Polynomial ℝ) = (X + 1).comp (-X) by
      simp [sub_eq_neg_add], ← pow_comp, ← neg_one_mul (X : Polynomial ℝ),
      show (-1 : Polynomial ℝ) = C (-1) by simp, comp_C_mul_X_coeff,
      coeff_X_add_one_pow, mul_comm]
  simp only [finsetSum_coeff, coeff_C_mul, h]

/-- Newton's recursion for the high-temperature polynomial: its `i`-th coefficient carries `tⁱ`,
and its constant coefficient is `(1 + t)^|E|`. -/
theorem eval_one_add_X_pow_mul_of_recursion {β : Type*} (E : Finset β) (j : Finset β → ℕ)
    (hj : ∀ A, j A ≤ #A) (t : ℝ) (g : ℕ → ℝ) (k : ℕ)
    (h : (k : ℝ) * (∑ A ∈ E.powerset, C (t ^ #A) * (1 - X) ^ j A).coeff k =
      ∑ p ∈ antidiagonal k,
        (∑ A ∈ E.powerset, C (t ^ #A) * (1 - X) ^ j A).coeff p.1 * g p.2) :
    ((1 + X) ^ #E : Polynomial ℝ).eval t * g k =
      k * (t ^ k * (∑ A ∈ E.powerset, C ((-1) ^ k * ((j A).choose k : ℝ)) *
        X ^ (#A - k)).eval t) - ∑ i ∈ Finset.Icc 1 k, t ^ i *
          (∑ A ∈ E.powerset, C ((-1) ^ i * ((j A).choose i : ℝ)) *
            X ^ (#A - i)).eval t * g (k - i) := by
  have hcoeff (i : ℕ) :
      (∑ A ∈ E.powerset, C (t ^ #A) * (1 - X) ^ j A).coeff i =
      t ^ i * (∑ A ∈ E.powerset, C ((-1) ^ i * ((j A).choose i : ℝ)) *
        X ^ (#A - i)).eval t := by
    rw [coeff_sum_C_mul_one_sub_X_pow, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun A _ ↦ ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    rcases le_or_gt i (#A) with hi | hi
    · rw [show t ^ #A = t ^ i * t ^ (#A - i) by rw [← pow_add, Nat.add_sub_cancel' hi]]
      ring
    · simp [Nat.choose_eq_zero_of_lt ((hj A).trans_lt hi)]
  have h0 : ((1 + X) ^ #E : Polynomial ℝ).eval t =
      (∑ A ∈ E.powerset, C (t ^ #A) * (1 - X) ^ j A).coeff 0 := by
    rw [coeff_sum_C_mul_one_sub_X_pow]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, eval_pow,
      eval_add, eval_one, eval_X]
    rw [add_comm, ← prod_const, prod_add_one]
    exact sum_congr rfl fun A _ ↦ prod_const t
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos k),
    Nat.sub_zero, ← h0] at h
  simp only [Nat.succ_eq_add_one, zero_add, Ico_add_one_right_eq_Icc, hcoeff] at h
  linear_combination -h

/-- The homogenisation of `q` at `((1 - X) : (1 + X))` evaluates `q` at `(1 - a) / (1 + a)`. -/
theorem eval_sum_coeff_mul_one_sub_pow (q : Polynomial ℝ) {a : ℝ} (ha : 1 + a ≠ 0) :
    (∑ d ∈ range (q.natDegree + 1),
      C (q.coeff d) * (1 - X) ^ d * (1 + X) ^ (q.natDegree - d)).eval a =
        q.eval ((1 - a) / (1 + a)) * (1 + a) ^ q.natDegree := by
  rw [eval_eq_sum_range (p := q), sum_mul, eval_finsetSum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdD : d ≤ q.natDegree := Nat.lt_succ_iff.1 (mem_range.1 hd)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_one, eval_X, div_pow]
  rw [show (1 + a) ^ q.natDegree = (1 + a) ^ d * (1 + a) ^ (q.natDegree - d) by
    rw [← pow_add, Nat.add_sub_cancel' hdD]]
  field_simp

/-- A polynomial identity in `t = tanh K` gives divisibility by `(y - 1)ⁿ` at `y = a²`,
`a = exp (-2 K)`. -/
theorem X_sub_one_pow_dvd_comp_X_sq_of_tanh_identity {P q : Polynomial ℝ} {N n : ℕ} {V : ℝ}
    (hV : V ≠ 0)
    (h : ∀ K : ℝ, 0 ≤ K → (1 + tanh K) ^ (N * n) * (-(V * P.eval (Real.exp (-2 * K) ^ 2) / 2)) =
      tanh K ^ n * q.eval (tanh K)) :
    (X - C 1) ^ n ∣ P.comp (X ^ 2) := by
  set D := q.natDegree with hD
  set R : Polynomial ℝ := ∑ d ∈ range (D + 1),
    C (q.coeff d) * (1 - X) ^ d * (1 + X) ^ (D - d) with hR
  set c : ℝ := -(V * 2 ^ (N * n) / 2) with hc
  have hc0 : c ≠ 0 := neg_ne_zero.2 (div_ne_zero (mul_ne_zero hV (by positivity)) two_ne_zero)
  have hpoly : P.comp (X ^ 2) * (C c * (1 + X) ^ (n + D)) =
      (1 - X) ^ n * R * (1 + X) ^ (N * n) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioc_infinite (zero_lt_one' ℝ)).mono
      fun a ha ↦ ?_)
    have h1 : (1 + a) ≠ 0 := by have := ha.1; positivity
    set K := -(log a) / 2 with hK
    have hK0 : 0 ≤ K := by
      have := log_nonpos ha.1.le ha.2
      rw [hK]
      linarith
    have haK : Real.exp (-2 * K) = a := by
      rw [hK, show -2 * (-(log a) / 2) = log a by ring, exp_log ha.1]
    have ht : tanh K = (1 - a) / (1 + a) := by
      have h2 : Real.exp (-K) = a * Real.exp K := by
        rw [← haK, ← Real.exp_add]
        ring_nf
      have h3 : Real.exp K ≠ 0 := (Real.exp_pos K).ne'
      rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, h2]
      field_simp
    have hRa : R.eval a = q.eval ((1 - a) / (1 + a)) * (1 + a) ^ D := by
      rw [hR]
      exact eval_sum_coeff_mul_one_sub_pow q h1
    have h4 := h K hK0
    rw [haK] at h4
    change eval a _ = eval a _
    simp only [eval_mul, eval_comp, eval_pow, eval_X,
      eval_C, eval_add, eval_one, eval_sub, hRa]
    rw [ht, show 1 + (1 - a) / (1 + a) = 2 / (1 + a) by field_simp; ring, div_pow, div_pow] at h4
    rw [hc, pow_add]
    field_simp at h4 ⊢
    linear_combination h4
  have hdvd : (X - C (1 : ℝ)) ^ n ∣
      P.comp (X ^ 2) * (C c * (1 + X) ^ (n + D)) := by
    rw [hpoly, show (1 - X : Polynomial ℝ) = -(X - C 1) by
      rw [C_1]; ring, neg_pow]
    exact ((dvd_mul_left _ _).mul_right R).mul_right _
  refine IsCoprime.dvd_of_dvd_mul_right (IsCoprime.pow_left ?_) hdvd
  refine (isCoprime_mul_unit_left_right (isUnit_C.2 hc0.isUnit) _ _).2
    (IsCoprime.pow_right ?_)
  rw [show (1 + X : Polynomial ℝ) = X - C (-1) by
    rw [map_neg, C_1]; ring]
  exact isCoprime_X_sub_C_of_isUnit_sub (by norm_num)

/-- At a point of `(0, 1)` the generating function of Newton's recursion vanishes. -/
private lemma hasSum_recursion_defect {F : Polynomial ℝ} {m : ℕ → ℝ}
    (hm : ∀ k, m k ∈ Set.Icc (0 : ℝ) 1) {c N C : ℝ}
    (hF : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < F.eval w)
    (hlog : ∀ w ∈ Set.Ioo (0 : ℝ) 1, log (F.eval w) = c - N * S[m, w]) {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (hgC : ∀ k, ‖if k = 0 then (0 : ℝ) else -(N * m k / 2)‖ ≤ C) :
    HasSum (fun k ↦ (k * F.coeff k - ∑ p ∈ antidiagonal k,
      F.coeff p.1 * (if p.2 = 0 then 0 else -(N * m p.2 / 2))) * w ^ k) 0 := by
  set g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -(N * m k / 2) with hg
  have hw1 : w ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
  have hderiv :
      F.derivative.eval w / F.eval w = -(N * ∑' k : ℕ, m (k + 1) * w ^ k / 2) := by
    refine ((Polynomial.hasDerivAt F w).log (hF w hw).ne').unique ?_
    refine (((hasDerivAt_moment_series hm hw1).const_mul N).const_sub c).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hw] with v hv using hlog v hv
  have hFsum : HasSum (fun k ↦ F.coeff k * w ^ k) (F.eval w) := by
    rw [eval_eq_sum, sum_def]
    exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      simp [notMem_support_iff.1 hk]
  have hgsum : Summable fun k ↦ ‖g k * w ^ k‖ := by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hw.1.le hw.2).mul_left C)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hw.1.le]
    exact mul_le_mul_of_nonneg_right (hgC k) (pow_nonneg hw.1.le _)
  have hG : ∑' k, g k * w ^ k = w * -(N * ∑' k : ℕ, m (k + 1) * w ^ k / 2) := by
    rw [hgsum.of_norm.tsum_eq_zero_add, show g 0 * w ^ 0 = 0 by simp [hg], zero_add,
      ← tsum_mul_left, ← tsum_neg, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hg]
    simp only [Nat.add_one_ne_zero, ite_false, pow_succ]
    ring
  have hXF : HasSum (fun k : ℕ ↦ (k * F.coeff k) * w ^ k) (w * F.derivative.eval w) := by
    have h : HasSum (fun k ↦ (X * F.derivative).coeff k * w ^ k)
        ((X * F.derivative).eval w) := by
      rw [eval_eq_sum, sum_def]
      exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp [notMem_support_iff.1 hk]
    rw [eval_mul, eval_X] at h
    refine h.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have hprod : HasSum (fun k ↦ (∑ p ∈ antidiagonal k, F.coeff p.1 * g p.2) * w ^ k)
      (F.eval w * ∑' k, g k * w ^ k) := by
    have hFn : Summable fun k ↦ ‖F.coeff k * w ^ k‖ :=
      summable_of_ne_finset_zero (s := F.support) fun k hk ↦ by
        simp [notMem_support_iff.1 hk]
    have h := hasSum_sum_range_mul_of_summable_norm hFn hgsum
    rw [hFsum.tsum_eq] at h
    refine h.congr_fun fun k ↦ ?_
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦ F.coeff i * g l), sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i + (k - i) = k := by have := mem_range.1 hi; omega
    rw [mul_mul_mul_comm, ← pow_add, hik]
  have h := hXF.sub hprod
  rw [hG, show w * F.derivative.eval w - F.eval w * (w * -(N * ∑' k : ℕ, m (k + 1) * w ^ k / 2))
    = 0 by rw [← hderiv]; field_simp [(hF w hw).ne']; ring] at h
  exact h.congr_fun fun k ↦ by rw [sub_mul]

/-- If `log F = c - ∑ₖ N mₖ wᵏ / (2 k)` on `(0, 1)` for a polynomial `F`, the coefficients of
`F` and the `mₖ` satisfy Newton's recursion. -/
theorem natCast_mul_coeff_eq_sum_of_log_eval {F : Polynomial ℝ} {m : ℕ → ℝ}
    (hm : ∀ k, m k ∈ Set.Icc (0 : ℝ) 1) {c N : ℝ} (hN : 0 ≤ N)
    (hF : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 < F.eval w)
    (hlog : ∀ w ∈ Set.Ioo (0 : ℝ) 1, log (F.eval w) = c - N * S[m, w]) (n : ℕ) :
    (n : ℝ) * F.coeff n = ∑ p ∈ antidiagonal n,
      F.coeff p.1 * (if p.2 = 0 then 0 else -(N * m p.2 / 2)) := by
  set g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -(N * m k / 2) with hg
  have hgN (k : ℕ) : ‖g k‖ ≤ N := by
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [hg] using hN
    · simp only [hg, hk, ite_false, norm_neg, Real.norm_eq_abs]
      have h1 := (hm k).1
      rw [abs_of_nonneg (by positivity)]
      nlinarith [(hm k).2]
  have hFsum : Summable fun k ↦ ‖F.coeff k‖ :=
    summable_of_ne_finset_zero (s := F.support) fun k hk ↦ by
      simp [notMem_support_iff.1 hk]
  set bound : ℝ := (F.natDegree : ℝ) * ∑ k ∈ F.support, ‖F.coeff k‖ + N * ∑' k, ‖F.coeff k‖
    with hbound
  set a : ℕ → ℝ := fun k ↦ k * F.coeff k - ∑ p ∈ antidiagonal k, F.coeff p.1 * g p.2 with ha
  have hbd (k : ℕ) : ‖a k‖ ≤ bound := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rcases eq_or_ne (F.coeff k) 0 with h | h
      · rw [h, mul_zero, norm_zero]
        positivity
      rw [norm_mul, RCLike.norm_natCast]
      exact mul_le_mul (Nat.cast_le.2 (le_natDegree_of_ne_zero h))
        (single_le_sum (f := fun k ↦ ‖F.coeff k‖) (fun _ _ ↦ norm_nonneg _)
          (mem_support_iff.2 h)) (norm_nonneg _) (Nat.cast_nonneg _)
    · refine (norm_sum_le _ _).trans ?_
      rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i l ↦ ‖F.coeff i * g l‖), mul_comm N]
      refine (sum_le_sum fun i _ ↦ (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hgN _) (norm_nonneg _))).trans ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hFsum.sum_le_tsum _ fun _ _ ↦ norm_nonneg _) hN
  have h0 : a = 0 := by
    refine eq_zero_of_frequently_hasSum_mul_pow_zero hbd (Eventually.frequently ?_ |>.filter_mono
      (nhdsGT_le_nhdsNE (0 : ℝ)))
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with w hw
    exact hasSum_recursion_defect hm hF hlog hw hgN
  have := congrFun h0 n
  exact sub_eq_zero.1 this

/-- If `(1 - X)ⁿ` divides `P` after an injective ring homomorphism, it divides `P`, and the
degree of the quotient drops by `n`. -/
theorem exists_eq_one_sub_X_pow_mul {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
    {φ : R →+* S} (hφ : Function.Injective φ) {P : Polynomial R} {n : ℕ}
    (h : ∃ Q : Polynomial S, P.map φ = (1 - X) ^ n * Q) :
    ∃ B : Polynomial R, B.natDegree ≤ P.natDegree - n ∧ P = (1 - X) ^ n * B := by
  have hmonic : ((X - C 1 : Polynomial R) ^ n).Monic := (monic_X_sub_C 1).pow n
  have hR : (1 - X : Polynomial R) ^ n = (-1) ^ n * (X - C 1) ^ n := by
    rw [C_1, ← neg_pow, neg_sub]
  have hS : (1 - X : Polynomial S) ^ n = (-1) ^ n * (X - C 1) ^ n := by
    rw [C_1, ← neg_pow, neg_sub]
  have hdvd : (X - C 1) ^ n ∣ P := by
    refine (map_dvd_map φ hφ hmonic).1 ?_
    obtain ⟨Q, hQ⟩ := h
    rw [hQ, hS, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, map_one]
    exact (dvd_mul_left _ _).mul_right _
  obtain ⟨D, hD⟩ := hdvd
  refine ⟨(-1) ^ n * D, ?_, ?_⟩
  · have h1 : ((-1 : Polynomial R) ^ n * D).natDegree = D.natDegree := by
      rcases neg_one_pow_eq_or (Polynomial R) n with h | h <;> simp [h]
    rcases eq_or_ne D 0 with rfl | hD0
    · simp
    rw [h1, hD, hmonic.natDegree_mul' hD0, (monic_X_sub_C (1 : R)).natDegree_pow,
      natDegree_X_sub_C]
    omega
  · rw [hR, hD]
    rcases neg_one_pow_eq_or (Polynomial R) n with h | h <;> simp [h]

end Polynomial
