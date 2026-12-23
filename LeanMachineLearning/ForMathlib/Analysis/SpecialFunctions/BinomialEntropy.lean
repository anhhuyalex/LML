/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import TauCeti.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Binomial coefficients and the binary entropy

`C(N, j) ≤ exp (N * binEntropy (j / N))` for `j ≤ N` (Talagrand, Section 4.1, the upper bound in
(4.4) and (4.6)), and the elementary lower bound `exp (N * binEntropy (j / N)) < (N + 1) * C(N, j)`
(Krzakala--Zdeborová, Exercise 1.1).  Together they give the exponential growth rate
`log C(N, j) / N → binEntropy p` when `j / N → p` (`Nat.tendsto_log_choose_div`).
-/

@[expose] public section

namespace Nat

/-- For `j ≤ N` and `p = j / N`, `exp (N * binEntropy p) = (p ^ j * (1 - p) ^ (N - j))⁻¹`. -/
theorem exp_mul_binEntropy_eq_inv {N j : ℕ} (hj : j ≤ N) :
    Real.exp (N * Real.binEntropy (j / N)) =
      (((j : ℝ) / N) ^ j * (1 - (j : ℝ) / N) ^ (N - j))⁻¹ := by
  rw [TauCeti.pow_mul_one_sub_pow_eq_exp_neg_mul_binEntropy hj, Real.exp_neg, inv_inv]

/-- For `j ≤ N`, `exp (N * binEntropy (j / N)) = N ^ N / (j ^ j * (N - j) ^ (N - j))`. -/
theorem exp_mul_binEntropy_eq_pow_div {N j : ℕ} (hj : j ≤ N) :
    Real.exp (N * Real.binEntropy (j / N)) =
      (N : ℝ) ^ N / ((j : ℝ) ^ j * ((N - j : ℕ) : ℝ) ^ (N - j)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl := Nat.le_zero.1 hj
    simp
  have hNr : (N : ℝ) ≠ 0 := by positivity
  rw [exp_mul_binEntropy_eq_inv hj, one_sub_div hNr, ← Nat.cast_sub hj, div_pow, div_pow,
    _root_.div_mul_div_comm, inv_div, ← _root_.pow_add, Nat.add_sub_cancel' hj]

/-- **Entropy upper bound for binomial coefficients**: `C(N, j) ≤ exp (N * binEntropy (j / N))`,
for `j ≤ N`; see `TauCeti.choose_le_exp_mul_binEntropy`. -/
theorem cast_choose_le_exp_mul_binEntropy {N j : ℕ} :
    j ≤ N → (N.choose j : ℝ) ≤ Real.exp (N * Real.binEntropy (j / N)) := fun _ =>
  TauCeti.choose_le_exp_mul_binEntropy N j

/-- The Stirling sequence is at most its value `e / √2` at `1`. -/
theorem stirlingSeq_le_exp_one_div_sqrt_two (n : ℕ) :
    Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
  cases n with
  | zero => simpa using div_nonneg (Real.exp_pos 1).le (Real.sqrt_nonneg 2)
  | succ m => simpa [Stirling.stirlingSeq_one] using Stirling.stirlingSeq'_antitone m.zero_le

/-- The factorial through the Stirling sequence: `n ! = stirlingSeq n * (√(2 n) * (n / e) ^ n)`
for `0 < n`. -/
theorem factorial_eq_stirlingSeq_mul {n : ℕ} (hn : 0 < n) :
    (n ! : ℝ) = Stirling.stirlingSeq n * (√(2 * n : ℝ) * (n / Real.exp 1) ^ n) := by
  rw [Stirling.stirlingSeq]
  field_simp

/-- **Entropy lower bound for binomial coefficients** (Talagrand, (4.4), (4.6)): with the explicit
constant `L = exp 2 / (2 √(2π))`, `exp (N * binEntropy (j / N)) ≤ L √N C(N, j)` for `0 < N` and
`j ≤ N`. -/
theorem exp_mul_binEntropy_le_mul_sqrt_mul_choose {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    Real.exp (N * Real.binEntropy (j / N)) ≤
      (Real.exp 2 / (2 * √(2 * Real.pi))) * √N * (N.choose j : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpi : 0 < Real.pi := Real.pi_pos
  set L : ℝ := Real.exp 2 / (2 * √(2 * Real.pi)) with hL
  have hL1 : 1 ≤ L := by
    have h1 : √(2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    have h2 : 7 ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [hL, le_div_iff₀ (by positivity)]
    linarith
  have hsN : 1 ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  -- the endpoints
  by_cases hend : j = 0 ∨ j = N
  · have hc : (N.choose j : ℝ) = 1 := by rcases hend with rfl | rfl <;> simp
    have hb : Real.binEntropy ((j : ℝ) / N) = 0 := by
      rcases hend with rfl | rfl
      · simp
      · simp [hNr.ne']
    rw [hb, hc, mul_zero, Real.exp_zero, mul_one]
    nlinarith
  push Not at hend
  obtain ⟨hj0, hjN⟩ := hend
  have hj0' : 0 < j := Nat.pos_of_ne_zero hj0
  have hjN' : j < N := lt_of_le_of_ne hj hjN
  set k : ℕ := N - j with hk
  have hkpos : 0 < k := by omega
  have hNjk : N = j + k := by omega
  have hNr' : (N : ℝ) = j + k := by exact_mod_cast hNjk
  -- Stirling data
  have hlow : √Real.pi ≤ Stirling.stirlingSeq N := Stirling.sqrt_pi_le_stirlingSeq hN.ne'
  set e1 : ℝ := Real.exp 1 with he1
  have he1pos : 0 < e1 := Real.exp_pos 1
  have hbb : (e1 / √2) * (e1 / √2) = Real.exp 2 / 2 := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have he2 : Real.exp 2 = e1 * e1 := by rw [he1, ← Real.exp_add]; norm_num
    rw [he2]
    field_simp
    nlinarith [h2]
  have hLa : L * √Real.pi * √2 = Real.exp 2 / 2 := by
    have hs : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
    have hs2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have hs3 : 0 < √Real.pi := Real.sqrt_pos.2 hpi
    rw [hL, hs]
    field_simp
  -- the explicit value of the exponential of the entropy
  have hA : Real.exp (N * Real.binEntropy (j / N)) =
      (N : ℝ) ^ N / ((j : ℝ) ^ j * (k : ℝ) ^ k) := by
    exact exp_mul_binEntropy_eq_pow_div hj
  rw [hA]
  -- Stirling for `N!`, `j!` and `k!`
  have hjk : (N.choose j : ℝ) = (N ! : ℝ) / ((j ! : ℝ) * (k ! : ℝ)) := Nat.cast_choose ℝ hj
  rw [hjk, factorial_eq_stirlingSeq_mul hN, factorial_eq_stirlingSeq_mul hj0',
    factorial_eq_stirlingSeq_mul hkpos]
  have hpos : ∀ n : ℕ, 0 < n → 0 < Stirling.stirlingSeq n := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact Stirling.stirlingSeq'_pos m
  have hsj := hpos j hj0'
  have hsk := hpos k hkpos
  have hsjb := stirlingSeq_le_exp_one_div_sqrt_two j
  have hskb := stirlingSeq_le_exp_one_div_sqrt_two k
  set sN := Stirling.stirlingSeq N with hsN'
  set sj := Stirling.stirlingSeq j with hsj'
  set sk := Stirling.stirlingSeq k with hsk'
  -- the two square-root facts
  have hu : √(2 * (j : ℝ)) * √(2 * (k : ℝ)) ≤ N := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left hNr.le]
    nlinarith [sq_nonneg ((j : ℝ) - k)]
  have hv : √(N : ℝ) * √(2 * (N : ℝ)) = √2 * N := by
    rw [Real.sqrt_mul (by norm_num), ← mul_assoc, mul_comm (√(N : ℝ)) (√2), mul_assoc,
      Real.mul_self_sqrt hNr.le]
  -- rewrite the right-hand side as `A * Q`
  set A : ℝ := (N : ℝ) ^ N / ((j : ℝ) ^ j * (k : ℝ) ^ k) with hAdef
  have hApos : 0 < A := by positivity
  have hkey : L * √(N : ℝ) * (sN * (√(2 * (N : ℝ)) * ((N : ℝ) / e1) ^ N) /
      (sj * (√(2 * (j : ℝ)) * ((j : ℝ) / e1) ^ j) * (sk * (√(2 * (k : ℝ)) * ((k : ℝ) / e1) ^ k)))) =
      A * (L * √(N : ℝ) * sN * √(2 * (N : ℝ)) /
        (sj * sk * (√(2 * (j : ℝ)) * √(2 * (k : ℝ))))) := by
    have hpow : (N : ℝ) ^ N = (N : ℝ) ^ j * (N : ℝ) ^ k := by rw [← pow_add, ← hNjk]
    have hepow : e1 ^ N = e1 ^ j * e1 ^ k := by rw [← pow_add, ← hNjk]
    rw [hAdef, div_pow, div_pow, div_pow, hpow, hepow]
    have : ∀ x : ℝ, 0 < x → x ≠ 0 := fun x hx => hx.ne'
    have := he1pos
    field_simp
  rw [hkey]
  refine le_mul_of_one_le_right hApos.le ?_
  rw [le_div_iff₀ (by positivity), one_mul]
  have hnum : Real.exp 2 / 2 * N ≤ L * √(N : ℝ) * sN * √(2 * (N : ℝ)) := by
    calc Real.exp 2 / 2 * N = L * √Real.pi * √2 * N := by rw [hLa]
      _ = L * √Real.pi * (√(N : ℝ) * √(2 * (N : ℝ))) := by rw [hv]; ring
      _ ≤ L * sN * (√(N : ℝ) * √(2 * (N : ℝ))) := by gcongr
      _ = _ := by ring
  calc sj * sk * (√(2 * (j : ℝ)) * √(2 * (k : ℝ)))
      ≤ (e1 / √2) * (e1 / √2) * N := by gcongr
    _ = Real.exp 2 / 2 * N := by rw [hbb]
    _ ≤ _ := hnum

/-- **Elementary entropy lower bound for binomial coefficients** (Krzakala--Zdeborová,
Exercise 1.1): `exp (N * binEntropy (j / N)) < (N + 1) * C(N, j)` for `0 < N` and `j ≤ N`.
It follows from the Stirling form `exp_mul_binEntropy_le_mul_sqrt_mul_choose`, whose constant
`L = exp 2 / (2 √(2π))` is below `2`, so that `L √N < 2 √N ≤ N + 1`. At `N = 0` both sides are
`1` and the inequality is an equality. -/
theorem exp_mul_binEntropy_lt_succ_mul_choose {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    Real.exp (N * Real.binEntropy (j / N)) < (N + 1) * (N.choose j : ℝ) := by
  have hL : Real.exp 2 / (2 * √(2 * Real.pi)) < 2 := by
    have h1 : 2 ≤ √(2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_three]
    have h2 : Real.exp 2 < 8 := by
      have := Real.exp_one_lt_d9
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hc : (0 : ℝ) < N.choose j := Nat.cast_pos.2 (Nat.choose_pos hj)
  have hsq : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  calc Real.exp (N * Real.binEntropy (j / N))
      ≤ (Real.exp 2 / (2 * √(2 * Real.pi))) * √N * (N.choose j : ℝ) :=
        exp_mul_binEntropy_le_mul_sqrt_mul_choose hN hj
    _ < 2 * √N * (N.choose j : ℝ) := by gcongr
    _ ≤ (N + 1) * (N.choose j : ℝ) := by
        gcongr
        nlinarith [sq_nonneg (√(N : ℝ) - 1)]

/-- **Exponential growth rate of binomial coefficients**: if `N n → ∞` and `j n / N n → p` with
`j n ≤ N n`, then `log C(N n, j n) / N n → binEntropy p`. -/
theorem tendsto_log_choose_div {κ : Type*} {l : Filter κ} {N j : κ → ℕ}
    (hN : Filter.Tendsto N l Filter.atTop) (hj : ∀ n, j n ≤ N n) {p : ℝ}
    (hp : Filter.Tendsto (fun n => (j n : ℝ) / N n) l (nhds p)) :
    Filter.Tendsto (fun n => Real.log ((N n).choose (j n)) / N n) l
      (nhds (Real.binEntropy p)) := by
  have hent : Filter.Tendsto (fun n => Real.binEntropy ((j n : ℝ) / N n)) l
      (nhds (Real.binEntropy p)) := (Real.binEntropy_continuous.tendsto p).comp hp
  have hlower := hent.sub ((tendsto_log_mul_sqrt_natCast_div_natCast
    (Real.exp 2 / (2 * √(2 * Real.pi)))).comp hN)
  rw [sub_zero] at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hent ?_ ?_ <;>
    filter_upwards [hN.eventually (Filter.eventually_gt_atTop 0)] with n hn
  all_goals have hNr : (0 : ℝ) < N n := Nat.cast_pos.2 hn
  all_goals have hC : (0 : ℝ) < (N n).choose (j n) := Nat.cast_pos.2 (choose_pos (hj n))
  · have h := Real.log_le_log (Real.exp_pos _)
      (exp_mul_binEntropy_le_mul_sqrt_mul_choose hn (hj n))
    rw [Real.log_exp, Real.log_mul (by positivity) hC.ne'] at h
    rw [Function.comp_apply, le_div_iff₀ hNr, sub_mul, div_mul_cancel₀ _ hNr.ne']
    linarith
  · have h := Real.log_le_log hC (cast_choose_le_exp_mul_binEntropy (hj n))
    rw [Real.log_exp] at h
    rwa [div_le_iff₀' hNr]

end Nat
