/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SumIntegralHalfLine
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Power-law sums

The excess risk of ridge and random-feature regression with a power-law spectrum is governed by sums
such as `S(κ) = ∑_{k ≥ 1} k ^ (-a) / (1 + κ k ^ α) ^ b` as `κ → 0`. This file finds their order,
with two-sided bounds that are uniform in `0 < κ ≤ 1`, for all real exponents for which the series
converges.

The general principle is `mul_integral_le_sum_range_rpow_mul_kernel` and
`tsum_rpow_mul_kernel_le_mul_integral`: for a kernel `h` that is bounded above and below near `0`
and decays fast enough at infinity, `∑ k ^ (-a) h (ε k)` has the order of `∫₁^{1+1/ε} x ^ (-a) dx`,
for every real `a`. The kernel only decides where the sum of `k ^ (-a)` is cut off. No monotonicity
or continuity is assumed, so exponential kernels are covered as well. For
`h u = (1 + u ^ α) ^ (-b)` and `ε = κ ^ (1/α)` this leaves three regimes:

| exponent | order of `S(κ)`, `0 < κ ≤ 1` |
|---|---|
| `a < 1` | `κ ^ ((a - 1) / α)` |
| `a = 1` | `1 + log (1 / κ)` |
| `a > 1` | `1` |

A sum over the spectrum `k ^ (-α)`, that is `∑ k ^ (-p) / (k ^ (-α) + ν) ^ γ`, is the case
`a = p - α γ`, `b = γ`, `κ = ν` (`rpow_neg_div_rpow_neg_add_rpow`).

In all statements the index is `k : ℕ` and the summand is evaluated at `k + 1`.

## Main results

* `Real.summable_rpow_neg_div_one_add_mul_rpow_iff`: `S(κ)` converges exactly when `a + α b > 1`.
* `Real.exists_tsum_rpow_div_mem_Icc_of_lt_one`, `Real.exists_tsum_inv_div_mem_Icc`,
  `Real.exists_tsum_rpow_div_mem_Icc_of_one_lt`: the three regimes.
* `Real.tsum_rpow_div_mem_Icc_mul_rpow_neg`: for `κ` bounded below the order is `κ ^ (-b)`.
* `Real.mul_integral_le_sum_range_rpow_div`, `Real.sum_range_rpow_div_mem_Icc`: truncated sums, with
  constants that do not depend on the truncation.
* `Real.not_isBigO_one_tsum_rpow_div_rpow_add_rpow`: the logarithm in the critical case is real.

## References

* L. Defilippis, B. Loureiro, T. Misiakiewicz, *Dimension-free deterministic equivalents and scaling
  laws for random feature regression*, appendix on the derivation of the rates, the sums
  `T^s_{δγ}(ν)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-- On a cell `[i, i + 1)`, `i ≥ 1`, a power `x ^ (-a)` changes by at most the factor `2 ^ |a|`. -/
theorem rpow_neg_le_two_rpow_abs_mul_of_mem_Ico {i : ℕ} (hi : 1 ≤ i) {x : ℝ}
    (hx : x ∈ Ico (i : ℝ) (i + 1)) (a : ℝ) :
    x ^ (-a) ≤ 2 ^ |a| * (i : ℝ) ^ (-a) ∧ (i : ℝ) ^ (-a) ≤ 2 ^ |a| * x ^ (-a) := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨h1, h2⟩ := hx
  rw [← abs_neg a]
  exact ⟨rpow_le_rpow_abs_mul_rpow (by linarith) (by linarith) (by linarith) (by linarith) _,
    rpow_le_rpow_abs_mul_rpow (by linarith) (by linarith) (by linarith) (by linarith) _⟩

/-- The partial sums of `∑ k ^ (-a)` are at least `2 ^ (-|a|) ∫₁^{N+1} x ^ (-a)`, for every real
`a`. -/
theorem integral_rpow_neg_le_mul_sum_range (a : ℝ) (N : ℕ) :
    ∫ x in (1 : ℝ)..(N + 1), x ^ (-a) ≤ 2 ^ |a| * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a) := by
  have h := intervalIntegral_le_sum_Ico_of_le (a := 1) (b := N + 1)
    (f := fun i => 2 ^ |a| * (i : ℝ) ^ (-a)) (g := fun x => x ^ (-a)) (by omega)
    (fun i hi x hx => (rpow_neg_le_two_rpow_abs_mul_of_mem_Ico hi.1 hx a).1)
    (((intervalIntegral.intervalIntegrable_rpow (by
      right; rw [uIcc_of_le (by push_cast; linarith [N.cast_nonneg (α := ℝ)])]
      exact fun h => absurd h.1 (by norm_num))).1).congr_set_ae Ico_ae_eq_Ioc)
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum] at h
  simpa [add_comm] using h

/-- The partial sums of `∑ k ^ (-a)` are at most `2 ^ |a| ∫₁^{N+1} x ^ (-a)`, for every real `a`. -/
theorem sum_range_rpow_neg_le_mul_integral (a : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a) ≤ 2 ^ |a| * ∫ x in (1 : ℝ)..(N + 1), x ^ (-a) := by
  have h := sum_Ico_le_intervalIntegral_of_le (a := 1) (b := N + 1)
    (f := fun i => (i : ℝ) ^ (-a)) (g := fun x => 2 ^ |a| * x ^ (-a)) (by omega)
    (fun i hi x hx => (rpow_neg_le_two_rpow_abs_mul_of_mem_Ico hi.1 hx a).2)
    ((((intervalIntegral.intervalIntegrable_rpow (by
      right; rw [uIcc_of_le (by push_cast; linarith [N.cast_nonneg (α := ℝ)])]
      exact fun h => absurd h.1 (by norm_num))).1).congr_set_ae Ico_ae_eq_Ioc).const_mul _)
  rw [Finset.sum_Ico_eq_sum_range, intervalIntegral.integral_const_mul] at h
  simpa [add_comm] using h

/-- The tail of a convergent series `∑ k ^ (-p)`, `p > 1`, from any `X > 0` below its first index:
`∑_{k > N} k ^ (-p) ≤ 2 ^ p X ^ (1 - p) / (p - 1)` for `X ≤ N + 1`. -/
theorem tsum_rpow_neg_add_le {p X : ℝ} (hp : 1 < p) (hX : 0 < X) {N : ℕ} (hN : X ≤ N + 1) :
    ∑' k : ℕ, ((k : ℝ) + N + 1) ^ (-p) ≤ 2 ^ p * (X ^ (1 - p) / (p - 1)) := by
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h := tsum_le_mul_integral_Ioi_of_cell_ratio_le (a := N + 1) (g := fun x => x ^ (-p))
    (D := 2 ^ |p|) (fun x hx => rpow_nonneg (hN1.le.trans hx) _)
    (fun i hi x hx => (rpow_neg_le_two_rpow_abs_mul_of_mem_Ico (by omega) hx p).2)
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN1)
  rw [integral_Ioi_rpow_of_lt (by linarith) hN1, abs_of_pos (by linarith)] at h
  calc ∑' k : ℕ, ((k : ℝ) + N + 1) ^ (-p) = ∑' k : ℕ, ((k + (N + 1) : ℕ) : ℝ) ^ (-p) := by
        push_cast; simp only [add_assoc]
    _ ≤ 2 ^ p * (-((N + 1 : ℕ) : ℝ) ^ (-p + 1) / (-p + 1)) := h
    _ = 2 ^ p * (((N + 1 : ℕ) : ℝ) ^ (1 - p) / (p - 1)) := by
        rw [show -p + 1 = 1 - p by ring, ← neg_sub p 1, neg_div_neg_eq]
    _ ≤ 2 ^ p * (X ^ (1 - p) / (p - 1)) := by
        have : ((N + 1 : ℕ) : ℝ) ^ (1 - p) ≤ X ^ (1 - p) :=
          rpow_le_rpow_of_nonpos hX (by push_cast; exact hN) (by linarith)
        have hp' : 0 < p - 1 := by linarith
        gcongr

/-! ### The truncated integral `∫₁^{1+X} x ^ (-a)` -/

private theorem intervalIntegrable_rpow_neg (a : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun x : ℝ => x ^ (-a)) volume u v :=
  intervalIntegral.intervalIntegrable_rpow (Or.inr (notMem_uIcc_of_lt hu hv))

/-- The integral `∫₁^{1+X} x ^ (-a)` increases with `X`. -/
theorem integral_rpow_neg_mono (a : ℝ) {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    ∫ x in (1 : ℝ)..(1 + X), x ^ (-a) ≤ ∫ x in (1 : ℝ)..(1 + Y), x ^ (-a) := by
  refine intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) ?_
    (intervalIntegrable_rpow_neg a one_pos (by linarith))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact rpow_nonneg (by linarith [hx.1]) _

/-- The upper end of the interval already contributes the order `X ^ (1 - a)` to
`∫₁^{1+X} x ^ (-a)`, for every real `a`. -/
theorem rpow_one_sub_le_mul_integral_rpow_neg (a : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    X ^ (1 - a) ≤ 2 ^ (|a| + 1) * ∫ x in (1 : ℝ)..(1 + X), x ^ (-a) := by
  have hX0 : 0 < X := by linarith
  have h1 : ∫ _x in ((1 + X) / 2)..(1 + X), X ^ (-a) ≤
      ∫ x in ((1 + X) / 2)..(1 + X), 2 ^ |a| * x ^ (-a) := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp)
      ((intervalIntegrable_rpow_neg a (by linarith) (by linarith)).const_mul _) fun x hx => ?_
    rw [← abs_neg a]
    exact rpow_le_rpow_abs_mul_rpow hX0 (by linarith [hx.1]) (by linarith [hx.1])
      (by linarith [hx.2]) _
  have h2 : ∫ x in ((1 + X) / 2)..(1 + X), x ^ (-a) ≤ ∫ x in (1 : ℝ)..(1 + X), x ^ (-a) := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl ?_
      (intervalIntegrable_rpow_neg a one_pos (by linarith))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact rpow_nonneg (by linarith [hx.1]) _
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h1
  have hpow : X ^ (1 - a) = X * X ^ (-a) := by
    rw [sub_eq_add_neg, rpow_add hX0, rpow_one]
  have h3 : X / 2 * X ^ (-a) ≤ (1 + X - (1 + X) / 2) * X ^ (-a) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 ^ |a|)
  rw [hpow, rpow_add two_pos, rpow_one]
  linarith

/-- For `a < 1` the integral `∫₁^{1+X} x ^ (-a)` is at most `(2 X) ^ (1 - a) / (1 - a)`. -/
theorem integral_rpow_neg_le_of_lt_one {a X : ℝ} (ha : a < 1) (hX : 1 ≤ X) :
    ∫ x in (1 : ℝ)..(1 + X), x ^ (-a) ≤ 2 ^ (1 - a) / (1 - a) * X ^ (1 - a) := by
  have ha' : 0 < 1 - a := by linarith
  rw [integral_rpow (Or.inl (by linarith)), show -a + 1 = 1 - a by ring, one_rpow,
    div_mul_eq_mul_div, ← mul_rpow two_pos.le (by linarith)]
  have : (1 + X) ^ (1 - a) ≤ (2 * X) ^ (1 - a) := rpow_le_rpow (by linarith) (by linarith) ha'.le
  gcongr
  linarith

/-- For `a > 1` the integral `∫₁^{1+X} x ^ (-a)` is at most `1 / (a - 1)`. -/
theorem integral_rpow_neg_le_of_one_lt {a X : ℝ} (ha : 1 < a) (hX : 0 ≤ X) :
    ∫ x in (1 : ℝ)..(1 + X), x ^ (-a) ≤ 1 / (a - 1) := by
  have ha' : 0 < a - 1 := by linarith
  have h0 : (0 : ℝ) ∉ uIcc 1 (1 + X) := notMem_uIcc_of_lt one_pos (by linarith)
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), one_rpow, ← neg_div_neg_eq, neg_sub,
    show -(-a + 1) = a - 1 by ring]
  have : 0 ≤ (1 + X) ^ (-a + 1) := rpow_nonneg (by linarith) _
  gcongr
  linarith

/-- The integral `∫₁^{1+X} x ^ (-a)`, `X ≥ 1`, is at least `2 ^ (-|a|)`, for every real `a`. -/
theorem one_le_mul_integral_rpow_neg (a : ℝ) {X : ℝ} (hX : 1 ≤ X) :
    1 ≤ 2 ^ (|a| + 1) * ∫ x in (1 : ℝ)..(1 + X), x ^ (-a) := by
  calc (1 : ℝ) = 1 ^ (1 - a) := (one_rpow _).symm
    _ ≤ 2 ^ (|a| + 1) * ∫ x in (1 : ℝ)..(1 + 1), x ^ (-a) :=
        rpow_one_sub_le_mul_integral_rpow_neg a le_rfl
    _ ≤ _ := by gcongr; exact integral_rpow_neg_mono a zero_le_one hX

/-- In the critical case, `∫₁^{1+X} dx / x = log (1 + X)` lies between `(1 + log X) / 2` and
`1 + log X`. -/
theorem integral_rpow_neg_one_mem_Icc {X : ℝ} (hX : 1 ≤ X) :
    ∫ x in (1 : ℝ)..(1 + X), x ^ (-1 : ℝ) ∈ Icc ((1 + log X) / 2) (1 + log X) := by
  have hX0 : 0 < X := by linarith
  have h : ∫ x in (1 : ℝ)..(1 + X), x ^ (-1 : ℝ) = log (1 + X) := by
    simp_rw [rpow_neg_one]
    rw [integral_inv_of_pos one_pos (by linarith), div_one]
  have hexp : exp 1 * X = exp (1 + log X) := by rw [exp_add, exp_log hX0]
  rw [h]
  constructor
  · have : 1 + log X ≤ log ((1 + X) ^ 2) := by
      rw [le_log_iff_exp_le (by positivity), ← hexp]
      nlinarith [exp_one_lt_d9, sq_nonneg (X - 1)]
    rw [log_pow] at this
    push_cast at this
    linarith
  · rw [log_le_iff_le_exp (by linarith), ← hexp]
    nlinarith [exp_one_gt_d9]

/-! ### Sums of a power against a rescaled kernel -/

section Kernel

variable {a q ε m M : ℝ} {h : ℝ → ℝ}

/-- **Lower bound for a rescaled power-law sum.** If the kernel `h` is at least `m` on `(0, 2]`,
then `∑ k ^ (-a) h (ε k)`, over any range `k ≤ N` that reaches the scale `1 / ε`, is at least a
constant times `∫₁^{1+1/ε} x ^ (-a)`. -/
theorem mul_integral_le_sum_range_rpow_mul_kernel (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh0 : ∀ u, 0 < u → 0 ≤ h u) (hm : ∀ u ∈ Ioc (0 : ℝ) 2, m ≤ h u)
    {N : ℕ} (hN : ε⁻¹ ≤ N) :
    m / 2 ^ |a| * ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a) ≤
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a) * h (ε * (k + 1)) := by
  have hcN : ⌈ε⁻¹⌉₊ ≤ N := Nat.ceil_le.2 hN
  rcases lt_or_ge m 0 with hm0 | hm0
  · have hI : 0 ≤ ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a) :=
      intervalIntegral.integral_nonneg (by linarith [inv_pos.2 hε]) fun x hx =>
        rpow_nonneg (by linarith [hx.1]) _
    exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hm0.le (by positivity)) hI).trans
      (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hh0 _ (by positivity)))
  calc m / 2 ^ |a| * ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a)
      ≤ m / 2 ^ |a| * ∫ x in (1 : ℝ)..(1 + ⌈ε⁻¹⌉₊), x ^ (-a) := by
        gcongr
        exact integral_rpow_neg_mono a (by positivity) (Nat.le_ceil _)
    _ ≤ m / 2 ^ |a| * (2 ^ |a| * ∑ k ∈ Finset.range ⌈ε⁻¹⌉₊, ((k : ℝ) + 1) ^ (-a)) := by
        rw [add_comm (1 : ℝ)]
        gcongr
        exact integral_rpow_neg_le_mul_sum_range a _
    _ = ∑ k ∈ Finset.range ⌈ε⁻¹⌉₊, ((k : ℝ) + 1) ^ (-a) * m := by
        rw [← Finset.sum_mul]; field_simp
    _ ≤ ∑ k ∈ Finset.range ⌈ε⁻¹⌉₊, ((k : ℝ) + 1) ^ (-a) * h (ε * (k + 1)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k : ℝ) < ε⁻¹ := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
        have h1 : ε * k ≤ 1 := by
          calc ε * k ≤ ε * ε⁻¹ := by gcongr
            _ = 1 := mul_inv_cancel₀ hε.ne'
        gcongr
        exact hm _ ⟨by positivity, by linarith⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcN)
        fun k _ _ => mul_nonneg (by positivity) (hh0 _ (by positivity))

private theorem rpow_mul_kernel_le (hε : 0 < ε) (hM : ∀ u, 1 ≤ u → h u ≤ M * u ^ (-q)) {x : ℝ}
    (hx : ε⁻¹ ≤ x) : x ^ (-a) * h (ε * x) ≤ M * ε ^ (-q) * x ^ (-(a + q)) := by
  have hx0 : 0 < x := (inv_pos.2 hε).trans_le hx
  have h1 : 1 ≤ ε * x := by
    calc 1 = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ ε * x := by gcongr
  calc x ^ (-a) * h (ε * x) ≤ x ^ (-a) * (M * (ε * x) ^ (-q)) := by gcongr; exact hM _ h1
    _ = _ := by rw [mul_rpow hε.le hx0.le, neg_add, rpow_add hx0]; ring

/-- If `h` is nonnegative and at most `M u ^ (-q)` for `u ≥ 1`, with `a + q > 1`, then the terms
`k ^ (-a) h (ε k)` are summable. -/
theorem summable_rpow_mul_kernel (hε : 0 < ε) (hh0 : ∀ u, 0 < u → 0 ≤ h u)
    (hM : ∀ u, 1 ≤ u → h u ≤ M * u ^ (-q)) (haq : 1 < a + q) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-a) * h (ε * (k + 1)) := by
  have hs : Summable fun k : ℕ => M * ε ^ (-q) * ((k : ℝ) + 1) ^ (-(a + q)) := by
    have := (summable_nat_add_iff 1).2 (summable_nat_rpow.2 (by linarith : -(a + q) < -1))
    exact (by simpa using this : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(a + q))).mul_left _
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop ⌈ε⁻¹⌉₊] with k hk
  have hk' : ε⁻¹ ≤ k := Nat.ceil_le.1 hk
  rw [norm_of_nonneg (mul_nonneg (by positivity) (hh0 _ (by positivity)))]
  exact rpow_mul_kernel_le hε hM (hk'.trans (by linarith))

private theorem sum_range_rpow_mul_kernel_le (hε : 0 < ε) (hM0 : 0 ≤ M)
    (hM1 : ∀ u ∈ Ioc (0 : ℝ) 1, h u ≤ M) {n : ℕ} (hn : (n : ℝ) ≤ ε⁻¹) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-a) * h (ε * (k + 1)) ≤
      M * (2 ^ |a| * ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a)) := by
  calc ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-a) * h (ε * (k + 1))
      ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-a) * M := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
        gcongr
        refine hM1 _ ⟨by positivity, ?_⟩
        calc ε * (k + 1) ≤ ε * ε⁻¹ := by gcongr; linarith
          _ = 1 := mul_inv_cancel₀ hε.ne'
    _ = M * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (-a) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ M * (2 ^ |a| * ∫ x in (1 : ℝ)..(1 + n), x ^ (-a)) := by
        gcongr
        rw [add_comm (1 : ℝ) n]
        exact sum_range_rpow_neg_le_mul_integral a n
    _ ≤ _ := by gcongr; exact integral_rpow_neg_mono a (by positivity) hn

private theorem tsum_nat_add_rpow_mul_kernel_le (hε : 0 < ε) (hh0 : ∀ u, 0 < u → 0 ≤ h u)
    (hM0 : 0 ≤ M) (hM : ∀ u, 1 ≤ u → h u ≤ M * u ^ (-q)) (haq : 1 < a + q) {n : ℕ}
    (hn : ε⁻¹ ≤ n + 1) :
    ∑' k : ℕ, (((k + n : ℕ) : ℝ) + 1) ^ (-a) * h (ε * (((k + n : ℕ) : ℝ) + 1)) ≤
      M * (2 ^ (a + q) / (a + q - 1) * (ε⁻¹) ^ (1 - a)) := by
  have hsum : Summable fun k : ℕ => ((k : ℝ) + n + 1) ^ (-(a + q)) := by
    have := (summable_nat_add_iff (n + 1)).2 (summable_nat_rpow.2 (by linarith : -(a + q) < -1))
    simpa [add_assoc] using this
  calc _ ≤ ∑' k : ℕ, M * ε ^ (-q) * ((k : ℝ) + n + 1) ^ (-(a + q)) := by
        refine ((summable_nat_add_iff n).2 (summable_rpow_mul_kernel hε hh0 hM haq)).tsum_le_tsum
          (fun k => ?_) (hsum.mul_left _)
        push_cast
        exact rpow_mul_kernel_le hε hM (hn.trans (by linarith [k.cast_nonneg (α := ℝ)]))
    _ = M * ε ^ (-q) * ∑' k : ℕ, ((k : ℝ) + n + 1) ^ (-(a + q)) := tsum_mul_left
    _ ≤ M * ε ^ (-q) * (2 ^ (a + q) * ((ε⁻¹) ^ (1 - (a + q)) / (a + q - 1))) := by
        gcongr
        exact tsum_rpow_neg_add_le haq (by positivity) hn
    _ = _ := by
        have : (ε⁻¹) ^ (1 - a) = ε ^ (-q) * (ε⁻¹) ^ (1 - (a + q)) := by
          rw [rpow_neg hε.le, ← inv_rpow hε.le, ← rpow_add (by positivity)]
          ring_nf
        rw [this]; ring

/-- **Upper bound for a rescaled power-law sum.** If the kernel `h` is at most `M` on `(0, 1]` and
at most `M u ^ (-q)` for `u ≥ 1`, with `a + q > 1`, then `∑ k ^ (-a) h (ε k)` is at most a constant
times `∫₁^{1+1/ε} x ^ (-a)`. -/
theorem tsum_rpow_mul_kernel_le_mul_integral (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hh0 : ∀ u, 0 < u → 0 ≤ h u) (hM1 : ∀ u ∈ Ioc (0 : ℝ) 1, h u ≤ M)
    (hM : ∀ u, 1 ≤ u → h u ≤ M * u ^ (-q)) (haq : 1 < a + q) :
    ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) * h (ε * (k + 1)) ≤
      M * (2 ^ |a| + 2 ^ (a + q) / (a + q - 1) * 2 ^ (|a| + 1)) *
        ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a) := by
  have hM0 : 0 ≤ M := (hh0 1 one_pos).trans (hM1 1 ⟨one_pos, le_rfl⟩)
  have haq' : 0 < a + q - 1 := by linarith
  rw [← (summable_rpow_mul_kernel hε hh0 hM haq).sum_add_tsum_nat_add ⌊ε⁻¹⌋₊]
  calc _ ≤ M * (2 ^ |a| * ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a)) +
        M * (2 ^ (a + q) / (a + q - 1) * (2 ^ (|a| + 1) *
          ∫ x in (1 : ℝ)..(1 + ε⁻¹), x ^ (-a))) := by
        refine add_le_add
          (sum_range_rpow_mul_kernel_le hε hM0 hM1 (Nat.floor_le (by positivity)))
          ((tsum_nat_add_rpow_mul_kernel_le hε hh0 hM0 hM haq
            (Nat.lt_floor_add_one ε⁻¹).le).trans ?_)
        gcongr
        exact rpow_one_sub_le_mul_integral_rpow_neg a ((one_le_inv₀ hε).2 hε1)
    _ = _ := by ring

end Kernel

/-! ### The kernel `(1 + u ^ α) ^ (-b)` -/

section OneAddRpow

variable {a α b κ : ℝ}

private theorem one_add_rpow_neg_le {u : ℝ} (hα : 0 ≤ α) :
    (u ∈ Ioc (0 : ℝ) 1 → (1 + u ^ α) ^ (-b) ≤ 2 ^ |b|) ∧
      (1 ≤ u → (1 + u ^ α) ^ (-b) ≤ 2 ^ |b| * u ^ (-(α * b))) := by
  rw [← abs_neg b]
  constructor
  · rintro ⟨h0, h1⟩
    have h2 : u ^ α ≤ 1 := rpow_le_one h0.le h1 hα
    have h3 : 0 < u ^ α := by positivity
    simpa using rpow_le_rpow_abs_mul_rpow (a := 1 + u ^ α) (b := 1) (L := 2) (by linarith) one_pos
      (by linarith) (by linarith) (-b)
  · intro h1
    have h2 : 1 ≤ u ^ α := one_le_rpow h1 hα
    rw [← mul_neg, rpow_mul (by linarith)]
    exact rpow_le_rpow_abs_mul_rpow (by linarith) (by linarith) (by linarith) (by linarith) _

private theorem inv_le_one_add_rpow_neg {u : ℝ} (hα : 0 ≤ α) (hu : u ∈ Ioc (0 : ℝ) 2) :
    ((1 + 2 ^ α) ^ |b|)⁻¹ ≤ (1 + u ^ α) ^ (-b) := by
  have h3 : 0 < u ^ α := rpow_pos_of_pos hu.1 _
  have h2 : u ^ α ≤ 2 ^ α := rpow_le_rpow hu.1.le hu.2 hα
  have h := rpow_le_rpow_abs_mul_rpow (a := 1) (b := 1 + u ^ α) (L := 1 + 2 ^ α) one_pos
    (by linarith) (by nlinarith) (by linarith) (-b)
  rw [one_rpow, abs_neg] at h
  rwa [inv_le_iff_one_le_mul₀' (by positivity)]

private theorem kernel_rpow_inv_mul (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    ((k : ℝ) + 1) ^ (-a) * (1 + (κ ^ α⁻¹ * (k + 1)) ^ α) ^ (-b) =
      ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b := by
  rw [mul_rpow (by positivity) (by positivity), rpow_inv_rpow hκ.le hα.ne',
    rpow_neg (x := 1 + κ * ((k : ℝ) + 1) ^ α) (by positivity), div_eq_mul_inv]

/-- For `κ > 0`, `α ≥ 0` and `k ≥ 1`, the term `k ^ (-a) / (1 + κ k ^ α) ^ b` agrees with
`κ ^ (-b) k ^ (-(a + α b))` up to the factor `(1 + 1 / κ) ^ |b|`. -/
private theorem rpow_div_le_and_le (a b : ℝ) (hα : 0 ≤ α) (hκ : 0 < κ) (k : ℕ) :
    ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ≤
        (1 + κ⁻¹) ^ |b| * (κ ^ (-b) * ((k : ℝ) + 1) ^ (-(a + α * b))) ∧
      κ ^ (-b) * ((k : ℝ) + 1) ^ (-(a + α * b)) ≤
        (1 + κ⁻¹) ^ |b| * (((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b) := by
  have hy : 1 ≤ ((k : ℝ) + 1) ^ α := one_le_rpow (by linarith [k.cast_nonneg (α := ℝ)]) hα
  have hκy : 0 < κ * ((k : ℝ) + 1) ^ α := by positivity
  have h1 : 1 + κ * ((k : ℝ) + 1) ^ α ≤ (1 + κ⁻¹) * (κ * ((k : ℝ) + 1) ^ α) := by
    rw [add_mul, one_mul, inv_mul_cancel_left₀ hκ.ne']
    linarith
  have h2 : κ * ((k : ℝ) + 1) ^ α ≤ (1 + κ⁻¹) * (1 + κ * ((k : ℝ) + 1) ^ α) := by
    have : 0 < κ⁻¹ * (1 + κ * ((k : ℝ) + 1) ^ α) := by positivity
    linarith
  have hsplit : κ ^ (-b) * ((k : ℝ) + 1) ^ (-(a + α * b)) =
      ((k : ℝ) + 1) ^ (-a) * (κ * ((k : ℝ) + 1) ^ α) ^ (-b) := by
    rw [mul_rpow hκ.le (by positivity), ← rpow_mul (by positivity), neg_add,
      rpow_add (by positivity)]
    ring_nf
  rw [hsplit, div_eq_mul_inv, ← rpow_neg (by positivity), ← abs_neg b,
    mul_left_comm _ (((k : ℝ) + 1) ^ (-a)), mul_left_comm _ (((k : ℝ) + 1) ^ (-a))]
  exact ⟨mul_le_mul_of_nonneg_left (rpow_le_rpow_abs_mul_rpow (by positivity) hκy h1 h2 _)
      (by positivity),
    mul_le_mul_of_nonneg_left (rpow_le_rpow_abs_mul_rpow hκy (by positivity) h2 h1 _)
      (by positivity)⟩

private theorem summable_rpow_neg_add_one_iff {p : ℝ} :
    (Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-p)) ↔ 1 < p := by
  have := (summable_nat_add_iff 1).trans (summable_nat_rpow (p := -p))
  simp only [Nat.cast_add, Nat.cast_one] at this
  rw [this, neg_lt_neg_iff]

/-- For `α ≥ 0` and `κ > 0`, the series `∑ k ^ (-a) / (1 + κ k ^ α) ^ b` converges exactly when
`a + α b > 1`. -/
theorem summable_rpow_neg_div_one_add_mul_rpow_iff (hα : 0 ≤ α) (hκ : 0 < κ) :
    (Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b) ↔
      1 < a + α * b := by
  rw [← summable_rpow_neg_add_one_iff, ← summable_mul_left_iff
    (f := fun k : ℕ => ((k : ℝ) + 1) ^ (-(a + α * b))) (rpow_pos_of_pos hκ (-b)).ne']
  exact ⟨fun h => (h.mul_left _).of_nonneg_of_le (fun k => by positivity)
      fun k => (rpow_div_le_and_le a b hα hκ k).2,
    fun h => (h.mul_left _).of_nonneg_of_le (fun k => by positivity)
      fun k => (rpow_div_le_and_le a b hα hκ k).1⟩

/-- **Power-law sums, `κ` bounded below.** For every `κ > 0`, `∑ k ^ (-a) / (1 + κ k ^ α) ^ b`
agrees with `κ ^ (-b) ∑ k ^ (-(a + α b))` up to the factor `(1 + 1 / κ) ^ |b|`, which is at most
`2 ^ |b|` for `κ ≥ 1`. -/
theorem tsum_rpow_div_mem_Icc_mul_rpow_neg (a b : ℝ) (hα : 0 ≤ α) (hκ : 0 < κ) :
    ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ∈
      Icc (((1 + κ⁻¹) ^ |b|)⁻¹ * (κ ^ (-b) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(a + α * b))))
        ((1 + κ⁻¹) ^ |b| * (κ ^ (-b) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(a + α * b)))) := by
  by_cases hab : 1 < a + α * b
  · have hS := (summable_rpow_neg_div_one_add_mul_rpow_iff (a := a) (b := b) hα hκ).2 hab
    have hZ := (summable_rpow_neg_add_one_iff.2 hab).mul_left (κ ^ (-b))
    rw [mem_Icc, inv_mul_le_iff₀ (by positivity), ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    exact ⟨hZ.tsum_le_tsum (fun k => (rpow_div_le_and_le a b hα hκ k).2) (hS.mul_left _),
      hS.tsum_le_tsum (fun k => (rpow_div_le_and_le a b hα hκ k).1) (hZ.mul_left _)⟩
  · rw [tsum_eq_zero_of_not_summable (mt (summable_rpow_neg_div_one_add_mul_rpow_iff hα hκ).1 hab),
      tsum_eq_zero_of_not_summable (mt summable_rpow_neg_add_one_iff.1 hab)]
    simp

/-- **Truncated power-law sums below the cut-off.** If `κ N ^ α ≤ 1`, the denominators do not
matter: the partial sum of `k ^ (-a) / (1 + κ k ^ α) ^ b` over `k ≤ N` agrees with that of
`k ^ (-a)` up to the factor `2 ^ |b|`. -/
theorem sum_range_rpow_div_mem_Icc (a b : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ) {N : ℕ}
    (hN : κ * (N : ℝ) ^ α ≤ 1) :
    ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ∈
      Icc ((2 ^ |b|)⁻¹ * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a))
        (2 ^ |b| * ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a)) := by
  have hcmp : ∀ k ∈ Finset.range N, (1 + κ * ((k : ℝ) + 1) ^ α) ^ (-b) ≤ 2 ^ |b| ∧
      1 ≤ 2 ^ |b| * (1 + κ * ((k : ℝ) + 1) ^ α) ^ (-b) := fun k hk => by
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    have h1 : κ * ((k : ℝ) + 1) ^ α ≤ 1 := le_trans (by gcongr) hN
    have h0 : 0 ≤ κ * ((k : ℝ) + 1) ^ α := by positivity
    have h2 := rpow_le_rpow_abs_mul_rpow (a := 1 + κ * ((k : ℝ) + 1) ^ α) (b := 1) (L := 2)
      (by linarith) one_pos (by linarith) (by linarith) (-b)
    have h3 := rpow_le_rpow_abs_mul_rpow (a := 1) (b := 1 + κ * ((k : ℝ) + 1) ^ α) (L := 2)
      one_pos (by linarith) (by linarith) (by linarith) (-b)
    rw [one_rpow, abs_neg] at h2 h3
    exact ⟨by linarith, h3⟩
  rw [mem_Icc, inv_mul_le_iff₀ (by positivity), Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun k hk => ?_ <;>
    rw [div_eq_mul_inv, ← rpow_neg (by positivity)]
  · rw [mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) (hcmp k hk).2
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hcmp k hk).1 (by positivity)

/-- **Lower bound for truncated power-law sums, for all real `a`, `b`.** For `0 < κ ≤ 1` and any
`N` with `κ N ^ α ≥ 1`, the partial sum of `k ^ (-a) / (1 + κ k ^ α) ^ b` over `k ≤ N` is at least a
constant, independent of `κ` and `N`, times `∫₁^{1+κ^{-1/α}} x ^ (-a)`. -/
theorem mul_integral_le_sum_range_rpow_div (hα : 0 < α) (hκ : κ ∈ Ioc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ κ * (N : ℝ) ^ α) :
    ((1 + 2 ^ α) ^ |b|)⁻¹ / 2 ^ |a| * ∫ x in (1 : ℝ)..(1 + κ ^ (-α⁻¹)), x ^ (-a) ≤
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b := by
  have hκ0 := hκ.1
  have hNX : (κ ^ α⁻¹)⁻¹ ≤ N := by
    rw [← rpow_neg hκ0.le, rpow_neg_eq_inv_rpow, rpow_inv_le_iff_of_pos (by positivity)
      (by positivity) hα]
    rwa [inv_le_iff_one_le_mul₀' hκ0]
  have h := mul_integral_le_sum_range_rpow_mul_kernel (a := a) (h := fun u => (1 + u ^ α) ^ (-b))
    (by positivity) (rpow_le_one hκ0.le hκ.2 (by positivity)) (fun u hu => by positivity)
    (fun u hu => inv_le_one_add_rpow_neg (b := b) hα.le hu) hNX
  rw [rpow_neg hκ0.le]
  simpa only [kernel_rpow_inv_mul hα hκ0] using h

/-- **Upper bound for power-law sums.** For `0 < κ ≤ 1` and `a + α b > 1`, the series
`∑ k ^ (-a) / (1 + κ k ^ α) ^ b` is at most a constant, independent of `κ`, times
`∫₁^{1+κ^{-1/α}} x ^ (-a)`. -/
theorem tsum_rpow_div_le_mul_integral (hα : 0 < α) (hκ : κ ∈ Ioc (0 : ℝ) 1)
    (hab : 1 < a + α * b) :
    ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ≤
      2 ^ |b| * (2 ^ |a| + 2 ^ (a + α * b) / (a + α * b - 1) * 2 ^ (|a| + 1)) *
        ∫ x in (1 : ℝ)..(1 + κ ^ (-α⁻¹)), x ^ (-a) := by
  have hκ0 := hκ.1
  have h := tsum_rpow_mul_kernel_le_mul_integral (a := a) (ε := κ ^ α⁻¹)
    (h := fun u => (1 + u ^ α) ^ (-b))
    (by positivity) (rpow_le_one hκ0.le hκ.2 (by positivity)) (fun u hu => by positivity)
    (fun u hu => (one_add_rpow_neg_le (b := b) hα.le).1 hu)
    (fun u hu => (one_add_rpow_neg_le (b := b) hα.le).2 hu) hab
  rw [rpow_neg hκ0.le]
  simpa only [kernel_rpow_inv_mul hα hκ0] using h

/-! ### The three regimes -/

private theorem exists_natCast_one_le_mul_rpow (hα : 0 < α) (hκ : 0 < κ) :
    ∃ N : ℕ, 1 ≤ κ * (N : ℝ) ^ α := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((κ⁻¹) ^ α⁻¹)
  refine ⟨N, ?_⟩
  rw [← inv_le_iff_one_le_mul₀' hκ]
  exact (rpow_inv_le_iff_of_pos (by positivity) (by positivity) hα).1 hN

/-- The series `∑ k ^ (-a) / (1 + κ k ^ α) ^ b` has the order of `∫₁^{1+κ^{-1/α}} x ^ (-a)`,
uniformly in `0 < κ ≤ 1`: only the terms with `κ k ^ α ≤ 1` matter, and the denominator does not. -/
theorem mul_integral_le_tsum_rpow_div (hα : 0 < α) (hκ : κ ∈ Ioc (0 : ℝ) 1)
    (hab : 1 < a + α * b) :
    ((1 + 2 ^ α) ^ |b|)⁻¹ / 2 ^ |a| * ∫ x in (1 : ℝ)..(1 + κ ^ (-α⁻¹)), x ^ (-a) ≤
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b := by
  have hκ0 := hκ.1
  obtain ⟨N, hN⟩ := exists_natCast_one_le_mul_rpow hα hκ0
  exact (mul_integral_le_sum_range_rpow_div hα hκ hN).trans
    (((summable_rpow_neg_div_one_add_mul_rpow_iff hα.le hκ0).2 hab).sum_le_tsum _
      fun k _ => by positivity)

/-- A two-sided bound for `∫₁^{1+κ^{-1/α}} x ^ (-a)` transfers to the power-law sums. -/
private theorem exists_tsum_rpow_div_mem_Icc_of_integral (hα : 0 < α) (hab : 1 < a + α * b)
    {R : ℝ → ℝ} {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hR : ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∫ x in (1 : ℝ)..(1 + κ ^ (-α⁻¹)), x ^ (-a) ∈ Icc (c₀ * R κ) (C₀ * R κ)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ∈
        Icc (c * R κ) (C * R κ) := by
  have hab' : 0 < a + α * b - 1 := by linarith
  refine ⟨((1 + 2 ^ α) ^ |b|)⁻¹ / 2 ^ |a| * c₀,
    2 ^ |b| * (2 ^ |a| + 2 ^ (a + α * b) / (a + α * b - 1) * 2 ^ (|a| + 1)) * C₀,
    by positivity, by positivity, fun κ hκ => ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hR κ hκ).1 (by positivity)).trans
      (mul_integral_le_tsum_rpow_div hα hκ hab)
  · rw [mul_assoc]
    exact (tsum_rpow_div_le_mul_integral hα hκ hab).trans
      (mul_le_mul_of_nonneg_left (hR κ hκ).2 (by positivity))

/-- **Power-law sums, `a < 1`.** For `α > 0` and `1 - α b < a < 1`, the sum
`∑_{k ≥ 1} k ^ (-a) / (1 + κ k ^ α) ^ b` has the order `κ ^ ((a - 1) / α)`, uniformly in
`0 < κ ≤ 1`. -/
theorem exists_tsum_rpow_div_mem_Icc_of_lt_one (hα : 0 < α) (ha : a < 1) (hab : 1 < a + α * b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ∈
        Icc (c * κ ^ ((a - 1) / α)) (C * κ ^ ((a - 1) / α)) := by
  have ha' : 0 < 1 - a := by linarith
  refine exists_tsum_rpow_div_mem_Icc_of_integral hα hab (c₀ := (2 ^ (|a| + 1))⁻¹)
    (C₀ := 2 ^ (1 - a) / (1 - a)) (by positivity) (by positivity) fun κ hκ => ?_
  have hX : 1 ≤ κ ^ (-α⁻¹) := one_le_rpow_of_pos_of_le_one_of_nonpos hκ.1 hκ.2
    (by simpa using hα.le)
  have hpow : κ ^ ((a - 1) / α) = (κ ^ (-α⁻¹)) ^ (1 - a) := by
    rw [← rpow_mul hκ.1.le]; congr 1; field_simp; ring
  rw [hpow]
  exact ⟨(inv_mul_le_iff₀ (by positivity)).2 (rpow_one_sub_le_mul_integral_rpow_neg a hX),
    integral_rpow_neg_le_of_lt_one ha hX⟩

/-- **Power-law sums, the critical case `a = 1`.** For `α, b > 0` the sum
`∑_{k ≥ 1} k⁻¹ / (1 + κ k ^ α) ^ b` has the order `1 + log (1 / κ)`, uniformly in `0 < κ ≤ 1`. -/
theorem exists_tsum_inv_div_mem_Icc (hα : 0 < α) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ∈
        Icc (c * (1 + log κ⁻¹)) (C * (1 + log κ⁻¹)) := by
  simp only [← rpow_neg_one ((_ : ℝ) + 1)]
  refine exists_tsum_rpow_div_mem_Icc_of_integral hα (by nlinarith [mul_pos hα hb])
    (c₀ := min 1 α⁻¹ / 2) (C₀ := max 1 α⁻¹) (by positivity) (by positivity) fun κ hκ => ?_
  have hX : 1 ≤ κ ^ (-α⁻¹) := one_le_rpow_of_pos_of_le_one_of_nonpos hκ.1 hκ.2
    (by simpa using hα.le)
  have hlog : log (κ ^ (-α⁻¹)) = α⁻¹ * log κ⁻¹ := by rw [log_rpow hκ.1, log_inv]; ring
  have hL : 0 ≤ log κ⁻¹ := log_nonneg ((one_le_inv₀ hκ.1).2 hκ.2)
  obtain ⟨h1, h2⟩ := integral_rpow_neg_one_mem_Icc hX
  rw [hlog] at h1 h2
  have h3 := mul_le_mul_of_nonneg_right (min_le_right 1 α⁻¹) hL
  have h4 := mul_le_mul_of_nonneg_right (le_max_right 1 α⁻¹) hL
  constructor
  · linarith [min_le_left 1 α⁻¹]
  · linarith [le_max_left 1 α⁻¹]

/-- **Power-law sums, `a > 1`.** For `α > 0`, `a > 1` and `a + α b > 1`, the sum
`∑_{k ≥ 1} k ^ (-a) / (1 + κ k ^ α) ^ b` lies between two positive constants for `0 < κ ≤ 1`. -/
theorem exists_tsum_rpow_div_mem_Icc_of_one_lt (hα : 0 < α) (ha : 1 < a) (hab : 1 < a + α * b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ κ ∈ Ioc (0 : ℝ) 1,
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-a) / (1 + κ * ((k : ℝ) + 1) ^ α) ^ b ∈ Icc c C := by
  have ha' : 0 < a - 1 := by linarith
  have h := exists_tsum_rpow_div_mem_Icc_of_integral hα hab (R := fun _ => 1)
    (c₀ := (2 ^ (|a| + 1))⁻¹) (C₀ := 1 / (a - 1)) (by positivity) (by positivity) fun κ hκ => by
      have hX : 1 ≤ κ ^ (-α⁻¹) := one_le_rpow_of_pos_of_le_one_of_nonpos hκ.1 hκ.2
        (by simpa using hα.le)
      exact ⟨(inv_mul_le_iff₀ (by positivity)).2 (one_le_mul_integral_rpow_neg a hX),
        by simpa using integral_rpow_neg_le_of_one_lt ha (by linarith)⟩
  simpa only [mul_one] using h

/-! ### Sums over a power-law spectrum -/

/-- The sums of ridge regression over the spectrum `k ^ (-α)` are the power-law sums above:
`x ^ (-p) / (x ^ (-α) + ν) ^ γ = x ^ (-(p - α γ)) / (1 + ν x ^ α) ^ γ` for `x > 0` and `ν ≥ 0`. -/
theorem rpow_neg_div_rpow_neg_add_rpow {x ν : ℝ} (hx : 0 < x) (hν : 0 ≤ ν) (p α γ : ℝ) :
    x ^ (-p) / (x ^ (-α) + ν) ^ γ = x ^ (-(p - α * γ)) / (1 + ν * x ^ α) ^ γ := by
  have h : x ^ (-α) + ν = x ^ (-α) * (1 + ν * x ^ α) := by
    rw [mul_add, mul_one, mul_left_comm, ← rpow_add hx, neg_add_cancel, rpow_zero, mul_one]
  rw [h, mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le, ← div_div, ← rpow_sub hx]
  ring_nf

/-- In the critical case the sum over a power-law spectrum is unbounded as `ν → 0`:
`∑ k ^ (-(1 + α γ)) / (k ^ (-α) + ν) ^ γ` is not `O(1)`, because it has the order of
`log (1 / ν)`. -/
theorem not_isBigO_one_tsum_rpow_div_rpow_add_rpow {γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ¬ (fun ν : ℝ => ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + α * γ)) / (((k : ℝ) + 1) ^ (-α) + ν) ^ γ)
      =O[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
  obtain ⟨c, C, hc, -, h⟩ := exists_tsum_inv_div_mem_Icc hα hγ
  intro hO
  have hlog : Tendsto (fun ν : ℝ => c * (1 + log ν⁻¹)) (𝓝[>] 0) atTop :=
    (tendsto_atTop_add_const_left _ _
      (tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)).const_mul_atTop hc
  refine not_isBoundedUnder_of_tendsto_atTop (hlog.mono_left le_rfl) ?_
  obtain ⟨B, hB⟩ := (Asymptotics.isBigO_one_iff ℝ).1 hO
  refine ⟨B, ?_⟩
  rw [eventually_map] at hB ⊢
  filter_upwards [hB, Ioc_mem_nhdsGT one_pos] with ν hν hν1
  refine ((h ν hν1).1.trans (le_of_eq ?_)).trans ((le_abs_self _).trans hν)
  refine tsum_congr fun k => ?_
  rw [rpow_neg_div_rpow_neg_add_rpow (by positivity) hν1.1.le, add_sub_cancel_right, rpow_neg_one]

end OneAddRpow

end Real
