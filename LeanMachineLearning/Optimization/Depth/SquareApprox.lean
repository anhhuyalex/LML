/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.Basic
public import LeanMachineLearning.Optimization.Depth.AffinePieces
public import LeanMachineLearning.Optimization.Depth.ReLUCalculus
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Approximation of x² by deep ReLU networks (Section 5.3, Theorem 5.2)

This file formalizes Theorem 5.2 (roughly following Yarotsky 2016), which shows that
x² can be approximated on [0,1] by a deep ReLU network of logarithmic size.

## Construction

Define the grid Sᵢ := {0, 1/2^i, 2/2^i, …, 1} and let hᵢ be the piecewise-linear
interpolation of x² on Sᵢ. The key recursion is:
```
hᵢ₊₁ = hᵢ − Δ^{i+1} / 4^{i+1}
```
with h₀(x) = x (the zero-th interpolation of x²).

Therefore:
```
hᵢ(x) = x − ∑_{j=1}^{i} Δʲ(x) / 4ʲ
```

This gives:
* **Upper bound:** sup_{x ∈ [0,1]} |hᵢ(x) − x²| ≤ 4^{−i−1}
* **Network size:** hᵢ can be realized with i hidden layers and 3i nodes. The notes have 2i layers
  and 4i nodes, or 3i nodes with skip connections.
* **Lower bound (part 4):** a network with exactly L hidden layers of positive widths and N nodes
  satisfies ∫_{[0,1]} (f(x) − x²)² dx ≥ 1 / (5760 · (2N/L)^{4L}). The notes have "at most L layers
  and at most N nodes", which is false, see `squareApprox_lower_bound_source_counterexample`.

## Main definitions

* `squareInterpGrid i` : the grid Sᵢ = {k/2^i | k = 0, …, 2^i}
* `squareInterp i` : the piecewise-linear interpolation hᵢ of x² on Sᵢ

## Main results

* `squareInterp_recursion` : hᵢ₊₁ = hᵢ − Δ^{i+1} / 4^{i+1}
* `squareInterp_of_mem_Icc` : hᵢ is affine between neighbouring points of Sᵢ
* `squareInterp_error` : sup-norm error |hᵢ(x) − x²| ≤ 4^{−i−1}
* `squareInterp_network_size` : hᵢ is a ReLU network with i hidden layers of width 3
* `squareApprox_lower_bound` : L₂ lower bound for every ReLU network

-/

@[expose] public section

open Finset NeuralNetwork

namespace Depth

/-! ### Piecewise-linear interpolation grid -/

/-- The grid Sᵢ = {k/2^i | k = 0, …, 2^i} of 2^i+1 equally spaced points in [0,1]. -/
noncomputable def squareInterpGrid (i : ℕ) : Finset ℝ :=
  Finset.image (fun (k : ℕ) => (k : ℝ) / (2^i : ℝ)) (Finset.range (2^i + 1))

/-- The piecewise-linear interpolation of x² on Sᵢ.
  hᵢ(x) = x − ∑_{j=1}^{i} Δʲ(x)/4ʲ, with h₀(x) = x. -/
noncomputable def squareInterp (i : ℕ) (x : ℝ) : ℝ :=
  x - ∑ j ∈ range i, deltaTentIter (j + 1) x / 4^(j + 1)

/-! ### Recursion and formula -/

/-- The zero-th interpolation is the identity: h₀(x) = x. -/
@[simp]
lemma squareInterp_zero (x : ℝ) : squareInterp 0 x = x := by
  simp [squareInterp]

/-- Key recursion: hᵢ₊₁(x) = hᵢ(x) − Δ^{i+1}(x) / 4^{i+1}. -/
theorem squareInterp_recursion (i : ℕ) (x : ℝ) :
    squareInterp (i + 1) x = squareInterp i x - deltaTentIter (i + 1) x / 4^(i + 1) := by
  simp [squareInterp, sum_range_succ]
  ring

/-- On the interval `[j / 2^i, (j + 1) / 2^i]` the function `hᵢ` is the affine function that agrees
with `x²` at the end points. -/
theorem squareInterp_of_mem_Icc {i j : ℕ} (hj : j < 2 ^ i) {x : ℝ}
    (hx : x ∈ Set.Icc ((j : ℝ) / 2 ^ i) ((j + 1 : ℝ) / 2 ^ i)) :
    squareInterp i x = (2 * j + 1) / 2 ^ i * x - j * (j + 1) / 4 ^ i := by
  induction i generalizing j with
  | zero => simp [show j = 0 by simpa using hj]
  | succ i ih =>
    have hp : (0 : ℝ) < 2 ^ i := by positivity
    have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
    rw [squareInterp_recursion, deltaTentIter_of_mem_Icc hj hx]
    rw [Set.mem_Icc, div_le_iff₀' (by positivity), le_div_iff₀' (by positivity), pow_succ] at hx
    obtain ⟨m, hm⟩ : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
    have hx' : x ∈ Set.Icc ((m : ℝ) / 2 ^ i) ((m + 1 : ℝ) / 2 ^ i) := by
      rw [Set.mem_Icc, div_le_iff₀' hp, le_div_iff₀' hp]
      rcases hm with rfl | rfl <;> push_cast at hx <;> constructor <;> linarith
    rw [ih (by rw [pow_succ] at hj; omega) hx', pow_succ, pow_succ, h4]
    rcases hm with rfl | rfl
    · rw [ite_eq_left (even_two_mul m)]
      push_cast
      field_simp
      ring
    · rw [ite_eq_right (by simp)]
      push_cast
      field_simp
      ring

/-- Every point of `[0, 1]` is in one of the dyadic intervals of level `i`. -/
lemma exists_mem_Icc_div_two_pow (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j < 2 ^ i ∧ x ∈ Set.Icc ((j : ℝ) / 2 ^ i) ((j + 1 : ℝ) / 2 ^ i) := by
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  rcases hx.2.eq_or_lt with rfl | h1
  · refine ⟨2 ^ i - 1, Nat.sub_one_lt (by positivity), ?_⟩
    rw [Nat.cast_sub Nat.one_le_two_pow, Set.mem_Icc, div_le_iff₀' hp, le_div_iff₀' hp]
    push_cast
    constructor <;> linarith
  · have h0 : 0 ≤ 2 ^ i * x := mul_nonneg hp.le hx.1
    refine ⟨⌊2 ^ i * x⌋₊, (Nat.floor_lt h0).2 (by push_cast; nlinarith), ?_⟩
    rw [Set.mem_Icc, div_le_iff₀' hp, le_div_iff₀' hp]
    exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩

/-- On grid points, hᵢ interpolates x²: hᵢ(k/2^i) = (k/2^i)². -/
theorem squareInterp_on_grid (i k : ℕ) (hk : k ≤ 2 ^ i) :
    squareInterp i ((k : ℝ) / 2^i) = ((k : ℝ) / 2^i)^2 := by
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  rcases k with _ | k
  · rw [squareInterp_of_mem_Icc (j := 0) (by positivity) ⟨by simp, by simp⟩]
    simp
  · rw [squareInterp_of_mem_Icc (j := k) (by omega) ⟨by gcongr; simp,
      by push_cast; rfl⟩, h4]
    push_cast
    field_simp
    ring

/-- The refinement hᵢ₊₁ agrees with hᵢ on the coarser grid Sᵢ. -/
theorem squareInterp_agrees_on_coarser (i k : ℕ) (hk : k ≤ 2 ^ i) :
    squareInterp (i + 1) ((k : ℝ) / 2^i) = squareInterp i ((k : ℝ) / 2^i) := by
  have h : (k : ℝ) / 2 ^ i = ((2 * k : ℕ) : ℝ) / 2 ^ (i + 1) := by
    push_cast
    field_simp
    ring
  rw [squareInterp_on_grid i k hk, h,
    squareInterp_on_grid (i + 1) (2 * k) (by rw [pow_succ]; omega)]

/-- The mid-point correction is constant: hᵢ((2k+1)/2^{i+1}) − hᵢ₊₁((2k+1)/2^{i+1}) = 1/4^{i+1}. -/
theorem squareInterp_midpoint_diff (i k : ℕ) (hk : k < 2 ^ i) :
    squareInterp i (((2 * k + 1 : ℕ) : ℝ) / 2 ^ (i + 1)) -
      squareInterp (i + 1) (((2 * k + 1 : ℕ) : ℝ) / 2 ^ (i + 1)) = 1 / 4 ^ (i + 1) := by
  rw [squareInterp_recursion, deltaTentIter_of_mem_Icc (j := 2 * k + 1) (by rw [pow_succ]; omega)
    ⟨le_rfl, by gcongr; linarith⟩, ite_eq_right (by simp), mul_div_cancel₀ _ (by positivity)]
  ring

/-- The function `hᵢ` is convex on `[0, 1]`: it is the maximum of its affine pieces. -/
theorem convexOn_squareInterp (i : ℕ) : ConvexOn ℝ (Set.Icc 0 1) (squareInterp i) := by
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  have hle (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (2 * m + 1) / 2 ^ i * x - m * (m + 1) / 4 ^ i ≤ squareInterp i x := by
    obtain ⟨j, hj, hxj⟩ := exists_mem_Icc_div_two_pow i hx
    rw [squareInterp_of_mem_Icc hj hxj, h4]
    rw [Set.mem_Icc, div_le_iff₀' hp, le_div_iff₀' hp] at hxj
    have key : 0 ≤ ((j : ℝ) - m) * (2 * (2 ^ i * x) - (j + m + 1)) := by
      rcases lt_trichotomy j m with h | rfl | h
      · have : (j : ℝ) + 1 ≤ m := by exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · simp
      · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    rw [← sub_nonneg]
    refine (div_nonneg key (mul_pos hp hp).le).trans_eq ?_
    field_simp
    ring
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨j, hj, hz⟩ := exists_mem_Icc_div_two_pow i (convex_Icc (0 : ℝ) 1 hx hy ha hb hab)
  rw [squareInterp_of_mem_Icc hj hz]
  have h1 := mul_le_mul_of_nonneg_left (hle j hx) ha
  have h2 := mul_le_mul_of_nonneg_left (hle j hy) hb
  simp only [smul_eq_mul]
  have e : (j * (j + 1) / 4 ^ i : ℝ) = (a + b) * (j * (j + 1) / 4 ^ i) := by rw [hab, one_mul]
  rw [e]
  linarith

/-! ### Error bounds (Theorem 5.2, parts 2 and 3) -/

/-- The interpolation lies above `x²`, by at most `4^{-i-1}`. -/
theorem squareInterp_sub_sq_mem_Icc (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    squareInterp i x - x ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 4 ^ (i + 1)) := by
  have hp : (0 : ℝ) < 2 ^ i := by positivity
  have h4 : (4 : ℝ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  obtain ⟨j, hj, hxj⟩ := exists_mem_Icc_div_two_pow i hx
  have e : squareInterp i x - x ^ 2 = (x - j / 2 ^ i) * ((j + 1) / 2 ^ i - x) := by
    rw [squareInterp_of_mem_Icc hj hxj, h4]
    field_simp
    ring
  have h1 : (0 : ℝ) ≤ x - j / 2 ^ i := sub_nonneg.2 hxj.1
  have h2 : (0 : ℝ) ≤ (j + 1) / 2 ^ i - x := sub_nonneg.2 hxj.2
  have h3 : (x - j / 2 ^ i) + ((j + 1) / 2 ^ i - x) = 1 / 2 ^ i := by ring
  refine ⟨e ▸ mul_nonneg h1 h2, ?_⟩
  have h5 := four_mul_le_sq_add (x - j / 2 ^ i) ((j + 1) / 2 ^ i - x)
  have h6 : ((1 : ℝ) / 2 ^ i) ^ 2 = 1 / 4 ^ i := by rw [div_pow, one_pow, sq, h4]
  rw [h3, h6] at h5
  rw [e, pow_succ, ← div_div]
  linarith

/-- Theorem 5.2(3): The sup-norm error of hᵢ approximating x² is at most 4^{−i−1}. -/
theorem squareInterp_error (i : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |squareInterp i x - x^2| ≤ 4^(-(i + 1 : ℤ)) := by
  have h := squareInterp_sub_sq_mem_Icc i hx
  have e : (4 : ℝ) ^ (-(i + 1 : ℤ)) = 1 / 4 ^ (i + 1) := by
    rw [zpow_neg, ← Nat.cast_add_one, zpow_natCast, one_div]
  rw [abs_of_nonneg h.1, e]
  exact h.2

/-- Corollary: given error ε > 0, choosing i = ⌈log₄(1/ε)⌉ gives |hᵢ(x) − x²| ≤ ε. -/
theorem squareInterp_approx (ε : ℝ) (hε : 0 < ε) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |squareInterp ⌈Real.logb 4 (1 / ε)⌉₊ x - x ^ 2| ≤ ε := by
  intro x hx
  have h := squareInterp_sub_sq_mem_Icc ⌈Real.logb 4 (1 / ε)⌉₊ hx
  rw [abs_of_nonneg h.1]
  refine h.2.trans ?_
  have h1 : 1 / ε ≤ 4 ^ ⌈Real.logb 4 (1 / ε)⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).1 (Nat.le_ceil _)
  rw [div_le_iff₀ (by positivity), pow_succ]
  rw [div_le_iff₀ hε] at h1
  nlinarith

/-! ### Network size (Theorem 5.2, part 2) -/

/-- The networks behind Theorem 5.2(2). A layer keeps the pair `(hⱼ(x), Δ^j(x))` with three nodes:
one passes `hⱼ` on, which is nonnegative, and two compute `Δ`, which needs no third node on
`[0, 1]`. -/
theorem exists_isReLUNetwork_squareInterp (i : ℕ) : ∃ F : (Fin 1 → ℝ) → Fin 2 → ℝ,
    IsReLUNetwork (List.replicate i 3) F ∧
      ∀ x, x 0 ∈ Set.Icc (0 : ℝ) 1 → F x = ![squareInterp i (x 0), deltaTentIter i (x 0)] := by
  induction i with
  | zero =>
    refine ⟨fun x => ![x 0, x 0], fun j => ?_, fun x _ => by simp [deltaTentIter_zero]⟩
    fin_cases j <;> exact .apply 0
  | succ i ih =>
    obtain ⟨F, hF, h⟩ := ih
    have hA (l : Fin 3) : IsAffineFunctional fun y : Fin 2 → ℝ => ![y 0, y 1, y 1 - 1 / 2] l := by
      fin_cases l
      exacts [.apply 0, .apply 1, (IsAffineFunctional.apply 1).sub (.const _)]
    have hd : IsAffineFunctional fun z : Fin 3 → ℝ => 2 * z 1 - 4 * z 2 :=
      ((IsAffineFunctional.apply 1).const_mul 2).sub ((IsAffineFunctional.apply 2).const_mul 4)
    have hB (l : Fin 2) : IsAffineFunctional fun z : Fin 3 → ℝ =>
        ![z 0 - 1 / 4 ^ (i + 1) * (2 * z 1 - 4 * z 2), 2 * z 1 - 4 * z 2] l := by
      fin_cases l
      exacts [(IsAffineFunctional.apply 0).sub (hd.const_mul _), hd]
    refine ⟨_, List.replicate_succ' (n := i) (a := 3) ▸ (IsReLUNetwork.of_layer hA hB).comp hF,
      fun x hx => ?_⟩
    have h0 : 0 ≤ squareInterp i (x 0) := by
      nlinarith [(squareInterp_sub_sq_mem_Icc i hx).1, sq_nonneg (x 0)]
    have h1 := deltaTentIter_mem_Icc i hx
    have hΔ : deltaTentIter (i + 1) (x 0) = 2 * relu (deltaTentIter i (x 0)) -
        4 * relu (deltaTentIter i (x 0) - 1 / 2) := by
      rw [deltaTentIter_succ, deltaTent, relu_def (_ - 1), max_eq_right (by linarith [h1.2])]
      ring
    rw [h x hx, squareInterp_recursion, hΔ]
    ext l
    fin_cases l
    · simp [relu, h0]
      ring
    · simp

/-- **Theorem 5.2(2).** On `[0, 1]` the function `hᵢ` is computed by a ReLU network with `i` hidden
layers of width 3, hence with `3 i` nodes. The notes have `2 i` layers, and `4 i` nodes for a
network without skip connections. -/
theorem squareInterp_network_size (i : ℕ) :
    ∃ N : MLP relu 1 1, N.hiddenWidths = List.replicate i 3 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, N.eval (fun _ => x) 0 = squareInterp i x := by
  obtain ⟨F, hF, h⟩ := exists_isReLUNetwork_squareInterp i
  obtain ⟨N, hN, hNF⟩ := isReLUNetwork_iff.1 (hF.affine_comp (μ := Fin 1)
    (A := fun y _ => y 0) fun _ => .apply 0)
  exact ⟨N, hN, fun x hx => by simp [hNF, h (fun _ => x) hx]⟩

/-! ### Lower bound (Theorem 5.2, part 4) -/

/-- Minimum L₂ error of a linear function on an interval [a,b].
  ∫_{[a,b]} (x² − (cx+d))² dx is minimized over (c,d) to (b−a)⁵/180. -/
theorem minL2Error_affine_on_interval (a b : ℝ) (hab : a < b) :
    ∀ c d : ℝ, (b - a)^5 / 180 ≤ ∫ x in a..b, (x^2 - (c*x + d))^2 := by
  intro c d
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun x : ℝ => x ^ 5 / 5 - c * x ^ 4 / 2 + (c ^ 2 - 2 * d) * x ^ 3 / 3 + c * d * x ^ 2 +
        d ^ 2 * x) ((x ^ 2 - (c * x + d)) ^ 2) x := fun x _ => by
    have h := ((((((hasDerivAt_pow 5 x).div_const 5).sub
      (((hasDerivAt_pow 4 x).const_mul c).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul (c ^ 2 - 2 * d)).div_const 3)).add
      ((hasDerivAt_pow 2 x).const_mul (c * d))).add ((hasDerivAt_id x).const_mul (d ^ 2)))
    refine h.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((by fun_prop : Continuous fun x : ℝ => (x ^ 2 - (c * x + d)) ^ 2).intervalIntegrable _ _)]
  have hs : 0 < b - a := sub_pos.2 hab
  have h1 : 0 ≤ (b - a) * ((a ^ 2 + a * b + b ^ 2) / 3 - c * (a + b) / 2 - d) ^ 2 := by positivity
  have h2 : 0 ≤ (b - a) ^ 3 * (a + b - c) ^ 2 / 12 := by positivity
  linarith

/-- The counting argument of Theorem 5.2(4): a function with at most `n` affine pieces has squared
`L²` distance at least `1 / (5760 n⁴)` from `x²` on `[0, 1]`. -/
theorem le_integral_sub_sq_of_numAffinePieces_le {f : ℝ → ℝ} (hf : Continuous f) {n : ℕ}
    (hn : N_A(f) ≤ n) : 1 / (5760 * n ^ 4 : ℝ) ≤ ∫ x in (0 : ℝ)..1, (f x - x ^ 2) ^ 2 := by
  have hn0 : 1 ≤ n := by exact_mod_cast (one_le_numAffinePieces f).trans hn
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have key := le_integral_of_isAffinePieceOn (h := fun x => (f x - x ^ 2) ^ 2) (m := 2 * n)
    (δ := (1 / (2 * n)) ^ 5 / 180) hn (by omega) (by positivity)
    (fun a b => (by fun_prop : Continuous _).intervalIntegrable a b) (fun x => sq_nonneg _) ?_
  · refine le_trans ?_ key
    push_cast
    rw [show (2 * n - n + 1 : ℝ) = n + 1 by ring]
    calc 1 / (5760 * n ^ 4 : ℝ) = n * ((1 / (2 * n)) ^ 5 / 180) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  · rintro i - ⟨c, d, hcd⟩
    have hlt : (i / (2 * n : ℕ) : ℝ) < (i + 1 : ℕ) / (2 * n : ℕ) := by
      push_cast
      gcongr
      linarith
    have h := minL2Error_affine_on_interval _ _ hlt c d
    rw [show (((i + 1 : ℕ) : ℝ) / (2 * n : ℕ) - i / (2 * n : ℕ)) = 1 / (2 * n) by
      push_cast; ring] at h
    refine h.trans_eq (intervalIntegral.integral_congr fun x hx => ?_)
    rw [Set.uIcc_of_le hlt.le] at hx
    rw [hcd x hx]
    ring

/-- **Theorem 5.2(4).** A ReLU network with `L` hidden layers of positive widths and `m` nodes has
squared `L²` distance at least `1 / (5760 (2 m / L) ^ (4 L))` from `x²` on `[0, 1]`. -/
theorem squareApprox_lower_bound (N : MLP relu 1 1) (hN : 0 ∉ N.hiddenWidths) :
    1 / (5760 * (2 * N.hiddenWidths.sum / N.hiddenWidths.length) ^ (4 * N.hiddenWidths.length)) ≤
      ∫ x in (0 : ℝ)..1, (N.eval (fun _ => x) 0 - x ^ 2) ^ 2 := by
  have hc : Continuous fun x : ℝ => N.eval (fun _ => x) 0 :=
    (continuous_apply 0).comp ((N.continuous_eval continuous_relu).comp (by fun_prop))
  refine le_trans ?_ (le_integral_sub_sq_of_numAffinePieces_le hc
    (numAffinePieces_network_le_prod N hN 0))
  have h0 : 0 < N.hiddenWidths.prod := List.prod_pos fun w hw => Nat.pos_of_ne_zero fun h =>
    hN (h ▸ hw)
  have h := two_pow_mul_prod_hiddenWidths_le N
  rw [mul_comm 4, pow_mul]
  gcongr

/-- The bound of Theorem 5.2(4) fails for networks with *at most* `L` layers and *at most* `N`
nodes, as it is stated in the notes. For `L = 10` and `N = 1` the claimed lower bound is
`5 ^ 40 / 5760`, and the zero network with one layer and one node has the error `1 / 5`. -/
theorem squareApprox_lower_bound_source_counterexample :
    ∃ N : MLP relu 1 1, N.hiddenWidths = [1] ∧
      ∫ x in (0 : ℝ)..1, (N.eval (fun _ => x) 0 - x ^ 2) ^ 2 <
        1 / (5760 * (2 * 1 / 10) ^ (4 * 10)) := by
  obtain ⟨N, hN, h⟩ := isReLUNetwork_iff.1 (IsReLUNetwork.of_layer (ι := Fin 1) (κ := Fin 1)
    (μ := Fin 1) (A := fun _ _ => 0) (B := fun _ _ => 0) (fun _ => .const 0) fun _ => .const 0)
  refine ⟨N, by simpa using hN, ?_⟩
  have h5 : ∫ x in (0 : ℝ)..1, (N.eval (fun _ => x) 0 - x ^ 2) ^ 2 = 1 / 5 := by
    simp only [h, zero_sub, neg_sq, ← pow_mul]
    norm_num
  rw [h5]
  norm_num

end Depth

end
