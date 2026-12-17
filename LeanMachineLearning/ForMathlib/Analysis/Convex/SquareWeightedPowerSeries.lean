/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Convexity of power series with nonnegative coefficients

A power series `ξ(x) = ∑ₚ β_p² x^p` with `∑ₚ |β_p| < ∞` converges on `[-1, 1]`.  It is convex there
if no odd power except `x` occurs.  In a mean-field spin glass `ξ` is the covariance function of the
Hamiltonian, and the convexity is used at a weighted average of two points.

## Main declarations

* `ConvexOn.add_mul_apply_le`: the convexity inequality for weights whose sum is not normalized.
* `summable_sq_mul_pow_of_summable_abs`: convergence of `ξ` on `[-1, 1]`.
* `convexOn_sum_sq_mul_pow`: convexity of `ξ` on `[-1, 1]`.
-/

@[expose] public section

/-- **Weighted convexity:** for `ξ` convex on a set `s` of a real vector space, nonnegative
weights `a, b` with `a + b > 0` and `x, y ∈ s`,
`(a + b) ξ((a + b)⁻¹ • (a • x + b • y)) ≤ a ξ(x) + b ξ(y)`. -/
theorem ConvexOn.add_mul_apply_le {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {ξ : E → ℝ} (hξ : ConvexOn ℝ s ξ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (a + b) * ξ ((a + b)⁻¹ • (a • x + b • y)) ≤ a * ξ x + b * ξ y := by
  have h := hξ.2 hx hy (div_nonneg ha hab.le) (div_nonneg hb hab.le) (by field_simp)
  simp only [smul_eq_mul] at h
  have e : (a + b)⁻¹ • (a • x + b • y) = (a / (a + b)) • x + (b / (a + b)) • y := by
    rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  rw [e]
  calc (a + b) * ξ ((a / (a + b)) • x + (b / (a + b)) • y)
      ≤ (a + b) * (a / (a + b) * ξ x + b / (a + b) * ξ y) := mul_le_mul_of_nonneg_left h hab.le
    _ = a * ξ x + b * ξ y := by field_simp

variable {β : ℕ → ℝ}

/-- **The covariance function `ξ(x) = ∑ₚ β_p² x^p` converges on `[-1, 1]`.** -/
theorem summable_sq_mul_pow_of_summable_abs (hβ : Summable fun p => |β p|) {x : ℝ}
    (hx : |x| ≤ 1) : Summable fun p => β p ^ 2 * x ^ p :=
  Summable.of_norm_bounded (hβ.of_abs.pow two_pos) fun p => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

/-- **Convexity of the covariance function** ([Panchenko, 2013, §1.3]): if `β_p = 0` for every odd
`p ≥ 3` and `∑ₚ |β_p| < ∞`, then `ξ(x) = ∑ₚ β_p² x^p` is convex on `[-1, 1]`.  Each term is convex:
`x^p` for even `p`, the linear function `x` for `p = 1`, and the term vanishes for odd `p ≥ 3`. -/
theorem convexOn_sum_sq_mul_pow (hβ : Summable fun p => |β p|)
    (hodd : ∀ p, Odd p → 3 ≤ p → β p = 0) :
    ConvexOn ℝ (Set.Icc (-1) 1) (fun x => ∑' p, β p ^ 2 * x ^ p) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hs : ∀ z ∈ Set.Icc (-1 : ℝ) 1, Summable fun p => β p ^ 2 * z ^ p := fun z hz =>
    summable_sq_mul_pow_of_summable_abs hβ (abs_le.2 hz)
  have hz : a • x + b • y ∈ Set.Icc (-1 : ℝ) 1 := (convex_Icc (-1 : ℝ) 1) hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((hs x hx).mul_left a) ((hs y hy).mul_left b)]
  refine (hs _ hz).tsum_le_tsum (fun p => ?_) (((hs x hx).mul_left a).add ((hs y hy).mul_left b))
  by_cases hp : β p = 0
  · simp [hp]
  rcases Nat.even_or_odd p with he | ho
  · have h := (Even.convexOn_pow he).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at h
    calc β p ^ 2 * (a * x + b * y) ^ p ≤ β p ^ 2 * (a * x ^ p + b * y ^ p) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = a * (β p ^ 2 * x ^ p) + b * (β p ^ 2 * y ^ p) := by ring
  · have hp1 : p = 1 := by
      by_contra hne
      exact hp (hodd p ho (by obtain ⟨k, rfl⟩ := ho; omega))
    subst hp1
    have : b = 1 - a := by linarith
    subst this
    simp only [pow_one]
    ring_nf
    exact le_rfl
