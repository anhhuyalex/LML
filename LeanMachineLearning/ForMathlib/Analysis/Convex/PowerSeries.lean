/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init

/-!
# Convexity of power series with nonnegative coefficients

A power series `ξ(x) = ∑ₚ c p * x ^ p` with `c p ≥ 0` and `∑ₚ c p < ∞` is convex on `[-1, 1]` if no
odd power except `x` occurs.  In a mean-field spin glass `ξ` is the covariance function of the
Hamiltonian, with `c p = β_p²`, and the convexity is used at a weighted average of two points.

## Main declarations

* `ConvexOn.add_mul_apply_le`: the convexity inequality for weights whose sum is not normalized.
* `convexOn_tsum_mul_pow`: convexity of `ξ` on `[-1, 1]`.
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

/-- **Convexity of a power series:** if the coefficients are nonnegative and summable, and no odd
power except `x` occurs, then `∑ₚ c p * x ^ p` is convex on `[-1, 1]`.  Each term is convex: `x ^ p`
for even `p`, the linear function `x` for `p = 1`, and the term vanishes for odd `p ≥ 3`. -/
theorem convexOn_tsum_mul_pow {c : ℕ → ℝ} (hc0 : ∀ p, 0 ≤ c p) (hc : Summable c)
    (hodd : ∀ p, Odd p → 3 ≤ p → c p = 0) :
    ConvexOn ℝ (Set.Icc (-1) 1) fun x => ∑' p, c p * x ^ p := by
  have h p : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) fun x => c p * x ^ p := by
    rcases Nat.even_or_odd p with he | ho
    · exact ((he.convexOn_pow.smul (hc0 p)).subset (Set.subset_univ _) (convex_Icc _ _))
    · rcases (show p = 1 ∨ 3 ≤ p by obtain ⟨k, rfl⟩ := ho; omega) with rfl | h3
      · simpa using (convexOn_id (convex_Icc (-1 : ℝ) 1)).smul (hc0 1)
      · simpa [hodd p ho h3] using convexOn_const (0 : ℝ) (convex_Icc (-1 : ℝ) 1)
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hs {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) : Summable fun p => c p * z ^ p :=
    summable_mul_pow_of_mem_Icc hc.abs hz id
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((hs hx).mul_left a).tsum_add ((hs hy).mul_left b)]
  exact (hs (convex_Icc (-1 : ℝ) 1 hx hy ha hb hab)).tsum_le_tsum
    (fun p => (h p).2 hx hy ha hb hab) (((hs hx).mul_left a).add ((hs hy).mul_left b))
