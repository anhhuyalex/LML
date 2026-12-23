/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted sums of squares

* `Summable.abs_of_mul_sq`: if `∑ u i * β i ^ 2 < ∞` for positive weights `u i` with
  `∑ (u i)⁻¹ < ∞`, then the family `β` is absolutely summable. An example is `u p = 2 ^ p`.
* `abs_tsum_mul_sq_mul_sub_tsum_le`: the sum `∑ (b i * u i) ^ 2 * c i` is a Lipschitz function of
  the bounded family `u`.
-/

@[expose] public section

/-- If `∑ u i * β i ^ 2 < ∞` for positive weights with `∑ (u i)⁻¹ < ∞`, then `∑ |β i| < ∞`, since
`|β i| ≤ (u i * β i ^ 2 + (u i)⁻¹) / 2`. -/
theorem Summable.abs_of_mul_sq {ι : Type*} {u β : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hu' : Summable fun i => (u i)⁻¹) (h : Summable fun i => u i * β i ^ 2) :
    Summable fun i => |β i| := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_)
    ((h.add hu').mul_left (1 / 2))
  have hi := hu i
  have h1 : 0 ≤ (u i)⁻¹ * (u i * |β i| - 1) ^ 2 := by positivity
  have h2 : (u i)⁻¹ * (u i * |β i| - 1) ^ 2 = u i * β i ^ 2 - 2 * |β i| + (u i)⁻¹ := by
    rw [← sq_abs (β i)]; field_simp; ring
  linarith

/-- **The sum `∑ (b i u i)² c i` depends on `u` in a Lipschitz way:** for `|c i| ≤ 1` and
`|u i|, |v i| ≤ K`, a change of the family `u` by at most `δ` changes the sum by at most
`2 K δ ∑ b²`. -/
theorem abs_tsum_mul_sq_mul_sub_tsum_le {ι : Type*} {b c u v : ι → ℝ}
    (hb : Summable fun i => b i ^ 2) (hc : ∀ i, |c i| ≤ 1) {K δ : ℝ} (hu : ∀ i, |u i| ≤ K)
    (hv : ∀ i, |v i| ≤ K) (hδ : ∀ i, |u i - v i| ≤ δ) :
    |∑' i, (b i * u i) ^ 2 * c i - ∑' i, (b i * v i) ^ 2 * c i| ≤ 2 * K * δ * ∑' i, b i ^ 2 := by
  have hs : ∀ w : ι → ℝ, (∀ i, |w i| ≤ K) → Summable fun i => (b i * w i) ^ 2 * c i := fun w hw =>
    .of_norm_bounded (hb.mul_left (K ^ 2)) fun i => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_comm (b i ^ 2)]
      exact (mul_le_of_le_one_right (by positivity) (hc i)).trans (mul_le_mul_of_nonneg_right
        (sq_le_sq' (abs_le.1 (hw i)).1 (abs_le.1 (hw i)).2) (sq_nonneg _))
  rw [← (hs u hu).tsum_sub (hs v hv), ← tsum_mul_left]
  refine (Real.norm_eq_abs _).symm.trans_le
    (tsum_of_norm_bounded (hb.mul_left _).hasSum fun i => ?_)
  have h1 : (b i * u i) ^ 2 * c i - (b i * v i) ^ 2 * c i =
      b i ^ 2 * ((u i + v i) * (u i - v i)) * c i := by ring
  have h2 : |u i + v i| ≤ 2 * K := (abs_add_le _ _).trans (by linarith [hu i, hv i])
  rw [h1, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm (2 * K * δ)]
  exact (mul_le_of_le_one_right (by positivity) (hc i)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h2 (hδ i) (abs_nonneg _) ((abs_nonneg _).trans h2)) (sq_nonneg _))
