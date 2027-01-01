/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
public import TauCeti.Probability.Moments.SubGamma
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.TriangleEdgeDeletion
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.CodegreeMaximum
import LeanMachineLearning.ForMathlib.Probability.Combinatorics.MonotoneGraphConcentration

/-!
# The upper tail of the number of triangles in a random graph

Let `Z` be the number of triangles in the binomial random graph `G(V, p)` with `n` vertices, and let
`M` be the largest number of common neighbours of two different vertices. If one edge after the
other is deleted, then the sum of the squared changes of `√Z` is at most `3 M`, and the one of `M`
is at most `2 M`. So `√Z` has a sub-gamma upper tail with the variance factor `3 (1 - p) E M`, and
`E M` is at most `2 (log n + n p²)`.

## Main results

* `SimpleGraph.hasSubgammaMGF_sqrt_triangleCount_sub_integral`: `√Z - E √Z` is sub-gamma.
* `SimpleGraph.measureReal_integral_sqrt_triangleCount_add_le`: the upper tail of `√Z`.
* `SimpleGraph.measureReal_integral_triangleCount_add_le`: the upper tail of `Z`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 6.30 and Exercise 6.16. The constants here are smaller than in the book, and the
  factor `1 - p` is not in the book.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Real
open scoped SimpleGraph NNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] {p : I}

/-- If one edge after the other is deleted, then the sum of the squared changes of the square root
of the number of triangles is at most three times the largest codegree. -/
private theorem sum_sq_sqrt_triangleCount_sub_le (G : SimpleGraph V) :
    ∑ e : Sym2 V, (√G.triangleCount - √(G.deleteEdges {e}).triangleCount) ^ 2 ≤
      3 * G.maxCodegree := by
  have hle (e : Sym2 V) : (G.deleteEdges {e}).triangleCount ≤ G.triangleCount :=
    triangleCount_mono (G.deleteEdges_le {e})
  rcases Nat.eq_zero_or_pos G.triangleCount with h0 | h0
  · have h (e : Sym2 V) : (G.deleteEdges {e}).triangleCount = 0 := Nat.le_zero.1 (h0 ▸ hle e)
    simp [h0, h]
  have hZ : (0 : ℝ) < G.triangleCount := Nat.cast_pos.2 h0
  have hterm (e : Sym2 V) : (√G.triangleCount - √(G.deleteEdges {e}).triangleCount) ^ 2 ≤
      G.maxCodegree / G.triangleCount *
        (G.triangleCount - (G.deleteEdges {e}).triangleCount : ℕ) := by
    have h1 : G.triangleCount - (G.deleteEdges {e}).triangleCount ≤ G.maxCodegree := by
      by_cases he : e.IsDiag
      · rw [deleteEdges_of_subset_diagSet G (by simpa using he), Nat.sub_self]
        exact Nat.zero_le _
      · exact G.triangleCount_sub_deleteEdges_le he
    refine (sq_sqrt_sub_le hZ (sqrt_nonneg _)).trans ?_
    rw [sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_sub (hle e), div_mul_eq_mul_div, sq]
    gcongr
  refine (Finset.sum_le_sum fun e _ ↦ hterm e).trans_eq ?_
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_sub_triangleCount_deleteEdges]
  push_cast
  field_simp

/-- **The square root of the number of triangles is sub-gamma.** Let `Z` be the number of triangles
in `G(V, p)`, and let `M` be the largest codegree. Then `√Z - E √Z` is sub-gamma with the variance
factor `3 (1 - p) E M` and the scale `√6 (1 - p)`. -/
theorem hasSubgammaMGF_sqrt_triangleCount_sub_integral :
    TauCeti.HasSubgammaMGF
      (fun G : SimpleGraph V ↦ √G.triangleCount - ∫ H : SimpleGraph V, √H.triangleCount ∂G(V, p))
      (unitInterval.toNNReal (σ p) * 3 *
        (∫ G : SimpleGraph V, (G.maxCodegree : ℝ) ∂G(V, p)).toNNReal)
      (unitInterval.toNNReal (σ p) * NNReal.sqrt 6) G(V, p) := by
  have h6 : (6 : ℝ≥0) = 3 * 2 := by norm_num
  rw [h6]
  refine hasSubgammaMGF_sub_integral_binomialRandom_of_deleteEdges_le
    (fun G H h ↦ sqrt_le_sqrt (Nat.cast_le.2 (triangleCount_mono h)))
    (fun G H h ↦ Nat.cast_le.2 (maxCodegree_mono h)) (fun _ ↦ Nat.cast_nonneg _)
    sum_sq_sqrt_triangleCount_sub_le fun G ↦ ?_
  have h (e : Sym2 V) : ((G.maxCodegree : ℝ) - (G.deleteEdges {e}).maxCodegree) ^ 2 =
      ((G.maxCodegree - (G.deleteEdges {e}).maxCodegree) ^ 2 : ℕ) := by
    rw [Nat.cast_pow, Nat.cast_sub (maxCodegree_mono (G.deleteEdges_le {e}))]
  rw [Finset.sum_congr rfl fun e _ ↦ h e, ← Nat.cast_sum]
  exact (Nat.cast_le.2 G.sum_sq_maxCodegree_sub_deleteEdges_le).trans_eq (by push_cast; rfl)

/-- **The upper tail of the square root of the number of triangles** in `G(V, p)` with `n` vertices:
`P (√Z ≥ E √Z + t) ≤ exp (-t² / ((1 - p) (12 (log n + n p²) + 2 √6 t)))` for `t ≥ 0`. -/
theorem measureReal_integral_sqrt_triangleCount_add_le {t : ℝ} (ht : 0 ≤ t) :
    G(V, p).real {G : SimpleGraph V |
      (∫ H : SimpleGraph V, √H.triangleCount ∂G(V, p)) + t ≤ √G.triangleCount} ≤
      exp (-(t ^ 2 / ((1 - p) *
        (12 * (log (Fintype.card V) + Fintype.card V * (p : ℝ) ^ 2) + 2 * √6 * t)))) := by
  have hm := integral_maxCodegree_binomialRandom_le (V := V) (p := p)
  have h := (hasSubgammaMGF_sqrt_triangleCount_sub_integral (V := V) (p := p)).mono
    (mul_le_mul_right (Real.toNNReal_le_toNNReal hm) _) le_rfl
  have hm0 : 0 ≤ 2 * (log (Fintype.card V) + Fintype.card V * (p : ℝ) ^ 2) :=
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _).trans hm
  refine ((measureReal_mono fun G hG ↦ ?_).trans (h.measureReal_ge_le ht)).trans_eq ?_
  · exact le_sub_iff_add_le'.2 hG
  have hq : ((unitInterval.toNNReal (σ p) : ℝ≥0) : ℝ) = 1 - p := rfl
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ hm0, Real.coe_sqrt, NNReal.coe_ofNat, hq]
  congr 3
  ring

/-- **The upper tail of the number of triangles** in `G(V, p)` with `n` vertices. Let `m = E Z` and
`K ≥ 0`. Then for `0 ≤ t ≤ (K² - 1) m`,
`P (Z ≥ m + t) ≤ exp (-t² / ((1 - p) (12 (K + 1)² m (log n + n p²) + 2 √6 (K + 1) √m t)))`. -/
theorem measureReal_integral_triangleCount_add_le {K t : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t)
    (htK : t ≤ (K ^ 2 - 1) * ∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p)) :
    G(V, p).real {G : SimpleGraph V |
      (∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p)) + t ≤ G.triangleCount} ≤
      exp (-(t ^ 2 / ((1 - p) *
        (12 * (K + 1) ^ 2 * (∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p)) *
          (log (Fintype.card V) + Fintype.card V * (p : ℝ) ^ 2) +
        2 * √6 * (K + 1) * √(∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p)) * t)))) := by
  set m := ∫ H : SimpleGraph V, (H.triangleCount : ℝ) ∂G(V, p)
  have hm0 : 0 ≤ m := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rcases hm0.eq_or_lt with h0 | h0
  · simp [← h0]
  -- The level `t` for `Z` gives the level `t / c` with `c = (K + 1) √m` for `√Z`.
  have hs : 0 < √m := sqrt_pos.2 h0
  have hJ : ∫ H : SimpleGraph V, √H.triangleCount ∂G(V, p) ≤ √m :=
    integral_sqrt_le_sqrt_integral_of_integrable .of_finite (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
  have hc : 0 < (K + 1) * √m := by positivity
  have hc2 : ((K + 1) * √m) ^ 2 = (K + 1) ^ 2 * m := by rw [mul_pow, sq_sqrt hm0]
  have hx : √m + t / ((K + 1) * √m) ≤ √(m + t) := by
    refine le_sqrt_of_sq_le ?_
    have h1 : t / ((K + 1) * √m) ≤ (K - 1) * √m := by
      rw [div_le_iff₀ hc]
      refine htK.trans_eq ?_
      linear_combination (1 - K ^ 2) * sq_sqrt hm0
    calc (√m + t / ((K + 1) * √m)) ^ 2
        = √m ^ 2 + t / ((K + 1) * √m) * (2 * √m + t / ((K + 1) * √m)) := by ring
      _ ≤ m + t / ((K + 1) * √m) * (2 * √m + (K - 1) * √m) := by rw [sq_sqrt hm0]; gcongr
      _ = m + t / ((K + 1) * √m) * ((K + 1) * √m) := by ring
      _ = m + t := by rw [div_mul_cancel₀ _ hc.ne']
  refine ((measureReal_mono fun G hG ↦ ?_).trans (measureReal_integral_sqrt_triangleCount_add_le
    (V := V) (p := p) (t := t / ((K + 1) * √m)) (by positivity))).trans_eq ?_
  · exact (add_le_add_left hJ _).trans (hx.trans (sqrt_le_sqrt hG))
  · rw [div_pow, div_div, mul_left_comm]
    congr 4
    linear_combination
      12 * (log (Fintype.card V) + Fintype.card V * (p : ℝ) ^ 2) * hc2 +
      2 * √6 * ((K + 1) * √m) * div_mul_cancel₀ t hc.ne'

end SimpleGraph
