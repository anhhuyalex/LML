/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# The dimension needed to embed equidistant points

Points of a normed space of dimension `k` whose mutual distances all lie in `[m, M]`, `m > 0`, form
a separated subset of a ball of radius `M`, so that there are at most `(1 + 2 M / m) ^ k` of them.
Hence a map which changes the distances of `n` orthonormal vectors by at most the factors `1 - δ`
and `1 + δ` needs a target of dimension `k ≥ log n / log ((3 + δ) / (1 - δ))`. The dimension
`log n` in the Johnson-Lindenstrauss lemma is therefore necessary, for nonlinear maps and for every
norm on the target.

## Main results

* `card_le_one_add_pow_finrank_of_dist_mem_Icc`: points at mutual distances in `[m, M]`.
* `Orthonormal.log_card_le_finrank_mul_log`: images of orthonormal vectors.

## References

* R. van Handel, *Probability in High Dimension*, Problem 5.4.
-/

public section

open Metric Module Set

variable {ι E H : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A normed space of dimension `k` contains at most `(1 + 2 M / m) ^ k` points whose mutual
distances lie in `[m, M]`, for `m > 0`. -/
theorem card_le_one_add_pow_finrank_of_dist_mem_Icc {f : ι → E} {m M : ℝ} (hm : 0 < m)
    (hf : Pairwise fun i j ↦ dist (f i) (f j) ∈ Icc m M) (hM : m ≤ M) :
    (Fintype.card ι : ℝ) ≤ (1 + 2 * M / m) ^ finrank ℝ E := by
  have hM0 : 0 ≤ M := hm.le.trans hM
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  have h := TauCeti.encard_le_of_le_dist_of_subset_closedBall (S := univ) (x := f i₀) (R := M) hm
    (fun i _ j _ hij ↦ (hf hij).1) fun i _ ↦ by
      rcases eq_or_ne i i₀ with rfl | hi
      · simpa using hM0
      · exact (hf hi).2
  rw [encard_univ, ENat.card_eq_coe_fintype_card] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (by simpa using h)

/-- **The dimension in the Johnson-Lindenstrauss lemma is necessary**: if a map `T` into a normed
space of dimension `k` changes the distances of `n` orthonormal vectors by at most the factors
`1 - δ` and `1 + δ`, then `log n ≤ k log ((3 + δ) / (1 - δ))`. -/
theorem Orthonormal.log_card_le_finrank_mul_log [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ι → H} (hv : Orthonormal ℝ v) {T : H → E} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hT : ∀ i j, dist (T (v i)) (T (v j)) ∈
      Icc ((1 - δ) * dist (v i) (v j)) ((1 + δ) * dist (v i) (v j))) :
    Real.log (Fintype.card ι) ≤ finrank ℝ E * Real.log ((3 + δ) / (1 - δ)) := by
  have h1 : 0 < 1 - δ := sub_pos.2 hδ1
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hdist {i j : ι} (hij : i ≠ j) : dist (v i) (v j) = √2 := by
    rw [dist_eq_norm, eq_comm, Real.sqrt_eq_iff_mul_self_eq zero_le_two (norm_nonneg _), ← sq]
    rw [@norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]
    norm_num
  have hcard := card_le_one_add_pow_finrank_of_dist_mem_Icc (f := fun i ↦ T (v i))
    (mul_pos h1 h2) (fun i j hij ↦ hdist hij ▸ hT i j)
    (mul_le_mul_of_nonneg_right (by linarith) h2.le)
  have hval : 1 + 2 * ((1 + δ) * √2) / ((1 - δ) * √2) = (3 + δ) / (1 - δ) := by
    field_simp
    ring
  rw [hval] at hcard
  rcases isEmpty_or_nonempty ι with h | h
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg ((one_le_div h1).2 (by linarith)))
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
