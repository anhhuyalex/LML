/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
import LeanMachineLearning.ForMathlib.Data.Nat.TwoPowTwoPow
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.SqrtTwoPow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Admissible partitions from labelled partitions

The chaining functional `Metric.chainingFunctional α T` is defined by finer and finer partitions
of `T` whose pieces have diameter `r α ^ n` at the level `n`, and whose number is controlled by
the labels of the pieces. This file constructs partitions of the other kind, in which the number of
pieces at the level `n` is less than `2 ^ 2 ^ n` and the diameters vary, such that the sums
`∑ n, √(2 ^ n) diam (A n t)` over the pieces `A n t` of a point `t` are at most a constant times the
chaining functional.

The piece of `t` at the level `n` is obtained by reading labels of `t` as long as the weight
`∏ 16 (x m + 1) ^ 2` of the labels stays below `2 ^ 2 ^ n`. The sum of the inverse weights of all
finite sequences converges, which bounds the number of pieces.

A partition is given by a function `p n : T → ℕ`; its pieces are the sets on which `p n` is
constant.

## Main results

* `Metric.exists_admissible_partitions_of_labels`: the construction, for given labels.
* `Metric.exists_admissible_partitions`: the bound in terms of the chaining functional.
* `Metric.chainingFunctional_le_of_admissible_partitions`: the converse, for partitions which
  need not be finer and finer.
* `Metric.edist_le_two_mul_chainingFunctional`: the chaining functional bounds the distances.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Definition 6.29 and Theorem 6.30.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, second edition, Springer, 2021,
  Chapter 2.
-/

open Finset Filter Set
open scoped ENNReal NNReal Topology

public section

namespace Metric

/-- The weight `∏ m < k, 16 (x m + 1) ^ 2` of the first `k` labels of a sequence. -/
private def labelWeight (x : ℕ → ℕ) (k : ℕ) : ℕ := ∏ m ∈ range k, 16 * (x m + 1) ^ 2

private lemma labelWeight_congr {x y : ℕ → ℕ} {k : ℕ} (h : ∀ m < k, x m = y m) :
    labelWeight x k = labelWeight y k :=
  Finset.prod_congr rfl fun m hm => by rw [h m (Finset.mem_range.1 hm)]

private lemma lt_labelWeight (x : ℕ → ℕ) (k : ℕ) : k < labelWeight x k := by
  refine (Nat.lt_pow_self (by norm_num : 1 < 16)).trans_le ?_
  rw [labelWeight, ← Finset.card_range k, ← Finset.prod_const, Finset.card_range]
  exact Finset.prod_le_prod fun m _ => Nat.le_mul_of_pos_right _ (by positivity)

/-- The largest number of labels with weight less than `N`. -/
private def labelDepth (N : ℕ) (x : ℕ → ℕ) : ℕ :=
  Nat.findGreatest (fun k => labelWeight x k < N) N

private lemma le_labelDepth_iff {N : ℕ} (hN : 1 < N) {x : ℕ → ℕ} {k : ℕ} :
    k ≤ labelDepth N x ↔ labelWeight x k < N := by
  refine ⟨fun h => ?_, fun h => Nat.le_findGreatest ((lt_labelWeight x k).trans h).le h⟩
  have h0 : labelWeight x (labelDepth N x) < N :=
    Nat.findGreatest_spec (P := fun k => labelWeight x k < N) (Nat.zero_le N)
      (by simpa [labelWeight])
  refine lt_of_le_of_lt ?_ h0
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h)
    fun m _ _ => Nat.one_le_iff_ne_zero.2 (by positivity)

/-- If the first labels agree up to the depth for `N'`, then the depths for all `N ≤ N'` agree. -/
private lemma labelDepth_congr {N N' : ℕ} (hN : 1 < N) (hNN : N ≤ N') {x y : ℕ → ℕ}
    (hd : labelDepth N' x = labelDepth N' y) (h : ∀ m < labelDepth N' x, x m = y m) :
    labelDepth N x = labelDepth N y := by
  have key {x y : ℕ → ℕ} (h : ∀ m < labelDepth N' x, x m = y m) :
      labelDepth N x ≤ labelDepth N y := by
    have h1 := (le_labelDepth_iff hN).1 (le_refl (labelDepth N x))
    have h2 := (le_labelDepth_iff (hN.trans_le hNN)).2 (h1.trans_le hNN)
    rw [le_labelDepth_iff hN, ← labelWeight_congr fun m hm => h m (hm.trans_le h2)]
    exact h1
  exact (key h).antisymm (key fun m hm => (h m (hd ▸ hm)).symm)

/-- There are fewer than `N` sequences of labels of weight less than `N`. -/
private lemma card_le_of_prod_lt {N : ℕ} (hN : 1 < N) (E : Finset (Σ k : ℕ, Fin k → ℕ))
    (hE : ∀ e ∈ E, ∏ m, 16 * (e.2 m + 1) ^ 2 < N) : E.card < N := by
  set v : (Σ k : ℕ, Fin k → ℕ) → ℝ := fun e => ∏ m, (16 * ((e.2 m : ℝ) + 1) ^ 2)⁻¹ with hv
  have hz : Summable (fun k : ℕ => (16 * ((k : ℝ) + 1) ^ 2)⁻¹) ∧
      ∑' k : ℕ, (16 * ((k : ℝ) + 1) ^ 2)⁻¹ ≤ 1 / 8 := by
    have h1 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
      one_div] at h1
    norm_num at h1
    have h2 := h1.mul_left (16 : ℝ)⁻¹
    simp only [← mul_inv] at h2
    refine ⟨h2.summable, h2.tsum_eq.trans_le ?_⟩
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hv0 (e) : 0 ≤ v e := by positivity
  have hfib (k : ℕ) : HasSum (fun x : Fin k → ℕ => v ⟨k, x⟩)
      ((∑' j : ℕ, (16 * ((j : ℝ) + 1) ^ 2)⁻¹) ^ k) := by
    have h := (summable_prod_pi (J := Fin k) (f := fun _ (j : ℕ) => (16 * ((j : ℝ) + 1) ^ 2)⁻¹)
      fun _ => hz.1).hasSum
    rwa [tsum_prod_pi fun _ => hz.1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  set s : ℝ := ∑' j : ℕ, (16 * ((j : ℝ) + 1) ^ 2)⁻¹ with hs
  have hs0 : 0 ≤ s := tsum_nonneg fun _ => by positivity
  have hs1 : s < 1 := hz.2.trans_lt (by norm_num)
  have hgeo := hasSum_geometric_of_lt_one hs0 hs1
  have hsum : Summable v := (summable_sigma_of_nonneg hv0).2
    ⟨fun k => (hfib k).summable, hgeo.summable.congr fun k => (hfib k).tsum_eq.symm⟩
  have htot : ∑' e, v e ≤ 8 / 7 := by
    rw [(HasSum.sigma_of_hasSum hgeo hfib hsum).tsum_eq, inv_le_comm₀ (by linarith) (by norm_num)]
    linarith [hz.2]
  -- Add the empty sequence, whose term is much larger than one.
  set e₀ : Σ k : ℕ, Fin k → ℕ := ⟨0, Fin.elim0⟩ with he₀
  have hle (e) (he : e ∈ insert e₀ E) : 1 ≤ N * v e := by
    have h1 : ((∏ m, 16 * (e.2 m + 1) ^ 2 : ℕ) : ℝ) ≤ N := by
      rcases Finset.mem_insert.1 he with rfl | he
      · simpa [he₀] using hN.le
      · exact_mod_cast (hE e he).le
    rw [hv]
    simp only [Finset.prod_inv_distrib]
    push_cast at h1
    rwa [← div_eq_mul_inv, one_le_div (by positivity)]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) * v e₀ - 1 ≤ ∑ e ∈ insert e₀ E, (N * v e - 1) :=
    Finset.single_le_sum (f := fun e => N * v e - 1) (fun e he => sub_nonneg.2 (hle e he))
      (Finset.mem_insert_self _ _)
  have h2 : v e₀ = 1 := by simp [hv, he₀]
  have h3 := (hsum.sum_le_tsum (insert e₀ E) fun e _ => hv0 e).trans htot
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, h2] at h1
  have h4 : (E.card : ℝ) ≤ (insert e₀ E).card := by
    exact_mod_cast Finset.card_le_card (Finset.subset_insert _ _)
  have h5 : (N : ℝ) * ∑ e ∈ insert e₀ E, v e ≤ N * (8 / 7) := by gcongr
  exact_mod_cast (by linarith : (E.card : ℝ) < N)

/-- Numbers for the partition of the sequences of labels by their first labels. -/
private lemma exists_numbering {N : ℕ} (hN : 1 < N) :
    ∃ f : (ℕ → ℕ) → ℕ, (∀ x, f x + 1 < N) ∧ ∀ x y, f x = f y ↔
      labelDepth N x = labelDepth N y ∧ ∀ m < labelDepth N x, x m = y m := by
  set A : Set (Σ k : ℕ, Fin k → ℕ) := {e | ∏ m, 16 * (e.2 m + 1) ^ 2 < N} with hA
  have hfin : A.Finite := by
    by_contra h
    obtain ⟨E, hEA, hE⟩ := (show A.Infinite from h).exists_subset_card_eq N
    have := card_le_of_prod_lt hN E fun e he => hEA he
    omega
  have hcard : hfin.toFinset.card < N :=
    card_le_of_prod_lt hN _ fun e he => hfin.mem_toFinset.1 he
  obtain ⟨g⟩ : Nonempty (hfin.toFinset ↪ Fin (N - 1)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.le_sub_one_of_lt hcard)
  let q (x : ℕ → ℕ) : hfin.toFinset := ⟨⟨labelDepth N x, fun m => x m⟩, by
    rw [hfin.mem_toFinset, hA, mem_ofPred_eq, Fin.prod_univ_eq_prod_range
      (fun m => 16 * (x m + 1) ^ 2)]
    exact (le_labelDepth_iff hN).1 le_rfl⟩
  refine ⟨fun x => g (q x), fun x => Nat.add_lt_of_lt_sub (g (q x)).isLt, fun x y => ?_⟩
  rw [Fin.val_inj, g.injective.eq_iff, Subtype.mk.injEq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    refine ⟨h1, fun m hm => ?_⟩
    have h3 := (Fin.heq_fun_iff h1).1 h2 ⟨m, hm⟩
    exact h3
  · rintro ⟨h1, h2⟩
    exact Sigma.mk.inj_iff.2 ⟨h1, (Fin.heq_fun_iff h1).2 fun m => h2 m m.isLt⟩

/-- Summation by parts for a geometric weight in `[0, ∞]`. -/
private lemma tsum_pow_mul_sum_range_le {a K : ℝ≥0∞} (hK : 1 + a * K = K) (w : ℕ → ℝ≥0∞) :
    ∑' k, a ^ k * ∑ m ∈ range (k + 1), w m ≤ K * ∑' k, a ^ k * w k := by
  have h (N : ℕ) : ∑ k ∈ range N, a ^ k * ∑ m ∈ range (k + 1), w m +
      a ^ N * (K * ∑ m ∈ range N, w m) = K * ∑ k ∈ range N, a ^ k * w k := by
    induction N with
    | zero => simp
    | succ N ih =>
      calc _ = ∑ k ∈ range N, a ^ k * ∑ m ∈ range (k + 1), w m +
            a ^ N * ((1 + a * K) * ∑ m ∈ range (N + 1), w m) := by
            rw [Finset.sum_range_succ (fun k => a ^ k * ∑ m ∈ range (k + 1), w m), pow_succ]
            ring
        _ = (∑ k ∈ range N, a ^ k * ∑ m ∈ range (k + 1), w m +
            a ^ N * (K * ∑ m ∈ range N, w m)) + K * (a ^ N * w N) := by
            rw [hK, Finset.sum_range_succ w N]
            ring
        _ = _ := by rw [ih, Finset.sum_range_succ (fun k => a ^ k * w k), mul_add]
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N => (le_self_add.trans (h N).le).trans
    (mul_le_mul_right (sum_le_tsum _) _)

/-- The number of labels which fit into the budget `2 ^ 2 ^ n`, in terms of the entropies of the
labels. -/
private lemma sqrt_two_pow_le_sum (x : ℕ → ℕ) (n : ℕ) :
    (NNReal.sqrt (2 ^ n) : ℝ≥0∞) ≤ 2 * ∑ m ∈ range (labelDepth (2 ^ 2 ^ n) x + 1),
      ENNReal.ofReal (1 + √(Real.log ((x m + 1 : ℕ) : ℝ))) := by
  set d := labelDepth (2 ^ 2 ^ n) x with hd
  have h1 : 2 ^ 2 ^ n ≤ labelWeight x (d + 1) := by
    by_contra h
    have := (le_labelDepth_iff (Nat.one_lt_two_pow (by positivity))).2 (not_le.1 h)
    omega
  have h2 : (2 : ℝ) ^ n * Real.log 2 ≤
      ∑ m ∈ range (d + 1), (4 * Real.log 2 + 2 * Real.log ((x m + 1 : ℕ) : ℝ)) := by
    have h3 : Real.log ((2 ^ 2 ^ n : ℕ) : ℝ) ≤ Real.log (labelWeight x (d + 1)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [labelWeight, Nat.cast_prod, Real.log_prod fun m _ => by positivity] at h3
    refine le_of_eq_of_le ?_ (h3.trans_eq (Finset.sum_congr rfl fun m _ => ?_))
    · rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Real.log_pow,
        show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
  have hw (m : ℕ) : 0 ≤ 1 + √(Real.log ((x m + 1 : ℕ) : ℝ)) := by positivity
  have h4 : √((2 : ℝ) ^ n) ≤ 2 * ∑ m ∈ range (d + 1), (1 + √(Real.log ((x m + 1 : ℕ) : ℝ))) := by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg two_pos.le (Finset.sum_nonneg fun m _ => hw m), ?_⟩
    have h5 : ∑ m ∈ range (d + 1), (1 + √(Real.log ((x m + 1 : ℕ) : ℝ))) ^ 2 ≤
        (∑ m ∈ range (d + 1), (1 + √(Real.log ((x m + 1 : ℕ) : ℝ)))) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun m _ => hw m
    have h6 : ∑ m ∈ range (d + 1), (4 * Real.log 2 + 2 * Real.log ((x m + 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ range (d + 1), 4 * Real.log 2 * (1 + √(Real.log ((x m + 1 : ℕ) : ℝ))) ^ 2 := by
      refine Finset.sum_le_sum fun m _ => ?_
      have h7 : 0 ≤ Real.log ((x m + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
      have h8 := Real.sq_sqrt h7
      have h9 := Real.sqrt_nonneg (Real.log ((x m + 1 : ℕ) : ℝ))
      nlinarith [Real.log_two_gt_d9, mul_nonneg (sub_nonneg.2 Real.log_two_gt_d9.le) h7,
        mul_nonneg (Real.log_pos one_lt_two).le h9]
    rw [← Finset.mul_sum] at h6
    have h10 := Real.log_pos one_lt_two
    have h11 := h2.trans (h6.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
    nlinarith
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => hw m, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ h4)
  push_cast
  rfl

variable {T : Type*} [PseudoMetricSpace T] {α r : ℝ≥0} {ℓ : ℕ → T → ℕ}

/-- **Admissible partitions from labelled partitions.** If the points with the same first `n` labels
are at distance at most `2 r α ^ n`, then there are finer and finer partitions `p n` into fewer than
`2 ^ 2 ^ n` pieces whose weighted diameters along the pieces of `t` are bounded by the weighted
entropies of the labels of `t`, for every point `t`. -/
theorem exists_admissible_partitions_of_labels (hα : α < 1)
    (hℓ : ∀ n s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n)) :
    ∃ p : ℕ → T → ℕ, (∀ n t, p n t + 1 < 2 ^ 2 ^ n) ∧
      (∀ n s t, p (n + 1) s = p (n + 1) t → p n s = p n t) ∧
      ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤
        ENNReal.ofReal (16 / (1 - α)) * ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ))) := by
  have hN (n : ℕ) : 1 < 2 ^ 2 ^ n := Nat.one_lt_two_pow (by positivity)
  choose f hf hfe using fun n : ℕ => exists_numbering (hN n)
  refine ⟨fun n t => f n fun m => ℓ m t, fun n t => hf n _, fun n s t h => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2⟩ := (hfe _ _ _).1 h
    have hNN : 2 ^ 2 ^ n ≤ 2 ^ 2 ^ (n + 1) :=
      Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos n.le_succ)
    refine (hfe _ _ _).2 ⟨labelDepth_congr (hN n) hNN h1 h2, fun m hm => h2 m (hm.trans_le ?_)⟩
    exact (le_labelDepth_iff (hN _)).2 (((le_labelDepth_iff (hN n)).1 le_rfl).trans_le hNN)
  set w : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (1 + √(Real.log ((ℓ m t + 1 : ℕ) : ℝ))) with hw
  set D : ℕ → ℕ := fun n => labelDepth (2 ^ 2 ^ n) fun m => ℓ m t with hD
  have hdiam (n : ℕ) : ediam {s | f n (fun m => ℓ m s) = f n fun m => ℓ m t} ≤
      2 * (r * (α : ℝ≥0∞) ^ D n) := by
    refine ediam_le fun s hs s' hs' => ?_
    obtain ⟨h1, h2⟩ := (hfe _ _ _).1 ((show f n _ = f n _ from hs).symm)
    obtain ⟨-, h3⟩ := (hfe _ _ _).1 ((show f n _ = f n _ from hs').symm)
    rw [eDist_nnDist]
    exact_mod_cast hℓ (D n) s s' fun m hm => (h2 m hm).symm.trans (h3 m hm)
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα)
  have hK : 1 + (α : ℝ≥0∞) * ENNReal.ofReal (1 / (1 - α)) = ENNReal.ofReal (1 / (1 - α)) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul α.coe_nonneg, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1
    field_simp
    ring
  calc _ ≤ ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (2 * (r * (α : ℝ≥0∞) ^ D n)) :=
        tsum_le_tsum fun n => mul_le_mul_right (hdiam n) _
    _ ≤ 4 * ∑' k, 2 * (r * (α : ℝ≥0∞) ^ k) * (2 * ∑ m ∈ range (k + 1), w m) :=
        ENNReal.tsum_sqrt_two_pow_mul_comp_le (D := D) (fun k => 2 * (r * (α : ℝ≥0∞) ^ k))
          (L := fun k => 2 * ∑ m ∈ range (k + 1), w m) fun n => sqrt_two_pow_le_sum _ n
    _ = 16 * r * ∑' k, (α : ℝ≥0∞) ^ k * ∑ m ∈ range (k + 1), w m := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun k => by ring
    _ ≤ 16 * r * (ENNReal.ofReal (1 / (1 - α)) * ∑' k, (α : ℝ≥0∞) ^ k * w k) := by
        gcongr
        exact tsum_pow_mul_sum_range_le hK w
    _ = _ := by
        have h16 : ENNReal.ofReal (16 / (1 - α)) = 16 * ENNReal.ofReal (1 / (1 - α)) := by
          rw [← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num), mul_one_div]
        have hterm : ∑' k, ((r * α ^ k : ℝ≥0) : ℝ≥0∞) * w k =
            r * ∑' k, (α : ℝ≥0∞) ^ k * w k := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k => by push_cast; ring
        rw [h16, hterm]
        ring

/-- Every distance is at most twice the chaining functional. -/
theorem edist_le_two_mul_chainingFunctional (α : ℝ≥0) (s t : T) :
    edist s t ≤ 2 * chainingFunctional α T := by
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  refine le_iInf₂ fun r ℓ => le_iInf fun hℓ => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), eDist_nnDist,
    mul_comm]
  have h1 : ((nnDist s t : ℝ≥0) : ℝ≥0∞) ≤ 2 * r := by
    have h2 := hℓ 0 s t fun m hm => absurd hm m.not_lt_zero
    rw [pow_zero, mul_one] at h2
    exact_mod_cast h2
  refine h1.trans (mul_le_mul_right ?_ 2)
  refine le_iSup_of_le t (le_trans ?_ (le_tsum _ 0))
  rw [pow_zero, mul_one]
  refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 ?_)
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-- **Admissible partitions from the chaining functional** (van Handel, Theorem 6.30, lower bound):
there are finer and finer partitions `p n` into fewer than `2 ^ 2 ^ n` pieces such
that
`∑ n, √(2 ^ n) diam (A n t) ≤ 32 / (1 - α) * γ_α(T)` for the pieces `A n t` of every point `t`. -/
theorem exists_admissible_partitions (hα : α < 1) :
    ∃ p : ℕ → T → ℕ, (∀ n t, p n t + 1 < 2 ^ 2 ^ n) ∧
      (∀ n s t, p (n + 1) s = p (n + 1) t → p n s = p n t) ∧
      ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤
        ENNReal.ofReal (32 / (1 - α)) * chainingFunctional α T := by
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα)
  have hC : ENNReal.ofReal (32 / (1 - α)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rcases eq_or_ne (chainingFunctional α T) 0 with h0 | h0
  · refine ⟨fun _ _ => 0, fun n _ => Nat.one_lt_two_pow (by positivity), fun _ _ _ _ => rfl,
      fun t => ?_⟩
    have h1 : ediam (Set.univ : Set T) = 0 := by
      refine nonpos_iff_eq_zero.1 (ediam_le fun s _ s' _ => ?_)
      simpa [h0] using edist_le_two_mul_chainingFunctional α s s'
    simp [h1]
  rcases eq_or_ne (chainingFunctional α T) ∞ with htop | htop
  · refine ⟨fun _ _ => 0, fun n _ => Nat.one_lt_two_pow (by positivity), fun _ _ _ _ => rfl,
      fun t => ?_⟩
    rw [htop, ENNReal.mul_top hC]
    exact le_top
  have hlt : chainingFunctional α T < 2 * chainingFunctional α T := by
    rw [two_mul]
    exact ENNReal.lt_add_right htop h0
  nth_rewrite 1 [chainingFunctional_def] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨r, ℓ, hℓ, hlt⟩ := hlt
  obtain ⟨p, hp, hpr, hps⟩ := exists_admissible_partitions_of_labels hα hℓ
  refine ⟨p, hp, hpr, fun t => (hps t).trans ?_⟩
  calc _ ≤ ENNReal.ofReal (16 / (1 - α)) * (2 * chainingFunctional α T) := by
        gcongr
        exact (le_iSup (fun t => ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
          ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ)))) t).trans hlt.le
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- The levels `N k` at which a quantity `D` first drops below `c k`: the thresholds at the new
levels are controlled by the values of `D` just before them. -/
private lemma tsum_mul_sqrt_two_pow_le {N : ℕ → ℕ} (hN : Monotone N) {c D : ℕ → ℝ≥0∞}
    (h : ∀ k, N k < N (k + 1) → c k ≤ D (N (k + 1) - 1)) :
    ∑' k, (if N (k + 1) = N k then 0 else
        c k * (NNReal.sqrt (2 ^ (N (k + 1) - 1)) : ℝ≥0∞)) ≤
      ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * D n := by
  set S : Set ℕ := {k | N k < N (k + 1)} with hS
  set g : ℕ → ℝ≥0∞ := fun n => (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * D n
  have hinj : Function.Injective fun k : S => N (k + 1) - 1 := by
    refine StrictMono.injective fun k k' hkk => ?_
    have h1 : N (k + 1) ≤ N k' := hN (Nat.succ_le_of_lt hkk)
    have h2 : N k < N (k + 1) := Subtype.coe_prop k
    have h3 : N k' < N (k' + 1) := Subtype.coe_prop k'
    change N (k + 1) - 1 < N (k' + 1) - 1
    omega
  calc _ ≤ ∑' k, S.indicator (fun k => g (N (k + 1) - 1)) k := by
        refine tsum_le_tsum fun k => ?_
        rcases (hN k.le_succ).eq_or_lt with hk | hk
        · rw [ite_eq_left hk.symm]
          exact zero_le
        · rw [ite_eq_right hk.ne', Set.indicator_of_mem (show k ∈ S from hk), mul_comm]
          exact mul_le_mul_right (h k hk) _
    _ = ∑' k : S, g (N (k + 1) - 1) := (tsum_subtype S fun k => g (N (k + 1) - 1)).symm
    _ ≤ _ := tsum_comp_le_tsum_of_injective hinj g

/-- The least level at which the pieces of `t` have diameter at most `2 M α ^ k`. -/
private lemma exists_levels (hα0 : 0 < α) (hα : α < 1) {p : ℕ → T → ℕ} {M : ℝ≥0}
    (hpM : ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤ M) :
    ∃ N : ℕ → T → ℕ, (∀ t, Monotone fun k => N k t) ∧ (∀ t, N 0 t = 0) ∧
      (∀ k t, ediam {s | p (N k t) s = p (N k t) t} ≤ ((2 * (M * α ^ k) : ℝ≥0) : ℝ≥0∞)) ∧
      ∀ k t, N k t < N (k + 1) t → ((2 * (M * α ^ (k + 1)) : ℝ≥0) : ℝ≥0∞) ≤
        ediam {s | p (N (k + 1) t - 1) s = p (N (k + 1) t - 1) t} := by
  set D : ℕ → T → ℝ≥0∞ := fun n t => ediam {s | p n s = p n t}
  set c : ℕ → ℝ≥0∞ := fun k => ((2 * (M * α ^ k) : ℝ≥0) : ℝ≥0∞) with hc
  have hcanti : Antitone c := fun k l hkl => by
    refine ENNReal.coe_le_coe.2 ?_
    gcongr 2 * (M * ?_)
    exact pow_le_pow_of_le_one zero_le hα.le hkl
  have hD0 (t : T) : D 0 t ≤ M := by
    simpa using (le_tsum (f := fun n => (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * D n t) 0).trans (hpM t)
  have hex (k : ℕ) (t : T) : ∃ n, D n t ≤ c k := by
    by_contra! hcon
    rcases eq_or_ne (c k) 0 with h0 | h0
    · have hM0 : M = 0 := by simpa [hc, hα0.ne'] using h0
      exact (hcon 0).not_ge ((hD0 t).trans (by simp [hM0]))
    · refine ENNReal.coe_ne_top (top_le_iff.1 (le_trans ?_ (hpM t)))
      rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) h0]
      refine tsum_le_tsum fun n => (hcon n).le.trans (le_mul_of_one_le_left' ?_)
      exact ENNReal.one_le_coe_iff.2 (NNReal.one_le_sqrt.2 (one_le_pow₀ one_le_two))
  have hc0 : (M : ℝ≥0∞) ≤ c 0 := by
    refine ENNReal.coe_le_coe.2 ?_
    rw [pow_zero, mul_one, two_mul]
    exact le_self_add
  have hN (k : ℕ) (t : T) : D (sInf {n | D n t ≤ c k}) t ≤ c k :=
    Nat.sInf_mem (s := {n | D n t ≤ c k}) (hex k t)
  refine ⟨fun k t => sInf {n | D n t ≤ c k}, fun t k l hkl =>
    Nat.sInf_le ((hN l t).trans (hcanti hkl)), fun t =>
    Nat.le_zero.1 (Nat.sInf_le ((hD0 t).trans hc0)), hN, fun k t hk => ?_⟩
  exact (not_le.1 (Nat.notMem_of_lt_sInf (s := {n | D n t ≤ c (k + 1)})
    (Nat.sub_lt (Nat.zero_lt_of_lt hk) one_pos))).le

/-- The entropy of the label `2 ^ 2 ^ n + i` of a piece at a level `n > 0`. -/
private lemma ofReal_sqrt_log_label_le {n i : ℕ} (hn : 0 < n) (hi : i < 2 ^ 2 ^ n) :
    ENNReal.ofReal √(Real.log ((2 ^ 2 ^ n + i + 1 : ℕ) : ℝ)) ≤
      4 * (NNReal.sqrt (2 ^ (n - 1)) : ℝ≥0∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : √(Real.log ((2 ^ 2 ^ (m + 1) + i + 1 : ℕ) : ℝ)) ≤ 3 / 2 * √(2 ^ (m + 1)) :=
    (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (Nat.cast_le.2 (Nat.le_succ _)))).trans
      (Real.sqrt_log_two_pow_two_pow_add_le hi)
  have h3 : ((NNReal.sqrt (2 ^ m) : ℝ≥0) : ℝ) = √(2 ^ m) := by simp
  rw [h3]
  linarith [Real.sqrt_nonneg ((2 : ℝ) ^ m), Real.sqrt_two_pow_succ_le m]

/-- One term of the chaining functional: the label is `0` if the level `n` of the piece does not
change, and `2 ^ 2 ^ n + i` if it changes from `m` to `n`. -/
private lemma label_term_le (hα0 : 0 < α) {M : ℝ≥0} {k m n i : ℕ} (hi : i < 2 ^ 2 ^ n)
    (hmn : m ≤ n) : ((M * α ^ k : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (1 + √(Real.log (((if n = m then 0 else 2 ^ 2 ^ n + i) + 1 : ℕ) : ℝ))) ≤
        M * (α : ℝ≥0∞) ^ k + ENNReal.ofReal (2 / α) * (if n = m then 0 else
          ((2 * (M * α ^ (k + 1)) : ℝ≥0) : ℝ≥0∞) * (NNReal.sqrt (2 ^ (n - 1)) : ℝ≥0∞)) := by
  have hα0' : (0 : ℝ) < α := hα0
  rw [ENNReal.ofReal_add zero_le_one (Real.sqrt_nonneg _), ENNReal.ofReal_one, mul_add, mul_one]
  refine add_le_add (by push_cast; rfl) ?_
  split_ifs with hk
  · simp
  have hpos : 0 < n := Nat.zero_lt_of_lt (hmn.lt_of_ne' hk)
  refine (mul_le_mul_right (ofReal_sqrt_log_label_le hpos hi) _).trans_eq ?_
  have h1 : ENNReal.ofReal (2 / α) * ((2 * (M * α ^ (k + 1)) : ℝ≥0) : ℝ≥0∞) =
      ((M * α ^ k : ℝ≥0) : ℝ≥0∞) * 4 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  rw [← mul_assoc, ← mul_assoc, h1]

/-- **The chaining functional from admissible partitions** (van Handel, Theorem 6.30, upper bound):
if `p n` divides `T` into at most `2 ^ 2 ^ n` pieces `A n t`, with a single piece for `n = 0`, then
`γ_α(T)` is at most a constant times the largest sum `∑ n, √(2 ^ n) diam (A n t)`. The partitions
need not be finer and finer (van Handel, Problem 6.11 b). -/
theorem chainingFunctional_le_of_admissible_partitions (hα0 : 0 < α) (hα : α < 1)
    {p : ℕ → T → ℕ} (hp : ∀ n t, p n t < 2 ^ 2 ^ n) (hp0 : ∀ s t, p 0 s = p 0 t) {M : ℝ≥0∞}
    (hpM : ∀ t, ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * ediam {s | p n s = p n t} ≤ M) :
    chainingFunctional α T ≤ ENNReal.ofReal (1 / (1 - α) + 2 / α) * M := by
  have hα' : (0 : ℝ) < 1 - α := sub_pos.2 (by exact_mod_cast hα)
  have hα0' : (0 : ℝ) < α := hα0
  rcases eq_or_ne M ∞ with rfl | hM
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  lift M to ℝ≥0 using hM
  obtain ⟨N, hNmono, hN0, hN, hNlt⟩ := exists_levels hα0 hα hpM
  let ℓ (k : ℕ) (t : T) : ℕ := if N (k + 1) t = N k t then 0 else
    2 ^ 2 ^ N (k + 1) t + p (N (k + 1) t) t
  have key (n : ℕ) (s t : T) (h : ∀ m < n, ℓ m s = ℓ m t) :
      N n s = N n t ∧ p (N n t) s = p (N n t) t := by
    induction n with
    | zero => rw [hN0, hN0]; exact ⟨rfl, hp0 s t⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih fun m hm => h m (hm.trans n.lt_succ_self)
      have h3 := h n n.lt_succ_self
      have hpos (m : ℕ) : 0 < 2 ^ 2 ^ m := by positivity
      simp only [ℓ] at h3
      split_ifs at h3 with hs ht ht
      · rw [hs, ht]; exact ⟨h1, h2⟩
      · exact absurd h3 (Nat.add_pos_left (hpos _) _).ne
      · exact absurd h3 (Nat.add_pos_left (hpos _) _).ne'
      · obtain ⟨h4, h5⟩ := Nat.two_pow_two_pow_add_inj (hp _ _) (hp _ _) h3
        rw [h4] at h5
        exact ⟨h4, h5⟩
  rw [chainingFunctional_def]
  refine iInf₂_le_of_le M ℓ (iInf_le_of_le (fun n s t h => ?_) (iSup_le fun t => ?_))
  · rw [← ENNReal.coe_le_coe, ← eDist_nnDist]
    exact (edist_le_ediam_of_mem (s := {s | p (N n t) s = p (N n t) t}) (key n s t h).2 rfl).trans
      (hN n t)
  refine (tsum_le_tsum fun k =>
    label_term_le hα0 (hp (N (k + 1) t) t) ((hNmono t) k.le_succ)).trans ?_
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_right ?_ _)
  · rw [mul_comm, one_div, ENNReal.ofReal_inv_of_pos hα', ENNReal.ofReal_sub _ α.coe_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  · exact (tsum_mul_sqrt_two_pow_le (hNmono t) (hNlt · t)).trans (hpM t)

end Metric

end
