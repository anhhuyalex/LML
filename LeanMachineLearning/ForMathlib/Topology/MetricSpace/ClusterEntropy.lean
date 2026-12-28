/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Entropy integrals of a space of clusters of different sizes

Let a finite metric space consist of `n` clusters at mutual distances of order one. The cluster `k`
has the diameter `2 / 2 ^ k` and about `exp (4 ^ k)` points, so its own entropy integral is of order
one for every `k`. The entropy integral of the whole space counts the largest cluster at every
scale, and it is of order `n`. The local entropy integrals `∫ √(log N(B(t, c ε), ε)) dε` see only
the cluster of `t` and the number of the clusters. They are at most a constant times `√(log n)`.

The clusters are given by a function `cl : T → ℕ`.

## Main results

* `Metric.ofReal_div_four_le_lintegral_sqrt_log_externalCoveringNumber_of_cluster`: the lower bound
  of the entropy integral.
* `Metric.lintegral_sqrt_log_externalCoveringNumber_closedBall_le_of_cluster`: the upper bound of
  the local entropy integrals.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.7(b).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Metric

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {T : Type*} [PseudoMetricSpace T] [Fintype T] {cl : T → ℕ} {n : ℕ}

/-- **The entropy integral of a space of clusters is large** (van Handel, Problem 6.7(b)): if the
cluster `k < n` has at least `exp (4 ^ k)` points, at mutual distances of at least `1 / 2 ^ k`, then
the integral is at least `n / 4`. -/
theorem ofReal_div_four_le_lintegral_sqrt_log_externalCoveringNumber_of_cluster
    (hsep : ∀ s t, s ≠ t → cl s = cl t → (2⁻¹ : ℝ) ^ cl s ≤ dist s t)
    (hcard : ∀ k < n, Real.exp (4 ^ k) ≤ Finset.card {t | cl t = k}) :
    ENNReal.ofReal (n / 4) ≤
      ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) := by
  let I (k : Fin n) : Set ℝ := Ioo ((2⁻¹ : ℝ) ^ ((k : ℕ) + 1 + 1)) (2⁻¹ ^ ((k : ℕ) + 1))
  have hanti : Antitone fun k : ℕ => (2⁻¹ : ℝ) ^ (k + 1) := fun i j hij =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hdisj : Pairwise (Function.onFun Disjoint I) := fun i j hij =>
    hanti.pairwise_disjoint_on_Ioo_succ (Fin.val_injective.ne hij)
  have hI : ⋃ k, I k ⊆ Ioi 0 := iUnion_subset fun k ε hε => (pow_pos (by norm_num) _).trans hε.1
  refine le_trans ?_ (lintegral_mono_set hI)
  rw [lintegral_iUnion (fun _ => measurableSet_Ioo) hdisj, tsum_fintype]
  have hterm (k : Fin n) : ENNReal.ofReal (1 / 4) ≤ ∫⁻ ε in I k,
      sqrtLog((externalCoveringNumber ε.toNNReal (univ : Set T) : ℕ∞)) := by
    have hvol : ENNReal.ofReal (1 / 4) = ∫⁻ _ in I k, ENNReal.ofReal (2 ^ (k : ℕ)) := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ _ ((k : ℕ) + 1), pow_succ, inv_pow]
      field_simp
      norm_num
    rw [hvol]
    refine setLIntegral_mono' measurableSet_Ioo fun ε hε => ?_
    have hε0 : 0 < ε := (pow_pos (by norm_num) _).trans hε.1
    have hN : ((Finset.card {t | cl t = k} : ℕ) : ℕ∞) ≤
        externalCoveringNumber ε.toNNReal (univ : Set T) := by
      by_contra! hlt
      have h := div_two_le_of_externalCoveringNumber_lt_card (δ := (2⁻¹ : ℝ) ^ (k : ℕ))
        (subset_univ _) (fun s hs t ht hst => ?_) hlt
      · rw [Real.coe_toNNReal _ hε0.le, div_eq_mul_inv, ← pow_succ] at h
        exact h.not_gt hε.2
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hs ht
        exact hs ▸ hsep s t hst (hs.trans ht.symm)
    refine le_trans ?_ (ENNReal.monotone_sqrt_log (ENat.toENNReal_mono hN))
    have h1 : ENNReal.ofReal (Real.exp (4 ^ (k : ℕ))) ≤
        ((Finset.card {t | cl t = k} : ℕ) : ℝ≥0∞) :=
      ENNReal.ofReal_le_of_le_toReal (by simpa using hcard k k.isLt)
    rw [ENat.toENNReal_coe]
    refine le_trans (le_of_eq ?_) (ENNReal.monotone_sqrt_log h1)
    beta_reduce
    rw [ENNReal.sqrt_log_ofReal (Real.one_le_exp (by positivity)), Real.log_exp]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm, Real.sqrt_sq (by positivity)]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => hterm k)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma sqrt_log_eq_zero {x : ℝ≥0∞} (hx : x ≤ 1) : sqrtLog(x) = 0 := by
  rw [EReal.toENNReal_of_nonpos (by simpa using ENNReal.log_le_log hx),
    ENNReal.zero_rpow_of_pos (by norm_num)]

/-- At the scales `ε ≥ 1 / c`, one point from every cluster and all the points of the first `2 c`
clusters are enough. -/
private lemma externalCoveringNumber_univ_le [Nonempty T]
    (hdist : ∀ s t, cl s = cl t → dist s t ≤ 2 * 2⁻¹ ^ cl s) (hcl : ∀ t, cl t < n)
    (hcard : ∀ k, (Finset.card {t | cl t = k} : ℝ) ≤ 2 * Real.exp (4 ^ k)) {c ε : ℝ} (hε : 0 < ε)
    (hc : 1 ≤ c * ε) :
    (externalCoveringNumber ε.toNNReal (univ : Set T) : ℝ≥0∞) ≤
      ENNReal.ofReal (n + ∑ k ∈ Finset.range ⌈2 * c⌉₊, 2 * Real.exp (4 ^ k)) := by
  classical
  set m := ⌈2 * c⌉₊
  let A : Finset T := (Finset.range n).image (Function.invFun cl)
  let B : Finset T := {t | cl t < m}
  have hcov : IsCover ε.toNNReal (univ : Set T) (A ∪ B : Finset T) := fun s _ => by
    by_cases hs : cl s < m
    · exact ⟨s, by simp [B, hs], by simp⟩
    refine ⟨Function.invFun cl (cl s), ?_, ?_⟩
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (hcl s)))
    have h1 := hdist s (Function.invFun cl (cl s)) (Function.invFun_eq ⟨s, rfl⟩).symm
    have h2 : 2 * c ≤ 2 ^ cl s := (Nat.le_ceil _).trans <|
      (Nat.cast_le.2 (not_lt.1 hs)).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have h3 : 2 * (2⁻¹ : ℝ) ^ cl s ≤ ε := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith
    change edist s _ ≤ _
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h1.trans h3)
  have hA : A.card ≤ n := Finset.card_image_le.trans_eq (Finset.card_range n)
  have hB : (B.card : ℝ) ≤ ∑ k ∈ Finset.range m, 2 * Real.exp (4 ^ k) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := cl) (t := Finset.range m)
      fun t ht => by simpa [B] using ht]
    push_cast
    refine Finset.sum_le_sum fun k _ => (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hcard k)
    exact Finset.filter_subset_filter _ (Finset.subset_univ _)
  refine (ENat.toENNReal_mono (hcov.externalCoveringNumber_le_encard)).trans ?_
  rw [encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have := (Nat.cast_le (α := ℝ)).2 (Finset.card_union_le A B)
  push_cast at this
  have hA' : (A.card : ℝ) ≤ n := by exact_mod_cast hA
  linarith

/-- The local covering numbers of a space of clusters: near `t` only the cluster of `t` counts, and
at the scales `1 / c ≤ ε < 2` the number of the clusters. -/
private lemma sqrt_log_externalCoveringNumber_closedBall_le
    (hfar : ∀ s t, cl s ≠ cl t → 1 ≤ dist s t) (hdiam : ∀ s t : T, dist s t ≤ 2)
    (hdist : ∀ s t, cl s = cl t → dist s t ≤ 2 * 2⁻¹ ^ cl s) (hcl : ∀ t, cl t < n)
    (hcard : ∀ k, (Finset.card {t | cl t = k} : ℝ) ≤ 2 * Real.exp (4 ^ k)) (t : T) {c ε : ℝ}
    (hε : 0 < ε) :
    sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) ≤
      (Ioo 0 (2 * 2⁻¹ ^ cl t)).indicator (fun _ => ENNReal.ofReal (3 / 2 * 2 ^ cl t)) ε +
        (Ioo 0 2).indicator (fun _ => ENNReal.ofReal
          √(Real.log (n + ∑ k ∈ Finset.range ⌈2 * c⌉₊, 2 * Real.exp (4 ^ k)))) ε := by
  have hone {A : Set T} {δ : ℝ} (hA : ∀ s ∈ A, ∀ u ∈ A, dist s u ≤ δ) (h : δ ≤ ε) :
      sqrtLog((externalCoveringNumber ε.toNNReal A : ℕ∞)) = 0 :=
    sqrt_log_eq_zero <| by
      simpa using ENat.toENNReal_mono (externalCoveringNumber_le_one_of_ediam_le (A := A)
        (ediam_le fun s hs u hu => by
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal ((hA s hs u hu).trans h)))
  rcases le_or_gt 2 ε with h2 | h2
  · rw [hone (fun s _ u _ => hdiam s u) h2]
    exact zero_le
  rcases lt_or_ge (c * ε) 1 with hc | hc
  · refine le_add_right ?_
    have hsub : closedBall t (c * ε) ⊆ {s | cl s = cl t} := fun s hs => by
      by_contra hne
      exact ((hfar s t hne).trans (mem_closedBall.1 hs)).not_gt hc
    rcases le_or_gt (2 * 2⁻¹ ^ cl t) ε with h3 | h3
    · rw [hone (fun s hs u hu => ?_) h3]
      · exact zero_le
      · have e : cl s = cl t := hsub hs
        exact e ▸ hdist s u (e.trans (hsub hu).symm)
    rw [indicator_of_mem (mem_Ioo.2 ⟨hε, h3⟩)]
    have hN : (externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℝ≥0∞) ≤
        ENNReal.ofReal (2 * Real.exp (4 ^ cl t)) := by
      refine (ENat.toENNReal_mono ((externalCoveringNumber_mono_set hsub).trans
        (externalCoveringNumber_le_encard_self _))).trans ?_
      rw [show {s | cl s = cl t} = ((Finset.univ.filter fun s => cl s = cl t : Finset T) : Set T) by
        simp, encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hcard _)
    refine (ENNReal.monotone_sqrt_log hN).trans ?_
    beta_reduce
    have h4 : (1 : ℝ) ≤ 4 ^ cl t := one_le_pow₀ (by norm_num)
    rw [ENNReal.sqrt_log_ofReal (by linarith [Real.one_le_exp (zero_le_one.trans h4)]),
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [mul_pow, pow_right_comm, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith [Real.log_two_lt_d9]
  · have : Nonempty T := ⟨t⟩
    refine le_add_left ?_
    rw [indicator_of_mem (mem_Ioo.2 ⟨hε, h2⟩)]
    refine (ENNReal.monotone_sqrt_log ((ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (subset_univ _))).trans (externalCoveringNumber_univ_le hdist hcl hcard hε hc))).trans_eq ?_
    refine ENNReal.sqrt_log_ofReal (le_add_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun k _ => by positivity))
    exact_mod_cast (Nat.zero_le _).trans_lt (hcl t)

/-- **The local entropy integrals of a space of clusters are small** (van Handel, Problem 6.7(b)):
let the space have `n` clusters and a diameter of at most `2`, let the points of different clusters
have distances of at least `1`, and let the cluster `k` have a diameter of at most `2 / 2 ^ k` and
at most `2 exp (4 ^ k)` points. Then the integrals over balls of radius `c ε` are at most
`3 + 2 √(log (n + K))`, where `K` does not depend on `n`. -/
theorem lintegral_sqrt_log_externalCoveringNumber_closedBall_le_of_cluster
    (hfar : ∀ s t, cl s ≠ cl t → 1 ≤ dist s t) (hdiam : ∀ s t : T, dist s t ≤ 2)
    (hdist : ∀ s t, cl s = cl t → dist s t ≤ 2 * 2⁻¹ ^ cl s) (hcl : ∀ t, cl t < n)
    (hcard : ∀ k, (Finset.card {t | cl t = k} : ℝ) ≤ 2 * Real.exp (4 ^ k)) (t : T) (c : ℝ) :
    ∫⁻ ε in Ioi (0 : ℝ), sqrtLog((externalCoveringNumber ε.toNNReal (closedBall t (c * ε)) : ℕ∞)) ≤
      ENNReal.ofReal
        (3 + 2 * √(Real.log (n + ∑ k ∈ Finset.range ⌈2 * c⌉₊, 2 * Real.exp (4 ^ k)))) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun ε hε =>
    sqrt_log_externalCoveringNumber_closedBall_le hfar hdiam hdist hcl hcard t hε).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioo),
    lintegral_indicator_const measurableSet_Ioo, lintegral_indicator_const measurableSet_Ioo]
  simp only [Real.volume_Ioo, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), inv_pow]
  congr 1
  field_simp

end Metric

end
