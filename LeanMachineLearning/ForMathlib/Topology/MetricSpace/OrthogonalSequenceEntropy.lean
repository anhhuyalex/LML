/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralDivergence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.MetricSpace.CoveringNumbers

/-!
# Entropy and chaining for an orthogonal sequence with logarithmic decay

Let `z 0, z 1, …` be points with `dist (z m) (z n) ^ 2 = a m ^ 2 + a n ^ 2` for `m ≠ n`, where
`a n = 1 / √(1 + log (n + 1))`. These are the mutual distances of orthogonal vectors of the lengths
`a n`. The number of points outside of a ball of radius `ε` about the origin grows like
`exp (ε⁻²)`, so the entropy integral diverges. The local entropy integrals
`∫ √(log N(B(z m, c ε), ε)) dε` are not bounded in `m` either. The chaining functional is finite: at
every level of the partitions, all but finitely many points can be left in one part.

## Main results

* `Metric.ofReal_exp_le_externalCoveringNumber_closedBall_of_dist_sq_eq`: the lower bound of the
  local covering numbers.
* `Metric.setLIntegral_sqrt_log_externalCoveringNumber_range_eq_top_of_dist_sq_eq`: the entropy
  integral is infinite.
* `Metric.iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall_eq_top_of_dist_sq_eq`: the local
  entropy integrals are unbounded.
* `Metric.chainingFunctional_le_of_dist_le_div_sqrt_log`: the bound of the chaining functional.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 6.6(b), 6.7(c)
  and 6.9.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Metric

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {T : Type*} [PseudoMetricSpace T]

/-- There are more than `exp (x / 3)` numbers `n` for which `1 + log (n + 1)` lies in
`[x / 3, x / 2)`, if `x ≥ 15`. -/
private lemma exists_finset_log_mem {x : ℝ} (hx : 15 ≤ x) : ∃ s : Finset ℕ,
    Real.exp (x / 3) ≤ s.card ∧
      ∀ n ∈ s, x / 3 ≤ 1 + Real.log (n + 1) ∧ 1 + Real.log (n + 1) < x / 2 := by
  set A := ⌈Real.exp (x / 3)⌉₊ with hA
  have hexp : 1 ≤ Real.exp (x / 3) := Real.one_le_exp (by linarith)
  have hA1 : Real.exp (x / 3) ≤ A := Nat.le_ceil _
  have hA2 : (A : ℝ) ≤ 2 * Real.exp (x / 3) := by
    linarith [Nat.ceil_lt_add_one (Real.exp_pos (x / 3)).le]
  refine ⟨Finset.Ico A (2 * A), ?_, fun n hn => ?_⟩
  · rw [Nat.card_Ico, show 2 * A - A = A by omega]
    exact hA1
  obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
  have hn1' : (A : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2' : (n : ℝ) + 1 ≤ 2 * A := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  constructor
  · have h1 := (Real.le_log_iff_exp_le hn0).2 (by linarith : Real.exp (x / 3) ≤ n + 1)
    linarith
  · have h1 : Real.log (n + 1) ≤ Real.log (4 * Real.exp (x / 3)) :=
      Real.log_le_log hn0 (by linarith)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]

/-- **The local covering numbers of an orthogonal sequence with logarithmic decay.** If
`15 ε² ≤ 1`, then the ball of radius `2 ε` about a point `z m` with `1 / √(1 + log (m + 1)) ≤ ε` is
not covered by fewer than `exp (1 / (3 ε²))` balls of radius `ε`. -/
theorem ofReal_exp_le_externalCoveringNumber_closedBall_of_dist_sq_eq {z : ℕ → T}
    (hz : ∀ m n, m ≠ n →
      dist (z m) (z n) ^ 2 = (1 + Real.log (m + 1))⁻¹ + (1 + Real.log (n + 1))⁻¹)
    {ε : ℝ≥0} (hε : 0 < ε) (hε1 : 15 * (ε : ℝ) ^ 2 ≤ 1) {m : ℕ}
    (hm : (1 + Real.log (m + 1))⁻¹ ≤ (ε : ℝ) ^ 2) :
    ENNReal.ofReal (Real.exp (1 / 3 * ((ε : ℝ) ^ 2)⁻¹)) ≤
      externalCoveringNumber ε (range z ∩ closedBall (z m) (2 * ε)) := by
  have hε2 : (0 : ℝ) < (ε : ℝ) ^ 2 := by positivity
  obtain ⟨s, hs, hsl⟩ := exists_finset_log_mem (x := ((ε : ℝ) ^ 2)⁻¹)
    ((le_inv_comm₀ (by norm_num) hε2).2 (by linarith))
  have hbd {n : ℕ} (hn : n ∈ s) : 2 * (ε : ℝ) ^ 2 < (1 + Real.log (n + 1))⁻¹ ∧
      (1 + Real.log (n + 1))⁻¹ ≤ 3 * (ε : ℝ) ^ 2 := by
    obtain ⟨h1, h2⟩ := hsl n hn
    have h0 : 0 < 1 + Real.log (n + 1) := lt_of_lt_of_le (by positivity) h1
    refine ⟨(lt_inv_comm₀ (by positivity) h0).2 (h2.trans_eq ?_),
      (inv_le_comm₀ h0 (by positivity)).2 (le_trans (le_of_eq ?_) h1)⟩ <;> field_simp
  have hmem {n : ℕ} (hn : n ∈ s) : z n ∈ range z ∩ closedBall (z m) (2 * ε) := by
    refine ⟨mem_range_self n, ?_⟩
    have hnm : n ≠ m := fun h => by
      subst h
      linarith [(hbd hn).1]
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq (b := 2 * (ε : ℝ)) ?_ (by positivity))
    rw [hz n m hnm]
    nlinarith [(hbd hn).2]
  generalize hN : externalCoveringNumber ε (range z ∩ closedBall (z m) (2 * ε)) = N
  induction N with
  | top => simp
  | coe N =>
  obtain ⟨C, hCN, hC⟩ := externalCoveringNumber_le_natCast_iff.1 hN.le
  have : Nonempty T := ⟨z 0⟩
  choose! p hpC hp using fun n (hn : n ∈ s) => hC (hmem hn)
  have hinj : InjOn p s := fun i hi j hj hij => by
    by_contra hne
    have h1 := edist_le_coe.1 (hp i hi)
    have h2 := edist_le_coe.1 (hp j hj)
    rw [hij] at h1
    have h3 : dist (z i) (z j) ≤ 2 * ε := by
      rw [← NNReal.coe_le_coe, coe_nnDist] at h1 h2
      linarith [dist_triangle_right (z i) (z j) (p j)]
    have h4 := pow_le_pow_left₀ dist_nonneg h3 2
    rw [hz i j hne] at h4
    nlinarith [(hbd hi).1, (hbd hj).1]
  have hcard := (Finset.card_le_card_of_injOn p hpC hinj).trans hCN
  rw [ENat.toENNReal_coe, ENNReal.ofReal_le_natCast]
  refine le_trans (le_of_eq (by congr 1; ring)) (hs.trans (by exact_mod_cast hcard))

/-- **The entropy integral of an orthogonal sequence with logarithmic decay is infinite** (van
Handel, Problem 6.6(b)), already over every interval `(0, r)`. -/
theorem setLIntegral_sqrt_log_externalCoveringNumber_range_eq_top_of_dist_sq_eq {z : ℕ → T}
    (hz : ∀ m n, m ≠ n →
      dist (z m) (z n) ^ 2 = (1 + Real.log (m + 1))⁻¹ + (1 + Real.log (n + 1))⁻¹)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ ε in Ioo 0 r, sqrtLog((externalCoveringNumber ε.toNNReal (range z) : ℕ∞)) = ∞ := by
  refine setLIntegral_sqrt_log_externalCoveringNumber_eq_top (c := 1 / 3) (p := 2) (by norm_num)
    le_rfl ?_ hr
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ≥0) < 1 / 4 by positivity)] with ε hε
  have hε0 : (0 : ℝ) < ε := hε.1
  have hε1 : (ε : ℝ) ≤ 1 / 4 := by exact_mod_cast hε.2
  have hlim : Tendsto (fun m : ℕ => (1 + Real.log (m + 1))⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).inv_tendsto_atTop
  obtain ⟨m, hm⟩ := (hlim.eventually_le_const (by positivity : 0 < (ε : ℝ) ^ 2)).exists
  have h1 := ofReal_exp_le_externalCoveringNumber_closedBall_of_dist_sq_eq hz hε.1
    (by nlinarith) hm
  rw [Real.rpow_neg hε0.le, Real.rpow_two]
  exact h1.trans (ENat.toENNReal_mono (externalCoveringNumber_mono_set inter_subset_left))

/-- **The local entropy integrals of an orthogonal sequence with logarithmic decay are unbounded**
(van Handel, Problem 6.7(c)), for balls of radius `c ε` with any `c ≥ 2`. -/
theorem iSup_lintegral_sqrt_log_externalCoveringNumber_closedBall_eq_top_of_dist_sq_eq {z : ℕ → T}
    (hz : ∀ m n, m ≠ n →
      dist (z m) (z n) ^ 2 = (1 + Real.log (m + 1))⁻¹ + (1 + Real.log (n + 1))⁻¹)
    {c : ℝ} (hc : 2 ≤ c) :
    ⨆ m, ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((externalCoveringNumber ε.toNNReal (range z ∩ closedBall (z m) (c * ε)) : ℕ∞)) =
        ∞ := by
  have hpos (m : ℕ) : (0 : ℝ) < (1 + Real.log (m + 1))⁻¹ :=
    inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (by simp)))
  have hlim : Tendsto (fun m : ℕ => (1 + Real.log (m + 1))⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ 1 (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).inv_tendsto_atTop
  refine ENNReal.eq_top_of_forall_nnreal_le fun x => ?_
  -- Choose `m` so that the length `a` of the vector `z m` is at most `exp (-2 x) / 4`.
  have hb : 0 < Real.exp (-(2 * x)) / 4 := by positivity
  obtain ⟨m, hm⟩ := (hlim.eventually_le_const (pow_pos hb 2)).exists
  refine le_trans ?_ (le_iSup _ m)
  set b := Real.exp (-(2 * x)) / 4 with hbdef
  have hb1 : b ≤ 1 / 4 := by
    have := Real.exp_le_one_iff.2 (by simp : -(2 * (x : ℝ)) ≤ 0)
    linarith
  have hint : ∫⁻ ε in Ioc b (1 / 4), ENNReal.ofReal (1 / 2 * ε⁻¹) = x := by
    have hcont : ContinuousOn (fun ε : ℝ => 1 / 2 * ε⁻¹) (uIcc b (1 / 4)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun ε hε => by
        rw [uIcc_of_le hb1] at hε
        exact (hb.trans_le hε.1).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb1).1 hcont.intervalIntegrable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε =>
        mul_nonneg (by norm_num) (inv_nonneg.2 (hb.trans hε.1).le)),
      ← intervalIntegral.integral_of_le hb1, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hb (by norm_num)]
    rw [show (1 / 4 : ℝ) / b = Real.exp (2 * x) by rw [hbdef, Real.exp_neg]; field_simp,
      Real.log_exp, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    ring
  rw [← hint]
  refine (setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_).trans
    (lintegral_mono_set fun ε hε => hb.trans hε.1)
  have hε0 : 0 < ε := hb.trans hε.1
  have hεc : ((ε.toNNReal : ℝ≥0) : ℝ) = ε := Real.coe_toNNReal _ hε0.le
  have h1 := ofReal_exp_le_externalCoveringNumber_closedBall_of_dist_sq_eq hz (m := m)
    (Real.toNNReal_pos.2 hε0) (by rw [hεc]; nlinarith [hε.2])
    (by rw [hεc]; exact hm.trans (pow_le_pow_left₀ hb.le hε.1.le 2))
  rw [hεc] at h1
  refine le_trans ?_ (ENNReal.monotone_sqrt_log (h1.trans (ENat.toENNReal_mono
    (externalCoveringNumber_mono_set (inter_subset_inter_right _
      (closedBall_subset_closedBall (by gcongr)))))))
  beta_reduce
  rw [ENNReal.sqrt_log_ofReal (Real.one_le_exp (by positivity)), Real.log_exp]
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow, inv_pow]
  gcongr
  norm_num

/-- For `0 ≤ x < 1`, the sum of those terms `x ^ n * y` which are less than one is at
most `1 / (1 - x)`. -/
private lemma tsum_ofReal_ite_pow_mul_lt_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (y : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (if x ^ n * y < 1 then x ^ n * y else 0) ≤
      ENNReal.ofReal (1 / (1 - x)) := by
  have hex : ∃ n : ℕ, x ^ n * y < 1 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).mul_const y
    rw [zero_mul] at h
    exact (h.eventually_lt_const one_pos).exists
  obtain ⟨n₀, h0, hzero⟩ : ∃ n₀ : ℕ, x ^ n₀ * y < 1 ∧ ∀ n < n₀, ¬ x ^ n * y < 1 := by
    classical exact ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
  rw [← Summable.sum_add_tsum_nat_add' (k := n₀) CompleteLattice.summable,
    Finset.sum_eq_zero fun n hn => by
    rw [ite_eq_right (hzero n (Finset.mem_range.1 hn)), ENNReal.ofReal_zero], zero_add]
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (x ^ n) := by
        refine tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
        split_ifs
        · rw [pow_add, mul_assoc]
          exact mul_le_of_le_one_right (by positivity) h0.le
        · positivity
    _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one hx0 hx1), tsum_geometric_of_lt_one hx0 hx1, one_div]

/-- The weight of the labels which are `k + 1` at the levels `n` with
`α ^ n √(log (k + 2)) < 1`, and `0` at the other levels. -/
private lemma tsum_mul_one_add_sqrt_log_ite_le {α : ℝ≥0} (hα1 : α < 1) (r : ℝ≥0) (k : ℕ) :
    ∑' n : ℕ, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + √(Real.log
      (((if (α : ℝ) ^ n * √(Real.log ((k + 2 : ℕ) : ℝ)) < 1 then k + 1 else 0) + 1 : ℕ) : ℝ))) ≤
      ENNReal.ofReal (r * (2 / (1 - α))) := by
  set L := √(Real.log ((k + 2 : ℕ) : ℝ)) with hL
  have hα1' : (0 : ℝ) < 1 - α := sub_pos.2 hα1
  have hterm (n : ℕ) : ((r * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + √(Real.log
      (((if (α : ℝ) ^ n * L < 1 then k + 1 else 0) + 1 : ℕ) : ℝ))) = (r : ℝ≥0∞) *
        (ENNReal.ofReal ((α : ℝ) ^ n) +
          ENNReal.ofReal (if (α : ℝ) ^ n * L < 1 then (α : ℝ) ^ n * L else 0)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by split_ifs <;> positivity), ENNReal.coe_mul,
      mul_assoc]
    rw [← ENNReal.ofReal_coe_nnreal (p := α ^ n), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    congr 2
    split_ifs <;> simp [hL, mul_add, add_assoc, one_add_one_eq_two]
  simp only [hterm, ENNReal.tsum_mul_left, tsum_add]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_of_lt_one α.coe_nonneg hα1), tsum_geometric_of_lt_one α.coe_nonneg hα1]
  refine (mul_le_mul_right (add_le_add le_rfl
    (tsum_ofReal_ite_pow_mul_lt_one_le α.coe_nonneg hα1 _)) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  congr 1
  ring

/-- **An explicit sequence of partitions for a sequence with logarithmic decay** (van Handel,
Problem 6.9): let the points of `T` be numbered by `e : T → ℕ`, and let the distance of two points
with the smaller number `n` be at most `K / √(log (n + 2))`. Then
`γ_α(T) ≤ 2 K / (α (1 - α))`. At the level `n`, the points with `α ^ n √(log (e t + 2)) < 1` are
parts of their own, and all other points are in one part. -/
theorem chainingFunctional_le_of_dist_le_div_sqrt_log {e : T → ℕ} (he : Function.Injective e)
    {K : ℝ≥0} (hK : ∀ s t, s ≠ t → e s ≤ e t → dist s t ≤ K / √(Real.log ((e s + 2 : ℕ) : ℝ)))
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    chainingFunctional α T ≤ ENNReal.ofReal (2 * K / (α * (1 - α))) := by
  have hα' : (0 : ℝ) < α := hα
  have hα1' : (0 : ℝ) < 1 - α := sub_pos.2 hα1
  let L (t : T) : ℝ := √(Real.log ((e t + 2 : ℕ) : ℝ))
  have hL2 (t : T) : 1 / 2 ≤ L t := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (Real.log_le_log two_pos
      (by exact_mod_cast Nat.le_add_left 2 (e t))))
    linarith [Real.log_two_gt_d9]
  let ℓ (n : ℕ) (t : T) : ℕ := if (α : ℝ) ^ n * L t < 1 then e t + 1 else 0
  have hℓ (n : ℕ) {s t : T} (hst : s ≠ t) (h : ℓ n s = ℓ n t) : 1 ≤ (α : ℝ) ^ n * L s := by
    by_contra! hs
    simp only [ℓ, hs, ite_true] at h
    split_ifs at h with ht
    exact hst (he (Nat.succ_injective h))
  have hdist (n : ℕ) (s t : T) (hst : ∀ m < n, ℓ m s = ℓ m t) :
      nnDist s t ≤ 2 * (K / α * α ^ n) := by
    rcases eq_or_ne s t with rfl | hne
    · simp
    wlog hle : e s ≤ e t generalizing s t with H
    · rw [nnDist_comm]
      exact H t s (fun m hm => (hst m hm).symm) hne.symm (not_le.1 hle).le
    rw [← NNReal.coe_le_coe]
    push_cast
    refine (hK s t hne hle).trans ?_
    have hLs : 0 < L s := one_half_pos.trans_le (hL2 s)
    rw [div_le_iff₀ hLs]
    rcases n with _ | n
    · have h1 : (K : ℝ) ≤ K / α := le_div_self K.coe_nonneg hα' hα1.le
      calc (K : ℝ) = K * (2 * (1 / 2)) := by ring
        _ ≤ K / α * (2 * L s) := by gcongr; exact hL2 s
        _ = _ := by ring
    · have h1 := hℓ n hne (hst n n.lt_succ_self)
      calc (K : ℝ) ≤ K * (2 * (α ^ n * L s)) := le_mul_of_one_le_right K.coe_nonneg (by linarith)
        _ = _ := by rw [pow_succ]; field_simp
  rw [chainingFunctional_def]
  refine iInf₂_le_of_le (K / α) ℓ (iInf_le_of_le hdist (iSup_le fun t =>
    (tsum_mul_one_add_sqrt_log_ite_le hα1 (K / α) (e t)).trans_eq (congrArg ENNReal.ofReal ?_)))
  push_cast
  field_simp

end Metric

end
