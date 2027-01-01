/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.WeightedMeasureSum
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.SqrtTwoPow
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalEstimates

/-!
# Entropy numbers and the entropy integral

The entropy number `σ n` of a set `s` in a pseudometric space is the least radius at which `s` is
covered by `2 ^ 2 ^ n` balls. This file compares the sums `∑ n, √(2 ^ n) σ n`, which occur in
chaining arguments, with the entropy integral `∫ √(log N(ε)) dε`, and chooses the nets.

## Main results

* `Metric.externalCoveringNumber_le_one_of_subset_closedEBall`: one ball covers a subset of it.
* `Metric.tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log`: if `N ε ≥ 2 ^ 2 ^ n` for `ε < σ n`, then
  `∑ n, √(2 ^ n) σ n ≤ 5 ∫ √(log N(ε)) dε`, for any function `N`. Local versions follow by replacing
  `N` by `1` beyond a radius.
* `Metric.tsum_two_pow_mul_le_lintegral_log`: the same for `∑ n, 2 ^ n σ n` and `∫ log N(ε) dε`.
* `Metric.exists_nets_of_entropy`: nets whose radii are close to the entropy numbers.
* `Metric.exists_nets_forall_exists_level_le`: nets of a finite set such that, for any two points at
  distance `δ`, the chaining sum from a suitable level on is at most a constant times
  `∫₀^δ √(log N(ε)) dε`, up to a multiple of `δ`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Sections 5.3, 5.4 and
  6.4.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Metric

variable {T : Type*} [PseudoMetricSpace T] {s : Set T}

/-- A set in a ball of radius `ε` has external covering number at most one at the scale `ε`: the
centre of the ball is a net. With the diameter in place of the radius this is
`Metric.externalCoveringNumber_le_one_of_ediam_le`. -/
theorem externalCoveringNumber_le_one_of_subset_closedEBall {T : Type*} [PseudoEMetricSpace T]
    {s : Set T} {x : T} {ε : ℝ≥0} (h : s ⊆ closedEBall x ε) : externalCoveringNumber ε s ≤ 1 :=
  (IsCover.externalCoveringNumber_le_encard fun _ hy => ⟨x, rfl, h hy⟩).trans_eq
    (Set.encard_singleton x)

/-- The packing number is antitone in the radius. -/
theorem packingNumber_anti {T : Type*} [PseudoEMetricSpace T] (A : Set T) {ε δ : ℝ≥0}
    (h : ε ≤ δ) : packingNumber δ A ≤ packingNumber ε A :=
  iSup_mono fun _ => iSup_mono fun _ => iSup_mono' fun hC =>
    ⟨hC.anti (ENNReal.coe_le_coe.2 h), le_rfl⟩

/-- The packing number is monotone in the set. -/
theorem packingNumber_mono_set {T : Type*} [PseudoEMetricSpace T] {A B : Set T} (h : A ⊆ B)
    (ε : ℝ≥0) : packingNumber ε A ≤ packingNumber ε B :=
  iSup_mono fun _ => iSup_mono' fun hA => ⟨hA.trans h, le_rfl⟩

/-- The entropy term `√(log N)` of a covering number `N ≤ m` with `log m ≤ L` is at most `√L`. -/
theorem log_rpow_le_ofReal_sqrt {N : ℕ∞} {m : ℕ} {L : ℝ} (hN : N ≤ m) (hm : 0 < m)
    (hL : Real.log m ≤ L) :
    (ENNReal.log (N : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤ ENNReal.ofReal (√L) := by
  have h0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h1 : (ENNReal.log (N : ℝ≥0∞)).toENNReal ≤ ENNReal.ofReal L := by
    have h2 : (N : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hN
    refine (EReal.toENNReal_le_toENNReal (ENNReal.log_le_log h2)).trans ?_
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by exact_mod_cast hm),
      EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_le_ofReal hL
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (h0.trans hL) (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- At a radius with covering number at least `2 ^ 2 ^ n`, the entropy is at least
`2 ^ n log 2`. -/
theorem two_pow_mul_log_two_le_log {N : ℕ∞} {n : ℕ} (h : ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N) :
    ENNReal.ofReal (2 ^ n * Real.log 2) ≤ (ENNReal.log N).toENNReal := by
  have hM : ENNReal.log ((2 ^ 2 ^ n : ℕ) : ℝ≥0∞) = (2 ^ n * Real.log 2 : ℝ) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (by positivity), Nat.cast_pow,
      Real.log_pow]
    push_cast
    rfl
  rw [← EReal.real_coe_toENNReal, ← hM]
  exact EReal.toENNReal_le_toENNReal (ENNReal.log_le_log (by exact_mod_cast h))

/-- At a radius with covering number at least `2 ^ 2 ^ n`, the entropy term is at least
`(4 / 5) √(2 ^ n)`. -/
theorem sqrt_two_pow_le_log_rpow {N : ℕ∞} {n : ℕ} (h : ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N) :
    (NNReal.sqrt (2 ^ n) : ℝ≥0∞) ≤ 5 / 4 * (ENNReal.log N).toENNReal ^ (2⁻¹ : ℝ) := by
  have hlog := two_pow_mul_log_two_le_log h
  refine le_trans ?_ (mul_le_mul_right (ENNReal.rpow_le_rpow hlog (by norm_num)) _)
  have h54 : (5 / 4 : ℝ≥0∞) = ENNReal.ofReal (5 / 4) := by
    rw [ENNReal.ofReal_div_of_pos four_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hsqrt : (NNReal.sqrt (2 ^ n) : ℝ≥0∞) = ENNReal.ofReal √(2 ^ n) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt]
    norm_num
  have hlog2 : (4 / 5 : ℝ) ≤ √(Real.log 2) :=
    Real.le_sqrt_of_sq_le (by linarith only [Real.log_two_gt_d9])
  have hrpow : ENNReal.ofReal (2 ^ n * Real.log 2) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (√(2 ^ n) * √(Real.log 2)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← one_div,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity)]
  rw [hsqrt, h54, hrpow, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc √(2 ^ n) = 5 / 4 * (√(2 ^ n) * (4 / 5)) := by ring
    _ ≤ 5 / 4 * (√(2 ^ n) * √(Real.log 2)) := by gcongr

/-- **Sum over scales against the entropy integral**: if `N ε ≥ 2 ^ 2 ^ n` for every radius
`ε < σ n`, then `∑ n, √(2 ^ n) σ n ≤ 5 ∫ √(log N(ε)) dε`. -/
theorem tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log {N : ℝ≥0 → ℕ∞} {σ : ℕ → ℝ≥0∞}
    (hσ : ∀ n (ε : ℝ≥0), (ε : ℝ≥0∞) < σ n → ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N ε) :
    ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * σ n ≤
      5 * ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  have hA (n : ℕ) : MeasurableSet {ε : ℝ | ENNReal.ofReal ε < σ n} :=
    ENNReal.measurable_ofReal measurableSet_Iio
  have hmain := tsum_mul_measure_le_mul_lintegral (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun n => (NNReal.sqrt (2 ^ n) : ℝ≥0∞)) (K := 4)
    (g := fun ε => 5 / 4 *
      (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ))
    hA ENNReal.ofNat_ne_top (fun m => by exact_mod_cast NNReal.sum_range_sqrt_two_pow_le m)
    fun n x hx => sqrt_two_pow_le_log_rpow (hσ n x.toNNReal hx)
  simp only [ENNReal.volume_restrict_Ioi_setOf_ofReal_lt] at hmain
  refine hmain.trans_eq ?_
  have h54 : (5 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top ENNReal.ofNat_ne_top four_ne_zero
  rw [lintegral_const_mul' _ _ h54, ← mul_assoc,
    ENNReal.mul_div_cancel four_ne_zero ENNReal.ofNat_ne_top]

/-- **The entropy integral without the square root.** If the covering number at every radius below
`σ n` is at least `2 ^ 2 ^ n`, then `∑ 2 ^ n σ n ≤ 3 ∫ log N(ε) dε`. -/
theorem tsum_two_pow_mul_le_lintegral_log {N : ℝ≥0 → ℕ∞} {σ : ℕ → ℝ≥0∞}
    (hσ : ∀ n (ε : ℝ≥0), (ε : ℝ≥0∞) < σ n → ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N ε) :
    ∑' n, 2 ^ n * σ n ≤
      3 * ∫⁻ ε in Ioi (0 : ℝ), (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal := by
  have hA (n : ℕ) : MeasurableSet {ε : ℝ | ENNReal.ofReal ε < σ n} :=
    ENNReal.measurable_ofReal measurableSet_Iio
  have hmain := tsum_mul_measure_le_mul_lintegral (μ := volume.restrict (Ioi (0 : ℝ)))
    (w := fun n ↦ (2 : ℝ≥0∞) ^ n) (K := 2)
    (g := fun ε ↦ ENNReal.ofReal (3 / 2) * (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal)
    hA ENNReal.ofNat_ne_top (fun m ↦ by
      have h := Nat.geomSum_lt (m := 2) (n := m + 1) (s := Finset.range (m + 1)) le_rfl
        fun k hk ↦ Finset.mem_range.1 hk
      rw [pow_succ'] at h
      exact_mod_cast h.le)
    fun n x hx ↦ by
      refine le_trans ?_ (mul_le_mul_right (two_pow_mul_log_two_le_log (hσ n x.toNNReal hx)) _)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      have : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) := by
        rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
      rw [this]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 : ℝ) ≤ 3 / 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [pow_pos (two_pos (α := ℝ)) n]
  simp only [ENNReal.volume_restrict_Ioi_setOf_ofReal_lt] at hmain
  refine hmain.trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
  norm_num

/-- **The local form**: if in addition `σ n ≤ δ` for all `n`, only radii up to `δ` count. -/
theorem tsum_sqrt_two_pow_mul_le_setLIntegral_sqrt_log {N : ℝ≥0 → ℕ∞} {σ : ℕ → ℝ≥0∞} {δ : ℝ≥0}
    (hσδ : ∀ n, σ n ≤ δ)
    (hσ : ∀ n (ε : ℝ≥0), (ε : ℝ≥0∞) < σ n → ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N ε) :
    ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * σ n ≤
      5 * ∫⁻ ε in Ioc (0 : ℝ) δ, (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  refine (tsum_sqrt_two_pow_mul_le_lintegral_sqrt_log (N := fun ε ↦ if ε ≤ δ then N ε else 1)
    fun n ε hε ↦ ?_).trans (mul_le_mul_right ?_ _)
  · rw [ite_eq_left (ENNReal.coe_le_coe.1 (hε.le.trans (hσδ n)))]
    exact hσ n ε hε
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono fun ε ↦ ?_
  by_cases h0 : ε ∈ Ioi (0 : ℝ)
  · by_cases h : ε ≤ δ
    · rw [indicator_of_mem h0, indicator_of_mem (mem_Ioc.2 ⟨h0, h⟩),
        ite_eq_left (Real.toNNReal_le_iff_le_coe.2 h)]
    · rw [indicator_of_mem h0, ite_eq_right (mt Real.toNNReal_le_iff_le_coe.1 h)]
      simp
  · simp [indicator_of_notMem h0]

/-- One scale against the entropy integral: if `N ε ≥ 2 ^ 2 ^ n` for every radius `ε < a`, where
`a ≤ δ`, then `√(2 ^ n) a ≤ 5 ∫₀^δ √(log N(ε)) dε`. -/
theorem sqrt_two_pow_mul_le_setLIntegral_sqrt_log {N : ℝ≥0 → ℕ∞} {n : ℕ} {a : ℝ≥0∞} {δ : ℝ≥0}
    (ha : a ≤ δ) (hN : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) < a → ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N ε) :
    (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * a ≤
      5 * ∫⁻ ε in Ioc (0 : ℝ) δ, (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  refine le_trans ?_ (tsum_sqrt_two_pow_mul_le_setLIntegral_sqrt_log (N := N) (δ := δ)
    (σ := fun k ↦ if k = n then a else 0) (fun k ↦ ?_) fun k ε hε ↦ ?_)
  · simp
  · split_ifs
    exacts [ha, zero_le]
  · split_ifs at hε with hk
    · exact hk ▸ hN ε hε
    · simp at hε

/-- A bound `m` on the external covering number is attained by a finite set of at most `m`
centres. -/
theorem exists_finset_cover_of_externalCoveringNumber_le {ε : ℝ≥0} {m : ℕ}
    (h : externalCoveringNumber ε s ≤ (m : ℕ∞)) :
    ∃ C : Finset T, C.card ≤ m ∧ ∀ t ∈ s, ∃ c ∈ C, nnDist t c ≤ ε := by
  have hlt : externalCoveringNumber ε s < (m : ℕ∞) + 1 :=
    h.trans_lt (by exact_mod_cast Nat.lt_succ_self m)
  simp only [externalCoveringNumber, iInf_lt_iff] at hlt
  obtain ⟨C, hC, hcard⟩ := hlt
  have hle : C.encard ≤ m := Order.le_of_lt_add_one hcard
  have hfin : C.Finite := finite_of_encard_le_coe hle
  refine ⟨hfin.toFinset, ?_, fun t ht => ?_⟩
  · rw [hfin.encard_eq_coe_toFinset_card] at hle
    exact_mod_cast hle
  obtain ⟨c, hc, hd⟩ := hC ht
  refine ⟨c, hfin.mem_toFinset.2 hc, ENNReal.coe_le_coe.1 ?_⟩
  rw [← eDist_nnDist]
  exact hd

/-- Below half the largest distance to a point of `s`, one ball does not cover `s`. -/
theorem two_le_externalCoveringNumber {t₀ : T} (ht₀ : t₀ ∈ s) {ε : ℝ≥0}
    (hε : (ε : ℝ≥0∞) < (⨆ t ∈ s, edist t t₀) / 2) : 2 ≤ externalCoveringNumber ε s := by
  by_contra hlt
  have h1 : externalCoveringNumber ε s ≤ ((1 : ℕ) : ℕ∞) :=
    Order.le_of_lt_add_one (by rw [Nat.cast_one, one_add_one_eq_two]; exact not_le.1 hlt)
  obtain ⟨C, hC, hcov⟩ := exists_finset_cover_of_externalCoveringNumber_le h1
  refine hε.not_ge (ENNReal.div_le_of_le_mul' (iSup₂_le fun t ht => ?_))
  obtain ⟨c, hc, hct⟩ := hcov t ht
  obtain ⟨c₀, hc₀, hc₀t⟩ := hcov t₀ ht₀
  rw [Finset.card_le_one.1 hC c₀ hc₀ c hc] at hc₀t
  have hdist : nnDist t t₀ ≤ 2 * ε := by
    rw [two_mul]
    exact (nnDist_triangle_right t t₀ c).trans (add_le_add hct hc₀t)
  rw [eDist_nnDist]
  exact_mod_cast hdist

/-- The distance `δ` of two points of `s` is at most `10 ∫₀^δ √(log N(ε)) dε`. -/
theorem nnDist_le_mul_setLIntegral_sqrt_log {t u : T} (ht : t ∈ s) (hu : u ∈ s) :
    (nnDist t u : ℝ≥0∞) ≤ 10 * ∫⁻ ε in Ioc (0 : ℝ) (nnDist t u),
      (ENNReal.log (externalCoveringNumber ε.toNNReal s : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) := by
  have h := mul_le_mul_right (sqrt_two_pow_mul_le_setLIntegral_sqrt_log
    (N := fun ε ↦ externalCoveringNumber ε s) (n := 0) (δ := nnDist t u) ENNReal.half_le_self
    fun ε hε ↦ ?_) 2
  · simp only [pow_zero, NNReal.sqrt_one, ENNReal.coe_one, one_mul, ← mul_assoc] at h
    rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top,
      show (2 : ℝ≥0∞) * 5 = 10 by norm_num] at h
  · refine two_le_externalCoveringNumber hu (hε.trans_le (ENNReal.div_le_div_right ?_ 2))
    rw [← eDist_nnDist]
    exact le_iSup₂ (f := fun t (_ : t ∈ s) ↦ edist t u) t ht

/-- Below the `n`-th entropy number of a set the covering numbers are at least `2 ^ 2 ^ n`. For
`n = 0` the entropy number is replaced by half of the radius around a point of the set. -/
theorem two_pow_two_pow_le_externalCoveringNumber {t₀ : T} (ht₀ : t₀ ∈ s) {n : ℕ} {ε : ℝ≥0}
    (hε : (ε : ℝ≥0∞) < if n = 0 then (⨆ t ∈ s, edist t t₀) / 2 else
      ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞)) :
    ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ externalCoveringNumber ε s := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact two_le_externalCoveringNumber ht₀ hε
  rw [ite_eq_right hn] at hε
  exact (not_le.1 fun hle ↦ hε.not_ge (iInf₂_le (f := fun (ε : ℝ≥0)
    (_ : externalCoveringNumber ε s ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)) ↦ (ε : ℝ≥0∞)) ε hle)).le

/-- The radii of the chaining nets: if `σ 0` is half the largest distance to `t₀` and `σ n` the
entropy number, then `s` is covered by `2 ^ 2 ^ n` points within `2 σ n + δ n`. -/
theorem exists_nets_of_entropy {t₀ : T} {σ δ : ℕ → ℝ≥0∞} (hδ : ∀ n, δ n ≠ 0)
    (hσ0 : σ 0 = (⨆ t ∈ s, edist t t₀) / 2) (hfin : ∀ n, σ n ≠ ∞)
    (hσ : ∀ n ≠ 0, σ n = ⨅ (ε : ℝ≥0)
      (_ : externalCoveringNumber ε s ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞)) (n : ℕ) :
    ∃ (r : ℝ≥0) (C : Finset T), C.card ≤ 2 ^ 2 ^ n ∧ (∀ t ∈ s, ∃ c ∈ C, nnDist t c ≤ r) ∧
      (r : ℝ≥0∞) ≤ 2 * σ n + δ n ∧ (n = 0 → C = {t₀}) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hD : (⨆ t ∈ s, edist t t₀) = 2 * σ 0 := by
      rw [hσ0, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    have hDtop : (⨆ t ∈ s, edist t t₀) ≠ ∞ := by
      rw [hD]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hfin 0)
    refine ⟨(⨆ t ∈ s, edist t t₀).toNNReal, {t₀}, by simp, fun t ht => ?_, ?_, fun _ => rfl⟩
    · refine ⟨t₀, Finset.mem_singleton_self t₀, ENNReal.coe_le_coe.1 ?_⟩
      rw [← eDist_nnDist, ENNReal.coe_toNNReal hDtop]
      exact le_iSup₂ (f := fun t (_ : t ∈ s) => edist t t₀) t ht
    · rw [ENNReal.coe_toNNReal hDtop, hD]
      exact le_self_add
  have hlt : σ n < σ n + δ n := ENNReal.lt_add_right (hfin n) (hδ n)
  nth_rewrite 1 [hσ n hn] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨r, hr, hrlt⟩ := hlt
  obtain ⟨C, hC, hcov⟩ := exists_finset_cover_of_externalCoveringNumber_le hr
  refine ⟨r, C, hC, hcov, hrlt.le.trans (add_le_add_left ?_ _), fun h => absurd h hn⟩
  rw [two_mul]
  exact le_self_add

/-- Summing the radii `r n ≤ 2 σ n + η / 4 ^ n` against the chaining weights. -/
theorem tsum_sqrt_two_pow_mul_radius_le {σ : ℕ → ℝ≥0∞} {r : ℕ → ℝ≥0} {η : ℝ≥0∞}
    (hr : ∀ n, (r n : ℝ≥0∞) ≤ 2 * σ n + η * 4⁻¹ ^ n) :
    ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (r (n + 1) + r n) ≤
      2 * (2 * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * σ n + 2 * η) := by
  have hmono : Monotone fun n : ℕ => (NNReal.sqrt (2 ^ n) : ℝ≥0∞) := fun a b hab =>
    ENNReal.coe_le_coe.2 (NNReal.sqrt_le_sqrt.2 (pow_le_pow_right₀ one_le_two hab))
  have hw (n : ℕ) : (NNReal.sqrt (2 ^ n) : ℝ≥0∞) ≤ 2 ^ n := by
    refine (ENNReal.coe_le_coe.2 (NNReal.sqrt_le_iff_le_sq.2 ?_)).trans_eq (by rfl)
    exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
  have herr (n : ℕ) : (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (η * 4⁻¹ ^ n) ≤ η * 2⁻¹ ^ n := by
    have h24 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc]
      rw [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [mul_left_comm, ← h24, mul_pow]
    exact mul_le_mul_right (mul_le_mul_left (hw n) _) _
  have hsum : ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r n ≤
      2 * ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * σ n + 2 * η := by
    have hgeo : ∑' n : ℕ, η * 2⁻¹ ^ n = 2 * η := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
      rw [inv_inv, mul_comm]
    rw [← hgeo, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun n => (mul_le_mul_right (hr n) _).trans ?_
    rw [mul_add, mul_left_comm]
    exact add_le_add_right (herr n) _
  have hshift : ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r (n + 1) ≤
      ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r n :=
    (tsum_le_tsum fun n => mul_le_mul_left (hmono n.le_succ) _).trans
      (tsum_comp_le_tsum_of_injective Nat.succ_injective
        fun n => (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * r n)
  simp only [mul_add _ (r _ : ℝ≥0∞), tsum_add]
  refine (add_le_add (hshift.trans hsum) hsum).trans_eq ?_
  ring

/-- The entropy numbers of `s` are at most the radius of `s` around `t₀`. -/
theorem iInf_externalCoveringNumber_le_of_forall_nnDist_le {t₀ : T} {D : ℝ≥0}
    (hD : ∀ t ∈ s, nnDist t t₀ ≤ D) (n : ℕ) :
    ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε s ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞) ≤ D := by
  refine iInf₂_le D ?_
  have hcover : IsCover D s {t₀} := fun t ht => by
    refine ⟨t₀, rfl, ?_⟩
    change edist t t₀ ≤ D
    rw [eDist_nnDist]
    exact_mod_cast hD t ht
  refine hcover.externalCoveringNumber_le_encard.trans ?_
  rw [encard_singleton]
  exact_mod_cast Nat.one_le_two_pow

/-- The chaining sum of the radii from a level `J` on, if the entropy numbers from `J` on are at
most `δ`. -/
private theorem tsum_sqrt_two_pow_mul_radius_add_le {N : ℝ≥0 → ℕ∞} {σ : ℕ → ℝ≥0∞} {r : ℕ → ℝ≥0}
    {η δ : ℝ≥0} {J : ℕ} (hJ : ∀ n ≥ J, σ n ≤ δ)
    (hσ : ∀ n (ε : ℝ≥0), (ε : ℝ≥0∞) < σ n → ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N ε)
    (hr : ∀ n, (r n : ℝ≥0∞) ≤ 2 * σ n + η * 4⁻¹ ^ n) :
    ∑' n, (NNReal.sqrt (2 ^ (J + n)) : ℝ≥0∞) * (r (J + n + 1) + r (J + n)) ≤
      20 * (∫⁻ ε in Ioc (0 : ℝ) δ, (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
        4 * η := by
  set I := ∫⁻ ε in Ioc (0 : ℝ) δ, (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)
  set S := ∑' n, (NNReal.sqrt (2 ^ n) : ℝ≥0∞) *
    (((if J ≤ n + 1 then r (n + 1) else 0 : ℝ≥0) : ℝ≥0∞) + (if J ≤ n then r n else 0 : ℝ≥0))
  have hS : S ≤ 20 * I + 4 * η := by
    refine (tsum_sqrt_two_pow_mul_radius_le (r := fun n ↦ if J ≤ n then r n else 0)
      (σ := fun n ↦ if J ≤ n then σ n else 0) (η := η) fun n ↦ ?_).trans ?_
    · split_ifs
      exacts [hr n, by simp]
    refine (mul_le_mul_right (add_le_add_left (mul_le_mul_right
      (tsum_sqrt_two_pow_mul_le_setLIntegral_sqrt_log (N := N) (δ := δ) (fun n ↦ ?_)
        fun n ε hε ↦ ?_) 2) _) 2).trans_eq (by ring)
    · split_ifs with h
      exacts [hJ n h, zero_le]
    · split_ifs at hε with h
      · exact hσ n ε hε
      · simp at hε
  refine le_trans (le_trans (tsum_le_tsum fun n ↦ ?_)
      (tsum_comp_le_tsum_of_injective (add_right_injective J) fun n ↦
        (NNReal.sqrt (2 ^ n) : ℝ≥0∞) * (((if J ≤ n + 1 then r (n + 1) else 0 : ℝ≥0) : ℝ≥0∞) +
          (if J ≤ n then r n else 0 : ℝ≥0)))) hS
  simp [show J ≤ J + n + 1 by lia]

/-- The choice of the level: `K` is the larger one of the given level `k` and the first level `J`
such that `σ n ≤ δ` for all `n ≥ J`. -/
private theorem exists_level_ge_le {N : ℝ≥0 → ℕ∞} {σ : ℕ → ℝ≥0∞} {r : ℕ → ℝ≥0} {η δ : ℝ≥0} (k : ℕ)
    (hσ : ∀ n (ε : ℝ≥0), (ε : ℝ≥0∞) < σ n → ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ N ε)
    (hr : ∀ n, (r n : ℝ≥0∞) ≤ 2 * σ n + η * 4⁻¹ ^ n) (hzero : ∃ m, ∀ n ≥ m, σ n = 0)
    (h2 : ∀ ε : ℝ≥0, (ε : ℝ≥0∞) < δ / 2 → 2 ≤ N ε) :
    ∃ K ≥ k, (NNReal.sqrt (2 ^ K) : ℝ≥0∞) * (δ + 2 * r K) +
        2 * ∑' n, (NNReal.sqrt (2 ^ (K + n)) : ℝ≥0∞) * (r (K + n + 1) + r (K + n)) ≤
      90 * (∫⁻ ε in Ioc (0 : ℝ) δ, (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
        NNReal.sqrt (2 ^ k) * δ + 16 * η := by
  classical
  set I := ∫⁻ ε in Ioc (0 : ℝ) δ, (ENNReal.log (N ε.toNNReal : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)
  have hex : ∃ J, ∀ n ≥ J, σ n ≤ δ := hzero.imp fun m hm n hn ↦ (hm n hn).trans_le zero_le
  set J := Nat.find hex with hJdef
  have hJ : ∀ n ≥ J, σ n ≤ δ := Nat.find_spec hex
  have hdirect : (NNReal.sqrt (2 ^ J) : ℝ≥0∞) * δ ≤ 10 * I := by
    rcases Nat.eq_zero_or_pos J with h0 | hpos
    · have h := mul_le_mul_right (sqrt_two_pow_mul_le_setLIntegral_sqrt_log (N := N) (n := 0)
        ENNReal.half_le_self
        fun ε hε ↦ by simpa using h2 ε hε) 2
      rw [h0]
      simp only [pow_zero, NNReal.sqrt_one, ENNReal.coe_one, one_mul, ← mul_assoc] at h ⊢
      rwa [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top,
        show (2 : ℝ≥0∞) * 5 = 10 by norm_num] at h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one.2 hpos
    -- the level before `J` has `σ k > δ`
    have hlt : (δ : ℝ≥0∞) < σ k := by
      have hnot := Nat.find_min hex (m := k) (by lia)
      push Not at hnot
      obtain ⟨n, hn, hn'⟩ := hnot
      obtain rfl : n = k := by
        by_contra hne
        exact hn'.not_ge (hJ n (by lia))
      exact hn'
    have h := mul_le_mul_right (sqrt_two_pow_mul_le_setLIntegral_sqrt_log (n := k) le_rfl
      fun ε hε ↦ hσ k ε (hε.trans hlt)) 2
    rw [← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) * 5 = 10 by norm_num] at h
    refine (mul_le_mul_left ?_ _).trans h
    rw [hk]
    have hs := Real.sqrt_two_pow_succ_le k
    exact_mod_cast (show NNReal.sqrt (2 ^ (k + 1)) ≤ 2 * NNReal.sqrt (2 ^ k) by
      rw [← NNReal.coe_le_coe]; simpa using hs)
  set K := max J k with hK
  have htail := tsum_sqrt_two_pow_mul_radius_add_le (J := K)
    (fun n hn ↦ hJ n ((le_max_left J k).trans hn)) hσ hr
  set S := ∑' n, (NNReal.sqrt (2 ^ (K + n)) : ℝ≥0∞) * (r (K + n + 1) + r (K + n))
  have hrK : (NNReal.sqrt (2 ^ K) : ℝ≥0∞) * r K ≤ S := by
    refine le_trans ?_ (le_tsum (fun n ↦ (NNReal.sqrt (2 ^ (K + n)) : ℝ≥0∞) *
      (r (K + n + 1) + r (K + n))) 0)
    exact mul_le_mul_right le_add_self _
  have hdirect' : (NNReal.sqrt (2 ^ K) : ℝ≥0∞) * δ ≤ 10 * I + NNReal.sqrt (2 ^ k) * δ := by
    rcases max_choice J k with h | h <;> rw [hK, h]
    exacts [hdirect.trans le_self_add, le_add_self]
  refine ⟨K, le_max_right J k, ?_⟩
  calc _ = (NNReal.sqrt (2 ^ K) : ℝ≥0∞) * δ + 2 * ((NNReal.sqrt (2 ^ K) : ℝ≥0∞) * r K) +
        2 * S := by ring
    _ ≤ 10 * I + NNReal.sqrt (2 ^ k) * δ + 2 * (20 * I + 4 * η) + 2 * (20 * I + 4 * η) := by
      gcongr
      exact hrK.trans htail
    _ = 90 * I + NNReal.sqrt (2 ^ k) * δ + 16 * η := by ring

/-- **Nets for the modulus of continuity.** A finite set `F` has nets `C n`, of at most `2 ^ 2 ^ n`
points and radii `r n`, with the following property. For any two points of `F`, at distance `δ`, and
every `k` there is a level `K ≥ k` with
`√(2 ^ K) (δ + 2 r K) + 2 ∑_{n ≥ K} √(2 ^ n) (r (n + 1) + r n) ≤
90 ∫₀^δ √(log N(ε)) dε + √(2 ^ k) δ + 16 η`. -/
theorem exists_nets_forall_exists_level_le (F : Finset T) {t₀ : T} (ht₀ : t₀ ∈ F) {η : ℝ≥0}
    (hη : 0 < η) :
    ∃ (r : ℕ → ℝ≥0) (C : ℕ → Finset T), (∀ n, (C n).card ≤ 2 ^ 2 ^ n) ∧ C 0 = {t₀} ∧
      (∀ n, ∀ t ∈ F, ∃ c ∈ C n, nnDist t c ≤ r n) ∧ ∀ t ∈ F, ∀ u ∈ F, ∀ k, ∃ K ≥ k,
        (NNReal.sqrt (2 ^ K) : ℝ≥0∞) * (nnDist t u + 2 * r K) +
          2 * ∑' n, (NNReal.sqrt (2 ^ (K + n)) : ℝ≥0∞) * (r (K + n + 1) + r (K + n)) ≤
        90 * (∫⁻ ε in Ioc (0 : ℝ) (nnDist t u), (ENNReal.log
          (externalCoveringNumber ε.toNNReal (F : Set T) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ)) +
          NNReal.sqrt (2 ^ k) * nnDist t u + 16 * η := by
  let σ (n : ℕ) : ℝ≥0∞ := if n = 0 then (⨆ t ∈ (F : Set T), edist t t₀) / 2 else
    ⨅ (ε : ℝ≥0) (_ : externalCoveringNumber ε (F : Set T) ≤ ((2 ^ 2 ^ n : ℕ) : ℕ∞)), (ε : ℝ≥0∞)
  have hσ (n : ℕ) (ε : ℝ≥0) (hε : (ε : ℝ≥0∞) < σ n) :
      ((2 ^ 2 ^ n : ℕ) : ℕ∞) ≤ externalCoveringNumber ε (F : Set T) :=
    two_pow_two_pow_le_externalCoveringNumber ht₀ hε
  -- a finite set is covered by its own points
  have hzero (n : ℕ) (hn : F.card ≤ n) (h0 : n ≠ 0) : σ n = 0 := by
    refine le_antisymm ?_ zero_le
    simp only [σ, ite_eq_right h0]
    refine iInf₂_le (0 : ℝ≥0) ((externalCoveringNumber_le_encard_self _).trans ?_)
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast hn.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have hD (t : T) (ht : t ∈ (F : Set T)) : nnDist t t₀ ≤ ∑ t ∈ F, nnDist t t₀ :=
    Finset.single_le_sum (f := fun t ↦ nnDist t t₀) (fun _ _ ↦ zero_le) ht
  have hfin (n : ℕ) : σ n ≠ ∞ := by
    rcases eq_or_ne n 0 with rfl | hn
    · refine ENNReal.div_ne_top (ne_top_of_le_ne_top (ENNReal.coe_ne_top
        (r := ∑ t ∈ F, nnDist t t₀)) (iSup₂_le fun t ht ↦ ?_)) two_ne_zero
      rw [eDist_nnDist]
      exact ENNReal.coe_le_coe.2 (hD t ht)
    · simp only [σ, ite_eq_right hn]
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top
        (iInf_externalCoveringNumber_le_of_forall_nnDist_le hD n)
  choose r C hcard hcov hr h0 using fun n ↦
    exists_nets_of_entropy (s := (F : Set T)) (t₀ := t₀) (σ := σ)
      (δ := fun n ↦ (η : ℝ≥0∞) * 4⁻¹ ^ n)
      (fun n ↦ mul_ne_zero (by simpa using hη.ne')
        (pow_ne_zero n (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)))
      rfl hfin (fun n hn ↦ ite_eq_right hn) n
  refine ⟨r, C, hcard, h0 0 rfl, hcov, fun t ht u hu k ↦ exists_level_ge_le
    (N := fun ε ↦ externalCoveringNumber ε (F : Set T)) (δ := nnDist t u) k hσ hr
    ⟨F.card + 1, fun n hn ↦ hzero n (by lia) (by lia)⟩ fun ε hε ↦
      two_le_externalCoveringNumber hu (hε.trans_le (ENNReal.div_le_div_right ?_ 2))⟩
  rw [← eDist_nnDist]
  exact le_iSup₂ (f := fun t (_ : t ∈ (F : Set T)) ↦ edist t u) t ht

end Metric
