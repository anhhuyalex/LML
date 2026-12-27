/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Quantile.Median

/-!
# Small deviations around the median

Let `ν` be a probability measure on `ℝ`, `p ≥ 2` and `ε > 0`, and suppose that no gap of width
`ε` splits `ν` efficiently: `ν(-∞, b] ^ (1 / p) + ν[b + ε, ∞) ^ (1 / p) ≤ 1` for every `b`. Then
the tails of `ν` beyond `k ε` from a median are at most `2 * 2 ^ (-p ^ k)`, and the central
moment of order `p` is at most `(3 ε) ^ p`. Contrapositively, a measure which spreads out at scale
`ε` can be split at some level.

## Main results

* `MeasureTheory.Measure.IsMedian.measureReal_setOf_lt_abs_sub_le`: the doubly exponential tail.
* `MeasureTheory.Measure.IsMedian.lintegral_abs_sub_rpow_le`: the moment bound.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemmas 7.37 and 7.51.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure.IsMedian

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {p ε M : ℝ}

/-- If no gap of width `ε` splits `ν`, then a tail of mass `q` shrinks to mass at most `q ^ p`
after a further step of `ε`. -/
private lemma le_rpow_of_rpow_add_le_one {q r : ℝ} (hp : 1 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 0 ≤ r) (h : (1 - q) ^ p⁻¹ + r ^ p⁻¹ ≤ 1) : r ≤ q ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1 : 1 - q ≤ (1 - q) ^ p⁻¹ :=
    Real.self_le_rpow_of_le_one (by linarith) (by linarith) (inv_le_one_of_one_le₀ hp)
  have h2 : r ^ p⁻¹ ≤ q := by linarith
  have h3 := Real.rpow_le_rpow (by positivity) h2 hp0.le
  rwa [Real.rpow_inv_rpow hr hp0.ne'] at h3

/-- One step of the iteration of the tail bound. -/
private lemma le_half_rpow_succ {q r : ℝ} {k : ℕ} (hp : 1 ≤ p) (hq0 : 0 ≤ q)
    (hq : q ≤ (2⁻¹ : ℝ) ^ p ^ k) (hr : r ≤ q ^ p) : r ≤ (2⁻¹ : ℝ) ^ p ^ (k + 1) := by
  refine hr.trans ((Real.rpow_le_rpow hq0 hq (by linarith)).trans_eq ?_)
  rw [← Real.rpow_mul (by norm_num), pow_succ]

/-- The tails of `ν` beyond `M ± k ε` are at most `2 ^ (-p ^ k)`. -/
private lemma measureReal_tails_le (hM : ν.IsMedian M) (hp : 1 ≤ p)
    (h : ∀ b, ν.real (Iic b) ^ p⁻¹ + ν.real (Ici (b + ε)) ^ p⁻¹ ≤ 1) (k : ℕ) :
    ν.real (Ioi (M + k * ε)) ≤ (2⁻¹ : ℝ) ^ p ^ k ∧
      ν.real (Iio (M - k * ε)) ≤ (2⁻¹ : ℝ) ^ p ^ k := by
  induction k with
  | zero => simpa using ⟨hM.measureReal_Ioi_le, hM.measureReal_Iio_le⟩
  | succ k ih =>
    constructor
    · have hb := h (M + k * ε)
      rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi] at hb
      have hstep := le_rpow_of_rpow_add_le_one hp measureReal_nonneg measureReal_le_one
        measureReal_nonneg hb
      refine (measureReal_mono fun x hx => ?_).trans
        (le_half_rpow_succ hp measureReal_nonneg ih.1 hstep)
      rw [mem_Ioi] at hx
      rw [mem_Ici]
      push_cast at hx
      linarith only [hx]
    · have hb := h (M - k * ε - ε)
      rw [sub_add_cancel, ← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
        add_comm] at hb
      have hstep := le_rpow_of_rpow_add_le_one hp measureReal_nonneg measureReal_le_one
        measureReal_nonneg hb
      refine (measureReal_mono fun x hx => ?_).trans
        (le_half_rpow_succ hp measureReal_nonneg ih.2 hstep)
      rw [mem_Iio] at hx
      rw [mem_Iic]
      push_cast at hx
      linarith only [hx]

/-- **Doubly exponential tails** ([van Handel], proof of Lemma 7.37): if no gap of width `ε`
splits `ν`, then `ν {|x - M| > k ε} ≤ 2 * 2 ^ (-p ^ k)` around any median `M`. -/
theorem measureReal_setOf_lt_abs_sub_le (hM : ν.IsMedian M) (hp : 1 ≤ p)
    (h : ∀ b, ν.real (Iic b) ^ p⁻¹ + ν.real (Ici (b + ε)) ^ p⁻¹ ≤ 1) (k : ℕ) :
    ν.real {x | k * ε < |x - M|} ≤ 2 * (2⁻¹ : ℝ) ^ p ^ k := by
  have hsub : {x : ℝ | k * ε < |x - M|} ⊆ Ioi (M + k * ε) ∪ Iio (M - k * ε) := fun x hx => by
    change k * ε < |x - M| at hx
    rcases lt_abs.1 hx with hx | hx
    · exact Or.inl (mem_Ioi.2 (by linarith only [hx]))
    · exact Or.inr (mem_Iio.2 (by linarith only [hx]))
  have htails := measureReal_tails_le hM hp h k
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith only [htails.1, htails.2]

/-- The bound `k + 2 ≤ (3 / 4) ^ k 2 ^ 2 ^ k` used to sum the moment series. -/
private lemma natCast_add_two_le (k : ℕ) : (k : ℝ) + 2 ≤ (3 / 4) ^ k * 2 ^ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h2 : (2 : ℝ) ≤ 2 ^ 2 ^ k := le_self_pow₀ one_le_two (by positivity)
    have hsucc : (3 / 4 : ℝ) ^ (k + 1) * 2 ^ 2 ^ (k + 1) =
        3 / 4 * 2 ^ 2 ^ k * ((3 / 4) ^ k * 2 ^ 2 ^ k) := by
      rw [pow_succ (2 : ℕ), mul_two, pow_add, pow_succ]
      ring
    rw [hsucc]
    have hmul := mul_le_mul h2 ih (by positivity) (by positivity)
    push_cast
    linarith only [hmul, Nat.cast_nonneg (α := ℝ) k]

/-- The `k`-th term of the moment series is at most `2 ε ^ p (9 / 16) ^ k`. -/
private lemma moment_term_le (hp : 2 ≤ p) (hε : 0 ≤ ε) (k : ℕ) :
    ((k + 2) * ε) ^ p * (2 * (2⁻¹ : ℝ) ^ p ^ (k + 1)) ≤ 2 * ε ^ p * (9 / 16) ^ k := by
  have hp0 : 0 ≤ p := by linarith
  have h1 : (2⁻¹ : ℝ) ^ p ^ (k + 1) ≤ ((2⁻¹ : ℝ) ^ 2 ^ k) ^ p := by
    rw [← Real.rpow_natCast (2⁻¹ : ℝ) (2 ^ k), ← Real.rpow_mul (by norm_num), pow_succ]
    refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ two_pos.le hp k) hp0
  have h2 : (k + 2 : ℝ) * (2⁻¹) ^ 2 ^ k ≤ (3 / 4) ^ k := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact natCast_add_two_le k
  have h3 : ((k + 2 : ℝ) * (2⁻¹) ^ 2 ^ k) ^ p ≤ (9 / 16) ^ k := by
    refine (Real.rpow_le_rpow (by positivity) h2 hp0).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) hp).trans_eq ?_
    rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  calc ((k + 2) * ε) ^ p * (2 * (2⁻¹ : ℝ) ^ p ^ (k + 1))
      ≤ ((k + 2) * ε) ^ p * (2 * ((2⁻¹ : ℝ) ^ 2 ^ k) ^ p) := by gcongr
    _ = 2 * ε ^ p * ((k + 2 : ℝ) * (2⁻¹) ^ 2 ^ k) ^ p := by
      rw [Real.mul_rpow (by positivity) hε, Real.mul_rpow (by positivity) (by positivity)]
      ring
    _ ≤ 2 * ε ^ p * (9 / 16) ^ k := by gcongr

/-- A power of a nonnegative number is bounded by the steps of width `ε` it passes. -/
private lemma ofReal_rpow_le_add_tsum {y : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p) (hε : 0 < ε) :
    ENNReal.ofReal (y ^ p) ≤ ENNReal.ofReal (ε ^ p) +
      ∑' k : ℕ, if (k + 1) * ε < y then ENNReal.ofReal (((k + 2) * ε) ^ p) else 0 := by
  rcases le_or_gt y ε with h | h
  · exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hy h hp)).trans le_self_add
  have h1 : 1 < ⌈y / ε⌉₊ := Nat.lt_ceil.2 (by rwa [Nat.cast_one, one_lt_div hε])
  obtain ⟨k, hk⟩ : ∃ k, ⌈y / ε⌉₊ = k + 2 := ⟨⌈y / ε⌉₊ - 2, by omega⟩
  have hlo : (k + 1) * ε < y := by
    have h2 : ((k + 1 : ℕ) : ℝ) < y / ε := Nat.lt_ceil.1 (by omega)
    push_cast at h2
    exact (lt_div_iff₀ hε).1 h2
  have hhi : y ≤ (k + 2) * ε := by
    have h2 := Nat.le_ceil (y / ε)
    rw [hk] at h2
    push_cast at h2
    exact (div_le_iff₀ hε).1 h2
  refine le_trans ?_ (le_add_left (le_tsum _ k))
  rw [ite_eq_left hlo]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hy hhi hp)

/-- **The central moment when no gap splits** ([van Handel], Lemmas 7.37 and 7.51): for `p ≥ 2`,
if `ν(-∞, b] ^ (1 / p) + ν[b + ε, ∞) ^ (1 / p) ≤ 1` for every `b`, then
`∫ |x - M| ^ p dν ≤ (3 ε) ^ p` around any median `M`. -/
theorem lintegral_abs_sub_rpow_le (hM : ν.IsMedian M) (hp : 2 ≤ p) (hε : 0 < ε)
    (h : ∀ b, ν.real (Iic b) ^ p⁻¹ + ν.real (Ici (b + ε)) ^ p⁻¹ ≤ 1) :
    ∫⁻ x, ENNReal.ofReal (|x - M| ^ p) ∂ν ≤ ENNReal.ofReal ((3 * ε) ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  set S : ℕ → Set ℝ := fun k => {x | (k + 1) * ε < |x - M|} with hS
  have hSm (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const M))
  have hpt (x : ℝ) : ENNReal.ofReal (|x - M| ^ p) ≤ ENNReal.ofReal (ε ^ p) +
      ∑' k : ℕ, (S k).indicator (fun _ => ENNReal.ofReal (((k + 2) * ε) ^ p)) x := by
    simp only [indicator_apply, hS, mem_ofPred_eq]
    exact ofReal_rpow_le_add_tsum (abs_nonneg _) hp0 hε
  have hterm (k : ℕ) : ENNReal.ofReal (((k + 2) * ε) ^ p) * ν (S k) ≤
      ENNReal.ofReal (2 * ε ^ p * (9 / 16) ^ k) := by
    have htail := measureReal_setOf_lt_abs_sub_le hM (by linarith) h (k + 1)
    push_cast at htail
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left htail (by positivity)).trans
      (moment_term_le hp hε.le k))
  have hgeo : HasSum (fun k : ℕ => 2 * ε ^ p * (9 / 16) ^ k) (2 * ε ^ p * (16 / 7)) := by
    have h := (hasSum_geometric_of_lt_one (r := (9 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (2 * ε ^ p)
    rwa [show (1 - 9 / 16 : ℝ)⁻¹ = 16 / 7 by norm_num] at h
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ]
  rw [mul_one, lintegral_tsum fun k => (measurable_const.indicator (hSm k)).aemeasurable]
  simp only [lintegral_indicator_const (hSm _)]
  refine (add_le_add le_rfl (tsum_le_tsum hterm)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeo.summable, hgeo.tsum_eq,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h9 : (9 : ℝ) ≤ 3 ^ p := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num) hp
    rw [Real.rpow_two] at h2
    norm_num at h2
    exact h2
  rw [Real.mul_rpow (by norm_num) hε.le]
  have hmul := mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg hε.le p)
  linarith only [hmul, Real.rpow_nonneg hε.le p]

end MeasureTheory.Measure.IsMedian
