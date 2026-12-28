/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Analysis.BertrandSeries
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Independence.AlmostSureUpperBound
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Penalized maxima of independent standard Gaussian variables

Let `X 0, X 1, …` be independent standard Gaussian variables. Their supremum is infinite, but it
becomes finite if large indices are penalized. For a multiplicative penalty, `X n / a n` is almost
surely bounded above exactly when `a n` is at least of the order `√(log n)`. For an additive
penalty the constant matters: `X n - b n` is almost surely bounded above exactly when
`b n ≥ √(2 log n) - C` for a constant `C`. In particular the penalty `b n = √(log n)` is too small.

Both statements follow from the behaviour of the series of Gaussian tails `∑ P (ξ ≥ t n)`: for a
monotone sequence `t`, it converges for some translate of `t` exactly when
`t n ≥ √(2 log n) - C`. The sufficient conditions hold for sub-Gaussian
variables and do not need independence.

## Main results

* `ProbabilityTheory.exists_sqrt_two_mul_log_le_add_of_summable`,
  `ProbabilityTheory.summable_exp_neg_add_one_sq_div_two`: the series of tails.
* `ProbabilityTheory.ae_bddAbove_range_sub_of_hasSubgaussianMGF`,
  `ProbabilityTheory.ae_bddAbove_range_div_of_hasSubgaussianMGF`: sufficient penalties for
  sub-Gaussian variables.
* `ProbabilityTheory.iIndepFun.ae_bddAbove_range_gaussian_div_iff`: multiplicative penalties.
* `ProbabilityTheory.iIndepFun.ae_bddAbove_range_gaussian_sub_iff`: additive penalties.
* `ProbabilityTheory.iIndepFun.not_ae_bddAbove_range_gaussian_sub_sqrt_log`: the penalty
  `√(log n)` is too small.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.15.
-/

open Asymptotics Filter MeasureTheory Real Set
open scoped NNReal

public section

namespace ProbabilityTheory

/-- **Necessary growth of a sequence with summable Gaussian tails.** If `t` is monotone and
`∑ P (ξ ≥ t n) < ∞`, then `t n ≥ √(2 log (n + 1)) - C`. -/
theorem exists_sqrt_two_mul_log_le_add_of_summable {t : ℕ → ℝ} (ht : Monotone t)
    (h : Summable fun n ↦ (gaussianReal 0 1).real (Ici (t n))) :
    ∃ C, ∀ n : ℕ, √(2 * log (n + 1)) ≤ t n + C := by
  set p : ℕ → ℝ := fun n ↦ (gaussianReal 0 1).real (Ici (t n)) with hp
  have hp0 (n : ℕ) : 0 < p n := measureReal_gaussianReal_Ici_pos _
  have hanti : Antitone p := fun m n h ↦ measureReal_mono (Ici_subset_Ici.2 (ht h))
  have hP : 0 < ∑' n, p n := h.tsum_pos (fun n ↦ (hp0 n).le) 0 (hp0 0)
  -- An antitone summable sequence is at most `P / (n + 1)`.
  have h1 (n : ℕ) : (n + 1) * p n ≤ ∑' n, p n := by
    have h2 := Finset.card_nsmul_le_sum (Finset.range (n + 1)) p (p n) fun k hk ↦
      hanti (Finset.mem_range_succ_iff.1 hk)
    rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add_one] at h2
    exact h2.trans (h.sum_le_tsum _ fun k _ ↦ (hp0 k).le)
  set D := 2 + |log (∑' n, p n)| + |log (2 * √(2 * π))| with hD
  have hD1 : 2 ≤ D := by linarith [abs_nonneg (log (∑' n, p n)), abs_nonneg (log (2 * √(2 * π)))]
  refine ⟨1 + |t 0| + D, fun n ↦ ?_⟩
  have hv : max (t n) 1 ≤ t n + (1 + |t 0|) :=
    max_le (by linarith [abs_nonneg (t 0)]) (by linarith [ht n.zero_le, neg_abs_le (t 0)])
  refine le_trans (sqrt_le_iff.2 ⟨by positivity, ?_⟩) ((add_le_add_left hv D).trans_eq (by ring))
  have hv1 : 1 ≤ max (t n) 1 := le_max_right _ _
  set v := max (t n) 1
  have h3 := (neg_sq_div_two_sub_log_le_log_measureReal_Ici hv1).trans
    (log_le_log (measureReal_gaussianReal_Ici_pos _)
      (measureReal_mono (Ici_subset_Ici.2 (le_max_left (t n) 1)) : _ ≤ p n))
  have h4 := log_le_log (mul_pos n.cast_add_one_pos (hp0 n)) (h1 n)
  rw [log_mul n.cast_add_one_pos.ne' (hp0 n).ne'] at h4
  rw [log_mul (by positivity) (by positivity)] at h3
  have h5 := log_le_sub_one_of_pos (zero_lt_one.trans_le hv1)
  have h6 : log (n + 1) ≤ v ^ 2 / 2 + v + D := by
    linarith [le_abs_self (log (∑' n, p n)), le_abs_self (log (2 * √(2 * π)))]
  have h7 : 0 ≤ (2 * v + D) * (D - 2) := mul_nonneg (by linarith) (sub_nonneg.2 hD1)
  linarith only [h6, h7, hv1, hD1]

/-- **Sufficient growth for a summable series of Gaussian tail bounds.** If
`t n ≥ √(2 log (n + 1))`, then `∑ exp (-(t n + 1)² / 2) < ∞`. -/
theorem summable_exp_neg_add_one_sq_div_two {t : ℕ → ℝ}
    (h : ∀ n : ℕ, √(2 * log (n + 1)) ≤ t n) : Summable fun n ↦ exp (-(t n + 1) ^ 2 / 2) := by
  have hs := (summable_one_div_mul_log_pow_iff 2).2 (summable_one_div_nat_pow.2 one_lt_two)
  rw [← summable_nat_add_iff 1]
  refine .of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (fun n ↦ ?_) (hs.mul_left 6)
  set L := log ((n : ℝ) + 2) with hL
  have hL0 : 0 < L := log_pos (by linarith [n.cast_nonneg (α := ℝ)])
  have h1 : √(2 * L) + 1 ≤ t (n + 1) + 1 := by
    have := h (n + 1)
    rw [Nat.cast_add_one, add_assoc, one_add_one_eq_two] at this
    linarith
  have h2 : 0 ≤ √(2 * L) + 1 := by positivity
  have h3 : exp (-(t (n + 1) + 1) ^ 2 / 2) ≤ exp (-(√(2 * L) + 1) ^ 2 / 2) := by gcongr
  have hsq : √(2 * L) ^ 2 = 2 * L := sq_sqrt (by positivity)
  have h4 : L ^ 2 / 6 ≤ exp (√(2 * L)) := by
    refine le_trans (le_of_eq ?_) (pow_div_factorial_le_exp _ (sqrt_nonneg (2 * L)) 4)
    rw [show √(2 * L) ^ 4 = (√(2 * L) ^ 2) ^ 2 by ring, hsq]
    norm_num [Nat.factorial]
    ring
  refine h3.trans ?_
  calc exp (-(√(2 * L) + 1) ^ 2 / 2) ≤ exp (-L + -√(2 * L)) :=
        exp_le_exp.2 (by linarith only [hsq])
    _ = ((n : ℝ) + 2)⁻¹ * (exp √(2 * L))⁻¹ := by
        rw [exp_add, exp_neg, exp_neg]
        rw [hL, exp_log (by positivity)]
    _ ≤ ((n : ℝ) + 2)⁻¹ * (L ^ 2 / 6)⁻¹ := by gcongr
    _ = 6 * (1 / (((n : ℝ) + 2) * L ^ 2)) := by field_simp

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private theorem measureReal_lt_eq (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) (n : ℕ) (s : ℝ) :
    μ.real {ω | s < X n ω} = (gaussianReal 0 1).real (Ici s) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_congr (Ioi_ae_eq_Ici (a := s)).symm, ← (hX n).map_eq,
    map_measureReal_apply_of_aemeasurable (hX n).aemeasurable measurableSet_Ioi]
  rfl

/-- **Additive penalties.** If `X n` are sub-Gaussian with variance proxy `v` and
`b n ≥ √(2 v log (n + 1)) - C`, then `X n - b n` is almost surely bounded above. No independence is
needed. -/
theorem ae_bddAbove_range_sub_of_hasSubgaussianMGF [IsFiniteMeasure μ] {v : ℝ≥0}
    (hX : ∀ n, HasSubgaussianMGF (X n) v μ) {b : ℕ → ℝ} {C : ℝ}
    (h : ∀ n : ℕ, √(2 * v * log (n + 1)) ≤ b n + C) :
    ∀ᵐ ω ∂μ, BddAbove (range fun n ↦ X n ω - b n) := by
  rcases eq_or_ne v 0 with rfl | hv
  · filter_upwards [ae_all_iff.2 fun n ↦ (hX n).ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
    refine ⟨C, forall_mem_range.2 fun n ↦ ?_⟩
    have h1 := (sqrt_nonneg _).trans (h n)
    rw [hω n, Pi.zero_apply]
    linarith
  have hv0 : 0 < √(v : ℝ) := sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hs := summable_exp_neg_add_one_sq_div_two (t := fun n ↦ (b n + C) / √v) fun n ↦ by
    rw [le_div_iff₀ hv0, ← sqrt_mul (by positivity [log_nonneg (by simp : (1 : ℝ) ≤ n + 1)])]
    exact (congrArg _ (by ring)).trans_le (h n)
  refine ae_bddAbove_range_of_summable (K := C + √v) <|
    .of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hs
  have hbC : 0 ≤ b n + C := (sqrt_nonneg _).trans (h n)
  have hsub : {ω | C + √v < X n ω - b n} ⊆ {ω | b n + C + √v ≤ X n ω} := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢
    linarith
  refine (measureReal_mono hsub).trans
    (((hX n).measure_ge_le (add_nonneg hbC hv0.le)).trans_eq (congrArg exp ?_))
  · rw [div_add_one hv0.ne', div_pow, sq_sqrt v.coe_nonneg]
    field_simp

/-- **Additive penalties, the exact condition.** Let `X n` be independent standard Gaussian
variables and let `b` be monotone. Then `X n - b n` is almost surely bounded above if and only if
`b n ≥ √(2 log (n + 1)) - C` for a constant `C`. -/
theorem iIndepFun.ae_bddAbove_range_gaussian_sub_iff (hind : iIndepFun X μ)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) {b : ℕ → ℝ} (hb : Monotone b) :
    (∀ᵐ ω ∂μ, BddAbove (range fun n ↦ X n ω - b n)) ↔
      ∃ C, ∀ n : ℕ, √(2 * log (n + 1)) ≤ b n + C := by
  have := hind.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, fun ⟨C, hC⟩ ↦
    ae_bddAbove_range_sub_of_hasSubgaussianMGF (v := 1) (fun n ↦ (hX n).hasSubgaussianMGF)
      (by simpa using hC)⟩
  obtain ⟨K, hK⟩ := ((hind.comp (fun n x ↦ x - b n) fun n ↦ by fun_prop).ae_bddAbove_range_iff
    fun n ↦ (hX n).aemeasurable.sub_const _).1 h
  obtain ⟨C, hC⟩ := exists_sqrt_two_mul_log_le_add_of_summable (t := fun n ↦ b n + K)
    (hb.add_const K) <| hK.congr fun n ↦ by
      rw [← measureReal_lt_eq hX n]
      simp only [Function.comp_apply, lt_sub_iff_add_lt, add_comm]
  exact ⟨K + C, fun n ↦ (hC n).trans_eq (add_assoc _ _ _)⟩

/-- **The penalty `√(log n)` is too small.** The variables `X n - √(log (n + 1))` are not almost
surely bounded above. So for additive penalties, a lower bound of the order `√(log n)` is
not sufficient. -/
theorem iIndepFun.not_ae_bddAbove_range_gaussian_sub_sqrt_log (hind : iIndepFun X μ)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) :
    ¬∀ᵐ ω ∂μ, BddAbove (range fun n : ℕ ↦ X n ω - √(log (n + 1))) := by
  rw [hind.ae_bddAbove_range_gaussian_sub_iff hX fun m n h ↦ by gcongr]
  rintro ⟨C, hC⟩
  have h1 : Tendsto (fun n : ℕ ↦ (√2 - 1) * √(log (n + 1))) atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).const_mul_atTop
      (sub_pos.2 (lt_sqrt_of_sq_lt (by norm_num)))
  obtain ⟨n, hn⟩ := (h1.eventually_gt_atTop C).exists
  have h2 := hC n
  rw [sqrt_mul two_pos.le] at h2
  linarith

/-- **Multiplicative penalties.** If `X n` are sub-Gaussian with the same variance proxy and
`√(log n) = O(a n)` with `a n > 0` for large `n`, then `X n / a n` is almost surely bounded above.
No independence is needed. -/
theorem ae_bddAbove_range_div_of_hasSubgaussianMGF [IsFiniteMeasure μ] {v : ℝ≥0}
    (hX : ∀ n, HasSubgaussianMGF (X n) v μ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : (fun n : ℕ ↦ √(log n)) =O[atTop] a) :
    ∀ᵐ ω ∂μ, BddAbove (range fun n ↦ X n ω / a n) := by
  obtain ⟨c, hc, hle⟩ := h.exists_pos
  -- The variance proxy may vanish, so it is replaced by `v + 1`.
  refine ae_bddAbove_range_of_summable (K := 2 * c * √(v + 1)) <|
    .of_norm_bounded_eventually_nat (g := fun n ↦ 1 / (n : ℝ) ^ 2)
      (summable_one_div_nat_pow.2 one_lt_two) ?_
  filter_upwards [ha, hle.bound, eventually_ge_atTop 1] with n h1 h2 h3
  rw [norm_of_nonneg (sqrt_nonneg _), norm_of_nonneg h1.le] at h2
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have h4 := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
  rw [sq_sqrt (log_natCast_nonneg n)] at h4
  rw [norm_of_nonneg measureReal_nonneg]
  simp only [lt_div_iff₀ h1]
  refine (measureReal_mono fun ω hω ↦ le_of_lt hω).trans
    ((((hX n).mono (le_add_of_nonneg_right zero_le_one)).measure_ge_le (by positivity)).trans ?_)
  have hv : √((v : ℝ) + 1) ^ 2 = v + 1 := sq_sqrt (by positivity)
  calc exp (-(2 * c * √(v + 1) * a n) ^ 2 / (2 * (v + 1 : ℝ≥0))) = exp (-(2 * (c * a n) ^ 2)) := by
        congr 1
        rw [mul_right_comm, mul_pow, hv]
        push_cast
        field_simp
    _ ≤ exp (-(2 * log n)) := exp_le_exp.2 (by linarith)
    _ = 1 / (n : ℝ) ^ 2 := by rw [exp_neg, two_mul, exp_add, exp_log hn]; ring

/-- **Multiplicative penalties, the exact condition.** Let `X n` be independent standard Gaussian
variables and let `a` be monotone and positive for large `n`. Then `X n / a n` is almost surely
bounded above if and only if `√(log n) = O(a n)`. -/
theorem iIndepFun.ae_bddAbove_range_gaussian_div_iff (hind : iIndepFun X μ)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) μ) {a : ℕ → ℝ} (ha : Monotone a)
    (ha0 : ∀ᶠ n in atTop, 0 < a n) :
    (∀ᵐ ω ∂μ, BddAbove (range fun n ↦ X n ω / a n)) ↔ (fun n : ℕ ↦ √(log n)) =O[atTop] a := by
  have := hind.isProbabilityMeasure
  refine ⟨fun h ↦ ?_, ae_bddAbove_range_div_of_hasSubgaussianMGF
    (fun n ↦ (hX n).hasSubgaussianMGF) ha0⟩
  obtain ⟨K, hK⟩ := ((hind.comp (fun n x ↦ x / a n) fun n ↦ by fun_prop).ae_bddAbove_range_iff
    fun n ↦ (hX n).aemeasurable.div_const _).1 h
  obtain ⟨N, hN⟩ := eventually_atTop.1 ha0
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  have hs : Summable fun n ↦ (gaussianReal 0 1).real (Ici (max K 1 * a n)) := by
    rw [← summable_nat_add_iff N] at hK ⊢
    refine .of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hK
    rw [← measureReal_lt_eq hX (n + N)]
    refine measureReal_mono fun ω hω ↦ ?_
    exact (le_max_left K 1).trans_lt ((lt_div_iff₀ (hN _ (Nat.le_add_left N n))).2 hω)
  obtain ⟨C, hC⟩ := exists_sqrt_two_mul_log_le_add_of_summable
    (ha.const_mul hK1.le) hs
  refine IsBigO.of_bound (max K 1 + |C| / a N) ?_
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have haN := hN N le_rfl
  have h1 : (1 : ℝ) ≤ a n / a N := (one_le_div haN).2 (ha hn)
  rw [norm_of_nonneg (sqrt_nonneg _), norm_of_nonneg (hN n hn).le]
  calc √(log n) ≤ √(2 * log (n + 1)) := by
        have h2 : log n ≤ log (n + 1) := log_le_log (by exact_mod_cast hn1) (by linarith)
        exact sqrt_le_sqrt (by linarith [log_natCast_nonneg n])
    _ ≤ max K 1 * a n + |C| * 1 := (hC n).trans (by linarith [le_abs_self C])
    _ ≤ max K 1 * a n + |C| * (a n / a N) := by gcongr
    _ = (max K 1 + |C| / a N) * a n := by ring

end ProbabilityTheory

end
