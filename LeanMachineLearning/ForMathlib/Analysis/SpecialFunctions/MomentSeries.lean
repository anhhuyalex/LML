/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import TauCeti.LinearAlgebra.Matrix.Hankel.Hausdorff
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import LeanMachineLearning.ForMathlib.Analysis.Analytic.PowerSeriesZero
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Limits of moment series

The series `S a w = ∑_{k ≥ 1} aₖ wᵏ / (2 k)` of a sequence of moments `aₖ ∈ [0, 1]`: a bound on
`∑ₖ aₖ wᵏ` as `w → 1` controls its tail uniformly, and then convergence of `c n - S (m n) w` for
every `w ∈ (0, 1]` forces the constants `c n` and the moments `m n` to converge.

## Main results

* `sum_div_le_sqrt_pi_div`: if `a ≥ 0` is antitone and `∑ₖ aₖ wᵏ ≤ (1 - w)^(-1/2)`, then
  `∑_{k > N} aₖ / k ≤ √(π / N)`.
* `tsum_integral_pow_series_eq_neg_integral_log`: the series of the moments of a measure on
  `[0, 1]` is `-(∫ t, log (1 - w t)) / 2`.
* `exists_tendsto_of_tendsto_sub_tsum_moments`: the limits of the constants and of the moments.
-/

public section

open Filter MeasureTheory Real Finset
open scoped Topology

/-- `∫₀¹ (1 - u²)ᴺ du ≤ √(π / N) / 2`. -/
private lemma integral_one_sub_sq_pow_le {N : ℕ} (hN : 0 < N) :
    ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ N ≤ √(π / N) / 2 := by
  have hint : Integrable fun u : ℝ ↦ exp (-N * u ^ 2) :=
    integrable_exp_neg_mul_sq (Nat.cast_pos.2 hN)
  calc ∫ u in (0 : ℝ)..1, (1 - u ^ 2) ^ N
      ≤ ∫ u in (0 : ℝ)..1, exp (-N * u ^ 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u ^ 2) ^ N).intervalIntegrable _ _)
          hint.intervalIntegrable fun u hu ↦ ?_
        have h0 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        rw [neg_mul, ← mul_neg, exp_natCast_mul]
        exact pow_le_pow_left₀ h0 (one_sub_le_exp_neg _) N
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), exp (-N * u ^ 2) := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_mono_set hint.integrableOn
          (ae_of_all _ fun _ ↦ (exp_pos _).le)
          (ae_of_all _ fun _ hx ↦ Set.Ioc_subset_Ioi_self hx)
    _ = √(π / N) / 2 := integral_gaussian_Ioi _

/-- `∫₀¹ 2 u (1 - u²)ᵏ du = 1 / (k + 1)`. -/
private lemma integral_two_mul_mul_one_sub_sq_pow (k : ℕ) :
    (∫ u in (0 : ℝ)..1, 2 * u * (1 - u ^ 2) ^ k) = 1 / ((k : ℝ) + 1) := by
  have hderiv (u : ℝ) : HasDerivAt (fun u : ℝ ↦ -(1 - u ^ 2) ^ (k + 1) / (k + 1))
      (2 * u * (1 - u ^ 2) ^ k) u := by
    have h := (((hasDerivAt_pow 2 u).const_sub 1).fun_pow (k + 1)).fun_neg.div_const ((k : ℝ) + 1)
    refine h.congr_deriv ?_
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    ((by fun_prop : Continuous fun u : ℝ ↦ 2 * u * (1 - u ^ 2) ^ k).intervalIntegrable _ _)]
  simp [neg_div]

/-- **The tail bound.** An antitone nonnegative sequence whose power series is at most
`(1 - w)^(-1/2)`, written with `w = 1 - u²`, satisfies `∑_{k > N} aₖ / k ≤ √(π / N)`. -/
theorem sum_div_le_sqrt_pi_div {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (ha : Antitone a)
    (h : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ M, u * ∑ k ∈ range M, a k * (1 - u ^ 2) ^ k ≤ 1)
    {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N) := by
  have hcont (k : ℕ) : Continuous fun u : ℝ ↦ a k * (2 * u * (1 - u ^ 2) ^ (N + k)) := by
    fun_prop
  calc ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ)
      ≤ ∑ k ∈ range M, ∫ u in (0 : ℝ)..1, a k * (2 * u * (1 - u ^ 2) ^ (N + k)) := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, integral_two_mul_mul_one_sub_sq_pow,
          mul_one_div]
        refine div_le_div₀ (ha0 k) (ha (by lia)) (by positivity) (le_of_eq ?_)
        push_cast
        ring
    _ = ∫ u in (0 : ℝ)..1, ∑ k ∈ range M, a k * (2 * u * (1 - u ^ 2) ^ (N + k)) :=
        (intervalIntegral.integral_finsetSum fun k _ ↦ (hcont k).intervalIntegrable _ _).symm
    _ ≤ ∫ u in (0 : ℝ)..1, 2 * (1 - u ^ 2) ^ N := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
          ((continuous_finsetSum _ fun k _ ↦ hcont k).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun u : ℝ ↦ 2 * (1 - u ^ 2) ^ N).intervalIntegrable _ _)
          fun u hu ↦ ?_
        have h0 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hsum : ∑ k ∈ range M, a k * (2 * u * (1 - u ^ 2) ^ (N + k)) =
            2 * (1 - u ^ 2) ^ N * (u * ∑ k ∈ range M, a k * (1 - u ^ 2) ^ k) := by
          simp only [mul_sum]
          exact sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
        rw [hsum]
        exact mul_le_of_le_one_right (mul_nonneg zero_le_two (pow_nonneg h0 _)) (h u hu M)
    _ ≤ √(π / N) := by
        rw [intervalIntegral.integral_const_mul]
        linarith [integral_one_sub_sq_pow_le hN]

section MomentSeries

variable {a : ℕ → ℝ} {w : ℝ}

/-- The series `∑_{k ≥ 1} aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

private lemma term_nonneg (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) : 0 ≤ a (k + 1) * w ^ (k + 1) / (2 * (k + 1)) :=
  div_nonneg (mul_nonneg (ha _).1 (pow_nonneg hw.1 _)) (by positivity)

/-- The terms of order `> M` of the series add up to at most `√(π / M) / 2`. -/
private lemma sum_range_moment_tail_le (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ N, 0 < N → ∀ M, ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) (M : ℕ) :
    ∑ k ∈ range M, a (k + N + 1) * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤ √(π / N) / 2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (htail N hN M) zero_le_two)
  rw [sum_div]
  refine sum_le_sum fun k _ ↦ ?_
  rw [show k + N + 1 = N + 1 + k by ring, show (2 * (((k + N : ℕ) : ℝ) + 1)) =
    ((N + 1 + k : ℕ) : ℝ) * 2 by push_cast; ring, div_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (ha _).1 (pow_le_one₀ hw.1 hw.2)) (by positivity)

/-- **A power series of a decreasing sequence at `N / (N + 1)`** is at most the `N`-th partial sum
of its coefficients. -/
theorem tsum_mul_natCast_div_succ_pow_le_sum_range {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : Antitone a) (N : ℕ) :
    ∑' k : ℕ, a k * ((N : ℝ) / (N + 1)) ^ k ≤ ∑ k ∈ range (N + 1), a k := by
  set w : ℝ := (N : ℝ) / (N + 1) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w < 1 := by
    rw [hw, div_lt_one (by positivity)]
    exact lt_add_one _
  have h1w : (1 - w)⁻¹ = N + 1 := by
    rw [hw, one_sub_div (by positivity), add_sub_cancel_left, one_div, inv_inv]
  have hs : Summable fun k ↦ a k * w ^ k :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (ha0 k) (pow_nonneg hw0 k))
      (fun k ↦ mul_le_mul_of_nonneg_right (ha (Nat.zero_le k)) (pow_nonneg hw0 k))
      ((summable_geometric_of_lt_one hw0 hw1).mul_left _)
  have htail : ∑' k, a (k + (N + 1)) * w ^ (k + (N + 1)) ≤ a N * w ^ (N + 1) * (N + 1) := by
    rw [← h1w, ← tsum_geometric_of_lt_one hw0 hw1, ← tsum_mul_left]
    refine ((summable_nat_add_iff (N + 1)).2 hs).tsum_le_tsum (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hw0 hw1).mul_left _)
    rw [pow_add, mul_comm (w ^ k), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha (by omega))
      (pow_nonneg hw0 _)) (pow_nonneg hw0 _)
  have hhead : a N * w ^ (N + 1) * (N + 1) ≤ ∑ k ∈ range (N + 1), a k * (1 - w ^ k) := by
    have e : ∑ k ∈ range (N + 1), a N * (1 - w ^ k) = a N * w ^ (N + 1) * (N + 1) := by
      rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_one, geom_sum_eq hw1.ne,
        ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv, h1w]
      push_cast
      ring
    rw [← e]
    refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (ha ?_)
      (sub_nonneg.2 (pow_le_one₀ hw0 hw1.le))
    exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [mul_sub, mul_one, sum_sub_distrib] at hhead
  rw [← hs.sum_add_tsum_nat_add (N + 1)]
  linarith

/-- The series converges on all of `[0, 1]`. -/
theorem summable_moment_series (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ N, 0 < N → ∀ M, ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun k : ℕ ↦ a (k + 1) * w ^ (k + 1) / (2 * (k + 1)) :=
  (summable_nat_add_iff 1).1 <| summable_of_sum_range_le (fun _ ↦ term_nonneg ha hw _)
    fun M ↦ sum_range_moment_tail_le ha htail hw one_pos M

/-- The remainder after `N` terms is at most `w ^ (N + 1) / √N`. -/
theorem tsum_moment_tail_le (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ N, 0 < N → ∀ M, ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 0 < N) :
    ∑' k : ℕ, a (k + N + 1) * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤
      w ^ (N + 1) / √N := by
  refine Real.tsum_le_of_sum_range_le (fun k ↦ term_nonneg ha hw _) fun M ↦ ?_
  have h1 : ∑ k ∈ range M, a (k + N + 1) * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤
      w ^ (N + 1) * ∑ k ∈ range M, a (k + N + 1) * (1 : ℝ) ^ (k + N + 1) /
        (2 * ((k + N : ℕ) + 1)) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_div_assoc', mul_comm (w ^ (N + 1))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hw.1 hw.2 (by lia)) (ha _).1) (by positivity)
  have h2 : √(π / N) / 2 ≤ 1 / √N := by
    rw [sqrt_div' _ (Nat.cast_nonneg N), div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
    rw [div_le_one two_pos, sqrt_le_left zero_le_two]
    linarith [pi_le_four]
  refine h1.trans ((mul_le_mul_of_nonneg_left ((sum_range_moment_tail_le ha htail
    ⟨zero_le_one, le_rfl⟩ hN M).trans h2) (pow_nonneg hw.1 _)).trans_eq ?_)
  rw [mul_one_div]

variable {α : Type*} {l : Filter α} {m : α → ℕ → ℝ}

/-- Termwise convergence of the moments gives convergence of the series on all of `[0, 1]`, by the
uniform bound on the tails. -/
theorem tendsto_tsum_moment_series (hm : ∀ n k, m n k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ n N, 0 < N → ∀ M,
      ∑ k ∈ range M, m n (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    {μ : ℕ → ℝ} (hμ : Tendsto m l (𝓝 μ)) [l.NeBot] (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n ↦ S[m n, w]) l (𝓝 S[μ, w]) := by
  have hμm (k : ℕ) : μ k ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.1 hμ k) (Eventually.of_forall fun n ↦ hm n k)
  have hμt (N : ℕ) (hN : 0 < N) (M : ℕ) :
      ∑ k ∈ range M, μ (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N) :=
    le_of_tendsto' (tendsto_finsetSum _ fun k _ ↦
      (tendsto_pi_nhds.1 hμ (N + 1 + k)).div_const _) fun n ↦ htail n N hN M
  -- Each series is within `√(π / N) / 2` of its first `N` terms.
  have hcut (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
      (hat : ∀ N, 0 < N → ∀ M, ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
      (N : ℕ) (hN : 0 < N) :
      dist S[a, w] (∑ k ∈ range N, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))) ≤ √(π / N) / 2 := by
    have h := (summable_moment_series ha hat hw).sum_add_tsum_nat_add N
    rw [← h, dist_self_add_left, Real.norm_of_nonneg
      (tsum_nonneg fun k ↦ term_nonneg ha hw _)]
    exact Real.tsum_le_of_sum_range_le (fun k ↦ term_nonneg ha hw _)
      fun M ↦ sum_range_moment_tail_le ha hat hw hN M
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hsmall : Tendsto (fun N : ℕ ↦ √(π / N) / 2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat π).sqrt).div_const 2
  obtain ⟨N, hNε, hN⟩ := ((hsmall.eventually_lt_const (by positivity : (0 : ℝ) < ε / 3)).and
    (eventually_gt_atTop 0)).exists
  have hfin : Tendsto (fun n ↦ ∑ k ∈ range N, m n (k + 1) * w ^ (k + 1) / (2 * (k + 1))) l
      (𝓝 (∑ k ∈ range N, μ (k + 1) * w ^ (k + 1) / (2 * (k + 1)))) :=
    tendsto_finsetSum _ fun k _ ↦ ((tendsto_pi_nhds.1 hμ (k + 1)).mul_const _).div_const _
  filter_upwards [Metric.tendsto_nhds.1 hfin (ε / 3) (by positivity)] with n hn
  have h1 := hcut (m n) (hm n) (htail n) N hN
  have h2 := hcut μ hμm hμt N hN
  rw [dist_comm] at h2
  linarith [dist_triangle4 S[m n, w]
    (∑ k ∈ range N, m n (k + 1) * w ^ (k + 1) / (2 * (k + 1)))
    (∑ k ∈ range N, μ (k + 1) * w ^ (k + 1) / (2 * (k + 1))) S[μ, w]]

/-- The series at any finite volume is at most `(3/2) w`. -/
private lemma tsum_moment_series_le (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ N, 0 < N → ∀ M, ∑ k ∈ range M, a (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : ‖S[a, w]‖ ≤ 3 / 2 * w := by
  rw [Real.norm_of_nonneg (tsum_nonneg (term_nonneg ha hw)),
    (summable_moment_series ha htail hw).tsum_eq_zero_add]
  have h1 := tsum_moment_tail_le ha htail hw one_pos
  rw [Nat.cast_one, sqrt_one, div_one] at h1
  have h0 : a (0 + 1) * w ^ (0 + 1) / (2 * (((0 : ℕ) : ℝ) + 1)) ≤ w / 2 := by
    norm_num
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hw.1 (ha 1).2) zero_le_two
  have h2 : w ^ (1 + 1) ≤ w := (pow_le_pow_of_le_one hw.1 hw.2 one_le_two).trans_eq (pow_one w)
  exact (add_le_add h0 (h1.trans h2)).trans_eq (by ring)

/-- **Recovery of the moments**: the moments of order `≥ 1` are determined by the values of the
series on any set of arguments accumulating at some point of `(-1, 1)`. -/
theorem eq_of_frequently_tsum_moment_series_eq {b : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k, b k ∈ Set.Icc (0 : ℝ) 1) {w₀ : ℝ} (hw₀ : |w₀| < 1)
    (h : ∃ᶠ w in 𝓝[≠] w₀, S[a, w] = S[b, w]) (k : ℕ) : a (k + 1) = b (k + 1) := by
  have hbd (k : ℕ) : ‖(a (k + 1) - b (k + 1)) / (2 * (k + 1))‖ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 2 * (k + 1) := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k + 1))]
    exact (div_le_self (abs_nonneg _) h1).trans (abs_le.2
      ⟨by linarith [(ha (k + 1)).1, (hb (k + 1)).2], by linarith [(ha (k + 1)).2, (hb (k + 1)).1]⟩)
  have h0 : (fun k : ℕ ↦ (a (k + 1) - b (k + 1)) / (2 * (k + 1))) = 0 := by
    refine eq_zero_of_frequently_hasSum_mul_pow_zero_of_norm_lt_one hbd
      (by rwa [Real.norm_eq_abs]) ?_
    have hw₁ : ∀ᶠ w in 𝓝[≠] w₀, |w| < 1 :=
      nhdsWithin_le_nhds ((continuous_abs.tendsto w₀).eventually_lt_const hw₀)
    have hne : ∀ᶠ w in 𝓝[≠] w₀, w ≠ 0 := by
      rcases eq_or_ne w₀ 0 with rfl | h0
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)
    refine (h.and_eventually (hw₁.and hne)).mono fun w ⟨heq, hw, hw0⟩ => ?_
    have hsumm (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) :
        Summable fun k : ℕ ↦ a (k + 1) * w ^ (k + 1) / (2 * (k + 1)) := by
      refine .of_norm_bounded ((summable_nat_add_iff 1).2
        (summable_geometric_of_lt_one (abs_nonneg w) hw)) fun k ↦ ?_
      have h1 : (1 : ℝ) ≤ 2 * (k + 1) := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg (ha _).1, Real.norm_eq_abs w,
        Real.norm_of_nonneg (zero_le_one.trans h1)]
      exact (div_le_self (mul_nonneg (ha _).1 (pow_nonneg (abs_nonneg w) _)) h1).trans
        (mul_le_of_le_one_left (pow_nonneg (abs_nonneg w) _) (ha _).2)
    have hsummd : Summable fun k : ℕ ↦ (a (k + 1) - b (k + 1)) / (2 * (k + 1)) * w ^ k :=
      .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg w) hw) fun k ↦ by
        rw [norm_mul, norm_pow, Real.norm_eq_abs w]
        exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg w) _) (hbd k)
    refine hsummd.hasSum_iff.2 ((mul_eq_zero.1 ?_).resolve_left hw0)
    rw [← tsum_mul_left]
    have h1 := (hsumm a ha).tsum_sub (hsumm b hb)
    rw [heq, sub_self] at h1
    exact (tsum_congr fun k ↦ by rw [pow_succ']; ring).trans h1
  have := congrFun h0 k
  rw [Pi.zero_apply, div_eq_zero_iff, sub_eq_zero] at this
  exact this.resolve_right (by positivity)

/-- The moments of order `≥ 1` are determined by the values of the series on `(0, 1)`. -/
theorem eq_of_forall_tsum_moment_series_eq {b : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ k, b k ∈ Set.Icc (0 : ℝ) 1) (h : ∀ w ∈ Set.Ioo (0 : ℝ) 1, S[a, w] = S[b, w])
    (k : ℕ) : a (k + 1) = b (k + 1) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  refine eq_of_frequently_tsum_moment_series_eq ha hb (w₀ := 1 / 2)
    (by norm_num [abs_of_pos]) (Eventually.frequently ?_) k
  exact nhdsWithin_le_nhds (mem_of_superset hmem h)

/-- If `c n - S (m n) w` converges for every `w ∈ (0, 1]`, then the constants converge: the
series is small for small `w`, uniformly in `n`. -/
private lemma exists_tendsto_of_tendsto_sub [l.NeBot] {c : α → ℝ} {q : ℝ → ℝ}
    (hm : ∀ n k, m n k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ n N, 0 < N → ∀ M,
      ∑ k ∈ range M, m n (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    (hq : ∀ w ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun n ↦ c n - S[m n, w]) l (𝓝 (q w))) :
    ∃ c₀, Tendsto c l (𝓝 c₀) := by
  refine cauchy_map_iff_exists_tendsto.1
    (Metric.cauchy_iff.2 ⟨NeBot.map ‹_› c, fun ε hε ↦ ?_⟩)
  obtain ⟨w, hwε, hw⟩ : ∃ w : ℝ, w < ε / 6 ∧ w ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨min (ε / 12) 1, (min_le_left _ _).trans_lt (by linarith),
      lt_min (by positivity) one_pos, min_le_right _ _⟩
  have hnear := Metric.tendsto_nhds.1 (hq w hw) (ε / 4) (by positivity)
  refine ⟨c '' {n | dist (c n - S[m n, w]) (q w) < ε / 4}, image_mem_map hnear, ?_⟩
  rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
  have hbound (n : α) : |S[m n, w]| ≤ 3 / 2 * w :=
    tsum_moment_series_le (hm n) (htail n) ⟨hw.1.le, hw.2⟩
  have h1 := abs_le.1 (hbound n)
  have h2 := abs_le.1 (hbound n')
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ Set.mem_ofPred.1 hn)
  have h4 := abs_lt.1 (Real.dist_eq _ _ ▸ Set.mem_ofPred.1 hn')
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **Convergence of the constants and the moments.** Let `mₖ(n) ∈ [0, 1]` with `m₀(n) = 1`
satisfy the tail bound, and let `c n - S (m n) w` converge to `q w` for every `w ∈ (0, 1]`. Then
`c n` and every `mₖ(n)` converge, and `q w = c - S μ w`. -/
theorem exists_tendsto_of_tendsto_sub_tsum_moments [l.NeBot]
    {c : α → ℝ} {q : ℝ → ℝ} (hm : ∀ n k, m n k ∈ Set.Icc (0 : ℝ) 1)
    (hm0 : ∀ᶠ n in l, m n 0 = 1)
    (htail : ∀ n N, 0 < N → ∀ M,
      ∑ k ∈ range M, m n (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N))
    (hq : ∀ w ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun n ↦ c n - S[m n, w]) l (𝓝 (q w))) :
    ∃ (c₀ : ℝ) (μ : ℕ → ℝ), Tendsto c l (𝓝 c₀) ∧ Tendsto m l (𝓝 μ) ∧
      ∀ w ∈ Set.Ioc (0 : ℝ) 1, q w = c₀ - S[μ, w] := by
  obtain ⟨c₀, hc₀⟩ := exists_tendsto_of_tendsto_sub hm htail hq
  -- Along an ultrafilter on which the moments converge, the limit identifies their series.
  have hlim (y : ℕ → ℝ) (U : Ultrafilter α) (hU : (U : Filter α) ≤ l)
      (hy : Tendsto m (U : Filter α) (𝓝 y)) (w : ℝ) (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
      q w = c₀ - S[y, w] :=
    tendsto_nhds_unique ((hq w hw).mono_left hU) ((hc₀.mono_left hU).sub
      (tendsto_tsum_moment_series hm htail hy ⟨hw.1.le, hw.2⟩))
  have hK : IsCompact (Set.univ.pi fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmK : ∀ᶠ n in l, m n ∈ Set.univ.pi fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun n k _ ↦ hm n k
  obtain ⟨μ, -, hμ⟩ := hK.exists_mapClusterPt (le_principal_iff.2 hmK : map m l ≤ _)
  obtain ⟨U, hU, hUμ⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  have hmem (y : ℕ → ℝ) (U : Ultrafilter α) (hy : Tendsto m (U : Filter α) (𝓝 y)) (k : ℕ) :
      y k ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.1 hy k) (Eventually.of_forall fun n ↦ hm n k)
  have hzero (y : ℕ → ℝ) (U : Ultrafilter α) (hU : (U : Filter α) ≤ l)
      (hy : Tendsto m (U : Filter α) (𝓝 y)) : y 0 = 1 :=
    tendsto_nhds_unique (tendsto_pi_nhds.1 hy 0)
      (tendsto_const_nhds.congr' ((hm0.filter_mono hU).mono fun n hn ↦ hn.symm))
  refine ⟨c₀, μ, hc₀, hK.tendsto_nhds_of_unique_mapClusterPt hmK fun y _ hy ↦ ?_,
    hlim μ U hU hUμ⟩
  obtain ⟨U', hU', hU'y⟩ := mapClusterPt_iff_ultrafilter.1 hy
  have hsucc := eq_of_forall_tsum_moment_series_eq (hmem y U' hU'y) (hmem μ U hUμ)
    fun w hw ↦ by
      have hw' : w ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw.1, hw.2.le⟩
      exact sub_right_injective ((hlim y U' hU' hU'y w hw').symm.trans (hlim μ U hU hUμ w hw'))
  funext k
  cases k with
  | zero => rw [hzero y U' hU' hU'y, hzero μ U hU hUμ]
  | succ k => exact hsucc k

/-- The series differentiates term by term inside `(-1, 1)`. -/
theorem hasDerivAt_moment_series {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) {w : ℝ}
    (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun w ↦ ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1)))
      (∑' k : ℕ, a (k + 1) * w ^ k / 2) w := by
  obtain ⟨r, hwr, hr1⟩ := exists_between (abs_lt.2 hw)
  have hr0 : 0 < r := (abs_nonneg w).trans_lt hwr
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) (y₀ := 0)
    (g := fun k y ↦ a (k + 1) * y ^ (k + 1) / (2 * ((k : ℝ) + 1)))
    (g' := fun k y ↦ a (k + 1) * y ^ k / 2) (u := fun k ↦ r ^ k)
    (summable_geometric_of_lt_one hr0.le hr1) isOpen_Ioo
    isPreconnected_Ioo (fun k y _ ↦ ?_) (fun k y hy ↦ ?_) ⟨neg_lt_zero.2 hr0, hr0⟩
    ?_ (abs_lt.1 hwr)
  · refine (((hasDerivAt_pow (k + 1) y).const_mul (a (k + 1))).div_const _).congr_deriv ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (ha _).1, abs_two]
    refine (div_le_self (mul_nonneg (ha _).1 (pow_nonneg (abs_nonneg _) _)) one_le_two).trans ?_
    exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _) (ha _).2).trans
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.2 hy).le _)
  · exact summable_zero.congr fun k ↦ by simp

/-- **The series converges at `w = 1`** as soon as its terms of order at least `2` are bounded
uniformly for `w < 1`. -/
theorem summable_moment_series_one {C : ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1)
    (htail : ∀ w ∈ Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, a (k + 2) * w ^ (k + 2) / (2 * (k + 2)) ≤ C) :
    Summable fun k : ℕ ↦ a (k + 1) / (2 * (k + 1)) := by
  refine summable_of_sum_range_le (c := 1 / 2 + C)
    (fun k ↦ div_nonneg (ha _).1 (by positivity)) fun m ↦ ?_
  have hlim : Tendsto (fun w : ℝ ↦ ∑ k ∈ range m, a (k + 1) * w ^ (k + 1) / (2 * (k + 1)))
      (𝓝[<] 1) (𝓝 (∑ k ∈ range m, a (k + 1) / (2 * (k + 1)))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    refine (Continuous.tendsto' (by fun_prop) 1 _ ?_)
    simp
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
  have hw' : w ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hw
  have hs : Summable fun k : ℕ ↦ a (k + 1) * w ^ (k + 1) / (2 * (k + 1)) := by
    refine .of_nonneg_of_le (term_nonneg ha hw') (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hw.1.le hw.2).comp_injective (add_left_injective 1))
    refine (div_le_self (mul_nonneg (ha _).1 (pow_nonneg hw.1.le _)) ?_).trans
      (mul_le_of_le_one_left (pow_nonneg hw.1.le _) (ha _).2)
    exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
  refine (hs.sum_le_tsum _ fun k _ ↦ term_nonneg ha hw' k).trans ?_
  rw [hs.tsum_eq_zero_add]
  refine add_le_add ?_ (le_of_eq_of_le (tsum_congr fun k ↦ ?_) (htail w hw))
  · simpa using div_le_div_of_nonneg_right ((mul_le_of_le_one_left hw.1.le (ha
      1).2).trans hw.2.le) zero_le_two
  · push_cast
    ring_nf

end MomentSeries

open MeasureTheory Finset Filter in
/-- The averages of the powers of numbers in `[0, 1]` are completely monotone. -/
theorem TauCeti.isCompletelyMonotoneSeq_sum_pow_div {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.IsCompletelyMonotoneSeq fun k ↦ (∑ i, x i ^ k) / c := by
  refine TauCeti.isCompletelyMonotoneSeq_iff.2 fun n k ↦ ?_
  have h : ∑ j ∈ range (n + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) * ((∑ i, x i ^ (k + j)) / c) =
      (∑ i, x i ^ k * (1 - x i) ^ n) / c := by
    simp only [sub_eq_neg_add (1 : ℝ), add_pow, one_pow, mul_one, mul_sum, mul_div_assoc', sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow, pow_add]
    ring
  rw [h]
  exact div_nonneg (sum_nonneg fun i _ ↦
    mul_nonneg (pow_nonneg (hx i).1 _) (pow_nonneg (sub_nonneg.2 (hx i).2) _)) hc

open Finset Filter Topology in
/-- Pointwise limits of completely monotone sequences are completely monotone. -/
theorem TauCeti.IsCompletelyMonotoneSeq.of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {m : α → ℕ → ℝ} {μ : ℕ → ℝ} (hm : ∀ a, TauCeti.IsCompletelyMonotoneSeq (m a))
    (h : ∀ k, Tendsto (fun a ↦ m a k) l (𝓝 (μ k))) : TauCeti.IsCompletelyMonotoneSeq μ :=
  TauCeti.isCompletelyMonotoneSeq_iff.2 fun n k ↦
    ge_of_tendsto' (tendsto_finsetSum _ fun j _ ↦ (h (k + j)).const_mul _)
      fun a ↦ TauCeti.isCompletelyMonotoneSeq_iff.1 (hm a) n k

open MeasureTheory Real in
/-- The moment series of a finite measure on `[0, 1]` is an average of logarithms. -/
theorem tsum_integral_pow_series_eq_neg_integral_log {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 1) {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) :
    ∑' k : ℕ, (∫ t, t ^ (k + 1) ∂ν) * w ^ (k + 1) / (2 * (k + 1)) =
      -(∫ t, log (1 - w * t) ∂ν) / 2 := by
  have h : HasSum (fun k : ℕ ↦ ∫ t, (w * t) ^ (k + 1) / (k + 1) ∂ν)
      (∫ t, -log (1 - w * t) ∂ν) := by
    refine hasSum_integral_of_dominated_convergence (fun k _ ↦ w ^ (k + 1))
      (fun k ↦ (by fun_prop : Measurable fun t : ℝ ↦ (w * t) ^ (k + 1) / (k + 1))
        |>.aestronglyMeasurable) (fun k ↦ hν.mono fun t ht ↦ ?_)
      (ae_of_all _ fun _ ↦ (summable_nat_add_iff 1).2
        (summable_geometric_of_lt_one hw.1 hw.2)) (integrable_const _) (hν.mono fun t ht ↦ ?_)
    · have h0 : 0 ≤ w * t := mul_nonneg hw.1 ht.1
      rw [Real.norm_of_nonneg (by positivity)]
      refine (div_le_self (pow_nonneg h0 _) (le_add_of_nonneg_left (Nat.cast_nonneg k))).trans ?_
      exact pow_le_pow_left₀ h0 (mul_le_of_le_one_right hw.1 ht.2) _
    · refine hasSum_pow_div_log_of_abs_lt_one ?_
      rw [abs_of_nonneg (mul_nonneg hw.1 ht.1)]
      exact (mul_le_of_le_one_right hw.1 ht.2).trans_lt hw.2
  rw [← integral_neg, ← (h.div_const 2).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [mul_pow, integral_div, integral_const_mul]
  field_simp

