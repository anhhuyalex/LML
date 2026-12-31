/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinomialEntropy
import LeanMachineLearning.ForMathlib.Probability.PiHitting
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The random subcube model: solutions and complexity

The solution space is the union of `⌊2 ^ ((1 - α) N)⌋` random subcubes of `{0, 1} ^ N`, each
given by `N` i.i.d. symbols. A given configuration lies in one subcube with probability `q ^ N`,
where `q` is the probability that a symbol is compatible with a given bit. In
Krzakala–Zdeborová, Exercise 14.1, a symbol freezes the bit to `0` or to `1` with probability
`p / 2` each and leaves it free otherwise, so `q = 1 - p / 2`.

A given configuration is a solution with high probability if `α < log₂ (2 q)`, and with
vanishing probability if `α > log₂ (2 q)`. The symbols may have any law `ν`; the sets `B N i` of
symbols compatible with the configuration only need probability `q`.

## Main results

* `RandomSubcube.tendsto_measureReal_exists_mem`,
  `RandomSubcube.tendsto_measureReal_forall_notMem`: the two sides of the threshold
  `α_d = log₂ (2 q)`.
* `RandomSubcube.tendsto_measureReal_log_cluster_count`,
  `RandomSubcube.tendsto_measureReal_exists_cluster`: the number of subcubes with a fraction `s`
  of free variables is `exp (N σ(s))` if `σ(s) > 0` and zero if `σ(s) < 0`, where
  `σ(s) = (1 - α) log 2 + binEntropy s + s log r + (1 - s) log (1 - r)` and `r` is the probability
  that a variable is free.
* `RandomSubcube.complexity_add_le`, `RandomSubcube.complexity_add_eq`,
  `RandomSubcube.zero_le_complexity_iff`: the maximum of `σ(s) + s log 2`, and the condensation
  threshold.
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped Topology

namespace RandomSubcube

variable {α q : ℝ} {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
  {B : ∀ N : ℕ, Fin N → Set S}

/-- The probability that a random subcube of dimension `N` contains a given configuration. -/
theorem measureReal_univ_pi {N : ℕ} (hν : ∀ i, ν.real (B N i) = q) :
    (Measure.pi fun _ : Fin N => ν).real (Set.univ.pi (B N)) = q ^ N := by
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, hν, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The expected number of subcubes through a configuration is, on the exponential scale,
`exp (N (log (2 q) - α log 2))`. -/
private theorem two_rpow_mul_pow (hq : 0 < q) (N : ℕ) :
    (2 : ℝ) ^ ((1 - α) * N) * q ^ N = exp ((log (2 * q) - α * log 2) * N) := by
  have hpow : q ^ N = exp (N * log q) := by rw [exp_natCast_mul, exp_log hq]
  rw [rpow_def_of_pos two_pos, hpow, ← exp_add, log_mul two_ne_zero hq.ne']
  ring_nf

/-- `log ⌊2 ^ (c N)⌋ / N → c log 2` for `c > 0`. -/
private theorem tendsto_log_floor_two_rpow_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => log (⌊(2 : ℝ) ^ (c * N)⌋₊ : ℝ) / N) atTop (𝓝 (c * log 2)) := by
  have hx : Tendsto (fun N : ℕ => (2 : ℝ) ^ (c * N)) atTop atTop := by
    simp only [rpow_def_of_pos two_pos]
    exact tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).const_mul_atTop
      (log_pos one_lt_two))
  have hratio := (tendsto_nat_floor_div_atTop (R := ℝ)).comp hx
  have h := ((continuousAt_log one_ne_zero).tendsto.comp hratio).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.add_const (c * log 2)
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop 0, hx.eventually_ge_atTop 1] with N hN h1
  have hf : (⌊(2 : ℝ) ^ (c * N)⌋₊ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.floor_pos.2 h1).ne'
  have hp : (0 : ℝ) < 2 ^ (c * N) := rpow_pos_of_pos two_pos _
  simp only [Function.comp_apply]
  rw [log_div hf hp.ne', log_rpow two_pos]
  field_simp
  ring

/-- **Above the threshold** a given configuration is not a solution, with high probability. -/
theorem tendsto_measureReal_exists_mem (hν : ∀ N i, ν.real (B N i) = q) (hq : 0 < q)
    (hα : logb 2 (2 * q) < α) :
    Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin ⌊(2 : ℝ) ^ ((1 - α) * N)⌋₊ => Measure.pi fun _ : Fin N => ν).real
        {C | ∃ a, C a ∈ Set.univ.pi (B N)}) atTop (𝓝 0) := by
  have hc : log (2 * q) - α * log 2 < 0 :=
    sub_neg.2 ((div_lt_iff₀ (log_pos one_lt_two)).1 hα)
  refine tendsto_measureReal_pi_exists_mem (μ := fun N _ => Measure.pi fun _ : Fin N => ν) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    measureReal_univ_pi (hν _)]
  refine squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le N)) (fun N => ?_)
    (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc))
  rw [Function.comp_apply, ← two_rpow_mul_pow hq]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg zero_le_two _))
    (pow_nonneg hq.le N)

/-- **Below the threshold** a given configuration is a solution, with high probability. -/
theorem tendsto_measureReal_forall_notMem (hB : ∀ N i, MeasurableSet (B N i))
    (hν : ∀ N i, ν.real (B N i) = q) (hq : 0 < q) (hq1 : q ≤ 1) (hα : α < logb 2 (2 * q)) :
    Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin ⌊(2 : ℝ) ^ ((1 - α) * N)⌋₊ => Measure.pi fun _ : Fin N => ν).real
        {C | ∀ a, C a ∉ Set.univ.pi (B N)}) atTop (𝓝 0) := by
  have hc : 0 < log (2 * q) - α * log 2 :=
    sub_pos.2 ((lt_div_iff₀ (log_pos one_lt_two)).1 hα)
  refine tendsto_measureReal_pi_forall_notMem (μ := fun N _ => Measure.pi fun _ : Fin N => ν)
    (fun N _ => MeasurableSet.univ_pi (hB N)) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    measureReal_univ_pi (hν _)]
  refine tendsto_atTop_mono (fun N => ?_) (tendsto_atTop_add_const_right atTop (-1)
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)))
  rw [Function.comp_apply, ← two_rpow_mul_pow hq]
  have hfl := (Nat.sub_one_lt_floor ((2 : ℝ) ^ ((1 - α) * N))).le
  have h1 : q ^ N ≤ 1 := pow_le_one₀ hq.le hq1
  have h2 := mul_le_mul_of_nonneg_right hfl (pow_nonneg hq.le N)
  linear_combination h2 + h1

section Complexity

variable {r s : ℝ} {F : Set S} {k : ℕ → ℕ}

/-- The exponential growth rate of the probability that a subcube has `k N ≈ s N` free
variables. -/
private theorem tendsto_log_binomial_prob (hr0 : 0 < r) (hr1 : r < 1) (hk : ∀ N, k N ≤ N)
    (hs : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 s)) :
    Tendsto (fun N : ℕ => log ((N.choose (k N) : ℝ) * r ^ k N * (1 - r) ^ (N - k N)) / N) atTop
      (𝓝 (binEntropy s + s * log r + (1 - s) * log (1 - r))) := by
  have h := ((Nat.tendsto_log_choose_div (N := fun N => N) tendsto_id hk hs).add
    (hs.mul_const (log r))).add ((hs.const_sub 1).mul_const (log (1 - r)))
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hc : (N.choose (k N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (hk N)).ne'
  have h1 : (1 - r) ≠ 0 := (sub_pos.2 hr1).ne'
  simp only [log_mul (mul_ne_zero hc (pow_ne_zero _ hr0.ne')) (pow_ne_zero _ h1),
    log_mul hc (pow_ne_zero _ hr0.ne'), log_pow, Nat.cast_sub (hk N)]
  field_simp

/-- **No cluster of this size**: if `σ(s) < 0`, then with high probability no subcube has
`k N ≈ s N` free variables. -/
theorem tendsto_measureReal_exists_cluster (hF : MeasurableSet F) (hνF : ν.real F = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hk : ∀ N, k N ≤ N)
    (hs : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 s))
    (hσ : (1 - α) * log 2 + binEntropy s + s * log r + (1 - s) * log (1 - r) < 0) :
    Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin ⌊(2 : ℝ) ^ ((1 - α) * N)⌋₊ => Measure.pi fun _ : Fin N => ν).real
        {C | ∃ a, {i | C a i ∈ F}.ncard = k N}) atTop (𝓝 0) := by
  set q : ℕ → ℝ := fun N => (N.choose (k N) : ℝ) * r ^ k N * (1 - r) ^ (N - k N)
  have hq (N : ℕ) : 0 < q N := mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos (hk N)))
    (pow_pos hr0 _)) (pow_pos (sub_pos.2 hr1) _)
  refine tendsto_measureReal_pi_exists_mem (μ := fun N _ => Measure.pi fun _ : Fin N => ν)
    (A := fun N _ => {c : Fin N → S | {i | c i ∈ F}.ncard = k N}) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    measureReal_pi_ncard_mem_eq ν hF, hνF]
  have hexp : Tendsto (fun N : ℕ => (N : ℝ) * ((1 - α) * log 2 + log (q N) / N)) atTop atBot := by
    refine tendsto_natCast_atTop_atTop.atTop_mul_neg hσ ?_
    have h := (tendsto_log_binomial_prob hr0 hr1 hk hs).const_add ((1 - α) * log 2)
    simpa only [add_assoc] using h
  refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (Nat.cast_nonneg _) (hq N).le)
    ?_ (tendsto_exp_atBot.comp hexp)
  filter_upwards [eventually_ne_atTop 0] with N hN
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (rpow_nonneg zero_le_two _)) (hq N).le).trans_eq
    ?_
  have hsplit (a b : ℝ) : (N : ℝ) * (a + b / N) = N * a + b := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    field_simp
  rw [Function.comp_apply, hsplit, exp_add, exp_log (hq N)]
  refine congrArg (· * _) ((rpow_def_of_pos two_pos _).trans ?_)
  ring_nf

/-- **The complexity** (Krzakala–Zdeborová, Exercise 14.1(c)): if `σ(s) > 0`, the number of
subcubes with `k N ≈ s N` free variables is `exp (N (σ(s) + o(1)))` in probability. In the notes
`r = 1 - p` and `Σ(s) = σ(s) / log 2`. -/
theorem tendsto_measureReal_log_cluster_count (hF : MeasurableSet F) (hνF : ν.real F = r)
    (hr0 : 0 < r) (hr1 : r < 1) (hk : ∀ N, k N ≤ N) (hs01 : s ∈ Set.Icc (0 : ℝ) 1)
    (hs : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 s))
    (hσ : 0 < (1 - α) * log 2 + binEntropy s + s * log r + (1 - s) * log (1 - r)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin ⌊(2 : ℝ) ^ ((1 - α) * N)⌋₊ => Measure.pi fun _ : Fin N => ν).real
        {C | ε ≤ |log ({a | {i | C a i ∈ F}.ncard = k N}.ncard) / N -
          ((1 - α) * log 2 + binEntropy s + s * log r + (1 - s) * log (1 - r))|}) atTop (𝓝 0) := by
  have hα : 0 < 1 - α := by
    have h := binEntropy_add_mul_log_add_le_log_add hr0 (sub_pos.2 hr1) hs01
    rw [add_sub_cancel, log_one] at h
    exact pos_of_mul_pos_left (show 0 < (1 - α) * log 2 by linarith) (log_nonneg one_le_two)
  refine tendsto_measureReal_pi_log_ncard_div (μ := fun N _ => Measure.pi fun _ : Fin N => ν)
    (A := fun N _ => {c : Fin N → S | {i | c i ∈ F}.ncard = k N})
    (fun N _ => measurableSet_ncard_mem_eq hF _) tendsto_natCast_atTop_atTop hσ ?_ hε
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    measureReal_pi_ncard_mem_eq ν hF, hνF]
  have h := (tendsto_log_floor_two_rpow_div hα).add (tendsto_log_binomial_prob hr0 hr1 hk hs)
  simp only [← add_assoc] at h
  refine h.congr' ?_
  have hM : ∀ᶠ N : ℕ in atTop, (⌊(2 : ℝ) ^ ((1 - α) * N)⌋₊ : ℝ) ≠ 0 := by
    filter_upwards with N
    refine Nat.cast_ne_zero.2 (Nat.floor_pos.2 (one_le_rpow one_le_two ?_)).ne'
    exact mul_nonneg hα.le (Nat.cast_nonneg _)
  filter_upwards [hM] with N hN
  have hq : (N.choose (k N) : ℝ) * r ^ k N * (1 - r) ^ (N - k N) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos (hk N)).ne')
      (pow_ne_zero _ hr0.ne')) (pow_ne_zero _ (sub_pos.2 hr1).ne')
  rw [log_mul hN hq, add_div]

/-- **The total entropy:** `σ(s) + s log 2 ≤ (1 - α) log 2 + log (1 + r)`. -/
theorem complexity_add_le (hr0 : 0 < r) (hr1 : r < 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - α) * log 2 + binEntropy s + s * log r + (1 - s) * log (1 - r) + s * log 2 ≤
      (1 - α) * log 2 + log (1 + r) := by
  have h := binEntropy_add_mul_log_add_le_log_add (mul_pos two_pos hr0) (sub_pos.2 hr1) hs
  rw [log_mul two_ne_zero hr0.ne', show 2 * r + (1 - r) = 1 + r by ring] at h
  linear_combination h

/-- The total entropy is attained at `s = 2 r / (1 + r)`. -/
theorem complexity_add_eq (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - α) * log 2 + binEntropy (2 * r / (1 + r)) + 2 * r / (1 + r) * log r +
        (1 - 2 * r / (1 + r)) * log (1 - r) + 2 * r / (1 + r) * log 2 =
      (1 - α) * log 2 + log (1 + r) := by
  have h := binEntropy_div_add_add_mul_log (mul_pos two_pos hr0) (sub_pos.2 hr1)
  rw [log_mul two_ne_zero hr0.ne', show 2 * r + (1 - r) = 1 + r by ring] at h
  linear_combination h

/-- **The condensation threshold** `α_c = (1 - r) / (1 + r) + log₂ (1 + r)`: the complexity at the
maximiser of the total entropy is nonnegative exactly when `α ≤ α_c`. -/
theorem zero_le_complexity_iff (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ (1 - α) * log 2 + binEntropy (2 * r / (1 + r)) + 2 * r / (1 + r) * log r +
        (1 - 2 * r / (1 + r)) * log (1 - r) ↔
      α ≤ (1 - r) / (1 + r) + logb 2 (1 + r) := by
  have h2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  have hr : (1 + r) ≠ 0 := by positivity
  have key : (1 - α) * log 2 + binEntropy (2 * r / (1 + r)) + 2 * r / (1 + r) * log r +
      (1 - 2 * r / (1 + r)) * log (1 - r) =
      ((1 - r) / (1 + r) + logb 2 (1 + r) - α) * log 2 := by
    have h := complexity_add_eq (α := α) hr0 hr1
    rw [logb]
    field_simp at h ⊢
    linear_combination h
  rw [key, mul_nonneg_iff_of_pos_right h2, sub_nonneg]

end Complexity

end RandomSubcube
