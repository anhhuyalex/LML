/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PiHitting
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The random subcube model: when is a configuration a solution?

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
  rw [rpow_def_of_pos two_pos, ← exp_log (pow_pos hq N), log_pow, ← exp_add,
    log_mul two_ne_zero hq.ne']
  ring_nf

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

end RandomSubcube
