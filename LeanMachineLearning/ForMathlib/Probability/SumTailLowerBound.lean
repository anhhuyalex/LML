/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MaximumLowerBound

/-!
# A lower bound for the tail of a normalized sum

Let `X k` be independent with the same law, mean zero and variance one. An upper bound for the
normalized sum `n ^ (-1/2) ∑ k < n, X k` with the failure probability `δ` must be at least of the
order `√(2 log (1 / δ))`: for every `c < √2` and every constant `K`, the sum exceeds
`K + c √(log (1 / δ))` with a probability of more than `2 δ`, if `δ` is small and `n` is large.

So the constant in front of the variance term of a Bernstein or Bousquet inequality cannot be
smaller than `√2`, whatever the constants of the other terms are. Boucheron, Lugosi and Massart
state Theorem 13.19 with the constant `1`. This is false: take two parameters, the functions `0` and
`X`, with `L = 0` and the constant functions `ρ = ψ = 1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.19.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- **A lower bound for the tail of a normalized sum.** Let `X k` be independent with the same law,
mean zero and variance one, and let `c < √2`. For large `N` and all `n` that are large depending on
`N`, the normalized sum exceeds `K + c √(log N)` with a probability of more than `2 / N`. -/
theorem eventually_eventually_two_div_lt_measureReal_inv_sqrt_mul_sum (h0 : P[X 0] = 0)
    (h1 : P[X 0 ^ 2] = 1) (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (K : ℝ) {c : ℝ} (hc : c < √2) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      2 / (N : ℝ) < P.real {ω | K + c * √(Real.log N) < (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω} := by
  obtain ⟨d, hcd, hd2⟩ := exists_between (max_lt hc (Real.sqrt_pos.2 two_pos))
  have hd0 : 0 < d := (le_max_right _ _).trans_lt hcd
  have hd : d ^ 2 / 2 < 1 := by
    have := (Real.lt_sqrt hd0.le).1 hd2
    linarith
  obtain ⟨a, had, ha1⟩ := exists_between hd
  have hlog : Tendsto (fun N : ℕ ↦ √(Real.log N)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.2 ha1)).comp tendsto_natCast_atTop_atTop
  have hcd' : 0 < d - c := sub_pos.2 ((le_max_left _ _).trans_lt hcd)
  filter_upwards [eventually_rpow_neg_le_measureReal_gaussianReal_Ici hd0 had,
    (hlog.const_mul_atTop hcd').eventually_gt_atTop K, hpow.eventually_gt_atTop 2,
    eventually_gt_atTop 0] with N hN hK hN2 hN0
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h2 : 2 / (N : ℝ) < (gaussianReal 0 1).real (Ioi (K + c * √(Real.log N))) := by
    refine lt_of_lt_of_le ?_ (hN.trans (measureReal_mono fun x hx ↦ ?_))
    · rw [div_lt_iff₀ hN0', ← Real.rpow_add_one hN0'.ne', neg_add_eq_sub]
      exact hN2
    · exact lt_of_lt_of_le (by linarith) (mem_Ici.1 hx)
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendstoInDistribution_inv_sqrt_mul_sum (P' := gaussianReal 0 1) .id h0 h1 hindep
      hident).tendsto (isOpen_Ioi (a := K + c * √(Real.log N)))
  have h3 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).2 h2
  have hm (n : ℕ) : AEMeasurable (fun ω ↦ (√n)⁻¹ * ∑ k ∈ Finset.range n, X k ω) P :=
    .const_mul (Finset.aemeasurable_fun_sum _ fun _ _ ↦ (hident _).aemeasurable_fst) _
  simp only [Measure.map_id, Measure.coe_toProbabilityMeasure] at hlim
  filter_upwards [eventually_lt_of_lt_liminf (h3.trans_le hlim)] with n hn
  rw [Measure.map_apply_of_aemeasurable (hm n) measurableSet_Ioi] at hn
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).1 hn

end ProbabilityTheory
