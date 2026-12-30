/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Almost sure convergence from summable tail bounds and summable moments

A sequence of functions converges to zero almost everywhere if the measures of the sets where it is
at least `ε` are summable for every `ε > 0`, or if the integrals of the powers of its norm are
summable for one exponent.

## Main results

* `MeasureTheory.ae_tendsto_zero_of_summable_measureReal`: the criterion with tails, the lemma of
  Borel and Cantelli.
* `MeasureTheory.ae_tendsto_zero_of_lintegral_eNorm_rpow_le`: the criterion with moments.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

/-- **Almost sure convergence from summable tails:** if for every `ε > 0` the measures of
`{ε ≤ ‖X n‖}` are eventually bounded by a summable sequence, then `X n → 0` almost everywhere. -/
theorem ae_tendsto_zero_of_summable_measureReal {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {ν : Measure α} [IsFiniteMeasure ν] {X : ℕ → α → E}
    (h : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ → ℝ, Summable b ∧
      ∀ᶠ n in atTop, ν.real {x | ε ≤ ‖X n x‖} ≤ b n) :
    ∀ᵐ x ∂ν, Tendsto (fun n => X n x) atTop (𝓝 0) := by
  have htail (r : ℕ) : ∀ᵐ x ∂ν, ∀ᶠ n in atTop, ‖X n x‖ < 1 / (r + 1) := by
    obtain ⟨b, hb, hle⟩ := h (1 / (r + 1)) (by positivity)
    filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le
      hb hle] with x hx
    exact hx.mono fun n hn => not_le.1 hn
  filter_upwards [ae_all_iff.2 htail] with x hx
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  exact (hx r).mono fun n hn => hn.trans hr

/-- **Almost everywhere convergence from summable moments:** if the integrals of `‖X n‖ ^ p` are
eventually bounded by a summable sequence for one exponent `p > 0`, then `X n → 0` almost
everywhere. -/
theorem ae_tendsto_zero_of_lintegral_eNorm_rpow_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddGroup E] {ν : Measure α} {X : ℕ → α → E}
    (hX : ∀ n, AEMeasurable (fun x => ‖X n x‖ₑ) ν) {p : ℝ} (hp : 0 < p) {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ᶠ n in atTop, ∫⁻ x, ‖X n x‖ₑ ^ p ∂ν ≤ ENNReal.ofReal (b n)) :
    ∀ᵐ x ∂ν, Tendsto (fun n => X n x) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  have hs := ((summable_nat_add_iff m).2 hb).tsum_ofReal_ne_top
  filter_upwards [TauCeti.ae_tendsto_zero_of_tsum_lintegral_ne_top
    (fun n => (hX (n + m)).pow_const p) (ne_top_of_le_ne_top hs
      (tsum_le_tsum fun n => hm _ (Nat.le_add_left m n)))] with x hx
  have h1 := hx.ennrpow_const p⁻¹
  simp only [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (inv_pos.2 hp)] at h1
  exact (tendsto_add_atTop_iff_nat m).1 (tendsto_zero_iff_eNorm_tendsto_zero.2 h1)

end MeasureTheory
