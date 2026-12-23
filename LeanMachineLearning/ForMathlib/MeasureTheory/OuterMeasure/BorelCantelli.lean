/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost sure convergence from summable tail bounds

The Borel--Cantelli criterion for almost sure convergence.
-/

@[expose] public section

open Filter
open scoped Topology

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

end MeasureTheory
