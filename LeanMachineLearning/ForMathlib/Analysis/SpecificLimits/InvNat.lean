/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limits of continuous functions of `1 / n`

Many limits `n → ∞` are obtained by writing the term as `g (1 / n)` for a function `g` continuous
at `0` (a rational function of `n` divided through by its leading power).
-/

public section

open Filter Topology

/-- **Limit of a function of `1 / n`.** If `n i → ∞` along `l`, `g` is continuous at `0` with
`g 0 = L`, and `f i = g (1 / n i)` eventually along `l`, then `f i → L`. -/
theorem tendsto_of_eventually_eq_comp_one_div {ι 𝕜 X : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [ContinuousSMul ℚ≥0 𝕜] [TopologicalSpace X] {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) {g : 𝕜 → X} {L : X} (hg : ContinuousAt g 0) (hL : g 0 = L)
    {f : ι → X} (h : ∀ᶠ i in l, g (1 / n i) = f i) : Tendsto f l (𝓝 L) :=
  hL ▸ (hg.tendsto.comp (tendsto_one_div_atTop_nhds_zero_nat.comp hn)).congr' h
