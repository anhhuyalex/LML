/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.NearCoordinateAxis
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignQuadraticTruncatedMean
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# The expected truncated penalty away from the signed basis vectors

Talagrand, Lemma 4.3.11, (4.90)--(4.92). With `R_d z = 𝔼 min d ((⟪ε, z⟫² - m²)²)` for a uniform sign
row `ε ∈ {±1}^κ`: if `z` is at distance at least `ξ m` from every `± m eₖ` and `d = ξ² m⁴`, then
`R_d z ≥ ξ² m⁴ / 10368`. The geometric alternative is `exists_norm_sub_smul_single_lt`; the
probabilistic lower bound is Lemma 4.3.12 (`min_div_le_integral_min_inner_sq_sub_sq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {κ : Type*} [Fintype κ]

/-- **Lemma 4.3.11.** If `ξ m ≤ ‖z ∓ m eₖ‖` for all `k`, `0 ≤ ξ ≤ 1`, `0 ≤ m`, then
`ξ² m⁴ / 10368 ≤ 𝔼 min (ξ² m⁴) ((⟪ε, z⟫² - m²)²)` for a uniform sign row `ε`. -/
theorem sq_mul_pow_four_div_le_integral_min_inner_sq_sub_sq [DecidableEq κ] {m ξ : ℝ} (hm : 0 ≤ m)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) {z : EuclideanSpace ℝ κ}
    (hz : ∀ k, ξ * m ≤ ‖z - m • EuclideanSpace.single k (1 : ℝ)‖ ∧
      ξ * m ≤ ‖z + m • EuclideanSpace.single k (1 : ℝ)‖) :
    ξ ^ 2 * m ^ 4 / 10368 ≤
      ∫ u : κ → ℤˣ, min (ξ ^ 2 * m ^ 4) ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
        EuclideanSpace ℝ κ), z⟫ ^ 2 - m ^ 2) ^ 2)
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) := by
  have hd : 0 ≤ ξ ^ 2 * m ^ 4 := by positivity
  have hnn : 0 ≤ ∫ u : κ → ℤˣ, min (ξ ^ 2 * m ^ 4) ((⟪(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), z⟫ ^ 2 - m ^ 2) ^ 2)
      ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) :=
    integral_nonneg fun u => le_min hd (sq_nonneg _)
  by_cases hdeg : m = 0 ∨ ξ = 0
  · have h0 : ξ ^ 2 * m ^ 4 / 10368 = 0 := by rcases hdeg with rfl | rfl <;> simp
    rwa [h0]
  push Not at hdeg
  have hm0 : 0 < m := lt_of_le_of_ne hm (Ne.symm hdeg.1)
  have hξ : 0 < ξ := lt_of_le_of_ne hξ0 (Ne.symm hdeg.2)
  refine le_trans ?_ (min_div_le_integral_min_inner_sq_sub_sq hd z (m ^ 2))
  have hbig : ξ ^ 2 * m ^ 4 / 16 < (‖z‖ ^ 2 - m ^ 2) ^ 2 + (‖z‖ ^ 4 - ∑ k, z k ^ 4) := by
    by_contra hle
    obtain ⟨k, hk⟩ := EuclideanSpace.exists_norm_sub_smul_single_lt hm0 hξ hξ1 (not_lt.1 hle)
    rcases hk with hk | hk
    · exact absurd (hz k).1 (not_le.2 hk)
    · exact absurd (hz k).2 (not_le.2 hk)
  have hmin : ξ ^ 2 * m ^ 4 / 16 ≤
      min (ξ ^ 2 * m ^ 4) ((‖z‖ ^ 2 - m ^ 2) ^ 2 + (‖z‖ ^ 4 - ∑ k, z k ^ 4)) :=
    le_min (by linarith [hd]) hbig.le
  linarith

end SpinGlasses
