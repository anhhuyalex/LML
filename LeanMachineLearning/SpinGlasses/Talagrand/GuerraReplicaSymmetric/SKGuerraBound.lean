/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPointResidual
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKSmartPathProfile
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKReplicaSymmetricBound

/-!
# Guerra's replica-symmetric upper bound for the SK free energy

This module closes Talagrand's Theorem 1.3.7: for every `q ≥ 0`,
$$p_N(\beta, h) \le \log 2 + \mathbb{E}\log\cosh(\beta z\sqrt{q} + h) +
  \frac{\beta^2}{4}(1 - q)^2.$$
It combines the free energy profile along the smart path
(`exists_sk_smart_path_profile`) with the calculus endpoint estimate
(`le_endpoint_of_trig_square_deriv`).

## Main declarations

* `SpinGlasses.sk_replica_symmetric_upper_bound`: the bound for every `q ≥ 0`.
* `SpinGlasses.existsUnique_fixedPoint_replica_symmetric_upper_bound`: for `|β| ≤ 1` or
  `h ≠ 0`, the bound at *the* solution `q` of Eq. (1.74), as the book states it.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Eq. (1.74),
  Theorem 1.3.7 and Proposition 1.3.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Guerra's replica-symmetric upper bound (Talagrand, Theorem 1.3.7).** For every `q ≥ 0`,
`p_N(β, h) ≤ log 2 + 𝔼 log cosh (β √q z + h) + β²/4 (1 - q)²`, with `z ~ 𝒩(0, 1)`. -/
theorem sk_replica_symmetric_upper_bound {N : ℕ} (hN : 0 < N) (β h q : ℝ) (hq : 0 ≤ q) :
    (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp ((Real.sqrt N)⁻¹ * β *
        (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((σ i : ℤ) : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
    Real.log 2 + ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + h)) ∂(gaussianReal 0 1) +
      β ^ 2 / 4 * (1 - q) ^ 2 := by
  obtain ⟨φ, A, h0, hpi, hderiv, hAnn, -⟩ := exists_sk_smart_path_profile hN β h q hq
  have := le_endpoint_of_trig_square_deriv φ A β q hderiv fun s _ => hAnn s
  rw [← h0]
  linarith

section Unique

/-! ### Guerra's bound at *the* solution of the self-consistency equation (Talagrand, Section 1.3)

In the book, Theorem 1.3.7 is stated for `SK(β, h) := RS(q)` where `q` is *the* solution of
Eq. (1.74); this is well defined by Proposition 1.3.8.  The theorem above and those of
`SKModel/FixedPoint.lean` quantify over an arbitrary `q` or an arbitrary solution.  For `|β| ≤ 1`
or `h ≠ 0` the uniqueness theorem `existsUnique_fixedPoint` (`SKModel/FixedPointResidual.lean`)
lets us state the book's version.
-/

open MeasureTheory ProbabilityTheory Set

/-- **Guerra's bound at the unique solution of Eq. (1.74) (Talagrand, Theorem 1.3.7 with
Proposition 1.3.8), for `|β| ≤ 1` or `h ≠ 0`.**  There is exactly one `q ∈ [0, 1]` such that
`q = 𝔼 tanh²(β √q z + h)` and `p_N(β, h) ≤ log 2 + 𝔼 log cosh (β √q z + h) + β²/4 (1 - q)²`
for all `N ≥ 1`; so `SK(β, h) := RS(q)` is well defined. -/
theorem existsUnique_fixedPoint_replica_symmetric_upper_bound {β h : ℝ}
    (hβh : |β| ≤ 1 ∨ h ≠ 0) :
    ∃! q : ℝ, (q ∈ Icc (0 : ℝ) 1 ∧
        ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q) ∧
      ∀ N : ℕ, 0 < N →
        (N : ℝ)⁻¹ * ∫ g : FinPairs N → ℝ, Real.log (∑ σ : Fin N → ℤˣ,
          Real.exp ((Real.sqrt N)⁻¹ * β *
            (∑ p : FinPairs N, g p * ((σ p.val.1 : ℤ) : ℝ) * ((σ p.val.2 : ℤ) : ℝ)) +
            h * ∑ i, ((σ i : ℤ) : ℝ)))
          ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
        Real.log 2 + ∫ x : ℝ, Real.log (Real.cosh (β * Real.sqrt q * x + h)) ∂(gaussianReal 0 1) +
          β ^ 2 / 4 * (1 - q) ^ 2 := by
  obtain ⟨q, ⟨hq, hfix⟩, hu⟩ := existsUnique_fixedPoint hβh
  exact ⟨q, ⟨⟨hq, hfix⟩, fun N hN => sk_replica_symmetric_upper_bound hN β h q hq.1⟩,
    fun r hr => hu r hr.1⟩

end Unique

end SpinGlasses
