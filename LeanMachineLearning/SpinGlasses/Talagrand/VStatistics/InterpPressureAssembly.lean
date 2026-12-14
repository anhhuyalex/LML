/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureOfField
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative

/-!
# The derivative of the interpolating pressure (Theorem 5.5.8)

Talagrand, *Spin Glasses* Vol. I, Section 5.5, the first paragraph of the proof of
Theorem 5.5.8: for `0 < s < 1` and `r ≥ 0`,
`∂p_{N,M,s}/∂s = I + II = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`,
with `I = -(1/2) ν_s((R₁₂ - q) T)` (Gaussian integration by parts in the field,
`FieldInterpolation/InterpolatingFieldStein.lean`), `II = -(r/2)(1 - ν_s(R₁₂))` (Gaussian
integration by parts in the external field,
`FieldInterpolation/InterpolatingExternalFieldStein.lean`) and `T` the two-replica product
`interpPairProduct`. The derivative formula itself is `hasDerivAt_interpPressure_eq`
(`FieldInterpolation/InterpolatingPressureDerivative.lean`); the formula for a general field
energy, `hasDerivAt_interpPressure_of_field`, is in
`FieldInterpolation/InterpolatingPressureOfField.lean`.

## Main declarations

* `SpinGlasses.interpPairProduct_eq`: for `V = pairFieldEnergy ((N+1)⁻¹) u` this is
  `interpPairProduct`;
* `SpinGlasses.hasDerivAt_interpPressure`: **the derivative of `s ↦ p_{N,M,s}`** for the
  two-body energy of (5.11), the regrouped form used in (5.105).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- For the two-body energy `pairFieldEnergy ((N+1)⁻¹) u`, the sum
`(N+1)⁻¹ ∑_k ∂_kV(S¹) ∂_kV(S²)` of the products of partial derivatives of the two replicas is the
three-index sum `interpPairProduct` of (5.105). -/
theorem interpPairProduct_eq (w : ℝ → ℝ → ℝ) (q s : ℝ) (ω : InterpDisorder N M)
    (τ : Fin 2 → InterpState N M) :
    interpPairProduct N M w q s ω τ = 1 / ((N : ℝ) + 1) * ∑ k : Fin M,
      pairFieldPartial (1 / ((N : ℝ) + 1)) w k (interpField N M q s ω (τ 0)) *
        pairFieldPartial (1 / ((N : ℝ) + 1)) w k (interpField N M q s ω (τ 1)) := by
  simp only [interpPairProduct, pairFieldPartial_def]
  rw [show (1 / ((N : ℝ) + 1)) ^ 3 = (1 / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) ^ 2 by ring,
    mul_assoc]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  ring

/-- **The derivative of the interpolating pressure** (Theorem 5.5.8, end of the first paragraph of
the proof). For the two-body energy `pairFieldEnergy ((N+1)⁻¹) u` of (5.11), `0 < s < 1`,
`q ∈ [0, 1]` and `r ≥ 0`,
`∂p_{N,M,s}/∂s = -(r/2)(1 - q) - (1/2) ν_s((R₁₂ - q)(T - r))`, where `ν_s` is the average
`𝔼ᵢ⟨·⟩` of two replicas and `T = interpPairProduct` is the three-index sum of (5.105). Here
`-(1/2) ν_s((R₁₂ - q) T)` comes from Gaussian integration by parts in the field and
`-(r/2)(1 - ν_s(R₁₂))` from that in the external field. No symmetry of `u` is needed: the
second partial of `u` is `w(y, x)` by `PairPotential.hasFDerivAt`. -/
theorem hasDerivAt_interpPressure {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D) (N M : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s' : ℝ => interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r s')
      (-(r / 2) * (1 - q) - 1 / 2 *
        𝔼ᵢ⟨((∑ i, (((τ 0).1 i : ℤ) : ℝ) * (((τ 1).1 i : ℤ) : ℝ)) / ((N : ℝ) + 1) - q) *
            (interpPairProduct N M w q s ω τ - r)⟩[N, M, ω, τ;
          pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s]) s := by
  have h := hasDerivAt_interpPressure_of_field (N := N)
    (hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))) hq hr hs
  simp_rw [← interpPairProduct_eq] at h
  exact h

end SpinGlasses
