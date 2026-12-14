/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# The interpolation of Proposition 5.5.1

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.71)--(5.72).

* `SpinGlasses.interpFieldEnergy`: the energy `(1 - s)(V_{Jᶜ} + ∑_{j ∈ J} γ(Y_j)) + s V` whose
  exponential is `𝓔(s)` of (5.71) times the deleted weight. It is linear in `s`, so the existing
  cavity API accepts it, and the speed `E_s'` does not depend on `s`;
* `SpinGlasses.pairTripleWeight`: the product `B_v` of (5.36).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-! ### (i) The interpolating tilt (5.71) and the observable `B_v` of (5.36) -/

/-- **The interpolating field energy of (5.71).** For `s ∈ [0, 1]`,
`(1 - s) (VK[c, u, Jᶜ] + ∑_{j ∈ J} γ(Y_j)) + s · pairFieldEnergy c u`: at `s = 1` the full
V-statistics energy, at `s = 0` the deleted energy plus the decoupled `γ`-tilt. Evaluated on the
interpolated field vector at angle `π / 2` it is the exponent of `𝓔(s)` of (5.71) times the
deleted weight. -/
noncomputable def interpFieldEnergy {M : ℕ} (c : ℝ) (u : ℝ → ℝ → ℝ) (γ : ℝ → ℝ)
    (J : Finset (Fin M)) (s : ℝ) (Y : Fin M → ℝ) : ℝ :=
  (1 - s) * (c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) + ∑ j ∈ J, γ (Y j)) +
    s * pairFieldEnergy c u Y

/-- **The product `B_v` of (5.36)** at the interpolated fields `S̃_{j,v}^ℓ` of the replica state
`σ`: `w(S̃^{r₁}_{k₀}, S̃^{r₁}_{k₁}) w(S̃^{r₂}_{k₀}, S̃^{r₂}_{k₂})`. -/
noncomputable def pairTripleWeight {N M : ℕ} {R : Type*} (w : ℝ → ℝ → ℝ) (J : Finset (Fin M))
    (t q s : ℝ) (k₀ k₁ k₂ : Fin M) (r₁ r₂ : R) (p : SmartPathDisorder N M × (Fin M → ℝ))
    (σ : R → SmartPathState N M × (Fin M → ℝ)) : ℝ :=
  w (cavityFieldVec J t q s p.1 p.2 (σ r₁) k₀) (cavityFieldVec J t q s p.1 p.2 (σ r₁) k₁) *
    w (cavityFieldVec J t q s p.1 p.2 (σ r₂) k₀) (cavityFieldVec J t q s p.1 p.2 (σ r₂) k₂)

section Interp

variable {M : ℕ} {c : ℝ} {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {J : Finset (Fin M)}

/-- At `s = 1` the interpolating energy is the full V-statistics energy: `ψ(1)` of (5.72). -/
theorem interpFieldEnergy_one : interpFieldEnergy c u γ J 1 = pairFieldEnergy c u := by
  funext Y
  simp [interpFieldEnergy]

/-- At `s = 0` the interpolating energy is the deleted energy plus the decoupled tilt `∑ γ(Y_j)`:
the exponent of `exp(∑ γ(θ_j^ℓ))` of `𝓔(0)`. -/
theorem interpFieldEnergy_zero (Y : Fin M → ℝ) :
    interpFieldEnergy c u γ J 0 Y =
      c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) + ∑ j ∈ J, γ (Y j) := by
  simp [interpFieldEnergy]

end Interp

end SpinGlasses
