/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The interpolating system of Talagrand's Section 5.5 for a general field energy

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.86)--(5.87), and, for the one-body energy
`V(S) = ∑_k u(S_k)`, Section 2.4 (the interpolating pressure of the perceptron model). This file
holds the model-neutral definitions of the interpolating system: it imports only
`Perceptron/SmartPathModel.lean`, no cavity or fixed-point file, so that Chapter 2 and Chapter 5
share one interpolating pressure. Convention: the repository's `N + 1` is the book's `N`.

## Main declarations

* `SpinGlasses.InterpDisorder`, `InterpState`: disorder `ω = ((g, z), z')` and state `(σ, ξ)`;
* `SpinGlasses.interpDisorderLaw`, `interpBase`: the Gaussian law of `ω` and the base law of the
  state (counting measure on spins times the Gaussian law of `ξ`);
* `SpinGlasses.interpField`: the interpolated field `S_{k,s} = √s S_k + √(1-s) θ_k` of (5.86);
* `SpinGlasses.interpEnergy`: the interpolating Hamiltonian `-H_{N,M,s}` of (5.87) for a general
  field energy `V`;
* `SpinGlasses.interpPressure`: the interpolating pressure `p_{N,M,s}`;
* `SpinGlasses.interpPairProduct`: the two-replica three-index sum `T` of (5.105);
* the scoped notation `𝔼ᵢ⟨F⟩[N, M, ω, τ; V, q, r, s]` (namespace `FreeEnergyNotation`) for the
  two-replica interpolating Gibbs average `ν_s(F)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

/-! ### Definitions of the interpolating system -/

/-- Disorder `ω = ((g, z), z')` of the interpolating system (5.86)-(5.87): the Gaussian matrix
`g`, the shared Gaussians `z_k` of `θ_k`, and the external-field Gaussians `z'_i`. -/
abbrev InterpDisorder (N M : ℕ) :=
  ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)

/-- State `(σ, ξ)` of the interpolating system: spins and the Gaussian "new spins" `ξ_k`. -/
abbrev InterpState (N M : ℕ) := (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)

/-- The i.i.d. standard Gaussian law of `ω = ((g, z), z')`. -/
noncomputable def interpDisorderLaw (N M : ℕ) : Measure (InterpDisorder N M) :=
  (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
    (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

/-- The base law of the state: counting measure on spins times the Gaussian law of `ξ`. -/
noncomputable def interpBase (N M : ℕ) : Measure (InterpState N M) :=
  (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The interpolated field `S_{k,s} = √s S_k + √(1-s) θ_k` of (5.86),
`θ_k = √q z_k + √(1-q) ξ_k`. -/
noncomputable def interpField (N M : ℕ) (q s : ℝ) (ω : InterpDisorder N M)
    (x : InterpState N M) (k : Fin M) : ℝ :=
  √s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
    √(1 - s) * (√q * ω.1.2 k + √(1 - q) * x.2 k)

/-- The interpolating Hamiltonian `-H_{N,M,s}` of (5.87), for a general two-body (field) energy
`V` in place of `(1/N) ∑_{k₁<k₂} u(S_{k₁,s}, S_{k₂,s})`:
`V(S_{·,s}) + ∑_i σ_i √(1-s) z'_i √r`. -/
noncomputable def interpEnergy (N M : ℕ) (V : (Fin M → ℝ) → ℝ) (q r s : ℝ)
    (ω : InterpDisorder N M) (x : InterpState N M) : ℝ :=
  V (interpField N M q s ω x) + ∑ i, ((x.1 i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r

/-- The interpolating pressure `p_{N,M,s} = (N+1)⁻¹ E log E_ξ ∑_σ exp(-H_{N,M,s})`. -/
noncomputable def interpPressure (N M : ℕ) (V : (Fin M → ℝ) → ℝ) (q r s : ℝ) : ℝ :=
  (1 / ((N : ℝ) + 1)) * ∫ ω, Real.log (∫ x, Real.exp (interpEnergy N M V q r s ω x)
    ∂interpBase N M) ∂interpDisorderLaw N M

/-- The three-index sum `T = c³ ∑_{k₁} ∑_{k₂≠k₁} ∑_{k₃≠k₁} w(S¹_{k₁}, S¹_{k₂}) w(S²_{k₁}, S²_{k₃})`
of two replicas (`c = 1/(N+1)`), the quantity whose average is compared to `r` in (5.105). -/
noncomputable def interpPairProduct (N M : ℕ) (w : ℝ → ℝ → ℝ) (q s : ℝ) (ω : InterpDisorder N M)
    (τ : Fin 2 → InterpState N M) : ℝ :=
  (1 / ((N : ℝ) + 1)) ^ 3 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, ∑ k₃ ∈ Finset.univ.erase k₁,
    w (interpField N M q s ω (τ 0) k₁) (interpField N M q s ω (τ 0) k₂) *
      w (interpField N M q s ω (τ 1) k₁) (interpField N M q s ω (τ 1) k₃)

namespace FreeEnergyNotation

/-- `𝔼ᵢ⟨F⟩[N, M, ω, τ; V, q, r, s]` is the book's `ν_s(F)` for the interpolating Hamiltonian (5.87):
two replicas `τ` of the state, each with the Gibbs law of `interpEnergy`, averaged over `ω`. -/
scoped macro "𝔼ᵢ⟨" F:term "⟩[" N:term ", " M:term ", " ω:ident ", " τ:ident "; " V:term ", "
    q:term ", " r:term ", " s:term "]" : term =>
  `(∫ $ω:ident, ∫ $τ:ident : Fin 2 → InterpState $N $M, $F
    ∂(Measure.pi fun _ : Fin 2 => (interpBase $N $M).tilted
      (interpEnergy $N $M $V $q $r $s $ω)) ∂interpDisorderLaw $N $M)

end FreeEnergyNotation

end SpinGlasses
