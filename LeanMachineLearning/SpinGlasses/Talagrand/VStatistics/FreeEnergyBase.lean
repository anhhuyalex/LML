/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative

/-!
# Section 5.5, free energy: definitions and notations

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.86)--(5.90) and Proposition 5.5.6 / Theorem 5.5.8.
Convention: the repository's `N + 1` is the book's `N`; `c = 1 / (N + 1)`, `α = M / (N + 1)`.

* `SpinGlasses.fieldFixedPoint`: the fixed point `γ_{α,q}` of Lemma 5.4.2 as a function of `(α, q)`;
* the interpolating system (5.86)--(5.87) for a general field energy (`interpEnergy`,
  `interpPressure`, `interpPairProduct`, ...) is defined in
  `FieldInterpolation/InterpolatingSystem.lean`, which this file re-exports;
* the scoped notation `γ` (namespace `StdGaussianNotation`) for `gaussianReal 0 1`;
* scoped notations `pStar[N, M, u, q]` (5.89), `pFree[N, M, u]`, `Epress[u, α, q]`, `Wfun[u, α, q]`
  (5.90), `rAQ[u, α, q]`, and the decoupled and interpolating Gibbs averages `𝔼ξ⟨⟩`, `𝔼ξ₂⟨⟩`,
  `𝔼ᵢ⟨⟩`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-! ### Definitions of the free-energy objects -/

open scoped Classical in
/-- **The fixed point `γ_{α,q}` of Lemma 5.4.2 as a function** of `(α, q)`: the measurable
fixed point of the operator `U` of (5.46) with values in `[-1, 1]` if there is one, and `0`
otherwise. By `exists_tiltedFieldOperator_fixedPoint` and `eq_of_tiltedFieldOperator_fixedPoint`
there is exactly one
when `4 e⁴ α D ≤ 1`, so the value is determined there and the choice is irrelevant. -/
noncomputable def fieldFixedPoint (u : ℝ → ℝ → ℝ) (α q : ℝ) : ℝ → ℝ :=
  if h : ∃ γ : ℝ → ℝ, Measurable γ ∧ (∀ y, |γ y| ≤ 1) ∧ ∀ y, γ y = tiltedFieldOperator
      (gaussianReal 0 1) (gaussianReal 0 1) (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y
  then h.choose else 0

namespace FreeEnergyNotation

/-- `p*_{N,M}` of (5.89): `(N+1)⁻¹ E log E_ξ exp(c ∑_{k₁<k₂} u(θ_{k₁}, θ_{k₂}))`,
`θ_k = √q z_k + √(1-q) ξ_k`, `c = 1/(N+1)`, for symmetric `u` (`pairFieldEnergy` is the two-body
energy `(c/2) ∑_{k₁≠k₂}`). -/
scoped notation "pStar[" N ", " M ", " u ", " q "]" =>
  (1 / ((N : ℝ) + 1)) * ∫ z : Fin M → ℝ, Real.log (∫ ξ : Fin M → ℝ,
    Real.exp (pairFieldEnergy (1 / ((N : ℝ) + 1)) u (fun k => √q * z k + √(1 - q) * ξ k))
      ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))
    ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The free energy `p_{N,M}` of the V-statistics model (5.1)-(5.3) with `N + 1` sites:
`(N+1)⁻¹ E log ∑_σ exp((N+1)⁻¹ ∑_{k₁<k₂} u(S_{k₁}(σ), S_{k₂}(σ)))`, in the same normalization
as `GibbsOverlapVar`. -/
scoped notation "pFree[" N ", " M ", " u "]" =>
  (1 / ((N : ℝ) + 1)) * ∫ g : Fin M → Fin (N + 1) → ℝ, Real.log (∫ τ : Fin (N + 1) → ℤˣ,
    Real.exp (1 / ((N : ℝ) + 1) * ∑ p : Fin M × Fin M with (Prod.fst p) < (Prod.snd p),
      u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.fst p) i * ((τ i : ℤ) : ℝ))
        ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g (Prod.snd p) i * ((τ i : ℤ) : ℝ))) ∂Measure.count)
    ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)

/-- The integrand of (5.90) and (5.92): `E log E_ξ exp γ_{α,q}(θ)`, `γ_{α,q}` the fixed point of
Lemma 5.4.2 (`fieldFixedPoint`). -/
scoped notation "Epress[" u ", " α ", " q "]" =>
  ∫ z : ℝ, Real.log (∫ ξ : ℝ, Real.exp (fieldFixedPoint u α q (√q * z + √(1 - q) * ξ))
    ∂gaussianReal 0 1) ∂gaussianReal 0 1

/-- `W(α, q) = ∫₀^α E log E_ξ exp γ_{x,q}(θ) dx` (5.90). -/
scoped notation "Wfun[" u ", " α ", " q "]" => ∫ x in (0 : ℝ)..α, Epress[u, x, q]

/-- `r(α, q) = α r*(q, γ_{α,q})`, (5.79) and (5.67) for `γ = γ_{α,q}`. -/
scoped notation "rAQ[" u ", " α ", " q "]" => α * rStar[q, fieldFixedPoint u α q]

/-- `𝔼ξ⟨F⟩[z, ξ : κ; V, q]`: `E⟨F⟩` for the decoupled system (5.96): `z` quenched, the average
`⟨·⟩` over `ξ` against the Gaussian law tilted by `exp V(θ)`, `θ = √q z + √(1-q) ξ`. -/
scoped macro "𝔼ξ⟨" F:term "⟩[" z:ident ", " ξ:ident " : " κ:term "; " V:term ", " q:term "]" :
    term =>
  `(∫ $z:ident : $κ → ℝ, ∫ $ξ:ident : $κ → ℝ, $F
    ∂((Measure.pi fun _ : $κ => gaussianReal 0 1).tilted
      (fun ξ' : $κ → ℝ => $V (fun k => √$q * $z k + √(1 - $q) * ξ' k)))
    ∂(Measure.pi fun _ : $κ => gaussianReal 0 1))

/-- The same for two replicas `τ : Fin 2 → κ → ℝ` sharing `z` (the two-replica averages of
(5.101)). -/
scoped macro "𝔼ξ₂⟨" F:term "⟩[" z:ident ", " τ:ident " : " κ:term "; " V:term ", " q:term "]" :
    term =>
  `(∫ $z:ident : $κ → ℝ, ∫ $τ:ident : Fin 2 → $κ → ℝ, $F
    ∂(Measure.pi fun _ : Fin 2 => (Measure.pi fun _ : $κ => gaussianReal 0 1).tilted
      (fun ξ' : $κ → ℝ => $V (fun k => √$q * $z k + √(1 - $q) * ξ' k)))
    ∂(Measure.pi fun _ : $κ => gaussianReal 0 1))

end FreeEnergyNotation

namespace StdGaussianNotation

/-- The standard Gaussian law `γ = 𝒩(0, 1)` on `ℝ`, written `γ` in the free-energy files (it is a
separate scope so that files using `γ` for a function are not affected). -/
scoped notation "γ" => gaussianReal 0 1

end StdGaussianNotation

open scoped FreeEnergyNotation

end SpinGlasses
