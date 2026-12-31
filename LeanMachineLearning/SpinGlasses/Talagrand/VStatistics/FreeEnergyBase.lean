/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureZero
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative

/-!
# Section 5.5, free energy: definitions, notations and endpoint pressures

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.86)--(5.90) and Proposition 5.5.6 / Theorem 5.5.8.
Convention: the repository's `N + 1` is the book's `N`; `c = 1 / (N + 1)`, `α = M / (N + 1)`.

* `SpinGlasses.fieldFixedPoint`: the fixed point `γ_{α,q}` of Lemma 5.4.2 as a function of `(α, q)`;
* the interpolating system (5.86)--(5.87) for a general field energy (`interpEnergy`,
  `interpPressure`, `interpPairProduct`, ...) is defined in
  `FieldInterpolation/InterpolatingSystem.lean`, which this file re-exports;
* the scoped notation `γ` (namespace `StdGaussianNotation`) for `gaussianReal 0 1`;
* scoped notations `pStar[N, M, u, q]` (5.89), `pFree[N, M, u]`, `Epress[u, α, q]`, `Wfun[u, α, q]`
  (5.90), `rAQ[u, α, q]`, and the decoupled and interpolating Gibbs averages `𝔼ξ⟨⟩`, `𝔼ξ₂⟨⟩`,
  `𝔼ᵢ⟨⟩`;
* the values of the pressures at the endpoints: `p*_{N,0} = 0` in (5.89) (`pStar_zero`), (5.103)
  (`pStar_one`), also at a nearby density (`abs_pStar_one_sub_le`), and (5.88)
  (`interpPressure_one`, `interpPressure_zero`).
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

open scoped FreeEnergyNotation StdGaussianNotation

/-! ### Endpoint pressures -/

/-- **The endpoint `M = 0` of (5.89), `p*_{N,0} = 0`.** With no constraints, the auxiliary
pressure vanishes. -/
theorem pStar_zero (N : ℕ) (u : ℝ → ℝ → ℝ) (q : ℝ) : pStar[N, 0, u, q] = 0 := by
  simp [pairFieldEnergy_def]

/-- **Talagrand (5.103).** At `q = 1` the auxiliary field is entirely quenched. Each pair
contains two distinct Gaussian coordinates, so its expectation is against the product law.
The number of ordered distinct pairs is written as `M * (M - 1)` in `ℕ`, including `M = 0`.
Only integrability of `u` under that two-coordinate law is needed. -/
theorem pStar_one {N M : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : Integrable (Function.uncurry u) (Measure.prod γ γ)) :
    pStar[N, M, u, 1] = (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) *
      ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) := by
  let c := 1 / ((N : ℝ) + 1)
  let P := Measure.pi fun _ : Fin M => γ
  have h : pStar[N, M, u, 1] = c * ∫ z, pairFieldEnergy c u z ∂P := by
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero,
      integral_const, probReal_univ, one_smul, Real.log_exp, c]
  rw [h]
  simp only [pairFieldEnergy_def, integral_const_mul]
  have hs := integral_sum_sum_erase_pi_pair (univ : Finset (Fin M)) γ hu
  dsimp only [Function.uncurry] at hs
  rw [hs]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, c]
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **(5.103) at a nearby density.** If `|u| ≤ D` and `M/(N+1) ≤ α ≤ 2`, then `p*_{N,M}(1)` is
within `(2 (α - M/(N+1)) + 1/(N+1)) D` of `(α²/2) E u(z, z')`. -/
theorem abs_pStar_one_sub_le {N M : ℕ} {u : ℝ → ℝ → ℝ} {D α : ℝ}
    (hum : Measurable (Function.uncurry u)) (hu : ∀ x y, |u x y| ≤ D)
    (hMα : (M : ℝ) / ((N : ℝ) + 1) ≤ α) (hα : α ≤ 2) :
    |pStar[N, M, u, 1] - α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ| ≤
      (2 * (α - (M : ℝ) / ((N : ℝ) + 1)) + 1 / ((N : ℝ) + 1)) * D := by
  have hint : Integrable (Function.uncurry u) (Measure.prod γ γ) :=
    integrable_of_measurable_bound hum fun p => hu p.1 p.2
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (M : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcoef : (↑(M * (M - 1)) : ℝ) / (2 * ((N : ℝ) + 1) ^ 2) = β * (β - c) / 2 := by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [hβ]
    rw [Nat.cast_mul, Nat.cast_sub hM, hβ, hc]
    push_cast
    field_simp
  have hprod : ∫ p, u p.1 p.2 ∂(Measure.prod γ γ) = ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ :=
    integral_prod (fun p : ℝ × ℝ => u p.1 p.2) hint
  rw [← hβ] at hMα ⊢
  have hone : pStar[N, M, u, 1] - α ^ 2 / 2 * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ =
      (β * (β - c) / 2 - α ^ 2 / 2) * ∫ z : ℝ, ∫ z' : ℝ, u z z' ∂γ ∂γ := by
    rw [pStar_one hint, hcoef, hprod, sub_mul]
  rw [hone, ← hc, abs_mul]
  have hαβ := sub_nonneg.2 hMα
  refine mul_le_mul ?_ (abs_integral_le_of_forall_abs_le γ fun z =>
    abs_integral_le_of_forall_abs_le γ fun z' => hu z z') (abs_nonneg _) (by positivity)
  rw [show β * (β - c) / 2 - α ^ 2 / 2 = -(((α - β) * (α + β) + β * c) / 2) by ring, abs_neg,
    abs_of_nonneg (by have := hβ0.trans hMα; positivity)]
  nlinarith [mul_nonneg hαβ (sub_nonneg.2 hα), mul_nonneg hαβ (sub_nonneg.2 (hMα.trans hα)),
    mul_le_mul_of_nonneg_right (hMα.trans hα) hc0]

/-- At `s = 1`, the interpolation is the original spin pressure. The auxiliary coordinates
have no effect at this endpoint, and symmetry converts the ordered pair sum to the book's sum
over increasing pairs. -/
theorem interpPressure_one {u : ℝ → ℝ → ℝ} (hsymm : ∀ x y, u x y = u y x)
    (N M : ℕ) (q r : ℝ) :
    interpPressure N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 = pFree[N, M, u] := by
  simp only [interpPressure, interpDisorderLaw]
  congr 1
  let E (g : Fin M → Fin (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) := 1 / ((N : ℝ) + 1) *
      ∑ p : Fin M × Fin M with p.1 < p.2,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.1 i * ((σ i : ℤ) : ℝ))
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g p.2 i * ((σ i : ℤ) : ℝ))
  let L (g : Fin M → Fin (N + 1) → ℝ) :=
    Real.log (∫ σ, Real.exp (E g σ) ∂Measure.count)
  have hstate (ω : InterpDisorder N M) (x : InterpState N M) :
      interpEnergy N M (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 ω x =
        E ω.1.1 x.1 := by
    simp [interpEnergy, interpField, pairFieldEnergy_eq_sum_lt _ hsymm, E]
  have hlog (ω : InterpDisorder N M) :
      Real.log (∫ x, Real.exp (interpEnergy N M
        (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) q r 1 ω x) ∂interpBase N M) = L ω.1.1 := by
    simp_rw [hstate, interpBase, L]
    exact congrArg Real.log (integral_prod_fun_fst_of_isProbabilityMeasure
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)) (Measure.pi fun _ : Fin M => γ)
      (fun σ => Real.exp (E ω.1.1 σ)))
  simp_rw [hlog]
  exact (integral_prod_fun_fst_of_isProbabilityMeasure _ _
    fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) => L p.1).trans
      (integral_prod_fun_fst_of_isProbabilityMeasure _ _ L)

end SpinGlasses
