/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SqrtQuadratic
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeFTC
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeInputs
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceInequality
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridge

/-!
# Section 5.5: the overlap inequality (5.83) for the interpolating system

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5, proofs of Theorem 5.5.4
((5.83)–(5.85)) and Theorem 5.5.8 ("one then extends (5.83) to the interpolating system").  The
deduction of the overlap inequality from its five inputs is the abstract theorem
`SpinGlasses.overlap_sq_le_of_average_inputs` (`OverlapVarianceInequality.lean`); here it is
instantiated for the quenched interpolating average `𝔼ₑ` (`InterpBridgeNotation`), whose inputs
`h_site`, `h_zero`, `h_sqrt`, `h_ftc` are proved in `InterpBridgeInputs` and `InterpBridgeFTC`.
The fifth input `h_deriv`, Corollary 5.5.3 (5.80) for the interpolating system, is the hypothesis
of the theorems below; it is proved in `InterpDerivativeAverage`
(`exists_abs_deriv_interpAvg_le`), together with the unconditional
`exists_integral_interpAvg_overlap_sq_le`. It is stated for the average `𝔼ₑ` with the last-field
variance `v = s r` of the smart path, `|r - α r*| ≤ ρ` and the book's `D ≥ 1` of (5.5) (not an
`α ≤ 2`).

## Main declarations

* `SpinGlasses.exists_interp_overlap_inequality_of_abs_deriv_le`: the inequality
  `x ≤ C₀/(N+1) + Kc/√(N+1) √x + L a² D x` for `x = ν_{1,s}((R₁₂ - q)²)`, uniformly in `s`,
  from `h_deriv`;
* `SpinGlasses.exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le`: **(5.83) for the
  interpolating system, uniformly in `s`**, `ν_{1,s}((R₁₂ - q)²) ≤ Kc/(N+1)`, for `𝔼ₑ`, from
  `h_deriv`;
* `SpinGlasses.exists_integral_interpAvg_overlap_sq_le_of_abs_deriv_le`: the same for `𝔼ᵢ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.FreeEnergyNotation
  SpinGlasses.InterpBridgeNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

section ConditionalOnDerivativeBound

/-! **`h_deriv` for the interpolating system: Corollary 5.5.3 (5.80), the single open input.**
For a symmetric two-body potential, three removed constraints `J = {k₀, k₁, k₂}`,
`K = Jᶜ`, `α = |K|/(N+1)`, `c₀ (M/(N+1)) D ≤ 1`, `D ≥ 1` (5.5), `s ∈ [0, 1]`, `r ∈ [0, 1]` and a
solution `γ` of (5.46) at `α` with `|r - α r*| ≤ ρ`, every spin observable `f` of two
replicas satisfies, for `t ∈ (0, 1)`,
`|d/dt ν_{t,s}(f)| ≤ L a² D ν_{1,s}(f²)^{1/2} ν_{1,s}((R₁₂ - q)²)^{1/2} +
(Kc/√(N+1) + L ρ) ν_{1,s}(f²)^{1/2}`, `a = M/(N+1)`; here `ν_{t,s}` is `𝔼ₑ` with the last-field
variance `s r`.  The constants `c₀`, `L`, `Kc` do not depend on `s`. -/

variable (h_deriv : ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧
  ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
  PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
  ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
  J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ {α r ρ : ℝ},
  α = K.card / ((N : ℝ) + 1) → 0 ≤ r → r ≤ 1 → 0 ≤ ρ →
  c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → 1 ≤ D →
  ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ {t q : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
  q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
  (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
    (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
  |r - α * rStar[q, γ]| ≤ ρ → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
  |deriv (fun t' => 𝔼ₑ⟨f (fun l => (τ l).1)⟩[τ; N, M, Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), t']) t| ≤
    L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
      √(𝔼ₑ⟨f (fun l => (τ l).1) ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q,
        r, s, Real.toNNReal (s * r), 1]) *
      √(𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
        Real.toNNReal (s * r), 1]) +
    (Kc / √((N : ℝ) + 1) + L * ρ) *
      √(𝔼ₑ⟨f (fun l => (τ l).1) ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q,
        r, s, Real.toNNReal (s * r), 1]))

include h_deriv

/-- **The inequality behind (5.83) for the interpolating system**, from `h_deriv`.  With
`x = ν_{1,s}((R₁₂ - q)²)` (the quenched average `𝔼ₑ` at `t = 1`, last-field variance `s r`) and
`a = M/(N+1)`: `x ≤ C₀/(N+1) + Kc/√(N+1) √x + L a² D x`, uniformly in `s ∈ [0, 1]`, for the
solution `(q, r, γ)` of (5.46), (5.82) with `|r - α r*| ≤ Cρ/(N+1)`.  The inputs `h_site` (5.84),
`h_zero` (Lemma 5.2.1), `h_sqrt` (5.85) and `h_ftc` are `overlap_sq_le_two_div_add_extAvg`,
`extAvg_zero_gObs_eq_zero`, `sqrt_extAvg_gObs_sq_le` and `abs_extAvg_sub_le_of_abs_deriv_le`; the
arithmetic is `overlap_sq_le_of_average_inputs`.  The book's `D ≥ 1` with `c₀ a D ≤ 1`, `c₀ ≥ 1`
gives `a ≤ 1`. -/
theorem exists_interp_overlap_inequality_of_abs_deriv_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ Cρ : ℝ, 0 ≤ Cρ →
      ∃ C0 Kc : ℝ, 0 ≤ C0 ∧ 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ {α r : ℝ},
      α = K.card / ((N : ℝ) + 1) → 0 ≤ r → r ≤ 1 → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → ∀ {q : ℝ},
      q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      |r - α * rStar[q, γ]| ≤ Cρ / ((N : ℝ) + 1) →
      𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
          Real.toNNReal (s * r), 1] ≤
        C0 / ((N : ℝ) + 1) +
          Kc / √((N : ℝ) + 1) *
            √(𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r,
              s, Real.toNNReal (s * r), 1]) +
          L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
            𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
              Real.toNNReal (s * r), 1] := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := h_deriv
  refine ⟨max c₀ 1, 2 * L, lt_of_lt_of_le hc₀ (le_max_left _ _), by positivity, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm Cρ hCρ
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨2 + 2 * Kc + 2 * L * Cρ, 4 * L + 2 * Kc + 2 * L * Cρ, by positivity, by positivity, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 α r hα hr0 hr1 hc hD1 s hs q hq γ hγ hqt hρ
  have hm1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have ha0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := mul_nonneg ha0 hD
  have hc' : c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) haD0).trans hc
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (le_max_right c₀ 1) haD0
    linarith
  have hM : (M : ℝ) / ((N : ℝ) + 1) ≤ 2 :=
    ((le_mul_of_one_le_right ha0 hD1).trans haD).trans one_le_two
  have hρ0 : 0 ≤ Cρ / ((N : ℝ) + 1) := by positivity
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hv : ((Real.toNNReal (s * r) : ℝ≥0) : ℝ) = s * r :=
    Real.coe_toNNReal _ (mul_nonneg hs.1 hr0)
  have hder := fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) =>
    H' hJ hK h01 h02 h12 hα hr0 hr1 hρ0 hc' hD1 hs ht hq hγ hρ (fun σ => gObs[N, σ, q])
  have hx0 : 0 ≤ 𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q,
      r, s, Real.toNNReal (s * r), 1] :=
    integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have hq1 : |q| ≤ 1 := abs_le.2 ⟨by linarith [hq.1], hq.2⟩
  exact overlap_sq_le_of_average_inputs
    (G := fun t => 𝔼ₑ⟨gObs[N, (fun l => (τ l).1), q]⟩[τ; N, M, Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), t])
    hm1 hx0 hL hKc hCρ ha0 hD haD hM
    (overlap_sq_le_two_div_add_extAvg hV.measurable hV.le q r s _ hq1)
    (extAvg_zero_gObs_eq_zero hV.measurable hV.le hs.1 hs.2 hr0 hv q hqt)
    (fun {_} hC => abs_extAvg_sub_le_of_abs_deriv_le hV hs.2 q r _ (fun σ => gObs[N, σ, q]) hC)
    (sqrt_extAvg_gObs_sq_le hV.measurable hV.le q r s _ 1 hq1) hder

/-- **(5.83) for the interpolating system, uniformly in `s`** (Theorem 5.5.8, "one then extends
(5.83) to the interpolating system"), from `h_deriv`.  For every solution `(q, r, γ)` of (5.46),
(5.81), (5.82) with `α = M/(N+1)`, `c₀ α D ≤ 1`, `D ≥ 1` and every `s ∈ [0, 1]`,
`ν_{1,s}((R₁₂ - q)²) ≤ Kc/(N+1)` for the Gibbs average of the interpolating Hamiltonian (5.87)
(the quenched average `𝔼ₑ` at `t = 1`).  Proof as `exists_overlap_variance_le_smartPath`:
`γ'` the fixed point at `α' = (M - 3)/(N+1)` from `exists_fixedPoint_near_three_removed`
(`|α - α'| = 3/(N+1)`), then `exists_interp_overlap_inequality_of_abs_deriv_le` and the quadratic
step `le_div_of_overlap_inequality`.  The book's `D ≥ 1` replaces `α ≤ 2`: with `c₀ ≥ 4`,
`c₀ α D ≤ 1` gives `α ≤ α D ≤ 1/4`; `r ≤ 1` is derived from `r = α r*` and `r* ≤ (α D)²`. -/
theorem exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 3 ≤ M → α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
        Real.toNNReal (s * r), 1] ≤ Kc / ((N : ℝ) + 1) := by
  obtain ⟨c1, L1, hc1, hL1, HV⟩ := exists_interp_overlap_inequality_of_abs_deriv_le h_deriv
  obtain ⟨c2, hc2, Hp⟩ := exists_fixedPoint_near_three_removed
  refine ⟨max c1 (max c2 (4 * L1 + 4)), hc1.trans_le (le_max_left _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hD : 0 ≤ D := hu.toPairPotential.D_nonneg
  obtain ⟨Cρ, hCρ, Hp'⟩ := Hp hu.toPairPotential
  obtain ⟨C0, Kc, hC0, hKc, HV'⟩ := HV hu hsymm (3 * Cρ) (by positivity)
  refine ⟨4 * (C0 + Kc ^ 2), by positivity, ?_⟩
  intro N M α q r hM3 hαM hc hD1 γ hγ hr hq s hs
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 3 := ⟨M - 3, by omega⟩
  obtain ⟨k0, k1, k2, h01, h02, h12⟩ := Fintype.two_lt_card_iff.1
    (by simp : 2 < Fintype.card (Fin (M' + 3)))
  have hKcard : ({k0, k1, k2} : Finset (Fin (M' + 3)))ᶜ.card = M' := by
    rw [Finset.card_compl, Fintype.card_fin,
      Finset.card_eq_three.2 ⟨k0, k1, k2, h01, h02, h12, rfl⟩, Nat.add_sub_cancel]
  have hαK : α - (M' : ℝ) / ((N : ℝ) + 1) = 3 / ((N : ℝ) + 1) := by rw [hαM]; push_cast; ring
  have hle {c : ℝ} (h : c ≤ max c1 (max c2 (4 * L1 + 4))) :
      c * (((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h (by positivity)).trans (hαM ▸ hc)
  obtain ⟨hr01, γ', hγ', hρ⟩ := Hp' (by rw [hαM]; positivity)
    (by rw [hαK, abs_of_nonneg (by positivity)])
    (hle ((le_max_left _ _).trans (le_max_right _ _))) hD1 hγ
  rw [← hr] at hr01 hρ
  exact le_div_of_overlap_inequality (integral_nonneg fun _ => integral_nonneg fun _ =>
      integral_nonneg fun _ => sq_nonneg _) (by positivity) hL1 (by positivity) hD1
    (hle ((le_max_right _ _).trans (le_max_right _ _)))
    (HV' rfl rfl h01 h02 h12 (by rw [hKcard]) hr01.1 hr01.2 (hle (le_max_left _ _)) hD1 hs
      (hq ▸ integral_tanh_sq_sqrt_mem_Icc r) hγ' hq (hρ.trans_eq (by ring)))

/-- **(5.83) for the interpolating system in the form of the free-energy files.**
`ν_s((R₁₂ - q)²) ≤ Kc/(N+1)` for the average `𝔼ᵢ` of the interpolating Hamiltonian (5.87), the
consequence of `exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le` at `t = 1`
(`extAvg_overlap_sq_one_eq_interpAvg`), conditional on `h_deriv`. -/
theorem exists_integral_interpAvg_overlap_sq_le_of_abs_deriv_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 3 ≤ M → α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      𝔼ᵢ⟨((∑ i, ((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) -
          q) ^ 2⟩[N, M, ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s] ≤
        Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le h_deriv
  refine ⟨c₀, hc₀, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨Kc, hKc, fun {N M α q r} hM3 hαM hc hD1 γ hγ hr hq s hs => ?_⟩
  have hV := hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))
  rw [← extAvg_overlap_sq_one_eq_interpAvg (N := N) hV.measurable hV.le q r s
    (Real.toNNReal (s * r))]
  exact H' hM3 hαM hc hD1 hγ hr hq hs

end ConditionalOnDerivativeBound

end SpinGlasses
