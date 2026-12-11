/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SqrtQuadratic
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeFTC
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpBridgeInputs
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceInequality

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
measurable solution `γ` of (5.46) at `α` with `|r - α r*| ≤ ρ`, every spin observable `f` of two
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
  q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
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
      q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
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
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 α r hα hr0 hr1 hc hD1 s hs q hq γ hγm hγ hqt hρ
  have hm1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have ha0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) * D := mul_nonneg ha0 hD
  have hc' : c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) haD0).trans hc
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (le_max_right c₀ 1) haD0
    linarith
  have hM : (M : ℝ) / ((N : ℝ) + 1) ≤ 2 := by
    have h1 : (M : ℝ) / ((N : ℝ) + 1) ≤ (M : ℝ) / ((N : ℝ) + 1) * D :=
      le_mul_of_one_le_right ha0 hD1
    linarith
  have hρ0 : 0 ≤ Cρ / ((N : ℝ) + 1) := by positivity
  have hV := hP.toField (M := M) (1 / ((N : ℝ) + 1))
  have hv : ((Real.toNNReal (s * r) : ℝ≥0) : ℝ) = s * r :=
    Real.coe_toNNReal _ (mul_nonneg hs.1 hr0)
  have hder := fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) =>
    H' hJ hK h01 h02 h12 hα hr0 hr1 hρ0 hc' hD1 hs ht hq hγm hγ hρ (fun σ => gObs[N, σ, q])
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
`γ'` the fixed point at `α' = (M - 3)/(N+1)` from `exists_fixedPoint_near`
(`|α - α'| = 3/(N+1)`), then `exists_interp_overlap_inequality_of_abs_deriv_le` and the quadratic
step `quad_le_of_sqrt_error`.  The book's `D ≥ 1` replaces `α ≤ 2`: with `c₀ ≥ 4`,
`c₀ α D ≤ 1` gives `α ≤ α D ≤ 1/4`; `r ≤ 1` is derived from `r = α r*` and `r* ≤ (α D)²`. -/
theorem exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 3 ≤ M → α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M, Fin 2, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s,
        Real.toNNReal (s * r), 1] ≤ Kc / ((N : ℝ) + 1) := by
  obtain ⟨c1, L1, hc1, hL1, HV⟩ := exists_interp_overlap_inequality_of_abs_deriv_le h_deriv
  obtain ⟨c2, hc2, Hp⟩ := exists_fixedPoint_near
  refine ⟨max (max (max c1 c2) 4) (4 * L1 + 4), lt_of_lt_of_le
    (show (0 : ℝ) < 4 by norm_num)
    ((le_max_right (max c1 c2) 4).trans (le_max_left _ _)), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Cρ, hCρ, Hp'⟩ := Hp hP
  obtain ⟨C0, Kc, hC0, hKc, HV'⟩ := HV hu hsymm (3 * Cρ) (by positivity)
  refine ⟨4 * (C0 + Kc ^ 2), by positivity, ?_⟩
  intro N M α q r hM3 hαM hc hD1 γ hγm hγ hr hq s hs
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 3 := ⟨M - 3, by omega⟩
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨k0, hk0⟩ : ∃ k : Fin (M' + 3), k.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k : Fin (M' + 3), k.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : Fin (M' + 3), k.val = 2 := ⟨⟨2, by omega⟩, rfl⟩
  have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by omega)
  have h02 : k0 ≠ k2 := Fin.ne_of_val_ne (by omega)
  have h12 : k1 ≠ k2 := Fin.ne_of_val_ne (by omega)
  have hJ3 : ({k0, k1, k2} : Finset (Fin (M' + 3))).card = 3 :=
    Finset.card_eq_three.2 ⟨k0, k1, k2, h01, h02, h12, rfl⟩
  have hKcard : (((({k0, k1, k2} : Finset (Fin (M' + 3)))ᶜ).card : ℕ) : ℝ) = M' := by
    rw [Finset.card_compl, Fintype.card_fin, hJ3]; simp
  have hα0 : 0 ≤ α := by rw [hαM]; positivity
  have hαK : |α - (M' : ℝ) / ((N : ℝ) + 1)| ≤ 3 / ((N : ℝ) + 1) := by
    have : α - (M' : ℝ) / ((N : ℝ) + 1) = 3 / ((N : ℝ) + 1) := by
      rw [hαM]; push_cast; field_simp; ring
    rw [this, abs_of_pos (by positivity)]
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (rStar_nonneg _ _)
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have haMc : (M' : ℝ) / ((N : ℝ) + 1) ≤ α := by
    rw [hαM]; gcongr; linarith
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = max (max (max c1 c2) 4) (4 * L1 + 4) := ⟨_, rfl⟩
  rw [← hc0def] at hc
  have hc1c : c1 ≤ c0 := by
    rw [hc0def]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc2c : c2 ≤ c0 := by
    rw [hc0def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc4c : 4 ≤ c0 := by rw [hc0def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hcL : 4 * L1 + 4 ≤ c0 := by rw [hc0def]; exact le_max_right _ _
  have hαK0 : 0 ≤ (M' : ℝ) / ((N : ℝ) + 1) := by positivity
  have hc0pos : 0 < c0 := by linarith
  have hcα : c2 * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hc2c (mul_nonneg hα0 hD)).trans hc
  have hcβ : c2 * ((M' : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul hc2c (mul_le_mul_of_nonneg_right haMc hD) (mul_nonneg hαK0 hD)
      hc0pos.le).trans hc
  have hc1' : c1 * (((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 := by
    rw [← hαM]; exact (mul_le_mul_of_nonneg_right hc1c (mul_nonneg hα0 hD)).trans hc
  obtain ⟨γ', hγ'm, hγ', hdiff⟩ := Hp' (β := (M' : ℝ) / ((N : ℝ) + 1)) hα0 hαK0 hcα hcβ hγm hγ
  have hαD : α * D ≤ 1 / 4 := by
    have h0 : 0 ≤ α * D := mul_nonneg hα0 hD
    nlinarith
  have hM2 : α ≤ 2 := by
    have h1 : α ≤ α * D := le_mul_of_one_le_right hα0 hD1
    linarith
  have hv1 : r ≤ 1 := by
    have hrs := rStar_le hP hα0 hγm hγ
    have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
    rw [hr]
    calc α * rStar[q, γ] ≤ α * (α * D) ^ 2 := mul_le_mul_of_nonneg_left hrs hα0
      _ ≤ 2 * (1 / 4) ^ 2 := mul_le_mul hM2 (pow_le_pow_left₀ hp0 hαD 2)
          (sq_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  have hρ : |r - ((M' : ℝ) / ((N : ℝ) + 1)) * rStar[q, γ']| ≤ 3 * Cρ / ((N : ℝ) + 1) := by
    rw [hr]
    calc _ ≤ Cρ * |α - (M' : ℝ) / ((N : ℝ) + 1)| := hdiff
      _ ≤ Cρ * (3 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hαK hCρ
      _ = _ := by ring
  have hineq := HV' (k₀ := k0) (k₁ := k1) (k₂ := k2) (J := {k0, k1, k2})
    (K := ({k0, k1, k2} : Finset (Fin (M' + 3)))ᶜ) rfl rfl h01 h02 h12
    (α := (M' : ℝ) / ((N : ℝ) + 1)) (by rw [hKcard]) hr0 hv1 hc1' hD1 hs hqI hγ'm hγ' hq hρ
  have hx0 : 0 ≤ 𝔼ₑ⟨R₁₂[N, τ, q] ^ 2⟩[τ; N, M' + 3, Fin 2,
      pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, r, s, Real.toNNReal (s * r), 1] :=
    integral_nonneg fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have ha : L1 * α ^ 2 * D ≤ 1 / 2 := by
    have h0 : 0 ≤ α * D := mul_nonneg hα0 hD
    have h1 : (4 * L1 + 4) * (α * D) ≤ 1 := (mul_le_mul_of_nonneg_right hcL h0).trans hc
    have h2 : L1 * α ^ 2 * D = L1 * α * (α * D) := by ring
    have h3 : L1 * α * (α * D) ≤ L1 * 2 * (α * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hL1) h0
    nlinarith [mul_nonneg hL1 h0]
  rw [hαM] at ha
  push_cast at hineq ha
  exact quad_le_of_sqrt_error hx0 hm0 ha hineq

/-- **(5.83) for the interpolating system in the form of the free-energy files.**
`ν_s((R₁₂ - q)²) ≤ Kc/(N+1)` for the average `𝔼ᵢ` of the interpolating Hamiltonian (5.87), the
consequence of `exists_integral_extAvg_overlap_sq_le_of_abs_deriv_le` at `t = 1`
(`extAvg_overlap_sq_one_eq_interpAvg`), conditional on `h_deriv`. -/
theorem exists_integral_interpAvg_overlap_sq_le_of_abs_deriv_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 3 ≤ M → α = M / ((N : ℝ) + 1) →
      c₀ * (α * D) ≤ 1 → 1 ≤ D → ∀ {γ : ℝ → ℝ}, Measurable γ →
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
  refine ⟨Kc, hKc, fun {N M α q r} hM3 hαM hc hD1 γ hγm hγ hr hq s hs => ?_⟩
  have hV := hu.toPairPotential.toField (M := M) (1 / ((N : ℝ) + 1))
  rw [← extAvg_overlap_sq_one_eq_interpAvg (N := N) hV.measurable hV.le q r s
    (Real.toNNReal (s * r))]
  exact H' hM3 hαM hc hD1 hγm hγ hr hq hs

end ConditionalOnDerivativeBound

end SpinGlasses
