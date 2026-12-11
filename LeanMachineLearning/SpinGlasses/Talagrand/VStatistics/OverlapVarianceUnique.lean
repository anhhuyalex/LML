/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SqrtQuadratic
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceDerivativeTerm
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceInequality
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceSmallCount
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceSymmetry

/-!
# Theorem 5.5.4: the overlap variance (5.83) and uniqueness of the solution

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.83) and the uniqueness part of Theorem 5.5.4.
For a solution `(q, r, γ)` of (5.46), (5.81), (5.82) the overlap `R₁₂` of two replicas of the
original Gibbs measure concentrates at `q`: `ν((R₁₂ - q)²) ≤ Kc/(N+1)`.  Two solutions have
centres `q, q'` at distance `(q - q')² ≤ 2 ν((R₁₂ - q)²) + 2 ν((R₁₂ - q')²) → 0`, hence coincide.

* `SpinGlasses.exists_overlap_inequality`: the inequality
  `x ≤ C₀/(N+1) + Kc/√(N+1) √x + L a² D x` for `x = ν((R₁₂ - q)²)` ((5.84)–(5.85)), assembled
  from site symmetry (5.84), Lemma 5.2.1 at `t = 0`, the fundamental theorem of calculus along the
  smart path and Corollary 5.5.3 (5.80);
* `SpinGlasses.exists_overlap_variance_le_smartPath_of_three_le`: **(5.83)** at the end of the smart
  path for `M ≥ 3`, using `exists_fixedPoint_near` and the quadratic step `quad_le_of_sqrt_error`;
* `SpinGlasses.exists_overlap_variance_le_smartPath`: **(5.83)** at the end of the smart path for
  every `M`: the previous theorem for `M ≥ 3` and `exists_overlap_variance_le_smartPath_of_le_two`
  (`OverlapVarianceSmallCount`) for `M ≤ 2`;
* `SpinGlasses.exists_overlap_variance_le`: **(5.83)** for the original Gibbs measure, every `M`;
* `SpinGlasses.unique_solution`: the uniqueness part of **Theorem 5.5.4**.

The book writes the error as `K/N` and absorbs `ν(f²)^{1/2} ≤ 1`; with the correct `K/√N` of
Proposition 5.5.2 that would only give `K/√N`, so the quadratic inequality is solved instead
(plan §8–§10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **The inequality behind (5.83) (the content of (5.84)-(5.85)).**  With `x = ν((R₁₂ - q)²)` at
the end `t = 1` of the smart path and `a = M/(N+1)`,
`x ≤ C₀/(N+1) + Kc/√(N+1) √x + L a² D x` for the solution of (5.46), (5.82) with `v = r` and
`|v - α r*| ≤ Cρ/(N+1)`.
Proof: `overlap_sq_le_two_div_add` gives `x ≤ 2/(N+1) + ν(g)` (5.84); `integral_gObs_zero_eq_zero`
gives `ν₀(g) = 0`; `abs_sub_endpoints_le` with `exists_abs_deriv_integral_le` (5.80), applied to
`g` and `ρ = Cρ/(N+1)` for every `t ∈ (0, 1)`, bounds `|ν(g) - ν₀(g)|`; and
`sqrt_integral_gObs_sq_le` gives `ν(g²)^{1/2} ≤ 2(√x + 1/(N+1))`; the arithmetic is
`exists_overlap_inequality_of_inputs`.  This replaces the book's `(K/N) ν(f²)^{1/2} ≤ K/N`,
which with `K/√N` would only give `K/√N`. -/
theorem exists_overlap_inequality :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) → ∀ Cρ : ℝ, 0 ≤ Cρ →
      ∃ C0 Kc : ℝ, 0 ≤ C0 ∧ 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → (v : ℝ) ≤ 1 → ∀ {q : ℝ}, q ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      q = (∫ z, Real.tanh (z * √(v : ℝ)) ^ 2 ∂gaussianReal 0 1) →
      |(v : ℝ) - α * rStar[q, γ]| ≤ Cρ / ((N : ℝ) + 1) →
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v] ≤
        C0 / ((N : ℝ) + 1) +
          Kc / √((N : ℝ) + 1) *
            √(𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v]) +
          L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
            𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
              smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
                gaussianReal 0 1) v] :=
  exists_overlap_inequality_of_inputs
    (fun hP hsymm N M v q hq =>
      overlap_sq_le_two_div_add hsymm hP.measurable_uncurry N M v q
        (abs_le.2 ⟨by linarith [hq.1], hq.2⟩))
    (fun hP N M v q hq => integral_gObs_zero_eq_zero hP N M v q hq)
    (fun {_ _ _ _} hP N M v f {_} hC => abs_sub_endpoints_le hP N M v f hC)
    (fun hP N M v q hq s => sqrt_integral_gObs_sq_le hP.measurable_uncurry
      (fun x y => (abs_le.1 (hP.abs_le x y)).2) N M v q hq s)
    exists_abs_deriv_integral_le

/-- **(5.83) for the smart path (Theorem 5.5.4), three or more constraints.**  For every solution
`(q, r, γ)` of (5.46), (5.81), (5.82) with `M ≥ 3` and a real parameter `α` that is within `3/(N+1)`
of `(M - 3)/(N+1)` (so that the three removed constraints of the cavity argument leave `|K| = M - 3`
active ones; this window contains the book's density `α = M/(N+1)`),
`ν((R₁₂ - q)²) ≤ Kc/(N+1)`, with `Kc` independent of `N`, `M`, `α`, `q`, `r`, `γ`.  This is the
cavity branch of `exists_overlap_variance_le_smartPath`, which has no restriction on `M`.
Here `ν` is the end `t = 1` of the smart path with last-field variance `r` (the law at `t = 1`
does not depend on `r`).  Proof: `γ_K` the fixed point at `α_K = |K|/(N+1)` given by
`exists_fixedPoint_near` (so `|r - α_K r*(γ_K)| ≤ Cρ/(N+1)`), then
`exists_overlap_inequality` and the quadratic step `quad_le_of_sqrt_error`
(the smallness condition `L a² D ≤ 1/2` follows from `c₀ a D ≤ 1`, `a ≤ 2`, `c₀ ≥ 4 L`; `a ≤ 2`
is derived from the book's `D ≥ 1` of (5.5), `c₀ ≥ 4` and `c₀ a D ≤ 1`). -/
theorem exists_overlap_variance_le_smartPath_of_three_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 3 ≤ M → 0 ≤ α →
      |α - ((M : ℝ) - 3) / ((N : ℝ) + 1)| ≤ 3 / ((N : ℝ) + 1) →
      c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → 1 ≤ D →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) r.toNNReal] ≤ Kc / ((N : ℝ) + 1) := by
  obtain ⟨c1, L1, hc1, hL1, HV⟩ := exists_overlap_inequality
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
  intro N M α q r hM3 hα0 hαK hc hD1 γ hγm hγ hr hq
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
  have hcast : ((M' + 3 : ℕ) : ℝ) - 3 = M' := by push_cast; ring
  rw [hcast] at hαK
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg hα0 (rStar_nonneg _ _)
  have hqI : q ∈ Set.Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have haMc : (M' : ℝ) / ((N : ℝ) + 1) ≤ ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) := by
    gcongr; linarith
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = max (max (max c1 c2) 4) (4 * L1 + 4) := ⟨_, rfl⟩
  rw [← hc0def] at hc
  have hc1c : c1 ≤ c0 := by
    rw [hc0def]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc2c : c2 ≤ c0 := by
    rw [hc0def]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hc4c : 4 ≤ c0 := by rw [hc0def]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hcL : 4 * L1 + 4 ≤ c0 := by rw [hc0def]; exact le_max_right _ _
  have hM : ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ 2 := by
    have h0 : 0 ≤ ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) := by positivity
    have h1 : ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) * D :=
      le_mul_of_one_le_right h0 hD1
    have h2 := mul_le_mul_of_nonneg_right hc4c (mul_nonneg h0 hD)
    linarith
  obtain ⟨aM, haM⟩ : ∃ aM : ℝ, aM = ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hc' := hc
  have hM' := hM
  rw [← haM] at hc' hM'
  have haM0 : 0 ≤ aM := by rw [haM]; positivity
  have hαa : α ≤ aM := by
    have h1 := (abs_le.1 hαK).2
    have h2 : α ≤ ((M' : ℝ) + 3) / ((N : ℝ) + 1) := by rw [add_div]; linarith
    rw [haM]
    push_cast
    exact h2
  have hαKa : (M' : ℝ) / ((N : ℝ) + 1) ≤ aM := by
    rw [haM]; exact div_le_div_of_nonneg_right (by push_cast; linarith) hm0.le
  have hαK0 : 0 ≤ (M' : ℝ) / ((N : ℝ) + 1) := by positivity
  have hc0pos : 0 < c0 := by linarith
  have hcα : c2 * (α * D) ≤ 1 :=
    (mul_le_mul hc2c (mul_le_mul_of_nonneg_right hαa hD) (mul_nonneg hα0 hD) hc0pos.le).trans hc'
  have hcβ : c2 * ((M' : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul hc2c (mul_le_mul_of_nonneg_right hαKa hD) (mul_nonneg hαK0 hD)
      hc0pos.le).trans hc'
  have hc1' : c1 * (((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hc1c (mul_nonneg (by rw [← haM]; exact haM0) hD)).trans hc
  obtain ⟨γ', hγ'm, hγ', hdiff⟩ := Hp' (β := (M' : ℝ) / ((N : ℝ) + 1)) hα0 hαK0 hcα hcβ hγm hγ
  have hv : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
  have hαD : α * D ≤ 1 / 4 := by
    have h1 : aM * D ≤ 1 / 4 := by
      have h0 : 0 ≤ aM * D := mul_nonneg haM0 hD
      nlinarith
    exact (mul_le_mul_of_nonneg_right hαa hD).trans h1
  have hv1 : r ≤ 1 := by
    have hrs := rStar_le hP hα0 hγm hγ
    have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
    rw [hr]
    calc α * rStar[q, γ] ≤ α * (α * D) ^ 2 := mul_le_mul_of_nonneg_left hrs hα0
      _ ≤ 2 * (1 / 4) ^ 2 := mul_le_mul (hαa.trans hM') (pow_le_pow_left₀ hp0 hαD 2)
          (sq_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  have hρ : |((r.toNNReal : ℝ≥0) : ℝ) - ((M' : ℝ) / ((N : ℝ) + 1)) * rStar[q, γ']| ≤
      3 * Cρ / ((N : ℝ) + 1) := by
    rw [hv, hr]
    calc _ ≤ Cρ * |α - (M' : ℝ) / ((N : ℝ) + 1)| := hdiff
      _ ≤ Cρ * (3 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hαK hCρ
      _ = _ := by ring
  have hineq := HV' (k₀ := k0) (k₁ := k1) (k₂ := k2) (J := {k0, k1, k2})
    (K := ({k0, k1, k2} : Finset (Fin (M' + 3)))ᶜ) rfl rfl h01 h02 h12 r.toNNReal
    (α := (M' : ℝ) / ((N : ℝ) + 1)) (by rw [hKcard]) hc1' hD1 (by rw [hv]; exact hv1) hqI hγ'm
    hγ' (by rw [hv]; exact hq) hρ
  rw [← haM] at hineq
  have hx0 : 0 ≤ 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
      smartPathDisorder (Measure.pi fun _ : Fin (M' + 3) => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) r.toNNReal] :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have ha : L1 * aM ^ 2 * D ≤ 1 / 2 := by
    have h0 : 0 ≤ aM * D := mul_nonneg haM0 hD
    have h1 : (4 * L1 + 4) * (aM * D) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hcL h0).trans hc'
    have h2 : L1 * aM ^ 2 * D = L1 * aM * (aM * D) := by ring
    have h3 : L1 * aM * (aM * D) ≤ L1 * 2 * (aM * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' hL1) h0
    nlinarith [mul_nonneg hL1 h0]
  exact quad_le_of_sqrt_error hx0 hm0 ha hineq

/-- **(5.83) for the smart path (Theorem 5.5.4), every number `M` of constraints.**  The book has
no restriction on `M`.  For `M ≥ 3` this is
`exists_overlap_variance_le_smartPath_of_three_le` (the cavity argument removes three distinct
constraints); for `M ≤ 2` it is `exists_overlap_variance_le_smartPath_of_le_two` (the crude
derivative bound along the smart path is already of order `1/(N+1)`), whose hypotheses follow from
the window `|α - (M - 3)/(N+1)| ≤ 3/(N+1)`, which gives `α ≤ M/(N+1)`. -/
theorem exists_overlap_variance_le_smartPath :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 0 ≤ α →
      |α - ((M : ℝ) - 3) / ((N : ℝ) + 1)| ≤ 3 / ((N : ℝ) + 1) →
      c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → 1 ≤ D →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; pairFieldEnergy (1 / ((N : ℝ) + 1)) u, 1,
          smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) r.toNNReal] ≤ Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_overlap_variance_le_smartPath_of_three_le
  refine ⟨c₀, hc₀, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm => ?_⟩
  obtain ⟨K₃, hK₃, H₃⟩ := H hu hsymm
  obtain ⟨K₂, hK₂, H₂⟩ := exists_overlap_variance_le_smartPath_of_le_two hu.toPairPotential hsymm
  refine ⟨max K₃ K₂, hK₃.trans (le_max_left _ _),
    fun {N M α q r} hα0 hαK hc hD1 γ hγm hγ hr hq => ?_⟩
  have hm : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  by_cases hM : 3 ≤ M
  · exact (H₃ hM hα0 hαK hc hD1 hγm hγ hr hq).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hm.le)
  · have hαM : α ≤ (M : ℝ) / ((N : ℝ) + 1) := by
      have h1 := (abs_le.1 hαK).2
      have h2 : ((M : ℝ) - 3) / ((N : ℝ) + 1) + 3 / ((N : ℝ) + 1) = (M : ℝ) / ((N : ℝ) + 1) := by
        rw [← add_div]; ring_nf
      linarith
    exact (H₂ (by omega) hα0 hαM hγm hγ hr hq).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) hm.le)

/-- **(5.83), Theorem 5.5.4: the overlap concentrates at `q`, in the original model, every `M`.**
For every solution `(q, r, γ)` of (5.46), (5.81), (5.82) and the parameters `N`, `M` with
`|α - (M - 3)/(N+1)| ≤ 3/(N+1)` and `c₀ (M/(N+1)) D ≤ 1`: `ν((R₁₂ - q)²) ≤ Kc/(N+1)`. -/
theorem exists_overlap_variance_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {α q r : ℝ}, 0 ≤ α →
      |α - ((M : ℝ) - 3) / ((N : ℝ) + 1)| ≤ 3 / ((N : ℝ) + 1) →
      c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 → 1 ≤ D →
      ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      GibbsOverlapVar[N, M, u, q] ≤ Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_overlap_variance_le_smartPath
  refine ⟨c₀, hc₀, fun {u w w₁ w₂ w₁₁ w₁₂ w₂₂ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨Kc, hKc, fun {N M α q r} hα hαK hc hD1 γ hγm hγ hr hq => ?_⟩
  rw [← integral_overlap_sq_smartPath_eq_gibbs hsymm N M r.toNNReal q]
  exact H' hα hαK hc hD1 hγm hγ hr hq

/-- **Theorem 5.5.4, uniqueness part.**  If `c₀ α D ≤ 1`, `0 ≤ α ≤ 1`, `D ≥ 1` (5.5) and
`u` is a symmetric two-body potential, the system (5.46), (5.81), (5.82) has at most one solution
`(q, r, γ)` (existence is `PairPotentialTwo.exists_fixedPoint_overlap_equation`).
Proof: for every large `N` take `M = ⌊α (N+1)⌋₊ + 3`; then `(5.83)` holds for both solutions with
the same `Kc` and the same Gibbs measure, so `(q - q')² ≤ 4 Kc/(N+1) → 0`, i.e. `q = q'`.
Then `γ = γ'` by uniqueness of the fixed point `eq_of_tiltedFieldOperator_fixedPoint`
(`|γ| ≤ αD ≤ 1` by `abs_tiltedFieldOperator_le`, `4 e⁴ α D ≤ 1`) and `r = r'` by (5.81). -/
theorem unique_solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → c₀ * (α * D) ≤ 1 → 1 ≤ D →
      ∀ {q r q' r' : ℝ} {γ γ' : ℝ → ℝ}, Measurable γ → Measurable γ' →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      (∀ y, γ' y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q' * p.1 + √(1 - q') * p.2) α u γ' y) →
      r = α * rStar[q, γ] → q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
      r' = α * rStar[q', γ'] → q' = (∫ z, Real.tanh (z * √r') ^ 2 ∂gaussianReal 0 1) →
      q = q' ∧ r = r' ∧ γ = γ' := by
  obtain ⟨c83, hc83, H83⟩ := exists_overlap_variance_le
  refine ⟨max (2 * c83) (4 * Real.exp 4),
    lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm α hα0 hα1 hc hD1 q r q' r' γ γ' hγm hγ'm hγ hγ' hr hq
    hr' hq'
  have hP := hu.toPairPotential
  have hD : 0 ≤ D := hP.D_nonneg
  obtain ⟨Kc, hKc, H⟩ := H83 hu hsymm
  have hαD0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hc1 : 2 * c83 * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hαD0).trans hc
  have hc2 : 4 * Real.exp 4 * (α * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hαD0).trans hc
  have hqq : q = q' := by
    by_contra hne
    have hδ : 0 < (q - q') ^ 2 := by
      have := sub_ne_zero.2 hne
      positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * Kc / (q - q') ^ 2) (max (6 * c83 * D) 2))
    have hN1 : 4 * Kc / (q - q') ^ 2 < N := (le_max_left _ _).trans_lt hN
    have hN2 : 6 * c83 * D < N := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
    have hN3 : 2 < (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
    have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    obtain ⟨M', hM'⟩ : ∃ M' : ℕ, M' = ⌊α * ((N : ℝ) + 1)⌋₊ := ⟨_, rfl⟩
    have hf1 : (M' : ℝ) ≤ α * ((N : ℝ) + 1) := by
      rw [hM']; exact Nat.floor_le (by positivity)
    have hf2 : α * ((N : ℝ) + 1) < M' + 1 := by rw [hM']; exact Nat.lt_floor_add_one _
    have hcast : ((M' + 3 : ℕ) : ℝ) - 3 = M' := by push_cast; ring
    have habs : |α - (((M' + 3 : ℕ) : ℝ) - 3) / ((N : ℝ) + 1)| ≤ 3 / ((N : ℝ) + 1) := by
      rw [hcast, abs_le]
      have h1 : 0 ≤ 3 / ((N : ℝ) + 1) := by positivity
      constructor
      · have : (M' : ℝ) / ((N : ℝ) + 1) ≤ α := by rw [div_le_iff₀ hm0]; exact hf1
        linarith
      · have : α - (M' : ℝ) / ((N : ℝ) + 1) < 1 / ((N : ℝ) + 1) := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm0]; linarith
        have h13 : 1 / ((N : ℝ) + 1) ≤ 3 / ((N : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by norm_num) hm0.le
        exact this.le.trans h13
    have hMα : (M' : ℝ) / ((N : ℝ) + 1) ≤ α := by rw [div_le_iff₀ hm0]; exact hf1
    have haMα : ((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) ≤ α + 3 / ((N : ℝ) + 1) := by
      push_cast; rw [add_div]; linarith
    have h3 : 3 / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hm0]; linarith
    have hcM : c83 * (((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 := by
      have h4 : 3 * c83 * D / ((N : ℝ) + 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ hm0]; linarith
      calc c83 * (((M' + 3 : ℕ) : ℝ) / ((N : ℝ) + 1) * D)
          ≤ c83 * ((α + 3 / ((N : ℝ) + 1)) * D) := by gcongr
        _ = c83 * (α * D) + 3 * c83 * D / ((N : ℝ) + 1) := by ring
        _ ≤ 1 / 2 + 1 / 2 := add_le_add (by linarith) h4
        _ = 1 := by norm_num
    have hA := H (N := N) (M := M' + 3) (α := α) (q := q) (r := r) hα0 habs hcM hD1
      hγm hγ hr hq
    have hB := H (N := N) (M := M' + 3) (α := α) (q := q') (r := r') hα0 habs hcM hD1
      hγ'm hγ' hr' hq'
    have hsq := sq_sub_le_two_mul_add_gibbsOverlapVar (u := u) hP.measurable_uncurry N (M' + 3) q q'
    have h4 : 4 * Kc / ((N : ℝ) + 1) < (q - q') ^ 2 := by
      rw [div_lt_iff₀ hm0]
      have := (div_lt_iff₀ hδ).1 hN1
      nlinarith
    have hfin := hsq.trans (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)))
    have e4 : 2 * (Kc / ((N : ℝ) + 1)) + 2 * (Kc / ((N : ℝ) + 1)) = 4 * Kc / ((N : ℝ) + 1) := by
      ring
    linarith
  subst hqq
  have hθ : Measurable (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) := by fun_prop
  have hαD1 : α * D ≤ 1 := by
    have h1 : 1 ≤ 4 * Real.exp 4 := by
      have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4); linarith
    exact (le_mul_of_one_le_left hαD0 h1).trans hc2
  have hγ1 : ∀ x, |γ x| ≤ 1 := fun x => by
    rw [hγ x]; exact (abs_tiltedFieldOperator_le hα0 hP.abs_le γ x).trans hαD1
  have hγ'1 : ∀ x, |γ' x| ≤ 1 := fun x => by
    rw [hγ' x]; exact (abs_tiltedFieldOperator_le hα0 hP.abs_le γ' x).trans hαD1
  have hγγ : γ = γ' := eq_of_tiltedFieldOperator_fixedPoint (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) hθ hP.abs_le hP.measurable_fst hα0
    (by calc 4 * Real.exp 4 * α * D = 4 * Real.exp 4 * (α * D) := by ring
          _ ≤ 1 := hc2) hγm hγ'm hγ1 hγ'1 hγ hγ'
  exact ⟨rfl, by rw [hr, hr', hγγ], hγγ⟩

end SpinGlasses
