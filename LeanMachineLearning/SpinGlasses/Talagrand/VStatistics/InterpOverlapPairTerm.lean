/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityMarginal
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceDerivativeTerm

/-!
# The pair terms of Corollary 5.5.3 for the interpolating system

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Theorem 5.5.8). The
bound of each pair term `a³ T₁(i, j) - r T₂(i, j)`, `i ≠ j`, of the derivative of the interpolating
average, from the extended-system bound (5.77).

## Main declarations

* `SpinGlasses.exists_abs_interpPairTerm_le`: the pair-term bound (5.80) at the level of one pair.
* `SpinGlasses.abs_cavityBg_tripleTerm_le`, `SpinGlasses.abs_interpEff_lastSpin_le`: the
  Cauchy-Schwarz bounds of the two correction terms by `ν(f²)^{1/2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- The smart-path energy of the effective energy is jointly measurable in the quenched
environment `(ω, z)` (disorder first) and the configuration. -/
theorem measurable_smartPathFieldEnergy_interpEff_prod {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) (s q t : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) × SmartPathState N M =>
      smartPathFieldEnergy interpEff[M, V, q, s, p.1.2] t p.1.1 p.2 :=
  (measurable_smartPathFieldEnergy_interpEff (N := N) (Ω' := Fin M → ℝ) measurable_id hV s q
    t).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst) |>.prodMk measurable_snd)

/-- The Gibbs laws of the effective energy of the interpolating system are probability laws, for
every finite nonzero spin law. -/
theorem isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff {N M : ℕ}
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (q t : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    IsProbabilityMeasure ((smartBase[ρ, M]).tilted
      (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1)) :=
  isProbabilityMeasure_tilted_smartPathFieldEnergy (hV.interpEffectiveExplicit hs q p.2).measurable
    (hV.interpEffectiveExplicit hs q p.2).le p.1 t

/-- **Bound of an extended triple term by the second moment of the observable.** -/
theorem abs_cavityBg_tripleTerm_le {ι : Type*} [Fintype ι] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    [NeZero ρ] {s t q φ : ℝ} (hcφ : Real.cos φ = Real.sqrt s)
    (hsφ : Real.sin φ = Real.sqrt (1 - s))
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (F : (ι → PerceptronSpin N) → ℝ) (i j : ι) (k₀ k₁ k₂ : Fin M) :
    |𝔼νBg⟨F (fun r => (σ r).1.1) *
          ((((σ i).1.1.2 : ℤ) : ℝ) * (((σ j).1.1.2 : ℤ) : ℝ) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₂)))⟩[
          p, σ; ρ, ι, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, ∅, t, q, φ, φ, P]| ≤
      D ^ 2 * √(𝔼ρ⟨F (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
        fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t, P]) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_partial_le 0 0)
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite F
  have hΦ : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (ι → SmartPathState N M × (Fin M → ℝ)) => F fun r => (b.2 r).1.1 :=
    (measurable_of_finite F).comp (measurable_pi_iff.2 fun r => by fun_prop)
  have hmargBg := integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin (R := ι)
    (ρ := ρ) hV.measurable (fun S => hV.le S) (∅ : Finset (Fin M)) t q φ P
    (fun s : ι → PerceptronSpin N => F s ^ 2)
  simp only [hcφ, hsφ] at hmargBg
  rw [← hmargBg]
  have hprobBg : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2)) :=
    fun p => isProbabilityMeasure_tilted_cavityFieldEnergyBg hV.measurable
      (fun S => hV.le S) ∅ t q φ φ p
  refine abs_integral_integral_pi_tilted_le_mul_sqrt
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ
      p.1 p.2 x)
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable ∅ t q φ φ)
    (fun p => by exact hprobBg p) (P := P)
    (G := fun p σ => F (fun r => (σ r).1.1) *
          ((((σ i).1.1.2 : ℤ) : ℝ) * (((σ j).1.1.2 : ℤ) : ℝ) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₂))))
    (Φ := fun p σ => F fun r => (σ r).1.1)
    hΦ (C := C) (fun _ _ => hC _) (B := D ^ 2) (sq_nonneg D) fun p σ => ?_
  rw [abs_mul, mul_comm, abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one,
    abs_units_cast_eq_one, one_mul, one_mul, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hu.abs_partial_le _ _) (hu.abs_partial_le _ _)
    (abs_nonneg _) hD) (abs_nonneg _)

/-- **Bound of the last-spin term by the second moment of the observable.** -/
theorem abs_interpEff_lastSpin_le {ι : Type*} [Fintype ι] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    [NeZero ρ] {s : ℝ} (hs1 : s ≤ 1) (t q : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (F : (ι → PerceptronSpin N) → ℝ) (i j : ι) :
    |𝔼ρ⟨F (fun r => (σ r).1) * lastSpinKernel (σ i) (σ j)⟩[p, σ; ρ, ι,
        fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t, P]| ≤
      √(𝔼ρ⟨F (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
        fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t, P]) := by
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite F
  have hprobEff : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      ((smartBase[ρ, M]).tilted
        (smartPathFieldEnergy interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, p.2] t
          p.1)) :=
    fun p => isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff hV hs1 q t p
  have hEmEff := measurable_smartPathFieldEnergy_interpEff_prod (N := N) (M := M)
    hV.measurable s q t
  have hΦ : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) × (ι → SmartPathState N M) =>
      F fun r => (b.2 r).1 :=
    (measurable_of_finite F).comp (measurable_pi_iff.2 fun r => by fun_prop)
  have h := abs_integral_integral_pi_tilted_le_mul_sqrt
    (Ω := SmartPathDisorder N M × (Fin M → ℝ)) (α := SmartPathState N M) (ι := ι)
    (μ := smartBase[ρ, M])
    (E := fun p => smartPathFieldEnergy interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s,
      p.2] t p.1)
    hEmEff
    (fun p => by exact hprobEff p) (P := P)
    (G := fun p σ => F (fun r => (σ r).1) * lastSpinKernel (σ i) (σ j))
    (Φ := fun p σ => F fun r => (σ r).1) hΦ (C := C) (fun _ _ => hC _) (B := 1) zero_le_one
    (fun p σ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_lastSpinKernel_le _ _) (abs_nonneg _))
  rwa [one_mul] at h

/-- **The pair terms of Corollary 5.5.3 for the interpolating system.** This is (5.77) (the
unconditional extended-system theorem `exists_abs_sub_pairTripleKernelBg_le`) for the observable
`f ∘ (some ∘ some)` of four replicas, with `α³` replaced by `a³`, `a = M/(N+1)`, and `α r*` by `r`
(error `ρ'`), compared with the last-spin term `T₂` of the effective system: for `i ≠ j`,
`|a³ T₁(i, j) - r T₂(i, j)| ≤ L a² D X Y + (Kc/√(N+1) + L ρ') X`, `X² = ν(f²)`,
`Y² = ν(R₁₂²)`, where `ν` is the Gibbs law of `interpEff` at `t` averaged over `P`. Here
`cos φ = √s`, `sin φ = √(1-s)`, and `T₁` is the extended-system pair term of
`cavityFieldEnergyBg` (`J = ∅`, the book's `Y` field vector). -/
theorem exists_abs_interpPairTerm_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α r ρ' : ℝ},
      α = K.card / ((N : ℝ) + 1) → 0 ≤ ρ' → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {s t q φ : ℝ},
      s ≤ 1 → Real.cos φ = Real.sqrt s → Real.sin φ = Real.sqrt (1 - s) →
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      |r - α * rStar[q, γ]| ≤ ρ' → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
      ∀ T₁ T₂ : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ,
      (∀ i j, T₁ i j = 𝔼νBg⟨f (fun r => (σ (some (some r))).1.1) *
          ((((σ i).1.1.2 : ℤ) : ℝ) * (((σ j).1.1.2 : ℤ) : ℝ) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₂)))⟩[
          p, σ; ρ, Option (Option (Fin 2)), pairFieldEnergy (1 / ((N : ℝ) + 1)) u, ∅, t, q, φ, φ,
          (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) →
      (∀ i j, T₂ i j = 𝔼ρ⟨f (fun r => (σ (some (some r))).1) *
          lastSpinKernel (σ i) (σ j)⟩[p, σ; ρ, Option (Option (Fin 2)),
          fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
          (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) →
      ∀ i j : Option (Option (Fin 2)), i ≠ j →
      |((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * T₁ i j - r * T₂ i j| ≤
        L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        (Kc / √((N : ℝ) + 1) + L * ρ') *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  obtain ⟨c1, L1, hc1, hL1, H⟩ := exists_abs_sub_pairTripleKernelBg_le
  refine ⟨max c1 1, max (L1 ^ 4) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    zero_le_one.trans (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  obtain ⟨Kc1, hKc1, Hn⟩ := H hu hsymm 4
  refine ⟨Kc1 + 9, by positivity, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 v α r ρ' hα hρ' hc hD1 ρ _ _ s t q φ hs hcφ hsφ ht hq γ
    hγm hγ hr f T₁ T₂ hT₁ hT₂ i j hij
  have hD : 0 ≤ D := hP.D_nonneg
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hJcard : J.card = 3 := by
    rw [hJ]; exact Finset.card_eq_three.2 ⟨k₀, k₁, k₂, h01, h02, h12, rfl⟩
  have hKcard : K.card + 3 = M := by
    have h3 : J.card ≤ M := by simpa using Finset.card_le_univ J
    rw [hK, Finset.card_compl, Fintype.card_fin]
    omega
  have haM0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg haM0 hD) (le_max_right c1 1)).trans hc
  have hc1' : c1 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg haM0 hD)).trans hc
  have h77 := Hn (ι := Option (Option (Fin 2))) (by simp) hJ hK h01 h02 h12 hij v hα hc1' hD1
    (ρ := ρ) (φ := φ) ht hq hγm hγ (fun s => f fun r => s (some (some r)))
  simp only [cavityFieldEnergyBg_self (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J ∅ t q φ,
    cavityFieldVecBg_self J ∅ t q φ, hcφ, hsφ] at h77
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hs1 : s ≤ 1 := hs
  have hprob := isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff (ρ := ρ) hV hs1 q t
    (M := M) (N := N)
  have hEm := measurable_smartPathFieldEnergy_interpEff_prod (N := N) (M := M) hV.measurable s q t
  have hPd : IsProbabilityMeasure ((smartPathDisorder (Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin N => gaussianReal 0 1) v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    rw [smartPathDisorder_eq]; infer_instance
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFι : Measurable fun σ : Option (Option (Fin 2)) → SmartPathState N M =>
      f fun r => (σ (some (some r))).1 :=
    measurable_spin_only (fun s : Option (Option (Fin 2)) → PerceptronSpin N =>
      f fun r => s (some (some r)))
  have hFR : Measurable fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1 :=
    measurable_spin_only f
  have hmarg : 𝔼ρ⟨(f fun r => (σ (some (some r))).1) ^ 2⟩[p, σ; ρ, Option (Option (Fin 2)),
      fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
      (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ρ⟨(f fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
      (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    integral_congr_ae (ae_of_all _ fun p => by
      have := hprob p
      exact integral_pi_comp_injective ((smartBase[ρ, M]).tilted
        (smartPathFieldEnergy interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, p.2] t p.1))
        (R := Fin 2) (R' := Option (Option (Fin 2))) (ρ := fun r => some (some r))
        (fun _ _ h => by simpa using h)
        (fun τ : Fin 2 → SmartPathState N M => (f fun r => (τ r).1) ^ 2)
        (hFR.pow_const 2).aestronglyMeasurable)
  have hmargBg := integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin
    (R := Option (Option (Fin 2))) (ρ := ρ) hV.measurable (fun S => hV.le S)
    (∅ : Finset (Fin M)) t q φ
    ((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (fun s : Option (Option (Fin 2)) → PerceptronSpin N => (f fun r => s (some (some r))) ^ 2)
  simp only [hcφ, hsφ] at hmargBg
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = √(𝔼ρ⟨(f fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
      (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
        gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact Real.sqrt_nonneg _
  rw [← hX]
  have hCb : |T₁ i j| ≤ D ^ 2 * X := by
    have h := abs_cavityBg_tripleTerm_le hP (ρ := ρ) (t := t) (q := q) (P := (smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) hcφ hsφ
      (fun s : Option (Option (Fin 2)) → PerceptronSpin N => f fun r => s (some (some r))) i j
      k₀ k₁ k₂
    rw [hmarg] at h
    rw [hT₁ i j, hX]
    exact h
  have hEb : |T₂ i j| ≤ X := by
    have h := abs_interpEff_lastSpin_le hP (ρ := ρ) (P := (smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) hs1 t q
      (fun s : Option (Option (Fin 2)) → PerceptronSpin N => f fun r => s (some (some r))) i j
    rw [hmarg] at h
    rw [hT₂ i j, hX]
    exact h
  have hsm : √((N : ℝ) + 1) ≤ (N : ℝ) + 1 := by
    refine Real.sqrt_le_iff.2 ⟨hm0.le, ?_⟩
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hMm : (M : ℝ) = K.card + 3 := by exact_mod_cast hKcard.symm
  have e2 : T₂ i j = ∫ p, ∫ σ : Option (Option (Fin 2)) → SmartPathState N M,
      ((((σ i).1.2 : ℤ) : ℝ) * (((σ j).1.2 : ℤ) : ℝ)) * (f fun r => (σ (some (some r))).1)
        ∂(Measure.pi fun _ : Option (Option (Fin 2)) => (smartBase[ρ, M]).tilted
          (smartPathFieldEnergy interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, p.2] t
            p.1))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    rw [hT₂ i j]
    refine integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun σ => ?_))
    simp only [lastSpinKernel_eq]
    ring
  refine abs_pairTerm_arith hD (by rw [hα]; positivity) ?_ ?_ hm0 (Real.sqrt_pos.2 hm0) hsm haD
    hr hρ' hX0 (Real.sqrt_nonneg _) (le_max_left _ _) (le_max_right _ _) ?_
    (by simpa using hCb) (by simpa using hEb)
  · rw [hα, hMm]
    exact div_le_div_of_nonneg_right (by linarith) hm0.le
  · rw [hα, hMm]
    field_simp
    ring
  · rw [hT₁ i j, e2]
    rw [hmarg, ← hX] at h77
    exact h77

end SpinGlasses
