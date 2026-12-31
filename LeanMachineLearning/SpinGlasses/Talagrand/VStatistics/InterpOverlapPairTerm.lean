/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceDerivativeTerm
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFirstMoment
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.PairTripleKernelBound

/-!
# The pair terms of Corollary 5.5.3 for the interpolating system

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Theorem 5.5.8). The
bound of each pair term `a³ T₁(i, j) - r T₂(i, j)`, `i ≠ j`, of the derivative of the interpolating
average, from the extended-system bound (5.77).

## Main declarations

* `SpinGlasses.exists_abs_interpPairTerm_le`: the pair-term bound (5.80) at the level of one pair.
* `SpinGlasses.integral_integral_pi_tilted_interpEff_comp_injective`: the average of an observable
  does not change when its replicas are relabelled by an injective map.
* `SpinGlasses.abs_cavityBg_tripleTerm_le`, `SpinGlasses.abs_interpEff_lastSpin_le`: the
  Cauchy-Schwarz bounds of the two correction terms by `ν(f²)^{1/2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- The law of the disorder `(ω, z)` for standard Gaussian rows. -/
local notation "Gω[" N ", " M ", " v "]" =>
  Measure.prod (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
    gaussianReal 0 1) v) (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The smart-path energy of the effective energy is jointly measurable in the quenched
environment `(ω, z)` (disorder first) and the configuration. -/
theorem measurable_smartPathFieldEnergy_interpEff_prod {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) (s q t : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) × SmartPathState N M =>
      smartPathFieldEnergy interpEff[M, V, q, s, p.1.2] t p.1.1 p.2 := by
  -- elaborate the composition before comparing it with the goal (much cheaper unification)
  have h := (measurable_smartPathFieldEnergy_interpEff (N := N) (Ω' := Fin M → ℝ) measurable_id hV
    s q t).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst) |>.prodMk measurable_snd)
  exact h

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
    {s t q φ : ℝ} (hcφ : Real.cos φ = Real.sqrt s)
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
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
  have hΦ : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (ι → SmartPathState N M × (Fin M → ℝ)) => F fun r => (b.2 r).1.1 :=
    (measurable_of_finite F).comp (measurable_pi_iff.2 fun r => by fun_prop)
  have hmargBg := integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin (R := ι)
    (ρ := ρ) hV.measurable (fun S => hV.le S) (∅ : Finset (Fin M)) t q φ P
    (fun s : ι → PerceptronSpin N => F s ^ 2)
  simp only [hcφ, hsφ] at hmargBg
  rw [← hmargBg]
  refine abs_integral_integral_pi_tilted_le_mul_sqrt
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ
      p.1 p.2 x)
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable ∅ t q φ φ)
    (P := P)
    (G := fun p σ => F (fun r => (σ r).1.1) *
          ((((σ i).1.1.2 : ℤ) : ℝ) * (((σ j).1.1.2 : ℤ) : ℝ) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₂))))
    (Φ := fun p σ => F fun r => (σ r).1.1)
    hΦ (C := C) (fun _ _ => hC _) (B := D ^ 2) (sq_nonneg D) fun p σ => ?_
  rw [mul_comm]
  simp only [abs_mul, abs_unit_intCast, one_mul, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hu.abs_partial_le _ _) (hu.abs_partial_le _ _)
    (abs_nonneg _) hD) (abs_nonneg _)

/-- **Bound of the last-spin term by the second moment of the observable.** -/
theorem abs_interpEff_lastSpin_le {ι : Type*} [Fintype ι] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {N M : ℕ} {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    {s : ℝ} (t q : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (F : (ι → PerceptronSpin N) → ℝ) (i j : ι) :
    |𝔼ρ⟨F (fun r => (σ r).1) * lastSpinKernel (σ i) (σ j)⟩[p, σ; ρ, ι,
        fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t, P]| ≤
      √(𝔼ρ⟨F (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, ι,
        fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t, P]) := by
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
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
    (P := P)
    (G := fun p σ => F (fun r => (σ r).1) * lastSpinKernel (σ i) (σ j))
    (Φ := fun p σ => F fun r => (σ r).1) hΦ (C := C) (fun _ _ => hC _) (B := 1) zero_le_one
    (fun p σ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_lastSpinKernel_le _ _) (abs_nonneg _))
  rwa [one_mul] at h

/-- **Replica marginal of the interpolating average.** A spin observable of the replicas `e r`,
`e : R → R'` injective, has the same average over the `R'`-fold Gibbs measure of `interpEff` as the
observable of the replicas `r` over the `R`-fold one. -/
theorem integral_integral_pi_tilted_interpEff_comp_injective {N M : ℕ} {R R' : Type*} [Fintype R]
    [Fintype R'] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (q t : ℝ)
    (P : Measure (SmartPathDisorder N M × (Fin M → ℝ))) {e : R → R'} (he : Function.Injective e)
    (F : (R → PerceptronSpin N) → ℝ) :
    𝔼ρ⟨F (fun r => (σ (e r)).1)⟩[p, σ; ρ, R', fun z => interpEff[M, V, q, s, z], t, P] =
      𝔼ρ⟨F (fun r => (σ r).1)⟩[p, σ; ρ, R, fun z => interpEff[M, V, q, s, z], t, P] :=
  integral_congr_ae (ae_of_all _ fun p => by
    have := isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff (ρ := ρ) hV hs q t p
    exact integral_pi_comp_injective _ he (fun τ : R → SmartPathState N M => F fun r => (τ r).1)
      (measurable_spin_only F).aestronglyMeasurable)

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
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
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
          Gω[N, M, v]]) →
      (∀ i j, T₂ i j = 𝔼ρ⟨f (fun r => (σ (some (some r))).1) *
          lastSpinKernel (σ i) (σ j)⟩[p, σ; ρ, Option (Option (Fin 2)),
          fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
          Gω[N, M, v]]) →
      ∀ i j : Option (Option (Fin 2)), i ≠ j →
      |((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * T₁ i j - r * T₂ i j| ≤
        L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            Gω[N, M, v]]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            Gω[N, M, v]]) +
        (Kc / √((N : ℝ) + 1) + L * ρ') *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            Gω[N, M, v]]) := by
  obtain ⟨c1, L1, hc1, hL1, H⟩ := exists_abs_sub_pairTripleKernelBg_le
  refine ⟨max c1 1, max (L1 ^ 4) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    zero_le_one.trans (le_max_right _ _), ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  have hP := hu.toPairPotential
  obtain ⟨Kc1, hKc1, Hn⟩ := H hu hsymm 4
  refine ⟨Kc1 + 9, by positivity, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 v α r ρ' hα hρ' hc hD1 ρ _ _ s t q φ hs hcφ hsφ ht hq γ
    hγ hr f T₁ T₂ hT₁ hT₂ i j hij
  have hD : 0 ≤ D := hP.D_nonneg
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have haM0 : 0 ≤ (M : ℝ) / ((N : ℝ) + 1) := by positivity
  have haD : (M : ℝ) / ((N : ℝ) + 1) * D ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg haM0 hD) (le_max_right c1 1)).trans hc
  have hc1' : c1 * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg haM0 hD)).trans hc
  have h77 := Hn (ι := Option (Option (Fin 2))) (by simp) hJ hK h01 h02 h12 hij v hα hc1' hD1
    (ρ := ρ) (φ := φ) ht hq hγ (fun s => f fun r => s (some (some r)))
  simp only [cavityFieldEnergyBg_self (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) J ∅ t q φ,
    cavityFieldVecBg_self J ∅ t q φ, hcφ, hsφ] at h77
  have hmarg := integral_integral_pi_tilted_interpEff_comp_injective (ρ := ρ)
    (hu.toField (M := M) (1 / ((N : ℝ) + 1))) hs q t Gω[N, M, v]
    ((Option.some_injective _).comp (Option.some_injective (Fin 2))) fun s => f s ^ 2
  simp only [Function.comp_apply] at hmarg
  have hCb := abs_cavityBg_tripleTerm_le hP (ρ := ρ) (t := t) (q := q) (P := Gω[N, M, v]) hcφ hsφ
    (fun s : Option (Option (Fin 2)) → PerceptronSpin N => f fun r => s (some (some r))) i j
    k₀ k₁ k₂
  have hEb := abs_interpEff_lastSpin_le hP (ρ := ρ) (s := s) (P := Gω[N, M, v]) t q
    (fun s : Option (Option (Fin 2)) → PerceptronSpin N => f fun r => s (some (some r))) i j
  rw [hmarg] at h77 hCb hEb
  have hMm : (M : ℝ) = K.card + 3 := by
    have h3 := Finset.card_eq_three.2 ⟨k₀, k₁, k₂, h01, h02, h12, rfl⟩
    have h4 : K.card + 3 = M := by
      rw [hK, hJ, ← h3]
      exact (Finset.card_compl_add_card _).trans (Fintype.card_fin M)
    exact_mod_cast h4.symm
  refine abs_pow_three_mul_sub_mul_le hD (by rw [hα]; positivity) ?_ ?_
    (Real.sqrt_pos.2 hm0) (Real.sqrt_le_self_iff.2 (Or.inr (le_add_of_nonneg_left N.cast_nonneg)))
    haD hr hρ' (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (le_max_left _ _) (le_max_right _ _) ?_
    (by rw [hT₁ i j]; exact hCb) (by rw [hT₂ i j]; exact hEb)
  · rw [hα, hMm]
    exact div_le_div_of_nonneg_right (by linarith) hm0.le
  · rw [hα, hMm]
    field_simp
    ring
  · rw [hT₁ i j, hT₂ i j]
    simpa only [lastSpinKernel_eq, mul_comm (f _)] using h77

end SpinGlasses
