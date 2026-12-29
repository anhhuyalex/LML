/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityPath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel

/-!
# The deleted systems in the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, proof of Theorem 5.4.3, (5.52) and the comparison
(5.38) of Lemma 5.3.3 between the systems with `K` and `K* = K \ {k₀}` active constraints, for the
extended system with the background angle `φ` and the spin law `ρ` (see
`FieldFixedPointSymmetry`; `φ = 0`, `ρ = count` is the smart path). The observable
`A_*(y)² = (N⁻¹ ∑_{k∈K*} u(Y_k, y) - γ(y))²` depends on the quenched variables and the extended
state through the fields, which the spin-only comparison lemmas of `CavityModel` do not cover; here
the observable is any bounded measurable function of the quenched variable and the extended state,
through `integral_integral_tilted_le_exp_mul_of_abs_sub_le`.

* `SpinGlasses.sq_empiricalField_deleted_le_two_mul`: `E⟨A_*²⟩_* ≤ 2 E⟨A_*²⟩_{t,~}` when `αD ≤ 1/4`;
* `SpinGlasses.sq_empiricalField_deleted_le_add`: `E⟨A_*²⟩ ≤ E⟨A²⟩ + 5 D c` in the same system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

open scoped SpinGlasses.FieldEnergyNotation

section Model

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- `E⟨A_*(y)²⟩_* ≤ 2 E⟨A_*(y)²⟩_{t,~}`: Lemma 5.3.3 for the deleted system, the observable
depending on the fields, in the extended system. Needs `αD ≤ 1/4` so that `exp (2 αD) ≤ 2`. -/
theorem sq_empiricalField_deleted_le_two_mul (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card)
    (hαD : α * D ≤ 1 / 4) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (t q φ y : ℝ) :
    𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
        VK[c, u, K.erase k₀], ∅, t, q, φ, φ, P] ≤
      2 * 𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
        VK[c, u, K], ∅, t, q, φ, φ, P] := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hV := hu.toFieldOn (M := M) c K
  have hV' := hu.toFieldOn (M := M) c (K.erase k₀)
  have hKe : c * (K.erase k₀).card ≤ α :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_erase_le)) hc0).trans hα.ge
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = max (|c| * (K.card : ℝ) ^ 2 * D / 2)
      (|c| * ((K.erase k₀).card : ℝ) ^ 2 * D / 2) := ⟨_, rfl⟩
  have hB₀ : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ b := fun S =>
    (hV.le S).trans (hb ▸ le_max_left _ _)
  have hcard : (K \ K.erase k₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.erase_subset k₀ K), Finset.card_erase_of_mem hk₀]
    have := Finset.card_pos.2 ⟨k₀, hk₀⟩
    omega
  have hδ : ∀ S : Fin M → ℝ, |(VK[c, u, K.erase k₀] : (Fin M → ℝ) → ℝ) S -
      (VK[c, u, K] : (Fin M → ℝ) → ℝ) S| ≤ α * D := fun S => by
    rw [abs_sub_comm]
    refine (abs_pairFieldSum_sub_of_subset (c := c) hu.abs_le (Finset.erase_subset k₀ K) S).trans ?_
    rw [hcard, abs_of_nonneg hc0, hα]
    simp
  have hexp : Real.exp (2 * (α * D)) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
    have h2 : Real.exp (2 * (α * D)) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    refine h2.trans (h.le.trans_eq (by norm_num))
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  have hmain := integral_integral_tilted_le_exp_mul_of_abs_sub_le
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E₀ := fun p a => cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2 a)
    (E₁ := fun p a => cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1 p.2 a)
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable ∅ t q φ φ)
    (measurable_cavityFieldEnergyBg (N := N) hV'.measurable ∅ t q φ φ)
    (B := fun p => b + Real.sqrt (1 - t) * |p.1.2|) (fun p a => by
      have := cavityFieldEnergyBg_le hB₀ ∅ t q φ φ p.1 p.2 a
      linarith)
    (C := α * D)
    (fun p a => by
      rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, add_sub_add_left_eq_sub]
      exact hδ _)
    (P := P) (G := fun p a => (Aemp[c, u, γ, K.erase k₀, y,
      cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]) ^ 2)
    ((measurable_empiricalField hu.measurable_uncurry c γ y (K.erase k₀) ∅ t q φ φ).pow_const 2)
    (M := (2 * (α * D)) ^ 2) (fun p a => sq_nonneg _) (fun p a => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_empiricalField_le hu.abs_le hc0 hKe hγb _ y) 2)
  exact hmain.trans (mul_le_mul_of_nonneg_right hexp
    (integral_nonneg fun p => integral_nonneg fun a => sq_nonneg _))

/-- `E⟨A_*(y)²⟩ ≤ E⟨A(y)²⟩ + 5 D c` in the same extended system (`A_* = A - c u(Y_{k₀}, y)`,
(5.52)). -/
theorem sq_empiricalField_deleted_le_add (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card)
    (hαD : α * D ≤ 1) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (t q φ y : ℝ) :
    𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, V, ∅,
        t, q, φ, φ, P] ≤
      𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, V, ∅,
        t, q, φ, φ, P] + 5 * D * c := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hD := hu.D_nonneg
  have hKe : c * (K.erase k₀).card ≤ α :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_erase_le)) hc0).trans hα.ge
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg V ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg hVm hB ∅ t q φ φ p
  have hEm := measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ
  have hAb (J : Finset (Fin M)) (hJ : c * J.card ≤ α)
      (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)) :
      |Aemp[c, u, γ, J, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]| ≤ 2 * (α * D) :=
    abs_empiricalField_le hu.abs_le hc0 hJ hγb _ y
  have hδ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)) :
      |Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] -
        Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]| ≤ c * D := by
    have hsplit : Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] =
        Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] +
          c * u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k₀) y := by
      rw [← Finset.add_sum_erase K _ hk₀]; ring
    rw [hsplit, sub_add_cancel_left, abs_neg]
    exact (abs_mul _ _).trans_le
      (mul_le_mul (abs_of_nonneg hc0).le (hu.abs_le _ _) (abs_nonneg _) hc0)
  have h := integral_integral_tilted_sq_le_add_of_abs_sub_le
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) hEm hprob (P := P)
    (measurable_empiricalField hu.measurable_uncurry c γ y (K.erase k₀) ∅ t q φ φ)
    (measurable_empiricalField hu.measurable_uncurry c γ y K ∅ t q φ φ)
    (hAb _ hKe) (hAb K hα.ge) hδ
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (2 * (1 : ℝ) + 2 * 1) * (c * D) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hc0 hD)
    _ ≤ _ := by nlinarith [mul_nonneg hc0 hD]

end Model

end SpinGlasses
