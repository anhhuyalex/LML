/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyFieldMoment
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedTilted
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import Mathlib.Algebra.Order.Chebyshev
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyDensity
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyIncrement

/-!
# Section 5.5: the three-site perturbation of the cavity energy (5.102)

To compare the Gibbs measure of the pair energy `V = pairFieldEnergy c u` on `m + 3` sites with the
product measure in which three chosen sites are decoupled, the three sites are split off. Their
interaction with the remaining `m` sites differs from the fixed-point field `ψ` (the book's
`γ`, at density `c (m + 3)`) by a quantity whose mean square for the Gibbs law of the old sites is
`O(c D)`. This is (5.98) at density `c m`, the shift of the density from `c m` to `c (m + 3)`,
and the bounded energy among the three sites.

## Main declarations

* `SpinGlasses.sq_add_add_add_le`: the elementary mean-square inequality for the decomposition.
* `SpinGlasses.abs_pairFieldEnergy_three_le`: the energy of three sites is at most `9 c D / 2`.
* `SpinGlasses.abs_pairDelta_le`: the uniform bound on the perturbation of the cavity energy.
* `SpinGlasses.integral_integral_pairDelta_sq_le`: its quenched second moment is at most
  `1200 c D` for every position of the three sites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset

namespace SpinGlasses

/-- The sum of three bounded errors and a bounded energy has a mean square bounded termwise. -/
theorem sq_add_add_add_le {t₀ t₁ t₂ ε₀ ε₁ ε₂ e κ : ℝ} (h₀ : |ε₀| ≤ 6 * κ) (h₁ : |ε₁| ≤ 6 * κ)
    (h₂ : |ε₂| ≤ 6 * κ) (he : |e| ≤ 9 / 2 * κ) :
    ((t₀ + ε₀) + (t₁ + ε₁) + (t₂ + ε₂) + e) ^ 2 ≤ 8 * (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2) + 945 * κ ^ 2 := by
  have h4 (a b c d : ℝ) : (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 4))) (f := ![a, b, c, d])
    simpa [Fin.sum_univ_four, add_assoc] using this
  have h2 (t ε : ℝ) (h : |ε| ≤ 6 * κ) : (t + ε) ^ 2 ≤ 2 * t ^ 2 + 72 * κ ^ 2 := by
    have : ε ^ 2 ≤ (6 * κ) ^ 2 := sq_le_sq' (by linarith [abs_le.1 h]) (abs_le.1 h).2
    nlinarith [sq_nonneg (t - ε)]
  have he2 : e ^ 2 ≤ (9 / 2 * κ) ^ 2 := sq_le_sq' (by linarith [abs_le.1 he]) (abs_le.1 he).2
  nlinarith [h4 (t₀ + ε₀) (t₁ + ε₁) (t₂ + ε₂) e, h2 t₀ ε₀ h₀, h2 t₁ ε₁ h₁, h2 t₂ ε₂ h₂]

/-- The energy among three sites is at most `9 c D / 2`. -/
theorem abs_pairFieldEnergy_three_le {u : ℝ → ℝ → ℝ} {D c : ℝ} (hu : ∀ x y, |u x y| ≤ D)
    (hc0 : 0 ≤ c) (y : Fin 3 → ℝ) : |pairFieldEnergy c u y| ≤ 9 / 2 * (c * D) := by
  refine (abs_pairFieldEnergy_le hu y).trans_eq ?_
  rw [abs_of_nonneg hc0]
  push_cast
  ring

/-- **A uniform bound on the perturbation of the cavity energy by three sites.** -/
theorem abs_pairDelta_le {u : ℝ → ℝ → ℝ} {D c : ℝ} (hu : ∀ x y, |u x y| ≤ D) (hc0 : 0 ≤ c)
    {m : ℕ} {ψ : ℝ → ℝ} (hψ1 : ∀ y, |ψ y| ≤ 1) (s : Fin m → ℝ) (y : Fin 3 → ℝ) :
    |c * ∑ i : Fin m, ∑ j : Fin 3, u (s i) (y j) - ∑ j, ψ (y j) + pairFieldEnergy c u y| ≤
      3 * (c * m * D) + 3 + 9 / 2 * (c * D) := by
  have h1 : |c * ∑ i : Fin m, ∑ j : Fin 3, u (s i) (y j)| ≤ 3 * (c * m * D) := by
    rw [abs_mul, abs_of_nonneg hc0]
    have h := Finset.abs_sum_le_card_mul_of_abs_le (fun i : Fin m => ∑ j : Fin 3, u (s i) (y j))
      (C := 3 * D) fun i => by
        simpa using Finset.abs_sum_le_card_mul_of_abs_le (fun j : Fin 3 => u (s i) (y j))
          (C := D) fun j => hu _ _
    simp only [Fintype.card_fin] at h
    calc c * |∑ i : Fin m, ∑ j : Fin 3, u (s i) (y j)| ≤ c * (m * (3 * D)) :=
          mul_le_mul_of_nonneg_left h hc0
      _ = 3 * (c * m * D) := by ring
  have h2 : |∑ j, ψ (y j)| ≤ 3 := by
    simpa using Finset.abs_sum_le_card_mul_of_abs_le (fun j : Fin 3 => ψ (y j)) (C := 1)
      fun j => hψ1 _
  have h3 := abs_pairFieldEnergy_three_le hu hc0 y
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)

/-- Removing three sites from the density `c (m + 3)` moves the fixed-point field by at most
`6 c D`. -/
theorem abs_fieldFixedPoint_sub_le_six_mul {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {m : ℕ} {c : ℝ} (hc : 0 ≤ c) {q : ℝ}
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) {ψ : ℝ → ℝ}
    (hψ1 : ∀ y, |ψ y| ≤ 1)
    (hψ : ∀ y, ψ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * ((m + 3 : ℕ) : ℝ)) u ψ y) (x : ℝ) :
    |fieldFixedPoint u (c * (m : ℝ)) q x - ψ x| ≤ 6 * (c * D) := by
  have hD : 0 ≤ D := hu.D_nonneg
  have hθ : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
  have hcm : 4 * Real.exp 4 * (c * (m : ℝ)) * D ≤ 1 :=
    le_trans (by gcongr; exact_mod_cast Nat.le_add_right m 3) hsmall
  obtain ⟨hψmm, hψm1, hψmfix⟩ := fieldFixedPoint_spec hu.abs_le hu.measurable_fst
    hu.continuous_snd (mul_nonneg hc (Nat.cast_nonneg m)) hcm q
  have h := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density
    (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) hθ hu.abs_le hu.measurable_fst
    (mul_nonneg hc (Nat.cast_nonneg _)) hsmall
    (measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu hθ hψ) hψmm hψ1 hψm1 hψ
    hψmfix x
  rw [abs_sub_comm]
  refine h.trans_eq ?_
  rw [show c * (m : ℝ) - c * ((m + 3 : ℕ) : ℝ) = -(3 * c) by push_cast; ring, abs_neg,
    abs_of_nonneg (by positivity)]
  ring

/-- The square of the perturbation of the cavity energy by three sites is at most eight times the
sum of the squared errors of the empirical field at the three sites, up to `945 (c D)²`. -/
theorem sq_pairDelta_le {u : ℝ → ℝ → ℝ} {D c : ℝ} (hu : ∀ x y, |u x y| ≤ D) (hc : 0 ≤ c)
    {m : ℕ} {ψ φ : ℝ → ℝ} (hφ : ∀ x, |φ x - ψ x| ≤ 6 * (c * D)) (s : Fin m → ℝ)
    (y : Fin 3 → ℝ) :
    (c * ∑ i, ∑ j, u (s i) (y j) - ∑ j, ψ (y j) + pairFieldEnergy c u y) ^ 2 ≤
      ∑ j, 8 * (c * ∑ i, u (s i) (y j) - φ (y j)) ^ 2 + 945 * (c * D) ^ 2 := by
  refine le_trans (le_of_eq ?_) ((sq_add_add_add_le (t₀ := c * ∑ i, u (s i) (y 0) - φ (y 0))
    (t₁ := c * ∑ i, u (s i) (y 1) - φ (y 1)) (t₂ := c * ∑ i, u (s i) (y 2) - φ (y 2))
    (hφ (y 0)) (hφ (y 1)) (hφ (y 2)) (abs_pairFieldEnergy_three_le hu hc y)).trans_eq ?_)
  · simp only [Fin.sum_univ_three, Finset.sum_add_distrib, mul_add]
    ring
  · rw [Fin.sum_univ_three, mul_add, mul_add]

/-- **The perturbation of the cavity energy by three sites, second moment (5.102).** For `m`
old sites with energy `E₁` and three removed sites at positions `y_j`, the interaction of the
removed sites with the old ones, minus the fixed-point field `ψ` at density `c (m + 3)`, plus the
energy among the removed sites, has mean square `O(c D)` for the Gibbs law of the old sites. -/
theorem integral_integral_pairDelta_sq_le {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {N m : ℕ} {c : ℝ}
    (hc : c = 1 / ((N : ℝ) + 1)) {q : ℝ}
    (hsmall : 4 * Real.exp 4 * (c * ((m + 3 : ℕ) : ℝ)) * D ≤ 1) {ψ : ℝ → ℝ}
    (hψ : ∀ y, ψ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
      (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (c * ((m + 3 : ℕ) : ℝ)) u ψ y)
    (y : Fin 3 → ℝ) :
    ∫ z, ∫ a, (c * ∑ i : Fin m, ∑ j : Fin 3, u (√q * z i + √(1 - q) * a i) (y j) -
        ∑ j, ψ (y j) + pairFieldEnergy c u y) ^ 2
      ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).tilted
        fun a => pairFieldEnergy c u (fun i => √q * z i + √(1 - q) * a i))
      ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) ≤ 1200 * (c * D) := by
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hum : Measurable (uncurry u) := hu.measurable_uncurry
  -- the fixed point equation and the contraction condition give `|ψ| ≤ α D ≤ 1`
  have hαD : c * ((m + 3 : ℕ) : ℝ) * D ≤ 1 :=
    le_one_of_four_mul_exp_four_mul_le_one (by positivity) (by rwa [← mul_assoc])
  have hcD : c * D ≤ 1 := (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc0
    (by exact_mod_cast Nat.le_add_left 1 (m + 2))) hD).trans hαD
  have hψ1 (y : ℝ) : |ψ y| ≤ 1 := by
    rw [hψ y]
    exact (abs_tiltedFieldOperator_le (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by positivity) hu.abs_le ψ y).trans hαD
  have hsm : 4 * Real.exp 4 * (c * (m : ℝ)) * D ≤ 1 :=
    le_trans (by gcongr; exact_mod_cast Nat.le_add_right m 3) hsmall
  obtain ⟨hφm, hφ1, hφ⟩ := fieldFixedPoint_spec hu.abs_le hu.measurable_fst hu.continuous_snd
    (mul_nonneg hc0 (Nat.cast_nonneg m)) hsm q
  have hE := measurable_pairFieldEnergy_mul_add_mul (M := m) hum c √q √(1 - q)
  have hum' (x : ℝ) (i : Fin m) : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      u (√q * p.1 i + √(1 - q) * p.2 i) x := (hu.measurable_fst x).comp (by fun_prop)
  -- the squared error of the empirical field at each of the three sites
  have hTm (j : Fin 3) : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) =>
      8 * (c * ∑ i, u (√q * p.1 i + √(1 - q) * p.2 i) (y j) -
        fieldFixedPoint u (c * m) q (y j)) ^ 2 :=
    ((((Finset.measurable_sum _ fun i _ => hum' (y j) i).const_mul c).sub_const _).pow_const
      2).const_mul 8
  have hTb (j : Fin 3) (z a : Fin m → ℝ) :
      |8 * (c * ∑ i, u (√q * z i + √(1 - q) * a i) (y j) - fieldFixedPoint u (c * m) q (y j)) ^ 2|
        ≤ 8 * (c * m * D + 1) ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    gcongr
    refine (abs_sub _ _).trans (add_le_add ?_ (hφ1 _))
    simpa using abs_mul_sum_le_mul_card_mul_of_abs_le hc0 univ _ fun i _ =>
      hu.abs_le (√q * z i + √(1 - q) * a i) (y j)
  have h98 (j : Fin 3) := integral_integral_sq_empiricalField_le hum hu.abs_le hsymm hc0 q
    (by rwa [← mul_assoc]) hφm hφ (y j)
  have h := integral_integral_tilted_le_card_mul_add (K := 8 * (8 * (c * D))) hE
    (fun z => isProbabilityMeasure_pi_tilted_pairFieldEnergy hum hu.abs_le c q z)
    ((((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      hum' (y j) i).const_mul c).sub_const _ |>.add_const _).pow_const 2) hTm
    (fun z a => (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _)
      (abs_pairDelta_le hu.abs_le hc0 hψ1 (fun i => √q * z i + √(1 - q) * a i) y) 2)) hTb
    (fun z a => sq_pairDelta_le hu.abs_le hc0
      (abs_fieldFixedPoint_sub_le_six_mul hu hc0 hsmall hψ1 hψ) _ y)
    fun j => by
      simp_rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h98 j) (by norm_num)
  refine h.trans ?_
  rw [Fintype.card_fin]
  push_cast
  nlinarith [mul_nonneg hc0 hD]

end SpinGlasses
