/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Moments.Covariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.OverlapCovariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSampled
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSymmetry

/-!
# The covariance of two overlaps at a level of a tilted chain

We use the setting of the file `TiltedChainSampled.lean`: the last function of a recursion of Parisi
type is the logarithm of a partition function of a group of configurations, and the spins are
characters of the group. Two replicas at the level `j` are
independent given the position `X j`. For two characters `χ` and `ψ`, for example the spins at two
sites, the covariance of the overlaps `χ σ¹ * χ σ²` and `ψ σ¹ * ψ σ²` is
`𝔼 ⟨χ ψ⟩ ^ 2 - 𝔼 ⟨χ⟩ ^ 2 * 𝔼 ⟨ψ⟩ ^ 2`, where `⟨·⟩` is the mean at the level `j`.

## Main results

* `ProbabilityTheory.integral_sq_levelMean_mul_sub_eq`: this covariance is expressed by the
  conditional covariance `⟨χ ψ⟩ - ⟨χ⟩ * ⟨ψ⟩` and by the realized gains `2 * ⟨χ⟩ - ⟨χ⟩ ^ 2`.
* `ProbabilityTheory.integral_mul_residual_mul_residual_eq`: in means with a weight, the product of
  the residuals `1 - ⟨χ⟩` and `1 - ⟨ψ⟩` can be replaced by the conditional covariance.
* `ProbabilityTheory.levelMean_character_symmetry`: the mean of a character at a level is multiplied
  by the value of the character under a symmetry.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*, Lemma 3.3.
-/

public section

open MeasureTheory Function

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {E : Type*} [AddCommMonoid E]
  {A : ∀ i, T i → E} {ν : ∀ i, Measure (T i)} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ}
  {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableMul 𝒢] {ρ : Measure 𝒢}
  [ρ.IsMulLeftInvariant] {v : 𝒢 → E → ℝ} {R : 𝒢 → E → E} {Θ : 𝒢 → ∀ i, T i ≃ᵐ T i}
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))
  (hVn : ∀ x, V n x = Real.log (∫ σ, Real.exp (v σ x) ∂ρ))
  (hΘ : ∀ τ i, MeasurePreserving (Θ τ i) (ν i) (ν i))
  (hR : ∀ τ i x z, R τ (x + A i z) = R τ x + A i (Θ τ i z))
  (hv : ∀ τ σ x, v (τ * σ) (R τ x) = v σ x)
  [IsProbabilityMeasure ρ] [∀ i, IsProbabilityMeasure (ν i)] [MeasurableSpace E]
  [MeasurableAdd₂ E] (hvm : Measurable (uncurry v))
  (hvi : ∀ x, Integrable (fun σ => Real.exp (v σ x)) ρ) {χ ψ : 𝒢 →* ℤˣ}
  (hχ : Measurable fun σ => ((χ σ : ℤ) : ℝ)) (hψ : Measurable fun σ => ((ψ σ : ℤ) : ℝ))
  (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j))
  (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))
  (hR0 : ∀ τ, R τ 0 = 0)

/-- The law of the chain given that the sampled configuration is `1`. -/
local notation "𝐆" => Measure.tilted (Measure.tilted (Measure.pi ν) (tiltedChainLogDensity A ζ V n))
  fun y => v 1 (tiltedChainPosition A n y) - V n (tiltedChainPosition A n y)

/-- The mean of the character `χ` at the level `j`, as a function of the steps. -/
local notation "⟪" χ "⟫[" j "]" => fun y => tiltedChainMean A ν ζ V
  (fun x => ∫ σ, ((Units.val (χ σ) : ℤ) : ℝ) ∂Measure.tilted ρ fun σ => v σ x) j
    (tiltedChainPosition A j y)

include hV hVn hΘ hR hv hvm hvi hA hVm hi hR0

include hχ in
/-- The mean of a character at the level `j` is measurable, bounded by `1` and a function of the
first `j` steps, and it is multiplied by the value of the character under a symmetry. -/
theorem levelMean_character_symmetry {j : ℕ} (hj : j ≤ n) :
    Measurable ⟪χ⟫[j] ∧ (∀ y, |⟪χ⟫[j] y| ≤ 1) ∧ DependsOn ⟪χ⟫[j] {k | k.val < j} ∧
      ∀ τ y, ⟪χ⟫[j] (fun i => Θ τ i (y i)) = (χ τ : ℤ) * ⟪χ⟫[j] y := by
  have hm := measurable_integral_tilted_uncurry (ρ := ρ) hvm hχ
  refine ⟨(measurable_tiltedChainMean hA hVm hm hj).comp (measurable_tiltedChainPosition hA j),
    fun y => abs_tiltedChainMean_le hi (abs_integral_character_tilted_le hvi χ) hj _,
    fun y y' h => ?_, fun τ y => ?_⟩
  · exact congrArg _ (dependsOn_tiltedChainPosition A j h)
  · simp only [tiltedChainPosition_comp_symmetry (hR0 τ) (hR τ) hj]
    exact tiltedChainMean_character_comp hV hVn hΘ hR hv χ τ hj _

include hχ hψ

/-- **The covariance of two overlaps at a level,** for two characters `χ` and `ψ`. All means are for
the law of the steps given that the sampled configuration is `1`. The squares of the level means are
invariant under the symmetries, so they have the same means for the law of the chain. -/
theorem integral_sq_levelMean_mul_sub_eq {j : ℕ} (hj : j ≤ n) :
    ∫ y, ⟪(χ * ψ)⟫[j] y ^ 2 ∂𝐆 - (∫ y, ⟪χ⟫[j] y ^ 2 ∂𝐆) * ∫ y, ⟪ψ⟫[j] y ^ 2 ∂𝐆 =
      ∫ y, (⟪(χ * ψ)⟫[j] y - ⟪χ⟫[j] y * ⟪ψ⟫[j] y) ^ 2 ∂𝐆 +
        cov[fun y => 2 * ⟪χ⟫[j] y - ⟪χ⟫[j] y ^ 2, fun y => 2 * ⟪ψ⟫[j] y - ⟪ψ⟫[j] y ^ 2; 𝐆] -
          2 * ∫ y, ⟪χ⟫[j] y * ⟪ψ⟫[j] y * (⟪(χ * ψ)⟫[j] y - ⟪χ⟫[j] y * ⟪ψ⟫[j] y) ∂𝐆 := by
  have := isProbabilityMeasure_tilted_tiltedChain_of_symmetry hV hVn hΘ hR hv hvm hvi hA hVm hi hR0
  have hχψ : Measurable fun σ => (((χ * ψ) σ : ℤ) : ℝ) := by
    simp only [mul_apply, Units.val_mul, Int.cast_mul]
    exact hχ.mul hψ
  obtain ⟨m1, b1, d1, s1⟩ :=
    levelMean_character_symmetry hV hVn hΘ hR hv hvm hvi hχ hA hVm hi hR0 hj
  obtain ⟨m2, b2, d2, s2⟩ :=
    levelMean_character_symmetry hV hVn hΘ hR hv hvm hvi hψ hA hVm hi hR0 hj
  obtain ⟨m3, b3, -, -⟩ :=
    levelMean_character_symmetry hV hVn hΘ hR hv hvm hvi hχψ hA hVm hi hR0 hj
  have key {φ : 𝒢 →* ℤˣ} (hφ : Measurable fun σ => ((φ σ : ℤ) : ℝ)) (a b : ℕ)
      (h : ∀ τ, ((χ τ : ℤ) : ℝ) ^ a * ((ψ τ : ℤ) : ℝ) ^ b = (φ τ : ℤ)) :
      ∫ y, ⟪χ⟫[j] y ^ a * ⟪ψ⟫[j] y ^ b ∂𝐆 = ∫ y, ⟪χ⟫[j] y ^ a * ⟪ψ⟫[j] y ^ b * ⟪φ⟫[j] y ∂𝐆 := by
    refine integral_tilted_eq_integral_mul_levelMean hV hVn hΘ hR hv hvm hvi hA hVm hi hR0 hφ hj
      (H := fun y => ⟪χ⟫[j] y ^ a * ⟪ψ⟫[j] y ^ b) (C := 1) ((m1.pow_const a).mul (m2.pow_const b))
      (fun y => ?_) (fun y y' h => ?_) fun τ y => ?_
    · rw [abs_mul, abs_pow, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (b1 y)) (pow_le_one₀ (abs_nonneg _) (b2 y))
        (by positivity) zero_le_one).trans_eq (one_mul 1)
    · simp only [d1 h, d2 h]
    · simp only [s1, s2, mul_pow, ← h]
      ring
  have sq1 (φ : 𝒢 →* ℤˣ) (τ : 𝒢) : ((φ τ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (φ τ) with h | h <;> simp [h]
  refine integral_sq_sub_mul_integral_sq_eq m1 m2 m3 b1 b2 b3 ?_ ?_ ?_ ?_ ?_
  · simpa [← pow_two] using key hχ 1 0 (by simp)
  · simpa [← pow_two] using key hψ 0 1 (by simp)
  · simpa using key hχψ 1 1 (by simp)
  · have h := key hχ 1 2 (by simp [sq1])
    simp only [pow_one] at h
    exact h.trans (integral_congr_ae (ae_of_all _ fun y => by ring))
  · have h := key hψ 2 1 (by simp [sq1])
    simp only [pow_one] at h
    exact h.trans (integral_congr_ae (ae_of_all _ fun y => by ring))

/-- **The conditional covariance from the residuals.** Let `B` be a bounded function of the first
`j` steps that is multiplied by `χ τ * ψ τ` under the symmetry `τ`. Given that the sampled
configuration is `1`, the residuals of `χ` and `ψ` at the level `j` are `1 - ⟨χ⟩` and `1 - ⟨ψ⟩`. In
the mean with the weight `B`, their product can be replaced by the conditional covariance
`⟨χ ψ⟩ - ⟨χ⟩ * ⟨ψ⟩`. -/
theorem integral_mul_residual_mul_residual_eq {j : ℕ} (hj : j ≤ n) {B : (∀ i, T i) → ℝ}
    (hB : Measurable B) {C : ℝ} (hC : ∀ y, |B y| ≤ C) (hBj : DependsOn B {k | k.val < j})
    (hBΘ : ∀ τ y, B (fun i => Θ τ i (y i)) = (χ τ : ℤ) * (ψ τ : ℤ) * B y) :
    ∫ y, B y * ((1 - ⟪χ⟫[j] y) * (1 - ⟪ψ⟫[j] y)) ∂𝐆 =
      ∫ y, B y * (⟪(χ * ψ)⟫[j] y - ⟪χ⟫[j] y * ⟪ψ⟫[j] y) ∂𝐆 := by
  have := isProbabilityMeasure_tilted_tiltedChain_of_symmetry hV hVn hΘ hR hv hvm hvi hA hVm hi hR0
  have hχψ : Measurable fun σ => (((χ * ψ) σ : ℤ) : ℝ) := by
    simp only [mul_apply, Units.val_mul, Int.cast_mul]
    exact hχ.mul hψ
  obtain ⟨m1, b1, d1, s1⟩ :=
    levelMean_character_symmetry hV hVn hΘ hR hv hvm hvi hχ hA hVm hi hR0 hj
  obtain ⟨m2, b2, d2, s2⟩ :=
    levelMean_character_symmetry hV hVn hΘ hR hv hvm hvi hψ hA hVm hi hR0 hj
  obtain ⟨m3, b3, -, -⟩ :=
    levelMean_character_symmetry hV hVn hΘ hR hv hvm hvi hχψ hA hVm hi hR0 hj
  have sq1 (φ : 𝒢 →* ℤˣ) (τ : 𝒢) : ((φ τ : ℤ) : ℝ) * (φ τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (φ τ) with h | h <;> simp [h]
  have bd {g : (∀ i, T i) → ℝ} (hg : ∀ y, |g y| ≤ 1) (y : ∀ i, T i) : |B y * g y| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg y)).trans (hC y)
  have int {g : (∀ i, T i) → ℝ} (hm : Measurable g) (hg : ∀ y, |g y| ≤ 1) :
      Integrable (fun y => B y * g y) 𝐆 :=
    .of_bound (hB.mul hm).aestronglyMeasurable C (ae_of_all _ (bd hg))
  have e0 : ∫ y, B y ∂𝐆 = ∫ y, B y * ⟪(χ * ψ)⟫[j] y ∂𝐆 :=
    integral_tilted_eq_integral_mul_levelMean hV hVn hΘ hR hv hvm hvi hA hVm hi hR0 hχψ hj hB hC hBj
      fun τ y => by rw [hBΘ, mul_apply, Units.val_mul, Int.cast_mul]
  have e1 : ∫ y, B y * ⟪χ⟫[j] y ∂𝐆 = ∫ y, B y * ⟪χ⟫[j] y * ⟪ψ⟫[j] y ∂𝐆 :=
    integral_tilted_eq_integral_mul_levelMean hV hVn hΘ hR hv hvm hvi hA hVm hi hR0 hψ hj
      (hB.mul m1) (bd b1) (fun y y' h => by simp only [hBj h, d1 h]) fun τ y => by
        simp only [hBΘ, s1]
        linear_combination (ψ τ : ℤ) * B y * ⟪χ⟫[j] y * sq1 χ τ
  have e2 : ∫ y, B y * ⟪ψ⟫[j] y ∂𝐆 = ∫ y, B y * ⟪ψ⟫[j] y * ⟪χ⟫[j] y ∂𝐆 :=
    integral_tilted_eq_integral_mul_levelMean hV hVn hΘ hR hv hvm hvi hA hVm hi hR0 hχ hj
      (hB.mul m2) (bd b2) (fun y y' h => by simp only [hBj h, d2 h]) fun τ y => by
        simp only [hBΘ, s2]
        linear_combination (χ τ : ℤ) * B y * ⟪ψ⟫[j] y * sq1 ψ τ
  have b12 (y) : |⟪χ⟫[j] y * ⟪ψ⟫[j] y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b2 y)).trans (b1 y)
  have i0 : Integrable B 𝐆 := .of_bound hB.aestronglyMeasurable C (ae_of_all _ hC)
  have i1 := int m1 b1
  have i2 := int m2 b2
  have i3 := int m3 b3
  have i12 := int (m1.mul m2) b12
  refine integral_mul_one_sub_mul_one_sub_eq i0 i1 i2 i3 i12 e0 (e1.trans ?_) (e2.trans ?_) <;>
    exact integral_congr_ae (ae_of_all _ fun y => by ring)

end ProbabilityTheory
