/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.PaleyZygmund
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSquareExponential
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AnnealedWeights
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.UniformOn

/-!
# The truncated second moment of the Hopfield partition function

The patterns are the columns `c k : ι → ℤˣ`, `k ∈ κ`, of an array of independent uniform signs; `N`
is the number of sites and `M` the number of patterns. For a spin configuration `σ` let `Q(c, σ) =
N⁻¹ ∑ k, (∑ i, c k i σ i)²`, so that the partition function at zero field is `Z = ∑ σ, exp (β Q(c,
σ) / 2)`.

For `β ≥ 1/2` the second moment of `Z` grows faster than the square of the mean, for every load,
because of the pairs of equal configurations. So the sum is restricted to the configurations with
`Q(c, σ) ≤ t`, where `t` is slightly larger than the mean `M / (1 - β)` of `Q` under the annealed
weights. The restricted sum has almost the same mean, and its second moment is at most
`4^N e^{β ε N} (1 - β)^{-M} (1 - (M / N) y²)^{-1/2}` with `y = β / (1 - β)`. The condition
`(M / N) y² < 1` is `β (1 + √(M / N)) < 1`.

## Main results

* `SpinGlasses.integral_truncated_hopfield_ge`: the mean of the restricted sum.
* `SpinGlasses.integral_sq_truncated_hopfield_le`: its second moment.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The energy `Q(c, σ) = N⁻¹ ∑ k, (∑ i, c k i σ i)²` of the configuration `σ` for the patterns
`c k`. It is `N ‖m(σ)‖²`, where `m(σ)` is the magnetization vector. -/
noncomputable def patternEnergy (c : κ → ι → ℤˣ) (σ : ι → ℤˣ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ k, (∑ i, ((c k i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2

/-- The defining formula of `patternEnergy`. -/
theorem patternEnergy_def (c : κ → ι → ℤˣ) (σ : ι → ℤˣ) :
    patternEnergy c σ =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k, (∑ i, ((c k i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 := (rfl)

/-- The annealed weight of one configuration is the `M`-th power of the weight of one pattern. -/
theorem integral_exp_patternEnergy (σ : ι → ℤˣ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ c : κ → ι → ℤˣ, Real.exp (b / 2 * patternEnergy c σ)
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) =
      (∫ z, Real.cosh (√(b / Fintype.card ι) * z) ^ Fintype.card ι ∂gaussianReal 0 1) ^
        Fintype.card κ := by
  have h (c : κ → ι → ℤˣ) : Real.exp (b / 2 * patternEnergy c σ) =
      ∏ k, Real.exp (b / (2 * Fintype.card ι) *
        (∑ i, ((c k i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, patternEnergy_def, ← mul_assoc]
    congr 2
    ring
  simp only [h]
  rw [integral_fintype_prod_eq_prod (fun _ (ε : ι → ℤˣ) => Real.exp (b / (2 * Fintype.card ι) *
    (∑ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2)),
    integral_exp_sq_sum_units_eq_integral_cosh_pow σ hb]
  simp

/-- The annealed weight of one configuration is at most the Gaussian value. -/
theorem integral_exp_patternEnergy_le (σ : ι → ℤˣ) {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) :
    ∫ c : κ → ι → ℤˣ, Real.exp (b / 2 * patternEnergy c σ)
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) ≤
      (√(1 - b))⁻¹ ^ Fintype.card κ := by
  rw [integral_exp_patternEnergy σ hb, ← integral_exp_sq_sum_units_eq_integral_cosh_pow σ hb]
  refine pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) ?_ _
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simpa using (one_le_inv₀ (Real.sqrt_pos.2 (by linarith))).2 (Real.sqrt_le_one.2 (by linarith))
  · have h0' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 h0
    have h1 : 2 * ((Finset.univ : Finset ι).card : ℝ) * (b / (2 * Fintype.card ι)) = b := by
      rw [Finset.card_univ]
      field_simp
    have h2 := integral_exp_mul_sq_sum_units_le Finset.univ σ
      (s := b / (2 * Fintype.card ι)) (by positivity) (by rwa [h1])
    rwa [h1] at h2

/-- **The annealed weight of a pair of configurations** with overlap `R` is at most the Gaussian
value. -/
theorem integral_exp_patternEnergy_pair_le (σ τ : ι → ℤˣ) (hN : 0 < Fintype.card ι) {b R : ℝ}
    (hR : (Fintype.card ι : ℝ) * R = ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) (hb : 0 ≤ b)
    (h1 : b * (1 + R) < 1) (h2 : b * (1 - R) < 1) :
    ∫ c : κ → ι → ℤˣ, Real.exp (b / 2 * (patternEnergy c σ + patternEnergy c τ))
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) ≤
      (√((1 - b) ^ 2 - b ^ 2 * R ^ 2))⁻¹ ^ Fintype.card κ := by
  have h (c : κ → ι → ℤˣ) : Real.exp (b / 2 * (patternEnergy c σ + patternEnergy c τ)) =
      ∏ k, Real.exp (b / (2 * Fintype.card ι) *
        ((∑ i, ((c k i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 +
          (∑ i, ((c k i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) ^ 2)) := by
    simp only [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib, patternEnergy_def]
    congr 1
    ring
  simp only [h]
  rw [integral_fintype_prod_eq_prod (fun _ (ε : ι → ℤˣ) => Real.exp (b / (2 * Fintype.card ι) *
    ((∑ i, ((ε i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 +
      (∑ i, ((ε i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) ^ 2)))]
  rw [Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le)
    (integral_exp_mul_add_sq_sum_units_le σ τ hN hR hb h1 h2) _

/-- **The restricted weight of one configuration.** The restriction `Q ≤ t` removes at most
`e^{-λ t / 2} (1 - β - λ)^{-M / 2}`, for every `λ ≥ 0` with `β + λ < 1`. -/
theorem integral_truncated_patternEnergy_ge (σ : ι → ℤˣ) {β lam : ℝ} (hβ : 0 ≤ β)
    (hlam : 0 ≤ lam) (h1 : β + lam < 1) (t : ℝ) :
    (∫ z, Real.cosh (√(β / Fintype.card ι) * z) ^ Fintype.card ι ∂gaussianReal 0 1) ^
        Fintype.card κ - Real.exp (-(lam / 2 * t)) * (√(1 - (β + lam)))⁻¹ ^ Fintype.card κ ≤
      ∫ c : κ → ι → ℤˣ, {c | patternEnergy c σ ≤ t}.indicator
          (fun c => Real.exp (β / 2 * patternEnergy c σ)) c
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) := by
  have hpt (c : κ → ι → ℤˣ) : Real.exp (β / 2 * patternEnergy c σ) -
      Real.exp (-(lam / 2 * t)) * Real.exp ((β + lam) / 2 * patternEnergy c σ) ≤
      {c | patternEnergy c σ ≤ t}.indicator
        (fun c => Real.exp (β / 2 * patternEnergy c σ)) c := by
    rw [Set.indicator_apply]
    split_ifs with hc
    · exact sub_le_self _ (by positivity)
    · rw [sub_nonpos, ← Real.exp_add]
      rw [Set.mem_ofPred_eq, not_le] at hc
      refine Real.exp_le_exp.2 ?_
      nlinarith
  refine le_trans ?_ (integral_mono .of_finite .of_finite hpt)
  rw [integral_sub .of_finite .of_finite, integral_const_mul, integral_exp_patternEnergy σ hβ]
  gcongr
  exact integral_exp_patternEnergy_le σ (by linarith) h1

/-- **The restricted weight of a pair of configurations** with overlap `R`, for the threshold
`t = M / (1 - β) + ε N`. -/
theorem integral_truncated_patternEnergy_pair_le (σ τ : ι → ℤˣ) (hN : 0 < Fintype.card ι)
    {β ε R : ℝ} (hR : (Fintype.card ι : ℝ) * R = ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))
    (hR1 : R ^ 2 ≤ 1) (hβ : 0 ≤ β) (hβ1 : β < 1) (hε : 0 ≤ ε) :
    ∫ c : κ → ι → ℤˣ,
        {c | patternEnergy c σ ≤ Fintype.card κ / (1 - β) + ε * Fintype.card ι}.indicator
          (fun c => Real.exp (β / 2 * patternEnergy c σ)) c *
        {c | patternEnergy c τ ≤ Fintype.card κ / (1 - β) + ε * Fintype.card ι}.indicator
          (fun c => Real.exp (β / 2 * patternEnergy c τ)) c
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) ≤
      Real.exp (β * ε * Fintype.card ι) * (1 - β)⁻¹ ^ Fintype.card κ *
        Real.exp (Fintype.card κ * ((β / (1 - β)) ^ 2 * R ^ 2 / 2)) := by
  obtain ⟨b, hb0, hbβ, hb1, hb2, hb3⟩ := exists_inverse_temperature_pair_weight_le hβ hβ1 hR1
  set t := (Fintype.card κ : ℝ) / (1 - β) + ε * Fintype.card ι with ht
  have hpt (c : κ → ι → ℤˣ) :
      {c | patternEnergy c σ ≤ t}.indicator (fun c => Real.exp (β / 2 * patternEnergy c σ)) c *
        {c | patternEnergy c τ ≤ t}.indicator (fun c => Real.exp (β / 2 * patternEnergy c τ)) c ≤
      Real.exp ((β - b) * t) *
        Real.exp (b / 2 * (patternEnergy c σ + patternEnergy c τ)) := by
    rw [Set.indicator_apply, Set.indicator_apply]
    split_ifs with h1 h2
    · rw [← Real.exp_add, ← Real.exp_add]
      rw [Set.mem_ofPred_eq] at h1 h2
      refine Real.exp_le_exp.2 ?_
      nlinarith
    all_goals simp only [mul_zero, zero_mul]; positivity
  refine (integral_mono .of_finite .of_finite hpt).trans ?_
  rw [integral_const_mul]
  have hexp : Real.exp ((β - b) * t) = Real.exp ((β - b) * (ε * Fintype.card ι)) *
      Real.exp ((β - b) / (1 - β)) ^ Fintype.card κ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ht]
    congr 1
    ring
  calc _ ≤ Real.exp ((β - b) * t) * (√((1 - b) ^ 2 - b ^ 2 * R ^ 2))⁻¹ ^ Fintype.card κ := by
        gcongr
        exact integral_exp_patternEnergy_pair_le σ τ hN hR hb0 hb1 hb2
    _ = Real.exp ((β - b) * (ε * Fintype.card ι)) * (Real.exp ((β - b) / (1 - β)) *
          (√((1 - b) ^ 2 - b ^ 2 * R ^ 2))⁻¹) ^ Fintype.card κ := by
        rw [hexp, mul_pow]
        ring
    _ ≤ Real.exp (β * ε * Fintype.card ι) *
          ((1 - β)⁻¹ * Real.exp ((β / (1 - β)) ^ 2 * R ^ 2 / 2)) ^ Fintype.card κ := by
        have : (β - b) * (ε * Fintype.card ι) ≤ β * ε * Fintype.card ι := by
          rw [mul_assoc]
          gcongr
          linarith
        gcongr
    _ = _ := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        ring

/-- **The mean of the restricted partition function.** -/
theorem integral_truncated_hopfield_ge [DecidableEq ι] {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 ≤ lam)
    (h1 : β + lam < 1) (t : ℝ) :
    2 ^ Fintype.card ι *
        ((∫ z, Real.cosh (√(β / Fintype.card ι) * z) ^ Fintype.card ι ∂gaussianReal 0 1) ^
          Fintype.card κ - Real.exp (-(lam / 2 * t)) * (√(1 - (β + lam)))⁻¹ ^ Fintype.card κ) ≤
      ∫ c : κ → ι → ℤˣ, ∑ σ, {c | patternEnergy c σ ≤ t}.indicator
          (fun c => Real.exp (β / 2 * patternEnergy c σ)) c
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) := by
  rw [integral_finsetSum _ fun σ _ => .of_finite]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun σ _ =>
    integral_truncated_patternEnergy_ge σ hβ hlam h1 t)
  have hcard : ((Finset.univ : Finset (ι → ℤˣ)).card : ℝ) = 2 ^ Fintype.card ι := by
    simp [Fintype.card_units_int]
  rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- **The second moment of the restricted partition function**, for the threshold
`t = M / (1 - β) + ε N`. -/
theorem integral_sq_truncated_hopfield_le [DecidableEq ι] (hN : 0 < Fintype.card ι) {β ε : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hε : 0 ≤ ε)
    (hload : (Fintype.card κ : ℝ) / Fintype.card ι * (β / (1 - β)) ^ 2 < 1) :
    ∫ c : κ → ι → ℤˣ, (∑ σ,
        {c | patternEnergy c σ ≤ Fintype.card κ / (1 - β) + ε * Fintype.card ι}.indicator
          (fun c => Real.exp (β / 2 * patternEnergy c σ)) c) ^ 2
        ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)) ≤
      Real.exp (β * ε * Fintype.card ι) * (1 - β)⁻¹ ^ Fintype.card κ *
        ((2 ^ Fintype.card ι) ^ 2 *
          (√(1 - (Fintype.card κ : ℝ) / Fintype.card ι * (β / (1 - β)) ^ 2))⁻¹) := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  set a := (Fintype.card κ : ℝ) / Fintype.card ι * (β / (1 - β)) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  simp only [sq (∑ σ, _), Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun σ _ => .of_finite]
  simp only [integral_finsetSum _ fun σ _ => Integrable.of_finite]
  have hR (σ τ : ι → ℤˣ) :
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (inv_pos.2 hNr), inv_mul_le_one₀ hNr]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_mul, abs_unit_intCast]
  -- each pair of configurations
  have hpair (σ τ : ι → ℤˣ) := integral_truncated_patternEnergy_pair_le (κ := κ) σ τ hN (β := β)
    (ε := ε) (R := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ))
    (by field_simp) (hR σ τ) hβ hβ1 hε
  refine (Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => hpair σ τ).trans ?_
  simp only [← Finset.mul_sum]
  gcongr
  -- the sum over the pairs is a square-exponential moment
  have hsum (σ : ι → ℤˣ) : ∑ τ : ι → ℤˣ, Real.exp (Fintype.card κ * ((β / (1 - β)) ^ 2 *
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ((τ i : ℤ) : ℝ)) ^ 2 / 2)) ≤
      2 ^ Fintype.card ι * (√(1 - a))⁻¹ := by
    have h1 : 2 * ((Finset.univ : Finset ι).card : ℝ) * (a / (2 * Fintype.card ι)) = a := by
      rw [Finset.card_univ]
      field_simp
    have h2 := integral_exp_mul_sq_sum_units_le Finset.univ σ
      (s := a / (2 * Fintype.card ι)) (by positivity) (by rwa [h1])
    rw [h1, integral_pi_uniformOn_univ, smul_eq_mul, inv_mul_le_iff₀ (by positivity)] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun τ _ => ?_)) (h2.trans (le_of_eq (by
      simp [Fintype.card_units_int])))
    simp only [mul_comm ((σ _ : ℤ) : ℝ)]
    congr 1
    rw [ha]
    field_simp
  refine (Finset.sum_le_sum fun σ _ => hsum σ).trans (le_of_eq ?_)
  simp [Fintype.card_units_int, sq, mul_assoc]

end SpinGlasses
