/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter

/-!
# The tensorized comparison of the fixed points `μ_γ`

Lemma 6.4.7 of Talagrand's book: if `μ_-` is the fixed point of the operator `T_{γ_-}` of (6.51)
and `μ` that of `T_γ`, with `γ = γ_- + δ`, then the `k`-fold product of `T_γ μ_-` is close to the
`k`-fold product of `μ` in the transportation-cost distance of the `ℓ¹` metric (6.68) on
`[-1, 1]^k`:

`d(T_γ(μ_-)^{⊗k}, μ^{⊗k}) ≤ k d(T_γ μ_-, T_γ μ) ≤ (k / 2) d(μ_-, μ) ≤ 2 k δ`,

by the tensorization of the transport cost, the contraction (6.56) and Lemma 6.3.4.

## Main declarations

* `SpinGlasses.transportCost_pi_dilutedFieldOperator_le`: Lemma 6.4.7 with the rate difference `δ`.
* `SpinGlasses.transportCost_pi_dilutedFieldOperator_le_div`: Lemma 6.4.7 (6.96), with the rate
  comparison `N δ ≤ k p γ` of (6.75).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.7, (6.96).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ}

/-- **Lemma 6.4.7, in the form with the rate difference `δ`.** Let `μ'` be the fixed point of
`T_γ` and `μ` that of `T_{γ + δ}`, both probability measures concentrated on `[-1, 1]`, and let
`γ + δ` satisfy (6.52). Then the `k`-fold products of `T_{γ + δ} μ'` and of `μ` are at transport
cost at most `2 k δ` for the `ℓ¹` cost `∑ i, |x i - y i|` of (6.68). -/
theorem transportCost_pi_dilutedFieldOperator_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {Sθ : T → ℝ}
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * (γ + δ : ℝ≥0) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν (γ + δ) μ = μ) (hfix' : dilutedFieldOperator θ ν γ μ' = μ')
    (κ : Type*) [Fintype κ] :
    transportCost (fun x y : κ → ℝ => ∑ i, edist (x i) (y i))
      (Measure.pi fun _ : κ => dilutedFieldOperator θ ν (γ + δ) μ')
      (Measure.pi fun _ : κ => μ) ≤ Fintype.card κ * (2 * δ) := by
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => 1)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞ := by
    rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint]; exact ENNReal.ofReal_ne_top
  have hsmall : 4 * (γ : ℝ) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1 := by
    refine le_trans ?_ h
    have : (γ : ℝ) ≤ ((γ + δ : ℝ≥0) : ℝ) := by rw [NNReal.coe_add]; linarith [NNReal.coe_nonneg δ]
    have hq : (0 : ℝ) ≤ (q : ℝ) + 1 := by positivity
    gcongr
  have h1 := transportCost_fixedPoints_le hθm hθ hSm ν γ δ hint hsmall hμ' hμ hfix' hfix
  have h2 := transportCost_dilutedFieldOperator_le hθm hθ hSm ν (γ + δ) hA μ' μ hμ' hμ
  rw [hfix] at h2
  have hc : ((γ + δ : ℝ≥0) : ℝ≥0∞) * q *
      ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≤ 2⁻¹ := by
    rw [mul_natCast_mul_lintegral_ofReal_eq hS0 ν (γ + δ) hint]
    have := two_mul_mul_integral_le_half q (γ + δ).2 hE0 h
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal this
      _ = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : transportCost (fun x y => edist x y) (dilutedFieldOperator θ ν (γ + δ) μ') μ ≤
      2 * δ := by
    refine h2.trans ((mul_le_mul' hc h1).trans_eq ?_)
    have : (2⁻¹ : ℝ≥0∞) * 4 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    rw [← mul_assoc, this]
  refine (transportCost_pi_le (fun _ : κ => fun x y : ℝ => edist x y)
    (fun _ => measurable_edist) (fun _ : κ => dilutedFieldOperator θ ν (γ + δ) μ')
    (fun _ => μ)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' le_rfl h3

/-- **Lemma 6.4.7 (6.96).** Under the rate comparison `N δ ≤ k p γ` of (6.75), where `p = q + 1`
and `γ = γ_- + δ` is the rate of the `N`-site system, the transport cost between the `k`-fold
products (over any index type with `k` elements) of `T_γ(μ_-)` and of `μ_γ` is at most
`2 k² p γ / N` (the book has the constant `4`, because its (6.75) loses a factor `2`). -/
theorem transportCost_pi_dilutedFieldOperator_le_div {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {Sθ : T → ℝ} (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hSm : Measurable Sθ) (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * (γ + δ : ℝ≥0) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) (hμ' : μ' (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν (γ + δ) μ = μ) (hfix' : dilutedFieldOperator θ ν γ μ' = μ')
    (k N : ℕ) (κ : Type*) [Fintype κ] (hκ : Fintype.card κ = k) (hN : 0 < N)
    (hδ : (N : ℝ) * δ ≤ k * (q + 1) * ((γ + δ : ℝ≥0) : ℝ)) :
    transportCost (fun x y : κ → ℝ => ∑ i, edist (x i) (y i))
      (Measure.pi fun _ : κ => dilutedFieldOperator θ ν (γ + δ) μ')
      (Measure.pi fun _ : κ => μ) ≤
        ENNReal.ofReal (2 * k ^ 2 * (q + 1) * ((γ + δ : ℝ≥0) : ℝ) / N) := by
  refine (transportCost_pi_dilutedFieldOperator_le hθm hθ hSm ν γ δ hint h hμ hμ' hfix hfix'
    κ).trans ?_
  rw [hκ]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : (k : ℝ≥0∞) * (2 * δ) = ENNReal.ofReal (2 * k * δ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
    ring
  rw [this]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hNpos]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * k)]

end SpinGlasses
