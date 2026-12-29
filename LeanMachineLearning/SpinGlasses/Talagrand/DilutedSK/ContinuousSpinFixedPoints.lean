/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostPoissonMean
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousSpinOperator
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostCompleteness
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiProdAe
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.FunctionalOrderParameter

/-!
# Comparison of the fixed points `μ_γ` of the continuous-spin operators

Talagrand's Lemma 6.3.4 and Lemma 6.4.7 for the operators `T_γ` of Section 6.6
(`SpinGlasses.continuousSpinOperator`), acting on laws of random probability densities: the
operators `T_γ`, `T_{γ + δ}` are at transport cost at most `2 δ` (`(6.61)`), the fixed points are
at cost at most `4 δ`, and the `k`-fold products of `T_{γ}(μ_-)` and `μ_γ` are at cost at most
`2 k² p γ / N` under the rate comparison `N δ ≤ k p γ` (6.75).

## Main declarations

* `SpinGlasses.transportCost_continuousSpinOperator_poisson_le`: `d(T_γ μ, T_{γ+δ} μ) ≤ 2 δ`.
* `SpinGlasses.transportCost_continuousSpinOperator_fixedPoints_le`: Lemma 6.3.4.
* `SpinGlasses.transportCost_pi_continuousSpinOperator_le_div`: Lemma 6.4.7 (6.96).

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemmas 6.3.4 and 6.4.7.
-/

@[expose] public section

open TauCeti

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α] {η : Measure α} {T : Type*} [MeasurableSpace T] {q : ℕ}
  {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}
  [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)]

/-- **(6.61) for continuous spins.** Coupling a Poisson number `r` of mean `γ` with `r + r''`,
`r''` an independent Poisson number of mean `δ`: the operators `T_γ` and `T_{γ + δ}` are at
transport cost at most `2 δ` on every probability measure concentrated on the densities. -/
theorem transportCost_continuousSpinOperator_poisson_le
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (μ : Measure (Lp ℝ 1 η)) [IsProbabilityMeasure μ]
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1) :
    transportCost (fun z => edist z.1 z.2) (continuousSpinOperator η θ ν γ μ)
      (continuousSpinOperator η θ ν (γ + δ) μ) ≤ 2 * δ := by
  have hθm' : ∀ s, Measurable (θ s) := fun s => hθm.comp measurable_prodMk_left
  set R := (Measure.infinitePi fun _ : ℕ => ν).prod (Measure.infinitePi fun _ : ℕ × ℕ => μ)
    with hR
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have hae := Measure.ae_forall_mem_prod_prod_infinitePi (ι := ℕ × ℕ) (poissonMeasure γ)
    (Measure.infinitePi fun _ : ℕ => ν) μ hCm hμ
  have hm : ∀ γ' : ℝ≥0, AEMeasurable (fun z : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) =>
      fieldAt[η, θ, q, z.1, z.2.1, z.2.2]) ((poissonMeasure γ').prod R) := fun γ' =>
    aemeasurable_continuousSpinField (η := η) hθm hθ ν γ' μ hμ
  have key := transportCost_map_poissonMeasure_prod_le (Y := Lp ℝ 1 η) R
    (fun z : ℕ × ((ℕ → T) × (ℕ × ℕ → Lp ℝ 1 η)) => fieldAt[η, θ, q, z.1, z.2.1, z.2.2]) γ δ
    (c := 2) (hm γ) (hm (γ + δ)) (by
      filter_upwards [hae] with z hz n m _
      exact edist_le_two_of_ae_nonneg_of_integral_eq_one
        (continuousSpinField_mem (η := η) hθm' hθ n z.2.1 (fun i => (hz i).1)
          fun i => (hz i).2).1
        (continuousSpinField_mem (η := η) hθm' hθ n z.2.1 (fun i => (hz i).1)
          fun i => (hz i).2).2
        (continuousSpinField_mem (η := η) hθm' hθ (n + m) z.2.1 (fun i => (hz i).1)
          fun i => (hz i).2).1
        (continuousSpinField_mem (η := η) hθm' hθ (n + m) z.2.1 (fun i => (hz i).1)
          fun i => (hz i).2).2)
  exact key

/-- **Lemma 6.3.4, ordered form, for continuous spins.** Let `μ` be a fixed point of `T_γ` and `μ'`
a fixed point of `T_{γ + δ}`, both probability measures concentrated on the densities, and let `γ`
satisfy (6.52). The transport cost between `μ` and `μ'` is at most `4 δ`. -/
theorem transportCost_continuousSpinOperator_fixedPoints_le
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * γ * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hμ' : μ' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hfix : continuousSpinOperator η θ ν γ μ = μ)
    (hfix' : continuousSpinOperator η θ ν (γ + δ) μ' = μ') :
    transportCost (fun z => edist z.1 z.2) μ μ' ≤ 4 * δ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞ := by
    rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint]; exact ENNReal.ofReal_ne_top
  set d := transportCost (fun z => edist z.1 z.2) μ μ' with hd
  have hdfin : d ≠ ∞ := by
    refine ((transportCost_edist_le_ediam (K := {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1})
      (measurableSet_setOf_ae_nonneg_integral_eq_one η) μ μ' hμ hμ').trans_lt
      (lt_top_iff_ne_top.2 ?_)).ne
    refine ne_top_of_le_ne_top (b := 2) ENNReal.ofNat_ne_top (Metric.ediam_le fun f hf g hg => ?_)
    exact edist_le_two_of_ae_nonneg_of_integral_eq_one hf.1 hf.2 hg.1 hg.2
  have tri := transportCost_edist_triangle (continuousSpinOperator η θ ν γ μ)
    (continuousSpinOperator η θ ν γ μ') (continuousSpinOperator η θ ν (γ + δ) μ')
  have e : transportCost (fun z => edist z.1 z.2) (continuousSpinOperator η θ ν γ μ)
      (continuousSpinOperator η θ ν (γ + δ) μ') = d := by rw [hfix, hfix']
  rw [e] at tri
  have h1 := transportCost_continuousSpinOperator_le ν γ hθm hθ hSm hA μ μ' hμ hμ'
  have h2 := transportCost_continuousSpinOperator_poisson_le hθm hθ ν γ δ μ' hμ'
  have hc : (γ : ℝ≥0∞) * q * ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≤ 2⁻¹ := by
    rw [mul_natCast_mul_lintegral_ofReal_eq hS0 ν γ hint]
    have := two_mul_mul_integral_le_half q γ.val_nonneg hE0 h
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal this
      _ = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : d ≤ 2⁻¹ * d + 2 * δ :=
    tri.trans (add_le_add (h1.trans (mul_le_mul' hc le_rfl)) h2)
  have hhalf : 2⁻¹ * d ≠ ∞ := ENNReal.mul_ne_top (by simp) hdfin
  have h4 : 2⁻¹ * d ≤ 2 * δ := by
    have : 2⁻¹ * d + 2⁻¹ * d ≤ 2⁻¹ * d + 2 * δ := by
      rwa [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact (ENNReal.add_le_add_iff_left hhalf).1 this
  calc d = 2 * (2⁻¹ * d) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * (2 * δ) := mul_le_mul' le_rfl h4
    _ = 4 * δ := by rw [← mul_assoc]; norm_num

/-- **Lemma 6.4.7 for continuous spins, with the rate difference `δ`.** Let `μ'` be the fixed
point of `T_γ` and `μ` that of `T_{γ + δ}`, concentrated on the densities, and `γ + δ` satisfy
(6.52). The `κ`-fold products of `T_{γ + δ} μ'` and of `μ` are at transport cost at most
`|κ| · 2 δ` for the `ℓ¹(L¹(η))` cost `∑ i, ‖x i - y i‖₁`. -/
theorem transportCost_pi_continuousSpinOperator_le
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * (γ + δ : ℝ≥0) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hμ' : μ' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hfix : continuousSpinOperator η θ ν (γ + δ) μ = μ)
    (hfix' : continuousSpinOperator η θ ν γ μ' = μ') (κ : Type*) [Fintype κ] :
    transportCost (fun z : (κ → Lp ℝ 1 η) × (κ → Lp ℝ 1 η) => ∑ i, edist (z.1 i) (z.2 i))
      (Measure.pi fun _ : κ => continuousSpinOperator η θ ν (γ + δ) μ')
      (Measure.pi fun _ : κ => μ) ≤ Fintype.card κ * (2 * δ) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ t, 0 ≤ Sθ t := fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hE0 : 0 ≤ ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν :=
    integral_nonneg fun t => mul_nonneg (hS0 t) (Real.exp_pos _).le
  have hA : ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≠ ∞ := by
    rw [lintegral_ofReal_two_mul_exp_eq hS0 ν hint]; exact ENNReal.ofReal_ne_top
  have hsmall : 4 * (γ : ℝ) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1 := by
    refine le_trans ?_ h
    have : (γ : ℝ) ≤ ((γ + δ : ℝ≥0) : ℝ) := by rw [NNReal.coe_add]; linarith [NNReal.coe_nonneg δ]
    gcongr
  have h1 := transportCost_continuousSpinOperator_fixedPoints_le hθm hθ hSm ν γ δ hint hsmall
    hμ' hμ hfix' hfix
  have h2 := transportCost_continuousSpinOperator_le ν (γ + δ) hθm hθ hSm hA μ' μ hμ' hμ
  rw [hfix] at h2
  have hc : ((γ + δ : ℝ≥0) : ℝ≥0∞) * q *
      ∫⁻ t, ENNReal.ofReal (2 * Sθ t * Real.exp (2 * Sθ t)) ∂ν ≤ 2⁻¹ := by
    rw [mul_natCast_mul_lintegral_ofReal_eq hS0 ν (γ + δ) hint]
    have := two_mul_mul_integral_le_half q (γ + δ).val_nonneg hE0 h
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal this
      _ = 2⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : transportCost (fun z => edist z.1 z.2) (continuousSpinOperator η θ ν (γ + δ) μ') μ ≤
      2 * δ := by
    refine h2.trans ((mul_le_mul' hc h1).trans_eq ?_)
    have : (2⁻¹ : ℝ≥0∞) * 4 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    rw [← mul_assoc, this]
  refine (transportCost_pi_le (fun _ : κ => fun z : Lp ℝ 1 η × Lp ℝ 1 η => edist z.1 z.2)
    (fun _ => measurable_edist) (fun _ : κ => continuousSpinOperator η θ ν (γ + δ) μ')
    (fun _ => μ)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul' le_rfl h3

/-- **Lemma 6.4.7 (6.96) for continuous spins.** Under the rate comparison `N δ ≤ k p γ`, the
transport cost between the `k`-fold products of `T_γ(μ_-)` and of `μ_γ` is at most
`2 k² p γ / N`. -/
theorem transportCost_pi_continuousSpinOperator_le_div
    (hθm : Measurable (Function.uncurry θ)) (hθ : ∀ s x, |θ s x| ≤ Sθ s) (hSm : Measurable Sθ)
    (ν : Measure T) [IsProbabilityMeasure ν] (γ δ : ℝ≥0)
    (hint : Integrable (fun t => Sθ t * Real.exp (2 * Sθ t)) ν)
    (h : 4 * (γ + δ : ℝ≥0) * (q + 1) * ∫ t, Sθ t * Real.exp (2 * Sθ t) ∂ν ≤ 1)
    {μ μ' : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : μ {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hμ' : μ' {f | 0 ≤ᵐ[η] f ∧ ∫ x, f x ∂η = 1} = 1)
    (hfix : continuousSpinOperator η θ ν (γ + δ) μ = μ)
    (hfix' : continuousSpinOperator η θ ν γ μ' = μ')
    (k N : ℕ) (κ : Type*) [Fintype κ] (hκ : Fintype.card κ = k) (hN : 0 < N)
    (hδ : (N : ℝ) * δ ≤ k * (q + 1) * ((γ + δ : ℝ≥0) : ℝ)) :
    transportCost (fun z : (κ → Lp ℝ 1 η) × (κ → Lp ℝ 1 η) => ∑ i, edist (z.1 i) (z.2 i))
      (Measure.pi fun _ : κ => continuousSpinOperator η θ ν (γ + δ) μ')
      (Measure.pi fun _ : κ => μ) ≤
        ENNReal.ofReal (2 * k ^ 2 * (q + 1) * ((γ + δ : ℝ≥0) : ℝ) / N) := by
  refine (transportCost_pi_continuousSpinOperator_le hθm hθ hSm ν γ δ hint h hμ hμ' hfix hfix'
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
  nlinarith [mul_le_mul_of_nonneg_left hδ (by positivity : (0 : ℝ) ≤ 2 * k)]

end SpinGlasses
