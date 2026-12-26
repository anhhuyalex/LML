/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ZeroTemperatureFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula

/-!
# The minimal training loss of the Ising perceptron with random labels

A perceptron with weights `σ ∈ {±1}^N` is trained on `M` examples. An example is a label `θ` with
the law `ν` and an independent standard Gaussian vector `x ∈ ℝ^N`, and its loss is
`ℓ θ (N^{-1/2} σ · x)`. The loss `ℓ` need not be convex. Let `M / N → α`. The smallest total loss,
divided by `N`, converges in `L¹` to
`⨅ β > 0, -β⁻¹ P(β)`, where `P(β)` is the Parisi value `randomPerceptronParisiValue` of the random
activation functions `-β ℓ θ`.

The minimum of the loss is minus the maximum of an energy on `{±1}^N`, and the Parisi formula gives
the limits of the free energies of this energy at every temperature. So the theorem is a case of the
zero-temperature limit in `L¹`, `MeasureTheory.tendsto_integral_abs_mul_max_sub_iInf`.

The labels are independent of the vectors `x`. Labels given by a teacher, that is, by a function of
`N^{-1/2} τ · x` for a hidden vector `τ`, are not covered.

## Main results

* `SpinGlasses.IsIntegrableActivation.neg_mul_of_le`: a loss that is integrable and has an
  integrable lower bound satisfies the integrability conditions at every temperature.
* `SpinGlasses.tendsto_integral_abs_min_loss_sub`, `SpinGlasses.tendsto_measureReal_min_loss_sub`:
  convergence in `L¹` and in probability.
* `SpinGlasses.neg_inv_mul_randomPerceptronParisiValue_sub_iInf_mem_Icc`: the error at the inverse
  temperature `β` is between `0` and `β⁻¹ log 2`.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.1, for the
  free energy at positive temperature.
* D. Panchenko, *The Sherrington-Kirkpatrick Model*, 2013, Eq. (1.7), for the comparison of the free
  energy with the maximum of the energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Function Set

namespace SpinGlasses

open scoped IsingPerturbation

/-! ### Integrability and one sample -/

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {ℓ : Θ → ℝ → ℝ} {α ε : ℝ} {M : ℕ → ℕ}

/-- **Losses with a lower bound.** If the loss is integrable over the label and the field, and has a
lower bound `k θ` that is integrable over the label, then the activation functions `-β ℓ θ` satisfy
the integrability conditions for every `β ≥ 0`. For a nonnegative loss take `k = 0`. -/
theorem IsIntegrableActivation.neg_mul_of_le (hℓ : Measurable (uncurry ℓ))
    (hi : Integrable (uncurry ℓ) (ν.prod (gaussianReal 0 1))) {k : Θ → ℝ} (hk : Integrable k ν)
    (hkℓ : ∀ θ y, k θ ≤ ℓ θ y) {β : ℝ} (hβ : 0 ≤ β) :
    IsIntegrableActivation ν fun θ y => -(β * ℓ θ y) := by
  have hm : Measurable (uncurry fun θ y => -(β * ℓ θ y)) := (hℓ.const_mul β).neg
  have hi' : Integrable (uncurry fun θ y => -(β * ℓ θ y)) (ν.prod (gaussianReal 0 1)) :=
    (hi.const_mul β).neg
  have hle (θ : Θ) (y : ℝ) : Real.exp (-(β * ℓ θ y)) ≤ Real.exp (-(β * k θ)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hkℓ θ y) hβ))
  have he (θ : Θ) : Integrable (fun y => Real.exp (-(β * ℓ θ y))) (gaussianReal 0 1) :=
    .of_bound hm.of_uncurry_left.exp.aestronglyMeasurable (Real.exp (-(β * k θ)))
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle θ y)
  refine ⟨hm, hi', ae_of_all _ he, ?_⟩
  refine (hi'.integral_prod_left.abs.add (hk.const_mul β).neg.abs).mono'
    (hm.exp.stronglyMeasurable.integral_prod_right'
      (ν := gaussianReal 0 1)).measurable.log.aestronglyMeasurable ?_
  filter_upwards [hi'.prod_right_ae] with θ hθ
  have h1 := integral_le_log_integral_exp hθ (he θ)
  have h2 : Real.log (∫ y, Real.exp (-(β * ℓ θ y)) ∂gaussianReal 0 1) ≤ -(β * k θ) := by
    rw [Real.log_le_iff_le_exp (integral_exp_pos (he θ))]
    simpa using integral_mono (he θ) (integrable_const _) (hle θ)
  exact (abs_le_max_abs_abs h1 h2).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))

omit [MeasurableSpace Θ] in
/-- The minimum of the total loss is minus the maximum of its negative. -/
theorem min_loss_eq_neg_max (ℓ : Θ → ℝ → ℝ) {N m : ℕ} (x : Fin m → Θ × (Fin N → ℝ)) :
    (fun σ => ∑ a, typedEnergy[N, ℓ] σ (x a)).min =
      -(fun σ => -∑ a, typedEnergy[N, ℓ] σ (x a)).max :=
  .trans (by rw [neg_neg]) (neg_max_eq_min_neg (-fun σ => ∑ a, typedEnergy[N, ℓ] σ (x a))).symm

omit [MeasurableSpace Θ] in
/-- The free energy at the inverse temperature `β` is the logarithm of the partition function of
minus the total loss, up to `N log 2`. -/
theorem isingPatternFreeEnergy_neg_mul_loss (ℓ : Θ → ℝ → ℝ) {N m : ℕ} (x : Fin m → Θ × (Fin N → ℝ))
    (β : ℝ) :
    isingPatternFreeEnergy typedEnergy[N, fun θ y => -(β * ℓ θ y)] x =
      Real.log (∑ σ, Real.exp (β * -∑ a, typedEnergy[N, ℓ] σ (x a))) - N * Real.log 2 := by
  rw [isingPatternFreeEnergy_def, Real.log_mul (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_inv,
    Real.log_pow]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
  ring

/-- For `N ≠ 0`, the partition function of minus the total loss has an integrable logarithm. -/
theorem IsIntegrableActivation.integrable_log_sum_exp_neg_loss {β : ℝ}
    (hℓ : IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) {N : ℕ} (hN : N ≠ 0) (m : ℕ) :
    Integrable (fun x => Real.log (∑ σ, Real.exp (β * -∑ a, typedEnergy[N, ℓ] σ (x a))))
      (Measure.pi fun _ : Fin m => typedPatternLaw[ν, N]) := by
  refine ((hℓ.integrable_isingPatternFreeEnergy hN m).add
    (integrable_const (N * Real.log 2))).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, isingPatternFreeEnergy_neg_mul_loss, sub_add_cancel]

/-! ### The limit of the minimal training loss -/

/-- The logarithm of the partition function of minus the total loss, divided by `N`, converges in
`L¹` to `P(β) + log 2`. -/
theorem IsIntegrableActivation.tendsto_integral_abs_log_sum_exp_neg_loss_sub {β : ℝ}
    (hℓ : IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (β * -∑ a, typedEnergy[N, ℓ] σ (x a))) -
        (randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α + Real.log 2)|
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  refine (hℓ.tendsto_integral_abs_isingPatternFreeEnergy_sub hα hM).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  refine integral_congr_ae (ae_of_all _ fun x => congrArg _ ?_)
  rw [isingPatternFreeEnergy_neg_mul_loss, mul_sub, inv_mul_cancel_left₀ hN']
  ring

/-- The normalized logarithm of the number of configurations is at most `log 2`. -/
theorem inv_mul_log_card_configurations_le (N : ℕ) :
    (N : ℝ)⁻¹ * Real.log (Fintype.card (Fin N → ℤˣ)) ≤ Real.log 2 := by
  simpa [← mul_assoc] using
    mul_le_of_le_one_left (Real.log_nonneg one_le_two) (inv_mul_le_one (a := (N : ℝ)))

/-- The limit of the minimal training loss is minus the infimum of `β⁻¹ (P(β) + log 2)`, and
`-β⁻¹ P(β)` is above it by at most `β⁻¹ log 2`. -/
theorem neg_inv_mul_randomPerceptronParisiValue_sub_neg_iInf_mem_Icc
    (hℓ : ∀ β > 0, IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α) :
    ∀ β > 0, -(β⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α) -
      -⨅ γ : Ioi (0 : ℝ), (γ : ℝ)⁻¹ *
        (randomPerceptronParisiValue ν (fun θ y => -(γ * ℓ θ y)) α + Real.log 2) ∈
      Icc 0 (β⁻¹ * Real.log 2) := by
  intro β hβ
  have hM : Tendsto (fun N : ℕ => (⌈α * N⌉₊ : ℝ) / N) atTop (𝓝 α) :=
    tendsto_natCeil_mul_natCast_div hα
  have h := inv_mul_sub_iInf_mem_Icc (C := Real.log 2)
    (F := fun β => randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α + Real.log 2)
    (fun β hβ => (eventually_ne_atTop 0).mono fun N hN =>
      (hℓ β hβ).integrable_log_sum_exp_neg_loss hN ⌈α * N⌉₊)
    (.of_forall fun N => by positivity) (.of_forall inv_mul_log_card_configurations_le)
    (fun β hβ => by
      simpa only [integral_const_mul] using tendsto_integral_of_tendsto_integral_norm_sub
        ((eventually_ne_atTop 0).mono fun N hN =>
          ((hℓ β hβ).integrable_log_sum_exp_neg_loss hN ⌈α * N⌉₊).const_mul (N : ℝ)⁻¹)
        ((hℓ β hβ).tendsto_integral_abs_log_sum_exp_neg_loss_sub hα hM)) hβ
  simp only [mul_add] at h ⊢
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **The error at a positive temperature.** The number `-β⁻¹ P(β)` is above the limit of the
minimal training loss by at most `β⁻¹ log 2`. -/
theorem neg_inv_mul_randomPerceptronParisiValue_sub_iInf_mem_Icc
    (hℓ : ∀ β > 0, IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α) {β : ℝ}
    (hβ : 0 < β) :
    -(β⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α) -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(γ * ℓ θ y)) α) ∈
      Icc 0 (β⁻¹ * Real.log 2) := by
  have h := neg_inv_mul_randomPerceptronParisiValue_sub_neg_iInf_mem_Icc hℓ hα
  rw [iInf_Ioi_eq_of_sub_mem_Icc h]
  exact h β hβ

/-- **The minimal training loss with random labels.** Let `M / N → α`. The minimum over the weights
`σ ∈ {±1}^N` of the total loss `∑ a, ℓ θ_a (N^{-1/2} σ · x_a)`, divided by `N`, converges in `L¹` to
`⨅ β > 0, -β⁻¹ P(β)`, where `P(β)` is the Parisi value of the activation functions `-β ℓ θ`. The
loss need not be convex. -/
theorem tendsto_integral_abs_min_loss_sub
    (hℓ : ∀ β > 0, IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, typedEnergy[N, ℓ] σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(γ * ℓ θ y)) α)|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) := by
  rw [iInf_Ioi_eq_of_sub_mem_Icc
    (neg_inv_mul_randomPerceptronParisiValue_sub_neg_iInf_mem_Icc hℓ hα)]
  refine (tendsto_integral_abs_mul_max_sub_iInf
    (fun β hβ => (eventually_ne_atTop 0).mono fun N hN =>
      (hℓ β hβ).integrable_log_sum_exp_neg_loss hN (M N))
    (.of_forall fun N => by positivity) (.of_forall inv_mul_log_card_configurations_le)
    fun β hβ => (hℓ β hβ).tendsto_integral_abs_log_sum_exp_neg_loss_sub hα hM).congr fun N =>
      integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [min_loss_eq_neg_max]
  rw [mul_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]

/-- **The minimal training loss with random labels converges in probability.** -/
theorem tendsto_measureReal_min_loss_sub
    (hℓ : ∀ β > 0, IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]).real
      {x | ε ≤ |(N : ℝ)⁻¹ * (fun σ => ∑ a, typedEnergy[N, ℓ] σ (x a)).min - ⨅ γ : Ioi (0 : ℝ),
        -((γ : ℝ)⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(γ * ℓ θ y)) α)|})
      atTop (𝓝 0) := by
  have hm : Measurable (uncurry ℓ) := by
    have h : uncurry ℓ = fun p => -uncurry (fun θ y => -(1 * ℓ θ y)) p := by
      ext p
      simp [uncurry_def]
    exact h ▸ (hℓ 1 one_pos).measurable.neg
  refine tendsto_measureReal_le_abs_of_tendsto_integral_abs ((eventually_ne_atTop 0).mono
    fun N hN => ?_) (tendsto_integral_abs_min_loss_sub hℓ hα hM) hε
  have hH (σ : Fin N → ℤˣ) : Measurable fun x : Fin (M N) → Θ × (Fin N → ℝ) =>
      -∑ a, typedEnergy[N, ℓ] σ (x a) :=
    (Finset.measurable_sum _ fun a _ => (measurable_typedEnergy hm σ).comp
      (measurable_pi_apply a)).neg
  have h := integrable_max_of_integrable_log_sum_exp (fun σ => (hH σ).aemeasurable) (by
    simpa only [one_mul] using (hℓ 1 one_pos).integrable_log_sum_exp_neg_loss hN (M N))
  exact ((h.neg.congr (ae_of_all _ fun x => (min_loss_eq_neg_max ℓ x).symm)).const_mul _).sub
    (integrable_const _)

end SpinGlasses
