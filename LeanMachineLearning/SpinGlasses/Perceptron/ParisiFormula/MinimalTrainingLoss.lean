/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ZeroTemperatureFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationValue
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import Mathlib.Algebra.Order.Floor.Semifield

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

The step from the free energies to the minimum does not use the form of the loss or the law of the
patterns. `SpinGlasses.tendsto_integral_abs_min_sum_sub_iInf` states it for arbitrary losses. Labels
that depend on `x` through a hidden vector, the teacher, are treated with it in
`TeacherTrainingLoss.lean`.

## Main results

* `SpinGlasses.tendsto_integral_abs_min_sum_sub_iInf`: if the free energies per spin of the energies
  `-β U` converge in `L¹` to `P β` for every `β > 0`, then the smallest total loss, divided by `N`,
  converges in `L¹` to `⨅ β > 0, -β⁻¹ P β`.
* `SpinGlasses.tendsto_integral_abs_min_sum_sub_iInf_of_abs_le`: for bounded losses, convergence of
  the mean free energies is enough.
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

/-! ### General losses and patterns -/

/-- The normalized logarithm of the number of configurations is at most `log 2`. -/
theorem inv_mul_log_card_configurations_le (N : ℕ) :
    (N : ℝ)⁻¹ * Real.log (Fintype.card (Fin N → ℤˣ)) ≤ Real.log 2 := by
  simpa [← mul_assoc] using
    mul_le_of_le_one_left (Real.log_nonneg one_le_two) (inv_mul_le_one (a := (N : ℝ)))

/-- The free energy of the energies `-β U` is the logarithm of the partition function of minus the
total loss `∑ a, U σ (x a)` at the inverse temperature `β`, up to `N log 2`. -/
theorem isingPatternFreeEnergy_neg_mul {𝒳 : Type*} {N m : ℕ} (U : (Fin N → ℤˣ) → 𝒳 → ℝ) (β : ℝ)
    (x : Fin m → 𝒳) :
    isingPatternFreeEnergy (fun σ y => -(β * U σ y)) x =
      Real.log (∑ σ, Real.exp (β * -∑ a, U σ (x a))) - N * Real.log 2 := by
  rw [isingPatternFreeEnergy_def, Real.log_mul (by positivity)
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_inv,
    Real.log_pow]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
  ring

/-- The minimum of the total loss is minus the maximum of its negative. -/
theorem min_loss_eq_neg_max {𝒳 : Type*} {N m : ℕ} (U : (Fin N → ℤˣ) → 𝒳 → ℝ) (x : Fin m → 𝒳) :
    (fun σ => ∑ a, U σ (x a)).min = -(fun σ => -∑ a, U σ (x a)).max :=
  .trans (by rw [neg_neg]) (neg_max_eq_min_neg (-fun σ => ∑ a, U σ (x a))).symm

section General

variable {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)] {ρ : ∀ N, Measure (𝒳 N)}
  [∀ N, IsProbabilityMeasure (ρ N)] {U : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ} {P : ℝ → ℝ} {α B ε : ℝ}
  {M : ℕ → ℕ}

/-- If the free energy of `-β U` is integrable, then so is the logarithm of the partition function
of minus the total loss. -/
theorem integrable_log_sum_exp_neg_loss {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳}
    [IsProbabilityMeasure ρ] {N m : ℕ} {U : (Fin N → ℤˣ) → 𝒳 → ℝ} {β : ℝ}
    (h : Integrable (fun x => isingPatternFreeEnergy (fun σ y => -(β * U σ y)) x)
      (Measure.pi fun _ : Fin m => ρ)) :
    Integrable (fun x => Real.log (∑ σ, Real.exp (β * -∑ a, U σ (x a))))
      (Measure.pi fun _ : Fin m => ρ) := by
  refine (h.add (integrable_const (N * Real.log 2))).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, isingPatternFreeEnergy_neg_mul, sub_add_cancel]

omit [∀ N, IsProbabilityMeasure (ρ N)] in
/-- If the free energy per spin of `-β U` converges in `L¹` to `p`, then the logarithm of the
partition function of minus the total loss, divided by `N`, converges in `L¹` to `p + log 2`. -/
theorem tendsto_integral_abs_log_sum_exp_neg_loss_sub {β p : ℝ}
    (h : Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x - p|
        ∂(Measure.pi fun _ : Fin (M N) => ρ N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * Real.log (∑ σ, Real.exp (β * -∑ a, U N σ (x a))) - (p + Real.log 2)|
        ∂(Measure.pi fun _ : Fin (M N) => ρ N)) atTop (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  refine integral_congr_ae (ae_of_all _ fun x => congrArg _ ?_)
  rw [isingPatternFreeEnergy_neg_mul, mul_sub, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hN)]
  ring

/-- The number `-⨅ β⁻¹ (P β + log 2)` is below `-β⁻¹ P β` by at most `β⁻¹ log 2`. -/
private theorem neg_inv_mul_sub_neg_iInf_mem_Icc
    (hi : ∀ β > 0, ∀ᶠ N in atTop, Integrable
      (fun x => isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x)
        (Measure.pi fun _ : Fin (M N) => ρ N))
    (hP : ∀ β > 0, Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x - P β|
        ∂(Measure.pi fun _ : Fin (M N) => ρ N)) atTop (𝓝 0)) :
    ∀ β > 0, -(β⁻¹ * P β) - -⨅ γ : Ioi (0 : ℝ), (γ : ℝ)⁻¹ * (P γ + Real.log 2) ∈
      Icc 0 (β⁻¹ * Real.log 2) := by
  intro β hβ
  have hi' (β : ℝ) (hβ : 0 < β) := (hi β hβ).mono fun N h => integrable_log_sum_exp_neg_loss h
  have h := inv_mul_sub_iInf_mem_Icc (C := Real.log 2) (F := fun β => P β + Real.log 2)
    hi' (.of_forall fun N => by positivity) (.of_forall inv_mul_log_card_configurations_le)
    (fun β hβ => by
      simpa only [integral_const_mul] using tendsto_integral_of_tendsto_integral_norm_sub
        ((hi' β hβ).mono fun N h => h.const_mul (N : ℝ)⁻¹)
        (tendsto_integral_abs_log_sum_exp_neg_loss_sub (hP β hβ))) hβ
  simp only [mul_add] at h ⊢
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **The error at a positive temperature, for general losses.** Let the free energy per spin of
`-β U N` converge in `L¹` to `P β` for every `β > 0`. Then `-β⁻¹ P β` is above the limit of the
minimal training loss by at most `β⁻¹ log 2`. -/
theorem neg_inv_mul_sub_iInf_mem_Icc
    (hi : ∀ β > 0, ∀ᶠ N in atTop, Integrable
      (fun x => isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x)
        (Measure.pi fun _ : Fin (M N) => ρ N))
    (hP : ∀ β > 0, Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x - P β|
        ∂(Measure.pi fun _ : Fin (M N) => ρ N)) atTop (𝓝 0)) {β : ℝ} (hβ : 0 < β) :
    -(β⁻¹ * P β) - ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ) ∈ Icc 0 (β⁻¹ * Real.log 2) := by
  have h := neg_inv_mul_sub_neg_iInf_mem_Icc hi hP
  rw [iInf_Ioi_eq_of_sub_mem_Icc h]
  exact h β hβ

/-- **The minimal training loss from the free energies.** A pattern `y` gives the loss `U N σ y` to
the weights `σ ∈ {±1}^N`. If the free energy per spin of the energies `-β U N` converges in `L¹` to
`P β` for every `β > 0`, then the smallest total loss, divided by `N`, converges in `L¹` to
`⨅ β > 0, -β⁻¹ P β`. The law of the patterns and the loss are arbitrary. -/
theorem tendsto_integral_abs_min_sum_sub_iInf
    (hi : ∀ β > 0, ∀ᶠ N in atTop, Integrable
      (fun x => isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x)
        (Measure.pi fun _ : Fin (M N) => ρ N))
    (hP : ∀ β > 0, Tendsto (fun N : ℕ => ∫ x,
      |(N : ℝ)⁻¹ * isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x - P β|
        ∂(Measure.pi fun _ : Fin (M N) => ρ N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, U N σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ)| ∂(Measure.pi fun _ : Fin (M N) => ρ N))
        atTop (𝓝 0) := by
  rw [iInf_Ioi_eq_of_sub_mem_Icc (neg_inv_mul_sub_neg_iInf_mem_Icc hi hP)]
  refine (tendsto_integral_abs_mul_max_sub_iInf
    (fun β hβ => (hi β hβ).mono fun N h => integrable_log_sum_exp_neg_loss h)
    (.of_forall fun N => by positivity) (.of_forall inv_mul_log_card_configurations_le)
    fun β hβ => tendsto_integral_abs_log_sum_exp_neg_loss_sub (hP β hβ)).congr fun N =>
      integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [min_loss_eq_neg_max]
  rw [mul_neg, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]

/-- **The minimal training loss for bounded losses.** For bounded losses it is enough that the mean
free energies per spin converge. -/
theorem tendsto_integral_abs_min_sum_sub_iInf_of_abs_le (hU : ∀ N σ, Measurable (U N σ))
    (hB : ∀ N σ y, |U N σ y| ≤ B) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hP : ∀ β > 0, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∫ x, isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x
        ∂(Measure.pi fun _ : Fin (M N) => ρ N)) atTop (𝓝 (P β))) :
    (∀ β > 0, -(β⁻¹ * P β) - ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ) ∈
      Icc 0 (β⁻¹ * Real.log 2)) ∧
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, U N σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ)| ∂(Measure.pi fun _ : Fin (M N) => ρ N))
        atTop (𝓝 0) := by
  have hUβ (β : ℝ) (N : ℕ) (σ : Fin N → ℤˣ) : Measurable fun y => -(β * U N σ y) :=
    ((hU N σ).const_mul β).neg
  have hBβ {β : ℝ} (hβ : 0 < β) (N : ℕ) (σ : Fin N → ℤˣ) (y : 𝒳 N) : |-(β * U N σ y)| ≤ β * B := by
    rw [abs_neg, abs_mul, abs_of_pos hβ]
    exact mul_le_mul_of_nonneg_left (hB N σ y) hβ.le
  have hi (β : ℝ) (hβ : 0 < β) : ∀ᶠ N in atTop, Integrable
      (fun x => isingPatternFreeEnergy (fun σ y => -(β * U N σ y)) x)
        (Measure.pi fun _ : Fin (M N) => ρ N) := .of_forall fun N =>
    (memLp_two_and_variance_isingPatternFreeEnergy_le_of_abs_le (hUβ β N) (hBβ hβ N) _).1.integrable
      one_le_two
  have h (β : ℝ) (hβ : 0 < β) := tendsto_integral_abs_isingPatternFreeEnergy_sub_of_abs_le
    (hUβ β) (hBβ hβ) hM (hP β hβ)
  exact ⟨fun β hβ => neg_inv_mul_sub_iInf_mem_Icc hi h hβ,
    tendsto_integral_abs_min_sum_sub_iInf hi h⟩

end General

/-! ### Independent labels -/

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

/-- **The error at a positive temperature.** The number `-β⁻¹ P(β)` is above the limit of the
minimal training loss by at most `β⁻¹ log 2`. -/
theorem neg_inv_mul_randomPerceptronParisiValue_sub_iInf_mem_Icc
    (hℓ : ∀ β > 0, IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α) {β : ℝ}
    (hβ : 0 < β) :
    -(β⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α) -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(γ * ℓ θ y)) α) ∈
      Icc 0 (β⁻¹ * Real.log 2) :=
  neg_inv_mul_sub_iInf_mem_Icc (U := fun N => typedEnergy[N, ℓ]) (M := fun N => ⌈α * N⌉₊)
    (P := fun β => randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α)
    (fun β hβ => (eventually_ne_atTop 0).mono fun _ hN =>
      (hℓ β hβ).integrable_isingPatternFreeEnergy hN _)
    (fun β hβ => (hℓ β hβ).tendsto_integral_abs_isingPatternFreeEnergy_sub hα
      (tendsto_natCeil_mul_natCast_div hα)) hβ

/-- **The minimal training loss with random labels.** Let `M / N → α`. The minimum over the weights
`σ ∈ {±1}^N` of the total loss `∑ a, ℓ θ_a (N^{-1/2} σ · x_a)`, divided by `N`, converges in `L¹` to
`⨅ β > 0, -β⁻¹ P(β)`, where `P(β)` is the Parisi value of the activation functions `-β ℓ θ`. The
loss need not be convex. -/
theorem tendsto_integral_abs_min_loss_sub
    (hℓ : ∀ β > 0, IsIntegrableActivation ν fun θ y => -(β * ℓ θ y)) (hα : 0 ≤ α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * (fun σ => ∑ a, typedEnergy[N, ℓ] σ (x a)).min -
      ⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * randomPerceptronParisiValue ν (fun θ y => -(γ * ℓ θ y)) α)|
        ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 0) :=
  tendsto_integral_abs_min_sum_sub_iInf (U := fun N => typedEnergy[N, ℓ])
    (P := fun β => randomPerceptronParisiValue ν (fun θ y => -(β * ℓ θ y)) α)
    (fun β hβ => (eventually_ne_atTop 0).mono fun _ hN =>
      (hℓ β hβ).integrable_isingPatternFreeEnergy hN _)
    fun β hβ => (hℓ β hβ).tendsto_integral_abs_isingPatternFreeEnergy_sub hα hM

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
    simpa only [one_mul] using integrable_log_sum_exp_neg_loss (U := typedEnergy[N, ℓ])
      ((hℓ 1 one_pos).integrable_isingPatternFreeEnergy hN (M N)))
  exact ((h.neg.congr (ae_of_all _ fun x =>
    (min_loss_eq_neg_max typedEnergy[N, ℓ] x).symm)).const_mul _).sub (integrable_const _)

end SpinGlasses
