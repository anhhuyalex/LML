/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Topology.Order.UniformThresholdBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ZeroTimeTruncation
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinEmpiricalRate
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.ProductMeasure

/-!
# The upper bound for the perceptron in an external field

The patterns are Gaussian, the activation function is bounded, and the spin `σ i` has the additional
energy `e i σ i`. This file bounds the mean free energy per spin by a variational value in which the
field functional of the model without field is replaced by the mean over the sites of the field
functionals with the fields `e i`. For independent fields with one law `μ` this mean is replaced by
the mean over `μ`.

* The activation function does not depend on the field. So the field enters the comparison argument
  of `ContactPointUpperBound.lean` only through the weights of the configurations. Without patterns
  the sites are independent, which gives the mean of the field functionals.
* The bound is uniform over all fields. After division by `∏ i, cosh (e i)` the free energy is
  bounded by a constant, so only a bounded interval of values has to be considered.
* The field functional is a `1`-Lipschitz function of the field, for every path `h`. So the values
  for the empirical law of the fields and for `μ` differ at most by the Wasserstein distance.

## Main results

* `SpinGlasses.lipschitzWith_isingFieldFunctionalWithField`: the field functional is `1`-Lipschitz
  in the field.
* `SpinGlasses.eventually_forall_integral_log_sum_exp_field_le`: the upper bound for all fields.
* `SpinGlasses.eventually_integral_integral_log_sum_exp_field_le`: the upper bound for independent
  random fields.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5: the comparison argument
  without external field. No source was found for the version with a field.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Finset Matrix NNReal ENNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- The recursion increases the value at the field `e`: the field functional is at least
`log cosh e - h k / 2`, by Jensen's inequality. -/
theorem log_cosh_le_isingFieldFunctionalWithField {k : ℕ} {ζ h : ℕ → ℝ} (hh : IsStepPath k ζ h)
    (e : ℝ) : Real.log (Real.cosh e) - h k / 2 ≤ isingFieldFunctionalWithField k ζ h e :=
  sub_le_sub_right (le_parisiRecursion_of_convexOn Real.lipschitzWith_log_cosh.continuous.measurable
    Real.lipschitzWith_log_cosh.isBigO_one_add_abs Real.convexOn_log_cosh _
      (fun _ hp => hh.weight_nonneg hp.le) e) _

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- **The model without patterns in an external field.** If the weight of `σ` is proportional to
`exp (∑ i, e i σ i)`, then the sites are independent, and the mean free energy is at most the sum of
the field functionals with the fields `e i`, minus the logarithm of the normalizing sum. -/
theorem cascadeTruncatedMeanLogPartition_zero_le_of_field {r N : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} (hL : (fun _ => 0) ∈ L)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]
    {U : (Fin N → ℤˣ) → 𝒳 → ℝ} (hU : ∀ σ, Measurable (U σ)) {C : ℝ≥0} (hC : ∀ σ y, |U σ y| ≤ C)
    (e : Fin N → ℝ) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition ρ ζ L U (fun σ => Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)) /
        ∑ τ : Fin N → ℤˣ, Real.exp (∑ i, e i * ((τ i : ℤ) : ℝ))) b 0 h 0 ≤
      N * Real.log 2 - Real.log (∑ τ : Fin N → ℤˣ, Real.exp (∑ i, e i * ((τ i : ℤ) : ℝ))) +
        ∑ i, isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (extendFieldPath h)
          (e i) +
      ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
  have hW : 0 < ∑ τ : Fin N → ℤˣ, Real.exp (∑ i, e i * ((τ i : ℤ) : ℝ)) := by positivity
  refine (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp (ρ := ρ) hN hζ0 hζ1 hmono hL
    hU hC ⟨fun σ => div_pos (Real.exp_pos _) hW, by rw [← Finset.sum_div, div_self hW.ne']⟩
    (c := -Real.log (∑ τ : Fin N → ℤˣ, Real.exp (∑ i, e i * ((τ i : ℤ) : ℝ)))) (e := e)
    (fun σ => ?_) hb hb0 h0 hm).trans_eq ?_
  · rw [Real.exp_add, Real.exp_neg, Real.exp_log hW, div_eq_inv_mul]
  · simp only [← isingFieldFunctionalWithField_eq_stepPathRecursion hh hlast.le]
    ring

/-- The sum of the weights of all configurations in the external field `e`. -/
local notation "fieldSum[" N ", " e "]" =>
  ∑ τ : Fin N → ℤˣ, Real.exp (∑ i, e i * ((Units.val (τ i) : ℤ) : ℝ))

private theorem log_fieldSum {N : ℕ} (e : Fin N → ℝ) :
    Real.log fieldSum[N, e] = N * Real.log 2 + ∑ i, Real.log (Real.cosh (e i)) := by
  simp only [mul_comm (e _)]
  rw [Real.sum_exp_sum_units_mul_eq_prod, Real.log_prod fun i _ => by positivity]
  simp only [Real.log_mul two_ne_zero (Real.cosh_pos _).ne', Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The mean free energy per spin in the field `e` is the one for the normalized weights plus the
mean of `log cosh (e i)`. -/
private theorem integral_log_sum_exp_field_eq_add {N m : ℕ} {f : Θ → ℝ → ℝ}
    (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) (e : Fin N → ℝ) :
    ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin m => typedPatternLaw[ν, N]) =
      ∫ x, Real.log (∑ σ, Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)) / fieldSum[N, e] *
        Real.exp (∑ a : Fin m, typedEnergy[N, f] σ (x a)))
          ∂patternSeqLaw[typedPatternLaw[ν, N]] + ∑ i, Real.log (Real.cosh (e i)) := by
  have hW : 0 < fieldSum[N, e] := by positivity
  have hE (σ : Fin N → ℤˣ) (a : Fin m) : Measurable
      fun x : Fin m → Θ × (Fin N → ℝ) => typedEnergy[N, f] σ (x a) :=
    (measurable_typedEnergy hf σ).comp (measurable_pi_apply a)
  have hEi (σ : Fin N → ℤˣ) : Integrable (fun x : Fin m → Θ × (Fin N → ℝ) =>
      ∑ a, typedEnergy[N, f] σ (x a)) (Measure.pi fun _ => typedPatternLaw[ν, N]) :=
    integrable_finsetSum _ fun a _ => .of_bound (hE σ a).aestronglyMeasurable C
      (ae_of_all _ fun x => hC _ _)
  have hres := TauCeti.measurePreserving_infinitePi_pi_comp_of_injective
    (fun _ : ℕ => typedPatternLaw[ν, N]) (Fin.val_injective (n := m))
  have hmp := hres.integral_comp_of_aestronglyMeasurable
    (g := fun x => Real.log (∑ σ : Fin N → ℤˣ, Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)) /
      fieldSum[N, e] * Real.exp (∑ a : Fin m, typedEnergy[N, f] σ (x a))))
    (Finset.measurable_sum _ fun σ _ =>
      ((Finset.measurable_sum _ fun a _ => hE σ a).exp.const_mul _)).log.aestronglyMeasurable
  have hnorm := integral_log_sum_mul_exp_eq_add_log_sum
    (ν := Measure.pi fun _ : Fin m => typedPatternLaw[ν, N])
    (Finset.univ_nonempty (α := Fin N → ℤˣ))
    (w := fun σ => (2 ^ N)⁻¹ * Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)))
    (fun σ _ => by positivity) (E := fun x σ => ∑ a, typedEnergy[N, f] σ (x a)) fun σ _ => hEi σ
  rw [← Finset.mul_sum] at hnorm
  simp only [mul_div_mul_left _ _ (by positivity : ((2 : ℝ) ^ N)⁻¹ ≠ 0)] at hnorm
  simp only [Real.exp_add, Finset.mul_sum, ← mul_assoc]
  have hlog : Real.log ((2 ^ N)⁻¹ * fieldSum[N, e]) = ∑ i, Real.log (Real.cosh (e i)) := by
    rw [Real.log_mul (by positivity) hW.ne', log_fieldSum, Real.log_inv, Real.log_pow]
    exact neg_add_cancel_left _ _
  rw [hnorm, ← hmp, hlog]

/-- With normalized weights, a bounded activation function gives a bounded mean free energy. -/
private theorem integral_log_sum_fieldWeight_mul_exp_le {N m : ℕ} {f : Θ → ℝ → ℝ} {C : ℝ≥0}
    (hC : ∀ θ y, |f θ y| ≤ C) (e : Fin N → ℝ) :
    ∫ x, Real.log (∑ σ, Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)) / fieldSum[N, e] *
        Real.exp (∑ a : Fin m, typedEnergy[N, f] σ (x a)))
          ∂patternSeqLaw[typedPatternLaw[ν, N]] ≤ m * C := by
  have hW : 0 < fieldSum[N, e] := by positivity
  refine (le_abs_self _).trans (norm_integral_le_of_ae_norm_le (E := ℝ) (ae_of_all _ fun x => ?_))
  have h1 (σ : Fin N → ℤˣ) : |∑ a : Fin m, typedEnergy[N, f] σ (x a)| ≤ m * C :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hC _ _).trans_eq
      (by simp))
  have h2 := abs_log_sum_exp_sub_le_of_forall
    (fun σ : Fin N → ℤˣ => Real.log (Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)) / fieldSum[N, e]))
    (fun σ => ∑ a : Fin m, typedEnergy[N, f] σ (x a)) 0 (fun σ => by simpa using h1 σ)
  have h3 (σ : Fin N → ℤˣ) : 0 < Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ)) / fieldSum[N, e] :=
    div_pos (Real.exp_pos _) hW
  simp only [Real.exp_add, Real.exp_log (h3 _), Pi.zero_apply, Real.exp_zero, one_mul,
    ← Finset.sum_div, mul_comm (Real.exp (∑ a : Fin m, _))] at h2
  rwa [div_self hW.ne', Real.log_one, sub_zero] at h2

/-- The mean of `log cosh (e i)` is the value of the constant path `h = 0`. -/
private theorem inv_mul_sum_log_cosh_le {r N : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) (e : Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ i, Real.log (Real.cosh (e i)) ≤ (N : ℝ)⁻¹ * ∑ i,
      isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ]
        (extendFieldPath (0 : Fin (r + 1) → ℝ)) (e i) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.2 N.cast_nonneg)
  have h1 := log_cosh_le_isingFieldFunctionalWithField (isStepPath_extendFieldPath hζ0 hζ1 hmono
    (h := 0) le_rfl fun _ _ _ => le_rfl) (e i)
  have h2 : extendFieldPath (0 : Fin (r + 1) → ℝ) (r + 1) = 0 := extendFieldPath_succ 0 (Fin.last r)
  rwa [h2, zero_div, sub_zero] at h1

/-- The upper bound for one external field for every `N`. -/
private theorem eventually_integral_log_sum_exp_field_le {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) (e : ∀ N, Fin N → ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ S : ℝ,
      (∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
        (N : ℝ)⁻¹ * ∑ i, isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ]
            (extendFieldPath h) (e N i) +
          (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S) →
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, e N i * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
      α * ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν +
        S + η := by
  set V := ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν
  have hV : |V| ≤ C := norm_integral_le_of_ae_norm_le (E := ℝ) (ae_of_all _ fun θ =>
    abs_stepPathRecursion_le hf.of_uncurry_left (hC θ) _ _ _ _)
  have hW N : 0 < fieldSum[N, e N] := by positivity
  -- the comparison argument, uniformly in the number that bounds the model without patterns
  have hmain := Filter.eventually_forall_mem_Icc_le_add (fun N S₁ S₂ h12 hN L hL b hb hb0 h h0 hm =>
      (hN L hL b hb hb0 h h0 hm).trans (by gcongr))
    (fun S' η' hη' => (eventually_integral_log_sum_mul_exp_le_cascade_stepPath (ν := ν) hζ0 hζ1
      hmono q0 hqm hql hf hC (m₀ := fun N σ =>
        Real.exp (∑ i, e N i * ((σ i : ℤ) : ℝ)) / fieldSum[N, e N])
        (fun N => ⟨fun σ => div_pos (Real.exp_pos _) (hW N), by
          rw [← Finset.sum_div, div_self (hW N).ne']⟩) hα hM S' hη').mono fun N hN h =>
          sub_le_iff_le_add'.2 ((hN h).trans_eq (add_assoc _ _ _)))
      0 (2 * (α + 1) * C) hη
  filter_upwards [hmain, eventually_ne_atTop 0, hM.eventually_le_const (lt_add_one α)]
    with N hN hN0 hMN S hS
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  set c := (N : ℝ)⁻¹ * ∑ i, Real.log (Real.cosh (e N i)) with hc
  have hc0 : c ≤ S := (inv_mul_sum_log_cosh_le hζ0 hζ1 hmono (e N)).trans
    ((by simp : _ ≤ _).trans (hS 0 le_rfl fun _ _ _ => le_rfl))
  rw [integral_log_sum_exp_field_eq_add hf hC (e N), mul_add, ← hc]
  rcases le_total (S - c) (2 * (α + 1) * C) with hSc | hSc
  · have := hN (S - c) ⟨by linarith, hSc⟩ fun L hL b hb hb0 h h0 hm => by
      refine (cascadeTruncatedMeanLogPartition_zero_le_of_field hN0 hζ0 hζ1 hmono hL
        (fun σ => measurable_typedEnergy hf σ) (fun _ _ => hC _ _) (e N) hb hb0 h0 hm).trans ?_
      have h1 := (inv_mul_le_iff₀ hNpos).1 (le_sub_iff_add_le.2 (hS h h0 hm))
      have h2 : N * c = ∑ i, Real.log (Real.cosh (e N i)) := mul_inv_cancel_left₀ hNpos.ne' _
      rw [log_fieldSum]
      gcongr
      linarith
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hV).1 hα.le
    have h2 : (N : ℝ)⁻¹ * (M N * C) ≤ (α + 1) * C := by
      rw [← mul_assoc, inv_mul_eq_div]
      exact mul_le_mul_of_nonneg_right hMN C.coe_nonneg
    have h3 := (mul_le_mul_of_nonneg_left (integral_log_sum_fieldWeight_mul_exp_le (ν := ν)
      (m := M N) hC (e N)) (inv_nonneg.2 hNpos.le)).trans h2
    linarith [C.coe_nonneg]

/-- **The upper bound for the free energy in an external field, uniformly over all fields.** The
patterns are Gaussian, `M N / N → α > 0`, the activation functions `f θ` are bounded by `C`, and the
energy of a configuration `σ` has the additional term `∑ i, e i σ i`. Let `q` be a step path on the
partition of a cascade with values in `[0, 1)`, and let `S` be an upper bound, for all step paths
`h` on this partition, of the mean over the sites of the field functionals `ℓ_{e i}(h)` plus
`½ ∫₀¹ h q`. Then the mean free energy per spin is at most `α V(q) + S + η` for all `N ≥ N₀`, where
`V(q)` is the mean of the recursion of `f θ` along `q`. The number `N₀` does not depend on the field
`e` or on `S`; the field may be unbounded. -/
theorem eventually_forall_integral_log_sum_exp_field_le {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (e : Fin N → ℝ) (S : ℝ),
      (∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
        (N : ℝ)⁻¹ * ∑ i, isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ]
            (extendFieldPath h) (e i) +
          (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S) →
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
      α * ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν +
        S + η := by
  exact eventually_forall_of_forall_choice (A := fun N : ℕ => Fin N → ℝ) fun e =>
    eventually_integral_log_sum_exp_field_le hζ0 hζ1 hmono q0 hqm hql hf hC hα hM hη e

/-- The field functional is a `1`-Lipschitz function of the field, for every path. -/
theorem lipschitzWith_isingFieldFunctionalWithField (k : ℕ) (ζ h : ℕ → ℝ) :
    LipschitzWith 1 (isingFieldFunctionalWithField k ζ h) :=
  .of_dist_le_mul fun e e' => by
    simpa only [isingFieldFunctionalWithField_def, dist_sub_right] using
      (lipschitzWith_parisiRecursion Real.lipschitzWith_log_cosh k ζ _).dist_le_mul e e'

/-- The mean free energy in a bounded random field is an integrable function of the randomness of
the field. -/
private theorem integrable_integral_log_sum_exp_field {N m : ℕ} {f : Θ → ℝ → ℝ}
    (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Fin N → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) {R : ℝ} (hR : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ R) :
    Integrable (fun ω => ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, X i ω * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin m => typedPatternLaw[ν, N])) P := by
  have hm : Measurable fun e : Fin N → ℝ => ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (∑ i, e i * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
      ∂Measure.pi (fun _ : Fin m => typedPatternLaw[ν, N]) := by
    have hE (σ : Fin N → ℤˣ) (a : Fin m) : Measurable
        fun p : (Fin N → ℝ) × (Fin m → Θ × (Fin N → ℝ)) => typedEnergy[N, f] σ (p.2 a) :=
      (measurable_typedEnergy hf σ).comp ((measurable_pi_apply a).comp measurable_snd)
    exact (Measurable.stronglyMeasurable
      (f := fun p : (Fin N → ℝ) × (Fin m → Θ × (Fin N → ℝ)) => Real.log ((2 ^ N)⁻¹ *
        ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, p.1 i * ((σ i : ℤ) : ℝ) +
          ∑ a, typedEnergy[N, f] σ (p.2 a))))
      (((Finset.measurable_sum _ fun σ _ => ((by fun_prop : Measurable fun p : (Fin N → ℝ) ×
        (Fin m → Θ × (Fin N → ℝ)) => ∑ i, p.1 i * ((σ i : ℤ) : ℝ)).add
          (Finset.measurable_sum _ fun a _ => hE σ a)).exp).const_mul
            _).log)).integral_prod_right'.measurable
  refine .of_bound (hm.comp_aemeasurable (AEMeasurable.of_eval hX)).aestronglyMeasurable
    (N * R + m * C) ?_
  filter_upwards [ae_all_iff.2 hR] with ω hω
  refine norm_integral_le_of_ae_norm_le (E := ℝ) (ae_of_all _ fun x => ?_)
  have h1 (σ : Fin N → ℤˣ) : |∑ i, X i ω * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)| ≤
      N * R + m * C := by
    refine (abs_add_le _ _).trans (add_le_add ((Int.abs_sum_mul_units_cast_le_card_mul hω
      σ).trans_eq (by rw [Fintype.card_fin])) ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ => hC _ _).trans_eq
      (by simp))
  have h2 := abs_log_sum_exp_sub_le_of_forall (fun _ : Fin N → ℤˣ => 0)
    (fun σ => ∑ i, X i ω * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)) 0
      (fun σ => by simpa using h1 σ)
  have h3 : ∑ σ : Fin N → ℤˣ, Real.exp ((0 : (Fin N → ℤˣ) → ℝ) σ + 0) = 2 ^ N := by simp
  rw [h3] at h2
  simp only [add_zero] at h2
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_inv, neg_add_eq_sub]

/-- The mean of the field functionals at the fields `e i` is at most the mean for the law `μ` plus
the Wasserstein distance of `μ` and the empirical law of the `e i`. -/
private theorem inv_mul_sum_isingFieldFunctionalWithField_le (k : ℕ) (ζ h : ℕ → ℝ) {N : ℕ}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ} (hR : ∀ᵐ t ∂μ, |t| ≤ R)
    (e : Fin N → ℝ) (hw : TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalFiniteMeasure e : Measure ℝ) μ ≠ ∞) :
    (N : ℝ)⁻¹ * ∑ i, isingFieldFunctionalWithField k ζ h (e i) ≤
      ∫ t, isingFieldFunctionalWithField k ζ h t ∂μ + (TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalFiniteMeasure e : Measure ℝ) μ).toReal := by
  have hL := lipschitzWith_isingFieldFunctionalWithField k ζ h
  have hi : Integrable (isingFieldFunctionalWithField k ζ h) μ :=
    .of_bound hL.continuous.aestronglyMeasurable (|isingFieldFunctionalWithField k ζ h 0| + R)
      (hR.mono fun t ht => by
        have h1 := hL.dist_le_mul t 0
        simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul] at h1
        rw [Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (isingFieldFunctionalWithField k ζ h t)
          (isingFieldFunctionalWithField k ζ h 0)])
  have hKR := (ENNReal.ofReal_le_iff_le_toReal hw).1
    (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hL
      (TauCeti.Probability.integrable_empiricalFiniteMeasure _) hi)
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure hL.continuous.stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul] at hKR
  linarith

/-- **The upper bound for the free energy in a random external field.** In the setting of
`eventually_forall_integral_log_sum_exp_field_le` let the fields `X N i` at the sites be pairwise
independent random variables with one law `μ`, which is carried by a bounded interval. Let `S` be an
upper bound, for all step paths `h` on the partition, of the mean `∫ ℓ_t(h) dμ(t)` plus `½ ∫₀¹ h q`.
Then the mean free energy per spin is eventually at most `α V(q) + S + η`. The fields of different
systems `N` may live on different probability spaces. -/
theorem eventually_integral_integral_log_sum_exp_field_le {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hR : ∀ᵐ t ∂μ, |t| ≤ R) {S : ℝ}
    (hS : ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
      ∫ t, isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (extendFieldPath h) t ∂μ +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, Fin N → Ω N → ℝ} (hX : ∀ N i, HasLaw (X N i) μ (P N))
    (hind : ∀ N, Pairwise fun i j => X N i ⟂ᵢ[P N] X N j) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∫ ω, (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, X N i ω * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ∂P N ≤
      α * ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν +
        S + η := by
  set c := α * ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ]
    (extendFieldPath q) ∂ν
  have hlim : Tendsto (fun N : ℕ => (R - -R) / (2 * √(N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
  filter_upwards [eventually_forall_integral_log_sum_exp_field_le (ν := ν) hζ0 hζ1 hmono q0 hqm hql
    hf hC hα hM (half_pos hη), hlim.eventually_le_const (half_pos hη), eventually_ne_atTop 0]
    with N hN hsmall hN0
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
  have := (hX N (Classical.arbitrary _)).isProbabilityMeasure
  have hXR (i : Fin N) : ∀ᵐ ω ∂P N, |X N i ω| ≤ R :=
    ae_of_ae_map (hX N i).aemeasurable ((hX N i).map_eq.symm ▸ hR)
  have hint := (integrable_integral_log_sum_exp_field (ν := ν) (m := M N) hf hC
    (fun i => (hX N i).aemeasurable) hXR).const_mul (N : ℝ)⁻¹
  set G := fun ω => (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (∑ i, X N i ω * ((σ i : ℤ) : ℝ) + ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])
  have hle (ω : Ω N) : ENNReal.ofReal (G ω - (c + S + η / 2)) ≤ TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalFiniteMeasure fun i => X N i ω : Measure ℝ) μ := by
    set w := TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalFiniteMeasure fun i => X N i ω : Measure ℝ) μ
    rcases eq_or_ne w ∞ with hw | hw
    · exact hw ▸ le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hN (fun i => X N i ω) (S + w.toReal) fun h h0 hm => ?_
    · linarith
    have := inv_mul_sum_isingFieldFunctionalWithField_le (r + 1) cascadePartition[r, ζ]
      (extendFieldPath h) hR (fun i => X N i ω) hw
    linarith [hS h h0 hm]
  have hmean := (lintegral_mono hle).trans
    (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_Icc (hX N) (hind N)
      (hR.mono fun t ht => abs_le.1 ht))
  rw [Fintype.card_fin] at hmean
  have hR0 : 0 ≤ R := let ⟨t, ht⟩ := hR.exists; (abs_nonneg t).trans ht
  linarith [integral_le_add_of_lintegral_ofReal_sub_le hint
    (div_nonneg (by linarith) (by positivity)) hmean]

end SpinGlasses
