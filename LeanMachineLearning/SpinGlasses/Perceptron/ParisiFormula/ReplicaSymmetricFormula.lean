/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldOverlapPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricVariational
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableActivation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationEntropy
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Constant paths and the replica-symmetric formula

Let `q = 𝔼 tanh² (z √r)`, which is the first of the two replica-symmetric equations. Then the
constant field path `r` is a maximizer in the definition of the entropy of the constant path `q`.
So the functional of the variational formula at the constant path `q` is equal to the
replica-symmetric functional at `(r, q)`, up to `log 2`. This gives a replica-symmetric upper bound
of the variational value for every `α ≥ 0`.

For a small `α` and a function `u` with three bounded derivatives, the limit theorem and Talagrand's
Theorem 2.4.2 have the same limit. So the upper bound is an equality, and the constant path is a
minimizer in the variational formula.

## Main results

* `SpinGlasses.isingEntropy_const`: the entropy of a constant path.
* `SpinGlasses.perceptronParisiValue_le_perceptronRSFunctional_sub_log_two`: the upper bound.
* `SpinGlasses.exists_unique_rs_fixed_point_and_perceptronParisiValue_eq`: the equality for a
  small `α`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 2.
* Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, Theorem 2.4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {α r s : ℝ}

/-- The overlap path of the constant field path `r` is the constant path `𝔼 tanh² (z √r)`. -/
theorem fieldOverlapPath_const (hr : 0 ≤ r) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    fieldOverlapPath 1 (fun p => p) (fun p => if p = 0 then 0 else r) u =
      ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 := by
  rw [fieldOverlapPath_of_mem_Ico (isStepPath_const hr) zero_lt_one (by simpa using hu),
    fieldDerivSecondMoment_def, parisiDerivSecondMoment_def]
  rw [zero_add, parisiRecursionMean_succ]
  simp [parisiRecursionMean_zero, parisiRecursion_zero, Real.deriv_log_cosh, mul_comm]

/-- **The entropy of a constant path** `s = 𝔼 tanh² (z √r)`: the constant field path `r` is a
maximizer. -/
theorem isingEntropy_const (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else s) =
      ((isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else r) + r * s / 2 : ℝ) :
        EReal) := by
  rw [isingEntropy_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
      stepPath_const s hu.1.le), ← stepPathConjugate_magnetizationFieldFunctional_zero,
    stepPathConjugate_magnetizationFieldFunctional_const (e := 0) hr
      (integral_eq_zero_of_odd (.of_forall fun z => by
        simp only [zero_add, mul_neg, Real.tanh_neg]))
      (by simpa only [zero_add, mul_comm] using hs.symm),
    isingFieldFunctional_of_one_interval (isStepPath_const hr)]
  congr 1
  simp only [zero_add, zero_mul, one_ne_zero, ite_false]
  ring

/-- The slopes of the entropy at constant paths: `S(v) - S(c) ≤ ρ (v - c) / 2` for
`v = 𝔼 tanh² (√ρ Z)`. The entropies are written with the fields `ρ` and `r`. -/
theorem isingFieldFunctional_const_add_sub_le {c : ℝ} (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (v : ℝ) :
    isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else ρ) + ρ * v / 2 -
        (isingFieldFunctional 1 (fun p => p) (fun p => if p = 0 then 0 else r) + r * c / 2) ≤
      ρ * (v - c) / 2 := by
  have h := le_isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else c)
    (isStepPath_const hρ)
  rw [isingEntropy_const hr hc, EReal.coe_le_coe_iff, integral_congr_of_eqOn_Ico
    (g' := fun _ => ρ * c) (fun u hu => by rw [stepPath_const _ hu.1, stepPath_const _ hu.1])
      (left_mem_Icc.2 zero_le_one)] at h
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h
  linarith

/-- **The functional at a constant path is the replica-symmetric functional,** up to `log 2`, if
`s = 𝔼 tanh² (z √r)`. For other values of `s` it is at least the replica-symmetric functional, see
`perceptronRSFunctional_sub_log_two_le`. -/
theorem coe_perceptronRSFunctional_sub_log_two (f : ℝ → ℝ) (α : ℝ) (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    ((perceptronRSFunctional f α r s - Real.log 2 : ℝ) : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) (fun p => if p = 0 then 0 else s) : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else s) := by
  have hs0 : 0 ≤ s := hs ▸ (integral_tanh_sq_sqrt_mem_Icc r).1
  rw [isingEntropy_const hr hs, perceptronRSFunctional_eq_stepPathRecursion_add f α hr hs0,
    add_sub_cancel_left, EReal.coe_add]

/-- **The replica-symmetric upper bound of the variational value:** if `s = 𝔼 tanh² (z √r)`, then
`𝒫_f(α) ≤ F(α, r, s) - log 2`. The second replica-symmetric equation is not needed. -/
theorem perceptronParisiValue_le_perceptronRSFunctional_sub_log_two (hf : Measurable f)
    (hi : Integrable f (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f y)) (gaussianReal 0 1)) (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hs : s = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) :
    perceptronParisiValue f α ≤ perceptronRSFunctional f α r s - Real.log 2 := by
  have hs1 := hs ▸ integral_tanh_sq_sqrt_mem_Icc r
  rw [← EReal.coe_le_coe_iff, coe_perceptronRSFunctional_sub_log_two f α hr hs]
  exact perceptronParisiValue_le_stepPathRecursion_add_isingEntropy_of_integrable hf hi he hα
    (isStepPath_const hs1.1) (by simpa using hs1.2)

/-- A sequence with `a N / N → x` also has the shifted limit `a (N + 1) / (N + 1) → x`. -/
private theorem tendsto_succ_div_add_one {a : ℕ → ℝ} {x : ℝ}
    (h : Tendsto (fun N : ℕ => a N / N) atTop (𝓝 x)) :
    Tendsto (fun N : ℕ => a (N + 1) / ((N : ℝ) + 1)) atTop (𝓝 x) :=
  (h.comp (tendsto_add_atTop_nat 1)).congr fun N => by rw [Function.comp_apply, Nat.cast_add_one]

/-- **The replica-symmetric formula for a small `α`** (Talagrand, Theorem 2.4.2, and the limit
theorem). There is a number `K ≥ 0` that depends only on `D` such that the following holds for all
functions `u` with three derivatives and `|u|, |u'|, |u''|, |u'''| ≤ D`, and for all `α ≥ 0` with
`α K ≤ 1`. The replica-symmetric equations have exactly one solution `(q, r)`, the variational value
is `F(α, r, q) - log 2`, and the constant path `q` is a minimizer in the variational formula. -/
theorem exists_unique_rs_fixed_point_and_perceptronParisiValue_eq (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {u : ℝ → ℝ}, (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) → ∀ {α : ℝ}, 0 ≤ α → α * K ≤ 1 →
        (∃! p : ℝ × ℝ, p.1 = (∫ z, Real.tanh (z * √p.2) ^ 2 ∂gaussianReal 0 1) ∧
          p.2 = α * perceptronRhat u p.1) ∧
        ∀ q r : ℝ, q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) →
          r = α * perceptronRhat u q →
          perceptronParisiValue u α = perceptronRSFunctional u α r q - Real.log 2 ∧
          (perceptronParisiValue u α : EReal) =
            ((α * stepPathRecursion u 1 1 (fun p => p) (fun p => if p = 0 then 0 else q) : ℝ) :
              EReal) + isingEntropy (stepPath 1 (fun p => p) fun p => if p = 0 then 0 else q) := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_unique_rs_fixed_point D
  obtain ⟨K₂, C, hK₂, -, h2⟩ := abs_perceptron_pressure_sub_rs_free_energy_le D
  obtain ⟨K₃, hK₃, h3⟩ := exists_branch_hasDerivAt_perceptronRSFunctional D
  refine ⟨K₁ + K₂ + K₃ + 1, by positivity, fun {u} hd hb {α} hα0 hα => ?_⟩
  have hlt {K : ℝ} (hK : K ≤ K₁ + K₂ + K₃) : α * K < 1 := by
    rcases hα0.eq_or_lt with rfl | h
    · simp
    · nlinarith [mul_le_mul_of_nonneg_left hK hα0]
  have huniq := h1 hd hb hα0 (hlt (by linarith)).le
  suffices h : ∃ q r : ℝ, q = (∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) ∧
      r = α * perceptronRhat u q ∧
      perceptronParisiValue u α = perceptronRSFunctional u α r q - Real.log 2 by
    refine ⟨huniq, fun q r hq hr => ?_⟩
    obtain ⟨q', r', hq', hr', h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq.unique (y₁ := (q', r')) (y₂ := (q, r))
      ⟨hq', hr'⟩ ⟨hq, hr⟩)
    exact ⟨h, h ▸ coe_perceptronRSFunctional_sub_log_two u α
      (hr ▸ mul_nonneg hα0 (perceptronRhat_nonneg u _)) hq⟩
  obtain ⟨q, r, hfix, hpos, hzero⟩ := h3 hd hb
  have hα3 : α * K₃ < 1 := hlt (by linarith)
  refine ⟨q α, r α, (hfix α hα0 hα3.le).1, (hfix α hα0 hα3.le).2, ?_⟩
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hO := isBigO_one_add_abs_of_forall_abs_le hu.abs_le
  obtain ⟨hui, hue⟩ := integrable_and_integrable_exp_of_isBigO hu.measurable hO
  -- the replica-symmetric value is continuous in `α`
  have hcont : ContinuousWithinAt (fun a => perceptronRSFunctional u a (r a) (q a)) (Ici 0) α := by
    rcases hα0.eq_or_lt with rfl | h
    exacts [hzero.continuousWithinAt, (hpos α h hα3).continuousAt.continuousWithinAt]
  -- the loads `⌊(N + 1) α⌋ / (N + 1)`
  set M : ℕ → ℕ := fun N => ⌊(N : ℝ) * α⌋₊ with hM
  have hMlim : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) :=
    tendsto_natFloor_natCast_mul_div hα0
  have ha : Tendsto (fun N : ℕ => (M (N + 1) : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 α) :=
    tendsto_succ_div_add_one hMlim
  have ha0 (N : ℕ) : 0 ≤ (M (N + 1) : ℝ) / ((N : ℝ) + 1) := by positivity
  have hRS := hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ha, .of_forall ha0⟩)
  have hP := ((tendsto_integral_perceptronFreeEnergy hu.measurable hO hMlim).comp
      (tendsto_add_atTop_nat 1)).add_const (Real.log 2)
  refine eq_sub_of_add_eq (tendsto_nhds_unique hP ?_)
  refine tendsto_of_tendsto_of_dist hRS (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_succ_div_add_one (a := fun _ => C) (tendsto_const_div_atTop_nhds_zero_nat C)))
  filter_upwards [(ha.mul_const K₂).eventually_lt_const (hlt (by linarith)),
    (ha.mul_const K₃).eventually_lt_const hα3] with N hN2 hN3
  have h := h2 N (M (N + 1)) hd hb hN2.le (hfix _ (ha0 N) hN3.le).1 (hfix _ (ha0 N) hN3.le).2
  simp only [log_sum_exp_eq_perceptronFreeEnergy_add] at h
  rw [integral_add (integrable_perceptronFreeEnergy_of_integrable hui _ _)
    (integrable_const _)] at h
  rw [dist_comm, Real.dist_eq]
  refine (le_of_eq ?_).trans h
  simp [Function.comp_apply, mul_add, N.cast_add_one_ne_zero]

end SpinGlasses
