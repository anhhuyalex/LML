/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Tilted

/-!
# The joint law of a signal and its noisy observation

Let `a` have the law `m`, and let `z` be an independent standard Gaussian vector. The joint law of
the observation `z + u a` and of `a` has the density `exp (y ⬝ u a - |u a| ^ 2 / 2)` with respect to
the product of the standard Gaussian law and `m`.

## Main results

* `ProbabilityTheory.measurePreserving_add_signal_gaussianReal`: a real signal.
* `ProbabilityTheory.measurePreserving_add_signal_pi_gaussianReal`: a vector.
* `ProbabilityTheory.integrable_and_integral_mul_exp_signal_pi_gaussianReal`: the likelihood has the
  mean one.
* `ProbabilityTheory.integrable_exp_signal_mul_log_pi_gaussianReal`: the likelihood times its
  logarithm is integrable.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] {m : Measure A} [SFinite m]

omit [SFinite m] in
/-- **The joint law of a real signal and its noisy observation.** If `z` is standard Gaussian and
`a` has the law `m` and is independent of `z`, then `(a, u a + z)` has the density
`exp (u a * y - u a ^ 2 / 2)` with respect to the product of `m` and the standard Gaussian law. -/
theorem measurePreserving_add_signal_gaussianReal {u : A → ℝ} (hu : Measurable u) :
    MeasurePreserving (fun p : A × ℝ => (p.1, u p.1 + p.2)) (m.prod (gaussianReal 0 1))
      ((m.prod (gaussianReal 0 1)).withDensity fun r =>
        ENNReal.ofReal (exp (u r.1 * r.2 - u r.1 ^ 2 / 2))) := by
  refine ⟨by fun_prop, Measure.map_prod_fst_eq_withDensity m (gaussianReal 0 1)
    (F := fun p => u p.1 + p.2) (by fun_prop) (by fun_prop) (ae_of_all _ fun a => ?_)⟩
  have h := TauCeti.Probability.withDensity_exp_mul_sub_gaussianReal 0 1 (u a)
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at h
  simpa only [h, zero_add] using gaussianReal_map_const_add (μ := 0) (v := 1) (u a)

/-- **The joint law of a signal and its noisy observation.** If `z` is a standard Gaussian vector
and `a` has the law `m` and is independent of `z`, then `(z + u a, a)` has the density
`exp (∑ i, (y i * u a i - u a i ^ 2 / 2))` with respect to the product of the standard Gaussian law
and `m`. -/
theorem measurePreserving_add_signal_pi_gaussianReal {ι : Type*} [Fintype ι] {u : A → ι → ℝ}
    (hu : Measurable u) :
    MeasurePreserving (fun p : (ι → ℝ) × A => (fun i => p.1 i + u p.2 i, p.2))
      ((Measure.pi fun _ => gaussianReal 0 1).prod m)
      (((Measure.pi fun _ => gaussianReal 0 1).prod m).withDensity fun r =>
        ENNReal.ofReal (exp (∑ i, (r.1 i * u r.2 i - u r.2 i ^ 2 / 2)))) := by
  have h : MeasurePreserving (fun p : A × (ι → ℝ) => (p.1, fun i => p.2 i + u p.1 i))
      (m.prod (Measure.pi fun _ => gaussianReal 0 1))
      ((m.prod (Measure.pi fun _ => gaussianReal 0 1)).withDensity fun r =>
        ENNReal.ofReal (exp (∑ i, (r.2 i * u r.1 i - u r.1 i ^ 2 / 2)))) := by
    refine ⟨by fun_prop, Measure.map_prod_fst_eq_withDensity m _
      (F := fun p : A × (ι → ℝ) => fun i => p.2 i + u p.1 i) (by fun_prop) (by fun_prop)
      (ae_of_all _ fun a => ?_)⟩
    have h := TauCeti.Probability.map_add_right_pi_gaussianReal_eq_withDensity (fun _ : ι => 0)
      (fun _ => 1) (a := u a) fun _ h => absurd h one_ne_zero
    simpa only [NNReal.coe_one, div_one, sub_zero, mul_one, mul_comm (u a _), Pi.add_def] using h
  exact ((Measure.measurePreserving_swap (μ := m)).withDensity_comp (g := fun r : (ι → ℝ) × A =>
    ENNReal.ofReal (exp (∑ i, (r.1 i * u r.2 i - u r.2 i ^ 2 / 2)))) (by fun_prop)).comp
      (h.comp Measure.measurePreserving_swap)

section Likelihood

variable {ι : Type*} [Fintype ι] {u : A → ι → ℝ}

/-- **The likelihood of a noisy observation has the mean one** given the signal. So the integral of
`D a` times the likelihood `exp (∑ i, (y i * u a i - u a i ^ 2 / 2))` over the noise and over `a` is
the integral of `D`. -/
theorem integrable_and_integral_mul_exp_signal_pi_gaussianReal (hu : Measurable u) {D : A → ℝ}
    (hD : Integrable D m) :
    Integrable (fun p : (ι → ℝ) × A => D p.2 * exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2)))
      ((Measure.pi fun _ => gaussianReal 0 1).prod m) ∧
    ∫ p : (ι → ℝ) × A, D p.2 * exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2))
      ∂(Measure.pi fun _ => gaussianReal 0 1).prod m = ∫ a, D a ∂m := by
  have hT := measurePreserving_add_signal_pi_gaussianReal (m := m) hu
  have hm : AEMeasurable (fun p : (ι → ℝ) × A =>
      exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2)))
        ((Measure.pi fun _ => gaussianReal 0 1).prod m) := by fun_prop
  have h0 : ∀ᵐ p ∂(Measure.pi fun _ : ι => gaussianReal 0 1).prod m,
      0 ≤ exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2)) := .of_forall fun _ => (exp_pos _).le
  have hDm := hD.aestronglyMeasurable.comp_snd (μ := Measure.pi fun _ : ι => gaussianReal 0 1)
  have hDm' := hDm.mono_ac (withDensity_absolutelyContinuous _ fun p : (ι → ℝ) × A =>
    ENNReal.ofReal (exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2))))
  have h1 := (hT.integrable_comp hDm').1 (hD.comp_snd _)
  have h2 := hT.integral_comp_of_aestronglyMeasurable hDm'
  rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm h0] at h1
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hm h0] at h2
  simp only [smul_eq_mul, mul_comm (exp _)] at h1 h2
  exact ⟨h1, h2.symm.trans (integral_prod_fun_snd_of_isProbabilityMeasure _ _ D)⟩

/-- **The likelihood of a noisy observation times its logarithm is integrable** if the signal is
square-integrable. -/
theorem integrable_exp_signal_mul_log_pi_gaussianReal [IsFiniteMeasure m] (hu : Measurable u)
    (h2 : ∀ i, MemLp (fun a => u a i) 2 m) : Integrable (fun p : (ι → ℝ) × A =>
      exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2)) *
        log (exp (∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2))))
      ((Measure.pi fun _ => gaussianReal 0 1).prod m) := by
  have hc : Measurable fun p : (ι → ℝ) × A => ∑ i, (p.1 i * u p.2 i - u p.2 i ^ 2 / 2) := by
    fun_prop
  simp only [log_exp]
  refine (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hc.exp.aemeasurable
    (.of_forall fun _ => (exp_pos _).le)).1 ?_
  rw [← (measurePreserving_add_signal_pi_gaussianReal hu).integrable_comp hc.aestronglyMeasurable]
  have h (p : (ι → ℝ) × A) (i : ι) : (p.1 i + u p.2 i) * u p.2 i - u p.2 i ^ 2 / 2 =
      p.1 i * u p.2 i + 1 / 2 * u p.2 i ^ 2 := by ring
  simp only [Function.comp_def, h]
  exact integrable_finsetSum _ fun i _ => ((integrable_comp_eval (μ := fun _ => gaussianReal 0 1)
    (i := i) (f := fun z => z) ((memLp_id_gaussianReal 1).integrable le_rfl)).mul_prod
      ((h2 i).integrable one_le_two)).add (((h2 i).integrable_sq.comp_snd _).const_mul _)

end Likelihood

end ProbabilityTheory
