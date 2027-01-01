/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdFiberLaw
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

end ProbabilityTheory
