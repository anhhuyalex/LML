/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# The joint law of a signal and its noisy observation

Let `a` have the law `m`, and let `z` be an independent standard Gaussian vector. The joint law of
the observation `z + u a` and of `a` has the density `exp (y ⬝ u a - |u a| ^ 2 / 2)` with respect to
the product of the standard Gaussian law and `m`.

## Main results

* `ProbabilityTheory.measurePreserving_add_signal_pi_gaussianReal`.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

/-- **The joint law of a signal and its noisy observation.** If `z` is a standard Gaussian vector
and `a` has the law `m` and is independent of `z`, then `(z + u a, a)` has the density
`exp (∑ i, (y i * u a i - u a i ^ 2 / 2))` with respect to the product of the standard Gaussian law
and `m`. -/
theorem measurePreserving_add_signal_pi_gaussianReal {A ι : Type*} [MeasurableSpace A] [Fintype ι]
    {m : Measure A} [SFinite m] {u : A → ι → ℝ} (hu : Measurable u) :
    MeasurePreserving (fun p : (ι → ℝ) × A => (fun i => p.1 i + u p.2 i, p.2))
      ((Measure.pi fun _ => gaussianReal 0 1).prod m)
      (((Measure.pi fun _ => gaussianReal 0 1).prod m).withDensity fun r =>
        ENNReal.ofReal (exp (∑ i, (r.1 i * u r.2 i - u r.2 i ^ 2 / 2)))) := by
  have hm : Measurable fun p : (ι → ℝ) × A => ((fun i => p.1 i + u p.2 i, p.2) : (ι → ℝ) × A) := by
    fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun g hg => ?_⟩
  have hD : Measurable fun r : (ι → ℝ) × A =>
      ENNReal.ofReal (exp (∑ i, (r.1 i * u r.2 i - u r.2 i ^ 2 / 2))) := by fun_prop
  have hg2 : Measurable fun p : (ι → ℝ) × A => g (fun i => p.1 i + u p.2 i, p.2) := hg.comp hm
  rw [lintegral_map hg hm, lintegral_withDensity_eq_lintegral_mul _ hD hg,
    lintegral_prod_symm _ hg2.aemeasurable, lintegral_prod_symm _ (hD.mul hg).aemeasurable]
  refine lintegral_congr fun x => ?_
  have h := TauCeti.Probability.map_add_right_pi_gaussianReal_eq_withDensity (fun _ : ι => 0)
    (fun _ => 1) (a := u x) fun _ h => absurd h one_ne_zero
  have hx : Measurable fun z : ι → ℝ => g (z, x) := hg.comp measurable_prodMk_right
  have h2 := congrArg (fun m => ∫⁻ z, g (z, x) ∂m) h
  rw [lintegral_map hx (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hx]
    at h2
  refine h2.trans (lintegral_congr fun z => ?_)
  simp only [Pi.mul_apply, NNReal.coe_one, div_one, sub_zero, mul_one, mul_comm (u x _)]

end ProbabilityTheory
