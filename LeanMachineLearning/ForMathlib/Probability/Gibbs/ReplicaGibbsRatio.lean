/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi

/-!
# Replica Gibbs ratios, also in site-major layout

* `integral_pi_mul_exp_sum_div_eq_div_integral_pi_tilted`: the ratio of two replica integrals
  weighted by `exp (∑ l, E (τ l))` is the ratio of the integrals against the product of the Gibbs
  measures `μ.tilted E`, as soon as the base normalizer `∫ exp E ∂μ` does not vanish.
* `integral_pi_pi_comp_transpose`: a configuration `σ : ι → κ → X` that lists, for every site `j`,
  the spins of all replicas, is the transpose of `l ↦ j ↦ σ j l`; the iterated product measure is
  carried to the transposed iterated product measure.

* `integral_pi_tilted_div_eq_integral_pi_pi_mul_exp_sum`: the two together, for an energy `E` on
  `ι → X`: a ratio of averages against the `κ`-fold product of `(Measure.pi fun _ => η).tilted E`
  is the ratio of the unnormalized integrals over site-major configurations `σ j l`.

Together they turn the replica ratios of the diluted model (site-major layout) into averages
against the product of Gibbs measures (replica-major layout).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Replicas in site-major layout.** The integral over `ι → κ → X` (site `j`, replica `l`) of a
function of the transposed configuration `l ↦ j ↦ σ j l`, valued in any real normed space, is the
integral over `κ → ι → X` under the transposed iterated product measure. -/
theorem integral_pi_pi_comp_transpose (η : Measure X) [SigmaFinite η] (H : (κ → ι → X) → V) :
    ∫ σ : ι → κ → X, H (fun l j => σ j l)
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) =
      ∫ τ, H τ ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => η) := by
  let e : (ι → κ → X) ≃ᵐ (κ → ι → X) :=
    { Equiv.piComm fun (_ : ι) (_ : κ) => X with
      measurable_toFun := Measurable.of_eval fun l => Measurable.of_eval fun j =>
        (measurable_pi_apply l).comp (measurable_pi_apply j)
      measurable_invFun := Measurable.of_eval fun j => Measurable.of_eval fun l =>
        (measurable_pi_apply j).comp (measurable_pi_apply l) }
  exact (measurePreserving_pi_pi_swap fun (_ : ι) (_ : κ) => η).integral_comp
    e.measurableEmbedding H

/-- **A replica ratio is a replica Gibbs average.** If the base normalizer `∫ exp E ∂μ` does not
vanish, the ratio of two replica integrals weighted by `exp (∑ l, E (τ l))` is the ratio of the
integrals against the product of the Gibbs measures `μ.tilted E`. -/
theorem integral_pi_mul_exp_sum_div_eq_div_integral_pi_tilted {μ : Measure X} [SigmaFinite μ]
    (E : X → ℝ) (hZ : ∫ a, Real.exp (E a) ∂μ ≠ 0) (Y W : (κ → X) → ℝ) :
    (∫ τ, Y τ * Real.exp (∑ l, E (τ l)) ∂(Measure.pi fun _ : κ => μ)) /
        ∫ τ, W τ * Real.exp (∑ l, E (τ l)) ∂(Measure.pi fun _ : κ => μ) =
      (∫ τ, Y τ ∂(Measure.pi fun _ : κ => μ.tilted E)) /
        ∫ τ, W τ ∂(Measure.pi fun _ : κ => μ.tilted E) := by
  rw [integral_pi_tilted_eq_div, integral_pi_tilted_eq_div,
    div_div_div_cancel_right₀ (by rw [integral_pi_exp_sum]; exact pow_ne_zero _ hZ)]

/-- **A replica Gibbs ratio for a vector observable, in site-major layout.** Let `E` be an energy on
configurations `ι → X` whose base normalizer under `Measure.pi fun _ => η` does not vanish. For `κ`
replicas, the observable `Yn` valued in a real normed space and the real observable `Yd` satisfy `(∫
Yd)⁻¹ • ∫ Yn = (∫ exp (∑ l, E (σ · l)) Yd)⁻¹ • ∫ exp (∑ l, E (σ · l)) • Yn`, where the left
integrals are against the `κ`-fold product of the Gibbs measures `(Measure.pi fun _ => η).tilted E`
and the right ones are unnormalized integrals over site-major configurations `σ j l`. The partition
function cancels. -/
theorem inv_smul_integral_pi_tilted_eq_inv_smul_integral_pi_pi {η : Measure X} [SigmaFinite η]
    (E : (ι → X) → ℝ) (hZ : ∫ ρ, Real.exp (E ρ) ∂(Measure.pi fun _ : ι => η) ≠ 0)
    (Yn : (κ → ι → X) → V) (Yd : (κ → ι → X) → ℝ) :
    (∫ τ, Yd τ ∂(Measure.pi fun _ : κ => (Measure.pi fun _ : ι => η).tilted E))⁻¹ •
        ∫ τ, Yn τ ∂(Measure.pi fun _ : κ => (Measure.pi fun _ : ι => η).tilted E) =
      (∫ σ : ι → κ → X, Real.exp (∑ l, E fun j => σ j l) * Yd (fun l j => σ j l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η))⁻¹ •
        ∫ σ : ι → κ → X, Real.exp (∑ l, E fun j => σ j l) • Yn (fun l j => σ j l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) := by
  have hZ' : (∫ τ : κ → ι → X, Real.exp (∑ l, E (τ l))
      ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => η)) ≠ 0 := by
    rw [integral_pi_exp_sum]; exact pow_ne_zero _ hZ
  rw [integral_pi_tilted_eq_inv_smul (Y := Yn), integral_pi_tilted_eq_inv_smul (Y := Yd),
    integral_pi_pi_comp_transpose η (fun τ => Real.exp (∑ l, E (τ l)) • Yn τ),
    integral_pi_pi_comp_transpose η (fun τ => Real.exp (∑ l, E (τ l)) * Yd τ)]
  set Z := ∫ τ : κ → ι → X, Real.exp (∑ l, E (τ l))
    ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => η)
  set A := ∫ τ : κ → ι → X, Real.exp (∑ l, E (τ l)) * Yd τ
    ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => η)
  have hA : (∫ τ : κ → ι → X, Real.exp (∑ l, E (τ l)) • Yd τ
      ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => η)) = A := rfl
  have h : (Z⁻¹ * A)⁻¹ * Z⁻¹ = A⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_right₀ hZ']
  rw [hA, smul_eq_mul, smul_smul, h]

/-- **A replica Gibbs ratio in site-major layout.** Let `E` be an energy on configurations
`ι → X` (site `j`, spin `ρ j`) whose base normalizer under `Measure.pi fun _ => η` does not
vanish. For `κ` replicas, the ratio of the averages of `Yn` and `Yd` against the product of the
Gibbs measures `(Measure.pi fun _ => η).tilted E` equals the ratio of the unnormalized integrals,
over site-major configurations `σ j l`, weighted by `exp (∑ l, E (σ · l))`. -/
theorem integral_pi_tilted_div_eq_integral_pi_pi_mul_exp_sum {η : Measure X} [SigmaFinite η]
    (E : (ι → X) → ℝ) (hZ : ∫ ρ, Real.exp (E ρ) ∂(Measure.pi fun _ : ι => η) ≠ 0)
    (Yn Yd : (κ → ι → X) → ℝ) :
    (∫ τ, Yn τ ∂(Measure.pi fun _ : κ => (Measure.pi fun _ : ι => η).tilted E)) /
        ∫ τ, Yd τ ∂(Measure.pi fun _ : κ => (Measure.pi fun _ : ι => η).tilted E) =
      (∫ σ : ι → κ → X, Yn (fun l j => σ j l) * Real.exp (∑ l, E fun j => σ j l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η)) /
        ∫ σ : ι → κ → X, Yd (fun l j => σ j l) * Real.exp (∑ l, E fun j => σ j l)
          ∂(Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) := by
  simpa only [smul_eq_mul, mul_comm (Real.exp _), inv_mul_eq_div] using
    inv_smul_integral_pi_tilted_eq_inv_smul_integral_pi_pi E hZ Yn Yd

end MeasureTheory
