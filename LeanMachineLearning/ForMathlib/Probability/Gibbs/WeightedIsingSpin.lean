/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingCavityIdentity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# An Ising spin whose energy also has a part that does not depend on the spin

Let `A` be an energy on a finite set `α`, and add a spin `ε = ±1` with the energy `V a + ε L a`. The
free energy, the mean of the spin and the averages over two replicas are averages for the Gibbs
measure of `A` with the weight `cosh (L a) exp (V a)`. The case `V = 0` is in
`IsingCavityIdentity.lean` and `FiniteGibbsMeasure.lean`.

## Main results

* `MeasureTheory.log_sum_exp_add_ising_spin`: the free energy.
* `MeasureTheory.integral_ising_spin_count_tilted_add`: the mean of the spin.
* `MeasureTheory.integral_pi_count_tilted_add_ising_spin_mul`: the mean of `g(a₁, a₂) ε₁ ε₂` for
  two replicas.
* `MeasureTheory.integral_pi_count_tilted_add_ising_spin`: the mean of `g(a₁, a₂)`.
-/

@[expose] public section

namespace MeasureTheory

variable {α : Type*} [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Nonempty α] in
/-- **The average for the energy `A + V`** is the average for `A` with the weight `exp V`. -/
private theorem integral_count_tilted_add_eq_div [Finite α] (A V c : α → ℝ) :
    ∫ a, c a ∂(Measure.count.tilted fun a => A a + V a) =
      (∫ a, c a * Real.exp (V a) ∂Measure.count.tilted A) /
        ∫ a, Real.exp (V a) ∂Measure.count.tilted A := by
  have e : (Measure.count : Measure α).tilted (fun a => A a + V a) =
    (Measure.count.tilted A).tilted V := (tilted_tilted .of_finite V).symm
  rw [e, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _), integral_div]

/-- The change of an energy `A` to `A + V` puts the weight `exp V` into the averages over replicas.
This is the form in which the average of `f` is divided by a power of the average of `c`. -/
private theorem inv_pow_mul_integral_pi_count_tilted_add [Finite α] {ι : Type*} [Fintype ι]
    (A V c : α → ℝ) (f : (ι → α) → ℝ) :
    (∫ a, c a ∂Measure.count.tilted fun a => A a + V a)⁻¹ ^ Fintype.card ι *
        ∫ σ, f σ ∂(Measure.pi fun _ : ι => Measure.count.tilted fun a => A a + V a) =
      (∫ a, c a * Real.exp (V a) ∂Measure.count.tilted A)⁻¹ ^ Fintype.card ι *
        ∫ σ, f σ * Real.exp (∑ i, V (σ i)) ∂(Measure.pi fun _ : ι => Measure.count.tilted A) := by
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure α)) (f := A) .of_finite
  have hE : 0 < ∫ a, Real.exp (V a) ∂Measure.count.tilted A := integral_exp_pos .of_finite
  rw [integral_count_tilted_add_eq_div, integral_pi_tilted_add_eq_div .of_finite]
  simp only [inv_div, div_pow, inv_pow]
  field_simp

/-- **The free energy of an additional Ising spin.** Adding a spin `ε` with the energy `V a + ε L a`
changes `log ∑ exp A` by `log 2 + log ⟨cosh L exp V⟩`. -/
theorem log_sum_exp_add_ising_spin [Fintype α] (A V L : α → ℝ) :
    Real.log (∑ x : α × ℤˣ, Real.exp (A x.1 + (V x.1 + ((x.2 : ℤ) : ℝ) * L x.1))) =
      Real.log (∑ a, Real.exp (A a)) + (Real.log 2 +
        Real.log (∫ a, Real.cosh (L a) * Real.exp (V a) ∂Measure.count.tilted A)) := by
  have h1 : ∑ x : α × ℤˣ, Real.exp (A x.1) = (∑ a, Real.exp (A a)) * 2 := by
    simp [Fintype.sum_prod_type, Finset.mul_sum, mul_comm _ (2 : ℝ)]
  have h2 (a : α) : (Real.exp (V a + (((1 : ℤˣ) : ℤ) : ℝ) * L a) +
      Real.exp (V a + (((-1 : ℤˣ) : ℤ) : ℝ) * L a)) / 2 = Real.cosh (L a) * Real.exp (V a) := by
    simp only [Real.exp_add, Real.cosh_eq, Units.val_one, Units.val_neg, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul]
    ring
  have h3 : 0 < ∑ a, Real.exp (A a) := Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty
  rw [log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp (fun x : α × ℤˣ => A x.1)
    fun x => V x.1 + ((x.2 : ℤ) : ℝ) * L x.1, integral_count_tilted_prod_units, h1,
    Real.log_mul h3.ne' two_ne_zero]
  simp only [h2, add_assoc]

variable [Finite α]

/-- **The mean of an additional Ising spin** with the energy `V a + ε L a` is
`⟨sinh L exp V⟩ / ⟨cosh L exp V⟩`. -/
theorem integral_ising_spin_count_tilted_add (A V L : α → ℝ) :
    ∫ x, ((x.2 : ℤ) : ℝ) ∂(Measure.count.tilted fun x : α × ℤˣ =>
        A x.1 + (V x.1 + ((x.2 : ℤ) : ℝ) * L x.1)) =
      (∫ a, Real.sinh (L a) * Real.exp (V a) ∂Measure.count.tilted A) /
        ∫ a, Real.cosh (L a) * Real.exp (V a) ∂Measure.count.tilted A := by
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure α)) (f := A) .of_finite
  have hE : 0 < ∫ a, Real.exp (V a) ∂Measure.count.tilted A := integral_exp_pos .of_finite
  have h := integral_count_tilted_cavity_units (fun a => A a + V a) L fun _ ε => ((ε : ℤ) : ℝ)
  simp only [← add_assoc]
  rw [h, integral_count_tilted_add_eq_div, integral_count_tilted_add_eq_div,
    div_div_div_cancel_right₀ hE.ne']
  simp [Real.sinh_eq, sub_eq_add_neg]

/-- **Two replicas with an additional Ising spin.** The average of `g(a₁, a₂) ε₁ ε₂`, where the
spins have the energy `V a + ε L a`. -/
theorem integral_pi_count_tilted_add_ising_spin_mul (A V L : α → ℝ) (g : α → α → ℝ) :
    ∫ σ : Fin 2 → α × ℤˣ, g (σ 0).1 (σ 1).1 * ((((σ 0).2 : ℤ) : ℝ) * (((σ 1).2 : ℤ) : ℝ))
      ∂(Measure.pi fun _ => Measure.count.tilted fun x : α × ℤˣ =>
        A x.1 + (V x.1 + ((x.2 : ℤ) : ℝ) * L x.1)) =
    (∫ a, Real.cosh (L a) * Real.exp (V a) ∂Measure.count.tilted A)⁻¹ ^ 2 *
      ∫ σ : Fin 2 → α, g (σ 0) (σ 1) * (Real.tanh (L (σ 0)) * Real.tanh (L (σ 1))) *
        ∏ k, (Real.cosh (L (σ k)) * Real.exp (V (σ k)))
          ∂(Measure.pi fun _ => Measure.count.tilted A) := by
  have h := inv_pow_mul_integral_pi_count_tilted_add A V (fun a => Real.cosh (L a))
    fun σ : Fin 2 → α => g (σ 0) (σ 1) * (Real.tanh (L (σ 0)) * Real.tanh (L (σ 1))) *
      ∏ k, Real.cosh (L (σ k))
  simp only [← add_assoc]
  rw [integral_pi_count_tilted_units_mul (fun a => A a + V a)]
  simpa only [Fintype.card_fin, Finset.prod_mul_distrib, Real.exp_sum, mul_assoc] using h

/-- **Two replicas with an additional Ising spin**, for an observable that ignores the spins. -/
theorem integral_pi_count_tilted_add_ising_spin (A V L : α → ℝ) (g : α → α → ℝ) :
    ∫ σ : Fin 2 → α × ℤˣ, g (σ 0).1 (σ 1).1
      ∂(Measure.pi fun _ => Measure.count.tilted fun x : α × ℤˣ =>
        A x.1 + (V x.1 + ((x.2 : ℤ) : ℝ) * L x.1)) =
    (∫ a, Real.cosh (L a) * Real.exp (V a) ∂Measure.count.tilted A)⁻¹ ^ 2 *
      ∫ σ : Fin 2 → α, g (σ 0) (σ 1) * ∏ k, (Real.cosh (L (σ k)) * Real.exp (V (σ k)))
        ∂(Measure.pi fun _ => Measure.count.tilted A) := by
  have h := inv_pow_mul_integral_pi_count_tilted_add A V (fun a => Real.cosh (L a))
    fun σ : Fin 2 → α => g (σ 0) (σ 1) * ∏ k, Real.cosh (L (σ k))
  simp only [← add_assoc]
  rw [integral_pi_count_tilted_units (fun a => A a + V a)]
  simpa only [Fintype.card_fin, Finset.prod_mul_distrib, Real.exp_sum, mul_assoc] using h

end MeasureTheory
