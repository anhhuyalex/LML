/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.EdwardsSokal
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Ferromagnetic Ising models as random-cluster models with a ghost vertex

A finite family of bonds `ends : ι → Sym2 (Option V)` with couplings `J` defines the Ising model on
`V` whose energy is the sum of `J i` times the product of the spins at the ends of the bond `i`,
the extra vertex `none`, the ghost, carrying the spin `+1`. A bond to the ghost is a field or a
plus boundary condition. In the random-cluster model with two colours, where the bond `i` is open
with weight `1 - exp (-2 J i)`, the mean of the spin at `x` is the probability that `x` is connected
to the ghost.

## Main results

* `RandomCluster.sum_weight_mul_div_eq_integral`: the coupling with the Ising model, for any
  function of the open bonds.
* `RandomCluster.integral_spin_tilted_bonds`: the magnetization as a connection probability.
* `RandomCluster.integral_spin_mul_ghost_tilted_bonds`: the ghost spin can be fixed to `+1`.

## References

* C. M. Fortuin, P. W. Kasteleyn, *On the random-cluster model. I*, Physica 57 (1972), 536-564.
* R. G. Edwards, A. D. Sokal, Phys. Rev. D 38 (1988), 2009-2012.
* M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. 47 (1987), for the ghost vertex.
-/

public section

open Finset MeasureTheory Real SimpleGraph

namespace RandomCluster

variable {V ι : Type*} [Finite V] [Fintype ι] [DecidableEq ι]
  (ends : ι → Sym2 (Option V)) (J : ι → ℝ)

/-- The weights of the bonds. -/
local notation "P[" J "]" => (fun i ↦ 1 - Real.exp (-2 * J i))

/-- The indicator that the two ends of the bond `i` carry the same spin. -/
local notation "δ[" ends ", " σ ", " i "]" =>
  (ite (Sym2.IsDiag (Sym2.map (fun o ↦ Option.elim o (1 : ℤˣ) σ) (ends i))) (1 : ℝ) 0)

/-- The Ising energy of the bonds, with spin `+1` at the ghost. -/
local notation "H[" ends ", " J ", " σ "]" => (∑ i, J i *
  Sym2.mul (Sym2.map (fun o ↦ ((Option.elim o (1 : ℤˣ) σ : ℤˣ) : ℝ)) (ends i)))

private lemma bond_factor (J : ℝ) (a b : ℤˣ) :
    (1 - exp (-2 * J)) * (if a = b then 1 else 0) + (1 - (1 - exp (-2 * J))) =
      exp (-J) * exp (J * (a * b : ℝ)) := by
  rw [← exp_add]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [show ¬(1 : ℤˣ) = -1 by decide, show ¬(-1 : ℤˣ) = 1 by decide, two_mul]

omit [Finite V] [DecidableEq ι] in
/-- The product of the bond factors is the Boltzmann weight, up to a constant. -/
private lemma prod_bond_factor (σ : V → ℤˣ) :
    ∏ i, (P[J] i * δ[ends, σ, i] + (1 - P[J] i)) =
      exp (-∑ i, J i) * exp (H[ends, J, σ]) := by
  rw [← sum_neg_distrib, exp_sum, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  induction ends i using Sym2.ind with
  | _ a b =>
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.mul_mk]
    exact bond_factor _ _ _

omit [Finite V] in
/-- A sum over the colourings of `V` and the ghost, for a summand that does not change under a
global change of sign, is twice the sum over the spins of `V`. -/
private lemma sum_ghost [Fintype V] [DecidableEq V] (f : (Option V → ℤˣ) → ℝ)
    (hf : ∀ (g : ℤˣ) τ, f (fun o ↦ g * τ o) = f τ) :
    ∑ τ, f τ = 2 * ∑ σ : V → ℤˣ, f fun o ↦ o.elim 1 σ := by
  have h : ∑ τ, f τ = ∑ x : ℤˣ × (V → ℤˣ), f fun o ↦ x.1 * o.elim 1 x.2 := by
    refine (Fintype.sum_bijective (fun x : ℤˣ × (V → ℤˣ) ↦ fun o : Option V ↦ x.1 * o.elim 1 x.2)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩) _ _ fun _ ↦ rfl).symm
    · rintro ⟨g, σ⟩ ⟨g', σ'⟩ h
      obtain rfl : g = g' := by simpa using congrFun h none
      exact congrArg (Prod.mk g) (funext fun v ↦ mul_left_cancel (congrFun h (some v)))
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_option, pow_succ']
  simp only [h, hf, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_units_int,
    nsmul_eq_mul, Nat.cast_ofNat]

/-- A mean under the Ising model as a ratio of sums. -/
private lemma integral_tilted_count [Fintype V] [DecidableEq V] (E f : (V → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂Measure.count.tilted E = (∑ σ, exp (E σ) * f σ) / ∑ σ, exp (E σ) := by
  rw [integral_tilted, integral_fintype .of_finite, integral_fintype .of_finite, sum_div]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [count_real_singleton, smul_eq_mul, one_mul, div_mul_eq_mul_div]

omit [DecidableEq ι] in
/-- **Gauge fixing at the ghost.** For the model on `V` and the ghost, the mean of the product of
the spins at `x` and at the ghost is the mean of the spin at `x` with the ghost spin `+1`. -/
theorem integral_spin_mul_ghost_tilted_bonds (x : V) :
    ∫ τ : Option V → ℤˣ, ((τ (some x) * τ none : ℤˣ) : ℝ) ∂Measure.count.tilted
        (fun τ ↦ ∑ i, J i * Sym2.mul (Sym2.map (fun o ↦ ((τ o : ℤˣ) : ℝ)) (ends i))) =
      ∫ σ, (σ x : ℝ) ∂Measure.count.tilted fun σ ↦ H[ends, J, σ] := by
  classical
  have := Fintype.ofFinite V
  have hsq (g : ℤˣ) (a b : ℤˣ) :
      (((g * a : ℤˣ) : ℤ) : ℝ) * (((g * b : ℤˣ) : ℤ) : ℝ) = ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  have hE (g : ℤˣ) (τ : Option V → ℤˣ) :
      (∑ i, J i * Sym2.mul (Sym2.map (fun o ↦ (((g * τ o : ℤˣ) : ℤ) : ℝ)) (ends i))) =
        ∑ i, J i * Sym2.mul (Sym2.map (fun o ↦ ((τ o : ℤˣ) : ℝ)) (ends i)) := by
    refine sum_congr rfl fun i _ ↦ congrArg (J i * ·) ?_
    induction ends i using Sym2.ind with
    | _ a b => simp only [Sym2.map_mk, Sym2.mul_mk, hsq]
  have hobs (g : ℤˣ) (τ : Option V → ℤˣ) : g * τ (some x) * (g * τ none) =
      τ (some x) * τ none := by
    rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]
  rw [integral_tilted_count, integral_tilted_count,
    sum_ghost _ fun g τ ↦ by rw [hE, hobs], sum_ghost _ fun g τ ↦ by rw [hE]]
  simp only [Option.elim_some, Option.elim_none, mul_one]
  rw [mul_div_mul_left _ _ two_ne_zero]

omit [Finite V] [Fintype ι] [DecidableEq ι] in
private lemma isDiag_map_mul (g : ℤˣ) (τ : Option V → ℤˣ) (e : Sym2 (Option V)) :
    (e.map fun o ↦ g * τ o).IsDiag ↔ (e.map τ).IsDiag := by
  induction e using Sym2.ind with
  | _ a b => simp

omit [Finite V] in
/-- The partition function of the random-cluster model is that of the Ising model. -/
private lemma sum_weight_eq [Fintype V] [DecidableEq V] :
    ∑ A, weight ends P[J] 2 A = 2 * exp (-∑ i, J i) * ∑ σ : V → ℤˣ, exp (H[ends, J, σ]) := by
  have hES := sum_prod_bond (α := ℤˣ) ends P[J]
  rw [Fintype.card_units_int, Nat.cast_ofNat] at hES
  rw [← hES, sum_ghost _ fun g τ ↦ by simp only [isDiag_map_mul], mul_assoc]
  simp only [prod_bond_factor, ← mul_sum]

/-- **The coupling of the random-cluster and Ising models**: the mean of a function of the open
bonds is obtained by drawing the spins from the Ising model and then opening, independently, the
bonds whose ends agree. -/
theorem sum_weight_mul_div_eq_integral (F : Finset ι → ℝ) :
    (∑ A, weight ends P[J] 2 A * F A) / ∑ A, weight ends P[J] 2 A =
      ∫ σ, (∑ A : Finset ι, (∏ i ∈ A, P[J] i * δ[ends, σ, i]) *
          (∏ i ∈ Aᶜ, (1 - P[J] i * δ[ends, σ, i])) * F A)
        ∂Measure.count.tilted fun σ ↦ H[ends, J, σ] := by
  classical
  have := Fintype.ofFinite V
  have hES := sum_weight_mul (α := ℤˣ) ends P[J] F
  rw [Fintype.card_units_int, Nat.cast_ofNat] at hES
  rw [hES, sum_ghost _ fun g τ ↦ by simp only [isDiag_map_mul], sum_weight_eq,
    integral_tilted_count, mul_assoc 2, mul_div_mul_left _ _ two_ne_zero]
  simp only [prod_bond_factor, mul_assoc (exp _), ← mul_sum]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']

open scoped Classical in
/-- **The magnetization is the probability of a connection to the ghost** in the random-cluster
model with two colours. -/
theorem integral_spin_tilted_bonds (x : V) :
    ∫ σ, (σ x : ℝ) ∂Measure.count.tilted (fun σ ↦ H[ends, J, σ]) =
      (∑ A with (SimpleGraph.fromEdgeSet (ends '' SetLike.coe A)).Reachable (some x) none,
          weight ends P[J] 2 A) / ∑ A, weight ends P[J] 2 A := by
  classical
  have := Fintype.ofFinite V
  have hN : ∑ A with (SimpleGraph.fromEdgeSet (ends '' SetLike.coe A)).Reachable (some x) none,
      weight ends P[J] 2 A =
        2 * exp (-∑ i, J i) * ∑ σ : V → ℤˣ, exp (H[ends, J, σ]) * σ x := by
    have hES := sum_two_point_mul_prod_bond (α := ℤˣ) ends P[J] (some x) none
    rw [Fintype.card_units_int, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hES
    rw [← hES, sum_ghost _ fun g τ ↦ by simp only [isDiag_map_mul, mul_right_inj], mul_assoc]
    refine congrArg _ ((sum_congr rfl fun σ _ ↦ ?_).trans (mul_sum _ _ _).symm)
    rw [prod_bond_factor]
    simp only [Option.elim_some, Option.elim_none]
    have hm : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or (σ x) with h | h <;> norm_num [h, hm]
  rw [hN, sum_weight_eq, integral_tilted_count, mul_div_mul_left _ _
    (mul_ne_zero two_ne_zero (exp_pos _).ne')]

end RandomCluster
