/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.RandomCluster.EdwardsSokal
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The magnetization of a ferromagnetic Ising model is a connection probability

A nonnegative field is a bond to one extra vertex, the ghost. The mean of the spin at `x` is then
the probability that `x` is connected to the ghost in the random-cluster model with two colours,
where a bond of coupling `J` is open with weight `1 - exp (-2 J)`.

## Main results

* `RandomCluster.integral_spin_tilted_isingEnergy`: the magnetization as a connection probability.

## References

* C. M. Fortuin, P. W. Kasteleyn, *On the random-cluster model. I*, Physica 57 (1972), 536-564.
* R. G. Edwards, A. D. Sokal, Phys. Rev. D 38 (1988), 2009-2012.
* M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. 47 (1987), for the ghost vertex.
-/

public section

open Finset MeasureTheory Real SimpleGraph

namespace RandomCluster

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The bonds of `G` and one bond from each vertex to the ghost `none`. -/
local notation "E[" G "]" =>
  (Sum.elim (fun e : SimpleGraph.edgeSet G ↦ Sym2.map some (Subtype.val e))
    fun v ↦ s(none, some v))

/-- The weights of the bonds. -/
local notation "P[" G ", " h ", " J "]" =>
  (Sum.elim (fun e : SimpleGraph.edgeSet G ↦ 1 - Real.exp (-2 * J (Subtype.val e)))
    fun v ↦ 1 - Real.exp (-2 * h v))

private lemma bond_factor (J : ℝ) (a b : ℤˣ) :
    (1 - exp (-2 * J)) * (if a = b then 1 else 0) + (1 - (1 - exp (-2 * J))) =
      exp (-J) * exp (J * (a * b : ℝ)) := by
  rw [← exp_add]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [show ¬(1 : ℤˣ) = -1 by decide, show ¬(-1 : ℤˣ) = 1 by decide, two_mul]

omit [DecidableEq V] in
/-- The product of the bond factors is the Boltzmann weight, up to a constant. -/
private lemma prod_bond_factor (h : V → ℝ) (J : Sym2 V → ℝ) (g : ℤˣ) (σ : V → ℤˣ) :
    ∏ i, (P[G, h, J] i * (if ((E[G] i).map fun o ↦ o.elim g fun v ↦ g * σ v).IsDiag then 1
          else 0) + (1 - P[G, h, J] i)) =
      exp (-(∑ e : G.edgeSet, J e) - ∑ v, h v) * exp (G.isingEnergy h J σ) := by
  have hg : (g : ℝ) * g = 1 := by
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp
  have hedge (e : G.edgeSet) :
      P[G, h, J] (.inl e) * (if ((E[G] (.inl e)).map fun o ↦ o.elim g fun v ↦ g * σ v).IsDiag
          then 1 else 0) + (1 - P[G, h, J] (.inl e)) =
        exp (-J e) * exp (J e * (e.val.map fun v ↦ (σ v : ℝ)).mul) := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sum.elim_inl, Sym2.map_mk, Sym2.mk_isDiag_iff, Option.elim_some,
        mul_right_inj, Sym2.mul_mk]
      exact bond_factor _ _ _
  have hsite (v : V) :
      P[G, h, J] (.inr v) * (if ((E[G] (.inr v)).map fun o ↦ o.elim g fun v ↦ g * σ v).IsDiag
          then 1 else 0) + (1 - P[G, h, J] (.inr v)) = exp (-h v) * exp (h v * σ v) := by
    simp only [Sum.elim_inr, Sym2.map_mk, Sym2.mk_isDiag_iff, Option.elim_none, Option.elim_some]
    rw [bond_factor]
    push_cast
    rw [show (g : ℝ) * (g * σ v) = σ v by rw [← mul_assoc, hg, one_mul]]
  have hsum : ∑ e : G.edgeSet, J e * (e.val.map fun v ↦ (σ v : ℝ)).mul =
      ∑ e ∈ G.edgeFinset, J e * (e.map fun v ↦ (σ v : ℝ)).mul :=
    (sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)
      fun e ↦ J e * (e.map fun v ↦ (σ v : ℝ)).mul).symm
  rw [Fintype.prod_sum_type]
  simp only [hedge, hsite, prod_mul_distrib, ← exp_sum]
  rw [isingEnergy_apply, ← hsum, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  simp only [sum_neg_distrib]
  ring

/-- A sum over the colourings of `V` and the ghost is a sum over the colour of the ghost and over
the spins measured against it. -/
private lemma sum_ghost {M : Type*} [AddCommMonoid M] (f : (Option V → ℤˣ) → M) :
    ∑ τ, f τ = ∑ g : ℤˣ, ∑ σ : V → ℤˣ, f fun o ↦ o.elim g fun v ↦ g * σ v := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun x : ℤˣ × (V → ℤˣ) ↦ fun o : Option V ↦
    o.elim x.1 fun v ↦ x.1 * x.2 v) ((Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩)
    _ _ fun _ ↦ rfl).symm
  · rintro ⟨g, σ⟩ ⟨g', σ'⟩ h
    obtain rfl : g = g' := congrFun h none
    exact congrArg (Prod.mk g) (funext fun v ↦ mul_left_cancel (congrFun h (some v)))
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_option, pow_succ']

open scoped Classical in
/-- **The magnetization is the probability of a connection to the ghost** in the random-cluster
model with two colours. -/
theorem integral_spin_tilted_isingEnergy (h : V → ℝ) (J : Sym2 V → ℝ) (x : V) :
    ∫ σ, (σ x : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) =
      (∑ A with (SimpleGraph.fromEdgeSet (E[G] '' SetLike.coe A)).Reachable (some x) none,
          weight E[G] P[G, h, J] 2 A) / ∑ A, weight E[G] P[G, h, J] 2 A := by
  set c := exp (-(∑ e : G.edgeSet, J e) - ∑ v, h v) with hc
  have hZ : ∑ A, weight E[G] P[G, h, J] 2 A = 2 * c * ∑ σ, exp (G.isingEnergy h J σ) := by
    have hES := sum_prod_bond (α := ℤˣ) E[G] P[G, h, J]
    rw [Fintype.card_units_int, Nat.cast_ofNat] at hES
    rw [← hES, sum_ghost]
    simp only [prod_bond_factor, ← hc, ← mul_sum, sum_const, card_univ, Fintype.card_units_int,
      nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
    ring
  have hN : ∑ A with (SimpleGraph.fromEdgeSet (E[G] '' SetLike.coe A)).Reachable (some x) none,
      weight E[G] P[G, h, J] 2 A = 2 * c * ∑ σ, (σ x : ℝ) * exp (G.isingEnergy h J σ) := by
    have hES := sum_two_point_mul_prod_bond (α := ℤˣ) E[G] P[G, h, J] (some x) none
    rw [Fintype.card_units_int, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hES
    have hterm (g : ℤˣ) (σ : V → ℤˣ) : ((2 : ℝ) * (if g * σ x = g then 1 else 0) - 1) *
        (c * exp (G.isingEnergy h J σ)) = c * ((σ x : ℝ) * exp (G.isingEnergy h J σ)) := by
      split_ifs with hg
      · rw [show σ x = 1 from mul_left_cancel (hg.trans (mul_one g).symm)]
        push_cast
        ring
      · rcases Int.units_eq_one_or (σ x) with hσ | hσ
        · exact absurd (by rw [hσ, mul_one]) hg
        rw [hσ]
        push_cast
        ring
    rw [← hES, sum_ghost]
    trans ∑ _g : ℤˣ, ∑ σ : V → ℤˣ, c * ((σ x : ℝ) * exp (G.isingEnergy h J σ))
    · refine sum_congr rfl fun g _ ↦ sum_congr rfl fun σ _ ↦ ?_
      rw [prod_bond_factor]
      exact hterm g σ
    rw [sum_const, card_univ, Fintype.card_units_int, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum,
      mul_assoc]
  rw [hN, hZ, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (exp_pos _).ne'), integral_tilted,
    integral_fintype .of_finite, integral_fintype .of_finite, sum_div]
  refine sum_congr rfl fun σ _ ↦ ?_
  simp only [count_real_singleton, smul_eq_mul]
  ring

end RandomCluster
