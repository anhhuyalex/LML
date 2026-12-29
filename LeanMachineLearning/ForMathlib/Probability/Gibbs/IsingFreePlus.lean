/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Combinatorics.SimpleGraph.Paths
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Two ferromagnets that agree on the edges agree on all pairs

Compare an Ising ferromagnet on a finite graph with nonnegative fields `h` to the same model
without field. The difference of a pair correlation, `⟨x a x b⟩_h - ⟨x a x b⟩_0 ≥ 0`, is
controlled along any walk from `a` to `b` by the differences on the edges of the walk. So if the
two models have nearly the same edge correlations, they have nearly the same pair correlations.

## Main results

* `SimpleGraph.sub_integral_spin_mul_spin_mul_prod_le_sum`: the inequality along a walk.

## References

* J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977),
  463-476.
-/

public section

open MeasureTheory Finset Real

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The correlation of the spins at `a` and `b` in the field `h` and with the couplings `J`. -/
local notation "⟪" a ", " b "⟫[" h ", " J "]" =>
  (∫ x, ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J))

variable {h : V → ℝ} {J : Sym2 V → ℝ}

private lemma integral_spin_mul_spin_zero_le (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (a b : V) : |⟪a, b⟫[0, J]| ≤ ⟪a, b⟫[h, J] := by
  have := G.abs_integral_tilted_isingEnergy_le (G' := G) (h := h) (h' := 0) (J' := J) le_rfl
    (fun v ↦ by simpa using hh v) hJ (fun e he ↦ (abs_of_nonneg (hJ e he)).le)
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ ↦ ℤˣ) b)
  simpa using this

/-- One step of the induction along a walk: Ginibre's inequality for the two models, with the pairs
`x z` and `x y`. -/
private lemma sub_mul_le_add (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (x y z : V) :
    (⟪x, z⟫[h, J] - ⟪x, z⟫[0, J]) * ⟪x, y⟫[0, J] ≤
      (⟪y, z⟫[h, J] - ⟪y, z⟫[0, J]) + (⟪x, y⟫[h, J] - ⟪x, y⟫[0, J]) := by
  have key := G.abs_integral_tilted_isingEnergy_cross_le (h := h) (h' := 0) (J := J) (J' := J)
    (fun v ↦ by simpa using hh v) (fun e he ↦ (abs_of_nonneg (hJ e he)).le)
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) z)
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y) (s := -1) (by simp)
  have hmul : (Pi.evalMonoidHom (fun _ ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) z) *
      (Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) x * Pi.evalMonoidHom (fun _ ↦ ℤˣ) y) =
      Pi.evalMonoidHom (fun _ ↦ ℤˣ) y * Pi.evalMonoidHom (fun _ ↦ ℤˣ) z := by
    ext σ : 1
    simp only [mul_apply, Pi.evalMonoidHom_apply]
    rw [mul_mul_mul_comm, Int.units_mul_self, one_mul, mul_comm]
  rw [hmul] at key
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul,
    neg_one_mul, ← sub_eq_add_neg] at key
  have h1 : |⟪x, z⟫[0, J]| ≤ 1 := by
    have hP : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy 0 J)) :=
      isProbabilityMeasure_tilted .of_finite
    have := norm_integral_le_of_norm_le_const (μ := Measure.count.tilted (G.isingEnergy 0 J))
      (f := fun σ ↦ ((σ x : ℤˣ) : ℝ) * ((σ z : ℤˣ) : ℝ)) (C := 1) (.of_forall fun σ ↦ by
        rcases Int.units_eq_one_or (σ x) with hx | hx <;>
          rcases Int.units_eq_one_or (σ z) with hz | hz <;> simp [hx, hz])
    simpa using this
  have hD := sub_nonneg.2 ((le_abs_self _).trans (G.integral_spin_mul_spin_zero_le hh hJ x y))
  have h2 := mul_le_of_le_one_left hD (abs_le.1 h1).2
  linarith [(abs_le.1 key).2]

/-- **Lebowitz's inequality along a walk.** In a ferromagnet with nonnegative fields, the change of
a pair correlation produced by the fields, weighted by the edge correlations without field along a
walk from `a` to `b`, is at most the sum of the changes of the edge correlations. -/
theorem sub_integral_spin_mul_spin_mul_prod_le_sum (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {c δ : Sym2 V → ℝ} (hc0 : ∀ e, 0 ≤ c e)
    (hc : ∀ a b, G.Adj a b → c s(a, b) ≤ ⟪a, b⟫[0, J])
    (hδ : ∀ a b, G.Adj a b → ⟪a, b⟫[h, J] - ⟪a, b⟫[0, J] ≤ δ s(a, b))
    {a b : V} (w : G.Walk a b) :
    (⟪a, b⟫[h, J] - ⟪a, b⟫[0, J]) * (w.edges.map c).prod ≤ (w.edges.map δ).sum ∧
      0 ≤ (w.edges.map c).prod ∧ (w.edges.map c).prod ≤ 1 := by
  induction w with
  | @nil u =>
    have hself (h' : V → ℝ) : ⟪u, u⟫[h', J] = 1 := by
      have : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy h' J)) :=
        isProbabilityMeasure_tilted .of_finite
      rw [integral_congr_ae (g := fun _ ↦ 1) (.of_forall fun σ ↦ by
        rcases Int.units_eq_one_or (σ u) with hu | hu <;> simp [hu])]
      simp
    simp [hself]
  | @cons x y z hxy w ih =>
    obtain ⟨ih, h0, h1⟩ := ih
    have hD (p q : V) : 0 ≤ ⟪p, q⟫[h, J] - ⟪p, q⟫[0, J] :=
      sub_nonneg.2 ((le_abs_self _).trans (G.integral_spin_mul_spin_zero_le hh hJ p q))
    have hF1 : ⟪x, y⟫[0, J] ≤ 1 := by
      have hP : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy 0 J)) :=
        isProbabilityMeasure_tilted .of_finite
      have := norm_integral_le_of_norm_le_const (μ := Measure.count.tilted (G.isingEnergy 0 J))
        (f := fun σ ↦ ((σ x : ℤˣ) : ℝ) * ((σ y : ℤˣ) : ℝ)) (C := 1) (.of_forall fun σ ↦ by
          rcases Int.units_eq_one_or (σ x) with hx | hx <;>
            rcases Int.units_eq_one_or (σ y) with hy | hy <;> simp [hx, hy])
      exact (le_abs_self _).trans (by simpa using this)
    have hcx := hc x y hxy
    have step : (⟪x, z⟫[h, J] - ⟪x, z⟫[0, J]) * c s(x, y) ≤
        (⟪y, z⟫[h, J] - ⟪y, z⟫[0, J]) + δ s(x, y) :=
      (mul_le_mul_of_nonneg_left hcx (hD x z)).trans
        ((G.sub_mul_le_add hh hJ x y z).trans (add_le_add_right (hδ x y hxy) _))
    simp only [Walk.edges_cons, List.map_cons, List.prod_cons, List.sum_cons]
    have hc1 : c s(x, y) ≤ 1 := hcx.trans hF1
    refine ⟨?_, mul_nonneg (hc0 _) h0, (mul_le_of_le_one_left h0 hc1).trans h1⟩
    have hδ0 : 0 ≤ δ s(x, y) := (hD x y).trans (hδ x y hxy)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right step h0).trans ?_
    rw [add_mul, add_comm (δ s(x, y))]
    exact add_le_add ih (mul_le_of_le_one_right hδ0 h1)

end SimpleGraph
