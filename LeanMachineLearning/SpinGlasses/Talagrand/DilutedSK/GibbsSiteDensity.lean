/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityGibbsAverage
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteDensity
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.Model
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureState
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# The Gibbs density of one spin of the diluted model is log-Lipschitz

Talagrand's Section 6.7: the terms `θ` are non positive and `A`-Lipschitz ((6.172), (6.173); the
concavity of Section 6.7 is not used here). Changing the spin at a site `i` moves the energy
`-H` by at most `A r dist`, where `r` is the number of terms through `i`
(`abs_dilutedEnergy_update_sub_le`), so the density `Y` of the law of the spin `σ i` under the
Gibbs measure, with respect to the spin law `η`, satisfies `Y y ≤ Y x exp (r A dist y x)`
(`exists_gibbs_siteDensity`, Lemma 6.7.4). This is purely deterministic: it holds for every
realization of the disorder.

## Main declarations

* `SpinGlasses.abs_dilutedEnergy_update_sub_le`: the energy is Lipschitz in one spin.
* `SpinGlasses.exists_gibbs_siteDensity`: Lemma 6.7.4, with the identification of the density.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.7.4.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped NNReal ENNReal

namespace SpinGlasses

variable {ι X T : Type*} [LinearOrder ι] [Fintype ι]

section Lipschitz

variable [PseudoMetricSpace X]

omit [Fintype ι] in
/-- The spins of a clause `I` before and after changing the spin at `i` from `x` to `y` are at
total distance `dist y x` when `i ∈ I`, and `0` otherwise. -/
theorem sum_dist_update_comp_orderEmbOfFin_le {p : ℕ} (I : {I : Finset ι // I.card = p})
    (σ : ι → X) (i : ι) (x y : X) :
    ∑ j, dist ((Function.update σ i y ∘ I.val.orderEmbOfFin I.property) j)
        ((Function.update σ i x ∘ I.val.orderEmbOfFin I.property) j) ≤
      if i ∈ I.val then dist y x else 0 := by
  have h : ∀ j : Fin p, dist ((Function.update σ i y ∘ I.val.orderEmbOfFin I.property) j)
      ((Function.update σ i x ∘ I.val.orderEmbOfFin I.property) j) =
      if I.val.orderEmbOfFin I.property j = i then dist y x else 0 := fun j => by
    by_cases hj : I.val.orderEmbOfFin I.property j = i
    · simp [hj]
    · simp [hj]
  simp only [h]
  split_ifs with hi
  · rw [← Finset.sum_filter]
    have hc : (univ.filter fun j : Fin p => I.val.orderEmbOfFin I.property j = i).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact (I.val.orderEmbOfFin I.property).injective (ha.trans hb.symm)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left dist_nonneg (by exact_mod_cast hc)
  · refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
    have : I.val.orderEmbOfFin I.property j ≠ i := fun hj => hi (hj ▸ orderEmbOfFin_mem _ _ j)
    simp [this]

/-- **Changing one spin moves the energy by a Lipschitz amount.** If every term is `A`-Lipschitz
for the `ℓ¹` distance of the clause spins (Talagrand (6.173)), changing the spin at `i` from `x`
to `y` changes the energy by at most `A dist y x` times the number of terms of the clauses
through `i`. -/
theorem abs_dilutedEnergy_update_sub_le (p : ℕ) {θ : T → (Fin p → X) → ℝ} {A : ℝ≥0}
    (hA : ∀ t (s s' : Fin p → X), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (σ : ι → X) (i : ι) (x y : X) :
    |dilutedEnergy p θ r t (Function.update σ i y) - dilutedEnergy p θ r t (Function.update σ i x)|
      ≤ A * dist y x * ∑ I with i ∈ I.val, (r I : ℝ) := by
  simp only [dilutedEnergy, ← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ range (r I),
      |θ (t I j) (Function.update σ i y ∘ I.val.orderEmbOfFin I.property) -
      θ (t I j) (Function.update σ i x ∘ I.val.orderEmbOfFin I.property)| ≤
      A * (if i ∈ I.val then dist y x else 0) := fun j _ =>
    (hA _ _ _).trans (mul_le_mul_of_nonneg_left
      (sum_dist_update_comp_orderEmbOfFin_le I σ i x y) A.val_nonneg)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  split_ifs <;> simp [mul_comm]

/-- A term that is `A`-Lipschitz for the `ℓ¹` distance of the clause spins is continuous. -/
theorem continuous_of_abs_sub_le_mul_sum_dist {p : ℕ} {f : (Fin p → X) → ℝ} {A : ℝ≥0}
    (hA : ∀ s s' : Fin p → X, |f s - f s'| ≤ A * ∑ j, dist (s j) (s' j)) : Continuous f := by
  have : LipschitzWith (A * p) f := LipschitzWith.of_dist_le_mul fun s s' => by
    rw [Real.dist_eq]
    refine (hA s s').trans ?_
    have h : ∑ j, dist (s j) (s' j) ≤ p * dist s s' := by
      calc ∑ j, dist (s j) (s' j) ≤ ∑ _j : Fin p, dist s s' :=
            Finset.sum_le_sum fun j _ => dist_le_pi_dist s s' j
        _ = p * dist s s' := by simp
    calc (A : ℝ) * ∑ j, dist (s j) (s' j) ≤ A * (p * dist s s') :=
          mul_le_mul_of_nonneg_left h A.val_nonneg
      _ = ↑(A * p) * dist s s' := by push_cast; ring
  exact this.continuous

end Lipschitz

section SiteDensity

variable [PseudoMetricSpace X] [MeasurableSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- **The Gibbs density of one spin is log-Lipschitz (Talagrand, Lemma 6.7.4).** Let every term
`θ t` be non positive and `A`-Lipschitz for the `ℓ¹` distance of the clause spins ((6.172),
(6.173); concavity is not needed). Then the law of the spin `σ i` under the Gibbs measure
`η^{⊗ι} e^{-H} / Z` has a measurable density `Y` with respect to `η`, namely
`Y x = (∫ e^{-H(σ with σ i := x)} dη^{⊗ι}(σ)) / Z`, and for every realization of the disorder
`Y y ≤ Y x exp (r A dist y x)`, where `r = ∑_{I ∋ i} r I` is the number of terms through `i`. -/
theorem exists_gibbs_siteDensity (p : ℕ) {θ : T → (Fin p → X) → ℝ} {A : ℝ≥0}
    (hA : ∀ t (s s' : Fin p → X), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (η : Measure X) [IsProbabilityMeasure η]
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T) (i : ι) :
    ∃ Y : X → ℝ, Measurable Y ∧ (∀ x, 0 ≤ Y x) ∧
      ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy p θ r t)).map (fun σ => σ i) =
        η.withDensity (fun x => ENNReal.ofReal (Y x)) ∧
      ∀ x y, Y y ≤ Y x * exp (A * (∑ I with i ∈ I.val, (r I : ℝ)) * dist y x) := by
  have hθm : ∀ t, Measurable (θ t) := fun t =>
    (continuous_of_abs_sub_le_mul_sum_dist (hA t)).measurable
  refine exists_pi_tilted_siteDensity (X := fun _ : ι => X) (fun _ => η) i
    (measurable_dilutedEnergy p hθm r t) (C := 0)
    (fun σ => Finset.sum_nonpos fun I _ => Finset.sum_nonpos fun k _ => hθ0 _ _)
    (L := A * ∑ I with i ∈ I.val, (r I : ℝ)) (ρ := fun x y => dist y x) fun σ x y => ?_
  have := (le_abs_self _).trans (abs_dilutedEnergy_update_sub_le p hA r t σ i x y)
  linarith

end SiteDensity

end SpinGlasses
