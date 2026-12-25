/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.EnergyDecomposition
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization

/-!
# A linear bound for the cavity energy (Talagrand, Lemma 6.7.10)

For `A`-Lipschitz terms (6.173) the energy `-H(σ, ε)` of the clauses meeting a set of sites is
bounded by `∑_{terms} (|θ_j(0)| + A ∑_{i ∈ clause} |σ_i|)`. The bound is affine in the vector of
absolute values `m = (|σ_i|)`, which is why its average against a law is the bound at the
averages `(∫ |σ_i|)`.

## Main declarations

* `SpinGlasses.cavityEnergyBound`: the bound as a function of the weights `m`.
* `SpinGlasses.abs_dilutedEnergy_cavity_le_cavityEnergyBound`: the pointwise inequality.
* `SpinGlasses.integral_cavityEnergyBound`: the average of the bound.
* `SpinGlasses.cavityEnergyBound_glueDisorder`: for the glued disorder the bound only involves the
  data `ω₁` of the clauses meeting `A`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.173), Lemma 6.7.10.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal

namespace SpinGlasses

variable {ι T X : Type*} [Fintype ι] [LinearOrder ι]

/-- **The linear bound of the cavity energy.** With the counts `r` and parameters `t` of the
clauses meeting `A` (the other counts are replaced by `0`) and weights `m i` standing for `|σ i|`,
the sum over the terms of `|θ (t I k) 0| + L ∑_{i ∈ I} m i`. -/
noncomputable def cavityEnergyBound (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (L : ℝ≥0) (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (m : ι → ℝ) : ℝ :=
  ∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I),
    (|θ (t I k) 0| + L * ∑ i ∈ I.val, m i)

/-- **The cavity energy is bounded by the linear bound (6.173).** -/
theorem abs_dilutedEnergy_cavity_le_cavityEnergyBound (p : ℕ) {θ : T → (Fin p → ℝ) → ℝ}
    {L : ℝ≥0} (hL : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ L * ∑ j, dist (s j) (s' j))
    (A : Finset ι) (r : {I : Finset ι // I.card = p} → ℕ)
    (t : {I : Finset ι // I.card = p} → ℕ → T) (σ : ι → ℝ) :
    |dilutedEnergy p θ (fun I => if Disjoint I.val A then 0 else r I) t σ| ≤
      cavityEnergyBound p θ L A r t (fun i => |σ i|) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have h := hL (t I k) (σ ∘ I.val.orderEmbOfFin I.property) 0
  have hsum : ∑ j : Fin p, dist ((σ ∘ I.val.orderEmbOfFin I.property) j) ((0 : Fin p → ℝ) j) =
      ∑ i ∈ I.val, |σ i| := by
    simp only [Function.comp_apply, Pi.zero_apply, Real.dist_eq, sub_zero]
    exact Finset.sum_bij (fun j _ => I.val.orderEmbOfFin I.property j)
      (fun j _ => Finset.orderEmbOfFin_mem _ _ _)
      (fun j _ j' _ h => (I.val.orderEmbOfFin I.property).injective h)
      (fun i hi => ⟨(I.val.orderIsoOfFin I.property).symm ⟨i, hi⟩, mem_univ _, by
        rw [← Finset.coe_orderIsoOfFin_apply]; simp⟩) (fun _ _ => rfl)
  rw [hsum] at h
  have : |θ (t I k) (σ ∘ I.val.orderEmbOfFin I.property)| ≤
      |θ (t I k) 0| + |θ (t I k) (σ ∘ I.val.orderEmbOfFin I.property) - θ (t I k) 0| := by
    linarith [abs_sub_abs_le_abs_sub (θ (t I k) (σ ∘ I.val.orderEmbOfFin I.property)) (θ (t I k) 0)]
  linarith

/-- The sum over the terms of the clauses with counts `if Disjoint I A then 0 else r I` is the sum
over the clauses meeting `A`. -/
theorem sum_range_ite_disjoint (A : Finset ι) {p : ℕ} (r : {I : Finset ι // I.card = p} → ℕ)
    (g : {I : Finset ι // I.card = p} → ℕ → ℝ) :
    ∑ I, ∑ k ∈ range (if Disjoint I.val A then 0 else r I), g I k =
      ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
        ∑ k ∈ range (r I.val), g I.val k := by
  have h1 : ∑ I : {I : Finset ι // I.card = p},
      ∑ k ∈ range (if Disjoint I.val A then 0 else r I), g I k =
      ∑ I ∈ univ.filter fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.val A,
        ∑ k ∈ range (r I), g I k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : Disjoint I.val A <;> simp [h]
  rw [h1, Finset.sum_subtype (univ.filter fun I : {I : Finset ι // I.card = p} =>
    ¬ Disjoint I.val A) (p := fun I : {I : Finset ι // I.card = p} => ¬ Disjoint I.val A)
    (fun I => by simp)]

/-- **The linear bound only involves the clause data `ω₁` of the clauses meeting `A`.** -/
theorem cavityEnergyBound_glueDisorder (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (L : ℝ≥0)
    (A : Finset ι) (ω₀ : {J : Finset {j // j ∉ A} // J.card = p} → ℕ × (ℕ → T))
    (ω₁ : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A} → ℕ × (ℕ → T)) (m : ι → ℝ) :
    cavityEnergyBound p θ L A (fun I => (glueDisorder p A ω₀ ω₁ I).1)
        (fun I => (glueDisorder p A ω₀ ω₁ I).2) m =
      ∑ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.val A},
        ∑ k ∈ range (ω₁ I).1, (|θ ((ω₁ I).2 k) 0| + L * ∑ i ∈ I.val.val, m i) := by
  refine (sum_range_ite_disjoint A (fun I => (glueDisorder p A ω₀ ω₁ I).1)
    (fun I k => |θ ((glueDisorder p A ω₀ ω₁ I).2 k) 0| + L * ∑ i ∈ I.val, m i)).trans
      (Finset.sum_congr rfl fun I _ => ?_)
  simp only [glueDisorder_of_not_disjoint p A ω₀ ω₁ I.val I.property]

/-- **The average of the linear bound.** If every `|σ i|` is integrable for a probability measure
`μ`, then the bound is integrable and its average is the bound at the averages `∫ |σ i| dμ`. -/
theorem integral_cavityEnergyBound (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (L : ℝ≥0) (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ i, Integrable (fun σ => |σ i|) μ) :
    Integrable (fun σ => cavityEnergyBound p θ L A r t (fun i => |σ i|)) μ ∧
      ∫ σ, cavityEnergyBound p θ L A r t (fun i => |σ i|) ∂μ =
        cavityEnergyBound p θ L A r t (fun i => ∫ σ, |σ i| ∂μ) := by
  have hterm : ∀ (I : {I : Finset ι // I.card = p}) (k : ℕ),
      Integrable (fun σ : ι → ℝ => |θ (t I k) 0| + L * ∑ i ∈ I.val, |σ i|) μ := fun I k =>
    (integrable_const _).add ((integrable_finsetSum _ fun i _ => hμ i).const_mul _)
  simp only [cavityEnergyBound]
  refine ⟨integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun k _ => hterm I k, ?_⟩
  rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun k _ => hterm I k]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_finsetSum _ fun k _ => hterm I k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun i _ => hμ i).const_mul _),
    integral_const_mul, integral_finsetSum _ fun i _ => hμ i]
  simp

end SpinGlasses
