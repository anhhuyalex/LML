/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport

/-!
# Symmetries of a tilted chain

Let `R` be a map of the space of positions, and let `Θ i` be measurable equivalences that preserve
the laws of the steps, with `R (x + A i z) = R x + A i (Θ i z)`. If the last function `V n` is
invariant under `R`, then the functions `V j` of all levels are invariant, and the law of the chain
is invariant under the maps `Θ i` of the steps.

For a spin system this is applied to the change of the signs of the spins.

## Main results

* `ProbabilityTheory.recursion_comp_eq_of_symmetry`: the functions of all levels are invariant.
* `ProbabilityTheory.tiltedChainMean_comp_symmetry`: the conditional means of `f` at the point `R x`
  are the ones of `f ∘ R` at `x`.
* `ProbabilityTheory.measurePreserving_tilted_tiltedChainLogDensity`: the law of the chain is
  invariant.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {E : Type*} [AddCommMonoid E]
  {A : ∀ i, T i → E} {ν : ∀ i, Measure (T i)} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {R : E → E}
  {Θ : ∀ i, T i ≃ᵐ T i} (hΘ : ∀ i, MeasurePreserving (Θ i) (ν i) (ν i))
  (hR : ∀ i x z, R (x + A i z) = R x + A i (Θ i z))

section Invariance

variable (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))
  (hVn : ∀ x, V n (R x) = V n x)

include hΘ hR hV hVn

/-- **If the last function of a recursion of Parisi type is invariant under a symmetry of the steps,
then the functions of all levels are.** -/
theorem recursion_comp_eq_of_symmetry {j : ℕ} (hj : j ≤ n) (x : E) : V j (R x) = V j x := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => exact hVn x
  | of_succ j hj ih =>
    have h (g : T ⟨j, hj⟩ → ℝ) : ∫ z, g (Θ ⟨j, hj⟩ z) ∂ν ⟨j, hj⟩ = ∫ z, g z ∂ν ⟨j, hj⟩ :=
      (hΘ _).integral_comp' g
    rw [hV ⟨j, hj⟩, hV ⟨j, hj⟩]
    simp only [← ih (x + _), hR, logMeanExp, cgf, mgf]
    rw [h fun z => V (j + 1) (R x + A ⟨j, hj⟩ z),
      h fun z => Real.exp (ζ j * V (j + 1) (R x + A ⟨j, hj⟩ z))]

/-- **The conditional means under a symmetry:** the conditional mean of `f` at the point `R x` is
the conditional mean of `f ∘ R` at the point `x`. -/
theorem tiltedChainMean_comp_symmetry (f : E → ℝ) {j : ℕ} (hj : j ≤ n) (x : E) :
    tiltedChainMean A ν ζ V f j (R x) = tiltedChainMean A ν ζ V (fun x => f (R x)) j x := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => simp
  | of_succ j hj ih =>
    rw [tiltedChainMean_apply ⟨j, hj⟩, tiltedChainMean_apply ⟨j, hj⟩]
    simp only [← ih, hR,
      ← recursion_comp_eq_of_symmetry hΘ hR hV hVn (Nat.succ_le_of_lt hj) (x + _)]
    exact ((hΘ ⟨j, hj⟩).integral_tilted_comp (fun z => ζ j * V (j + 1) (R x + A ⟨j, hj⟩ z))
      fun z => tiltedChainMean A ν ζ V f (j + 1) (R x + A ⟨j, hj⟩ z)).symm

end Invariance

omit [∀ i, MeasurableSpace (T i)] in
/-- The position of the transformed steps is the transformed position. -/
theorem tiltedChainPosition_comp_symmetry {θ : ∀ i, T i → T i} (hR0 : R 0 = 0)
    (hR : ∀ i x z, R (x + A i z) = R x + A i (θ i z)) {j : ℕ} (hj : j ≤ n) (y : ∀ i, T i) :
    tiltedChainPosition A j (fun i => θ i (y i)) = R (tiltedChainPosition A j y) := by
  induction j with
  | zero => simp [hR0]
  | succ j ih =>
    rw [tiltedChainPosition_succ A ⟨j, hj⟩, tiltedChainPosition_succ A ⟨j, hj⟩, hR,
      ih (Nat.le_of_succ_le hj)]

variable (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))
  (hVn : ∀ x, V n (R x) = V n x)

include hΘ hR hV hVn in
/-- The density of the chain is invariant under a symmetry. -/
theorem tiltedChainLogDensity_comp_symmetry (hR0 : R 0 = 0) (y : ∀ i, T i) :
    tiltedChainLogDensity A ζ V n (fun i => Θ i (y i)) = tiltedChainLogDensity A ζ V n y := by
  rw [tiltedChainLogDensity_def, tiltedChainLogDensity_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tiltedChainPosition_comp_symmetry hR0 hR i.isLt, tiltedChainPosition_comp_symmetry hR0 hR
    i.isLt.le, recursion_comp_eq_of_symmetry hΘ hR hV hVn i.isLt,
    recursion_comp_eq_of_symmetry hΘ hR hV hVn i.isLt.le]

include hΘ hR hV hVn in
/-- **The law of a tilted chain is invariant under a symmetry** of the steps that leaves the last
function invariant. -/
theorem measurePreserving_tilted_tiltedChainLogDensity [∀ i, SigmaFinite (ν i)] (hR0 : R 0 = 0) :
    MeasurePreserving (fun y i => Θ i (y i))
      ((Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n))
      ((Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n)) := by
  have h : MeasurePreserving (MeasurableEquiv.piCongrRight Θ) (Measure.pi ν) (Measure.pi ν) :=
    measurePreserving_pi _ _ hΘ
  exact ⟨h.measurable, (tilted_eq_map_of_comp_equiv (MeasurableEquiv.piCongrRight Θ) h
    (tiltedChainLogDensity_comp_symmetry hΘ hR hV hVn hR0)).symm⟩

end ProbabilityTheory
