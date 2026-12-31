/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A finite product measure with the last coordinate split off

Independent random variables `x₀, …, xₙ` are obtained from the independent family `x₀, …, xₙ₋₁` and
`xₙ` by `Fin.snoc`. The version for the first coordinate and `Fin.cons` is
`MeasureTheory.Measure.measurePreserving_finCons_succ` in Tau Ceti. Tau Ceti's lemma
`MeasureTheory.measurePreserving_finSnoc` is the case of coordinates in one space.
-/

@[expose] public section

namespace MeasureTheory

variable {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]

/-- `Fin.snoc` preserves the product measures. -/
theorem Measure.measurePreserving_finSnoc_castSucc :
    MeasurePreserving
      (fun p : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) => (Fin.snoc p.1 p.2 : ∀ i, α i))
      ((Measure.pi fun i : Fin n => μ i.castSucc).prod (μ (Fin.last n))) (Measure.pi μ) := by
  refine ⟨measurable_fin_snoc_pair, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_fin_snoc_pair (.univ_pi hs), Fin.prod_univ_castSucc,
    ← Measure.pi_pi, ← Measure.prod_prod]
  congr 1 with p
  simp [Fin.forall_fin_succ']

end MeasureTheory
