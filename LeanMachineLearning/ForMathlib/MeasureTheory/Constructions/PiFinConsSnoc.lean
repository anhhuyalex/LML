/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A finite product measure with one coordinate split off

Independent random variables `x₀, …, xₙ` are obtained from `x₀` and the independent family
`x₁, …, xₙ` by `Fin.cons`, and from the family `x₀, …, xₙ₋₁` and `xₙ` by `Fin.snoc`.
-/

@[expose] public section

namespace MeasureTheory

variable {n : ℕ} {α : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]

/-- `Fin.cons` preserves the product measures. -/
theorem measurePreserving_finCons :
    MeasurePreserving (fun p : α 0 × (∀ i : Fin n, α i.succ) => (Fin.cons p.1 p.2 : ∀ i, α i))
      ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) (Measure.pi μ) := by
  have hm : Measurable fun p : α 0 × (∀ i : Fin n, α i.succ) => (Fin.cons p.1 p.2 : ∀ i, α i) :=
    measurable_pi_iff.2 <| Fin.cases measurable_fst fun i =>
      (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs), Fin.prod_univ_succ, ← Measure.pi_pi, ← Measure.prod_prod]
  congr 1 with p
  simp [Fin.forall_fin_succ]

/-- `Fin.snoc` is measurable. -/
theorem measurable_finSnoc :
    Measurable
      fun p : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) => (Fin.snoc p.1 p.2 : ∀ i, α i) :=
  measurable_pi_iff.2 <| Fin.lastCases (by simpa using measurable_snd) fun i => by
    simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_fst

/-- `Fin.snoc` preserves the product measures. -/
theorem measurePreserving_finSnoc :
    MeasurePreserving
      (fun p : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) => (Fin.snoc p.1 p.2 : ∀ i, α i))
      ((Measure.pi fun i : Fin n => μ i.castSucc).prod (μ (Fin.last n))) (Measure.pi μ) := by
  refine ⟨measurable_finSnoc, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply measurable_finSnoc (.univ_pi hs), Fin.prod_univ_castSucc, ← Measure.pi_pi,
    ← Measure.prod_prod]
  congr 1 with p
  simp [Fin.forall_fin_succ']

end MeasureTheory
