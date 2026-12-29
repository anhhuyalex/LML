/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import Mathlib.Probability.Moments.Variance

/-!
# Laws of pairs of overlap arrays with the joint Ghirlanda–Guerra identities

A system with two overlaps, for instance the overlap of the spins and the overlap of the leaves of a
Ruelle cascade, gives an array with entries in `ℝ × ℝ`. This file collects the properties of the
limit laws of such arrays in one structure: the joint Ghirlanda–Guerra identities, invariance under
the permutations of finitely many replicas, and two positive semidefinite components with constant
diagonals. Each component then has a law in the set `𝒢` of `OverlapLawSpace.lean`.

## Main declarations

* `ProbabilityTheory.measurableSet_setOf_snd_eq_comp_fst`: the arrays whose second component is a
  function of the first one form a measurable set.
* `ProbabilityTheory.IsGhirlandaGuerraPairLaw`: the structure; `isGhirlandaGuerraPairLaw_iff` writes
  it out as a conjunction.
* `ProbabilityTheory.IsGhirlandaGuerraPairLaw.map_fst` and `map_snd`: the laws of the components.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- The set of the arrays of pairs whose second component is the function `a` of the first one off
the diagonal, and the constant `d` on the diagonal, is measurable. -/
theorem measurableSet_setOf_snd_eq_comp_fst {ι X : Type*} [Countable ι] [MeasurableSpace X]
    {a : X → ℝ} (ha : Measurable a) (d : ℝ) :
    MeasurableSet {Q : ι → ι → X × ℝ | ∀ k,
      (∀ k', k ≠ k' → (Q k k').2 = a (Q k k').1) ∧ (Q k k).2 = d} := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact .iInter fun k => (MeasurableSet.iInter fun k' => .iInter fun _ =>
    measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop))

/-- **Laws of pairs of overlap arrays with the joint Ghirlanda–Guerra identities.**  The array of
the pairs is invariant in law under permutations of finitely many indices, both components are
almost surely positive semidefinite, and the diagonal entries are equal to `(q₁, q₂)`. -/
@[mk_iff]
structure IsGhirlandaGuerraPairLaw (q₁ q₂ : ℝ) (μ : Measure (ℕ → ℕ → ℝ × ℝ)) : Prop where
  ghirlandaGuerra : GhirlandaGuerra μ
  map_perm : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun B l l' => B (e l) (e l')) = μ
  ae_posSemidef : ∀ᵐ B ∂μ, (Matrix.of fun l l' => (B l l').1).PosSemidef ∧
    (Matrix.of fun l l' => (B l l').2).PosSemidef
  ae_diag_eq : ∀ᵐ B ∂μ, ∀ l, B l l = (q₁, q₂)

namespace IsGhirlandaGuerraPairLaw

variable {q₁ q₂ : ℝ} {μ : Measure (ℕ → ℕ → ℝ × ℝ)} [SFinite μ]

/-- The first component is an overlap array with the Ghirlanda–Guerra identities. -/
theorem map_fst (h : IsGhirlandaGuerraPairLaw q₁ q₂ μ) :
    IsGhirlandaGuerraOverlapLaw q₁ (μ.map fun B l l' => (B l l').1) :=
  h.ghirlandaGuerra.isGhirlandaGuerraOverlapLaw_map h.map_perm measurable_fst
    (h.ae_posSemidef.mono fun _ hB => hB.1)
    (h.ae_diag_eq.mono fun _ hB l => congrArg Prod.fst (hB l))

/-- The second component is an overlap array with the Ghirlanda–Guerra identities. -/
theorem map_snd (h : IsGhirlandaGuerraPairLaw q₁ q₂ μ) :
    IsGhirlandaGuerraOverlapLaw q₂ (μ.map fun B l l' => (B l l').2) :=
  h.ghirlandaGuerra.isGhirlandaGuerraOverlapLaw_map h.map_perm measurable_snd
    (h.ae_posSemidef.mono fun _ hB => hB.2)
    (h.ae_diag_eq.mono fun _ hB l => congrArg Prod.snd (hB l))

end IsGhirlandaGuerraPairLaw

end ProbabilityTheory
