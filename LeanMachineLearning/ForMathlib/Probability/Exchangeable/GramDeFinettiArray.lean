/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Gram–de Finetti arrays

For a sequence `x l = (h l, a l)` in `H × ℝ`, `H` a Hilbert space, the array
`GramArray[x] l l' = ⟪h l, h l'⟫ + δ_{l, l'} a l` is the right-hand side of Eq. (1.97) in
[Panchenko, 2013].  The Dovbysh–Sudakov theorem (Theorem 1.7 there) says that every weakly
exchangeable positive semidefinite array has the law of `GramArray[x]` for a sequence `x` that is
conditionally i.i.d. from a random measure on `H × [0, ∞)`.  This file contains the notation, the
elementary properties of the array, and the converse of the theorem, for an arbitrary index type.

## Main declarations

* `ProbabilityTheory.measurable_gramArray`: the array is a measurable function of the family.
* `ProbabilityTheory.posSemidef_gramArray`: its finite submatrices are positive semidefinite if
  `a ≥ 0`.
* `ProbabilityTheory.map_gramArray_bind_comp_injective`,
  `ProbabilityTheory.identDistrib_gramArray_comp_injective`,
  `ProbabilityTheory.ae_posSemidef_map_gramArray_bind`: for a sample of a random measure the law of
  the array is weakly exchangeable and is carried by the positive semidefinite arrays.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- The array `⟪h l, h l'⟫ + δ_{l, l'} a l` of a sequence `x l = (h l, a l)` in `H × ℝ`
(Panchenko, Eq. (1.97)). -/
scoped notation "GramArray[" x "]" =>
  fun l l' => ⟪Prod.fst (x l), Prod.fst (x l')⟫ + ite (l = l') (Prod.snd (x l)) 0

variable {ι H : Type*} [DecidableEq ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The array of a family with `a ≥ 0` has positive semidefinite finite submatrices: for distinct
indices the submatrix is the sum of a Gram matrix and a nonnegative diagonal matrix. -/
theorem posSemidef_gramArray {κ : Type*} {x : ι → H × ℝ} (hx : ∀ l, 0 ≤ (x l).2)
    {f : κ → ι} (hf : Function.Injective f) :
    (Matrix.of fun l l' => GramArray[x] (f l) (f l')).PosSemidef := by
  classical
  have e : (Matrix.of fun l l' => GramArray[x] (f l) (f l')) =
      Matrix.gram ℝ (fun l => (x (f l)).1) + Matrix.diagonal fun l => (x (f l)).2 := by
    ext l l'
    simp [Matrix.gram, Matrix.diagonal_apply, hf.eq_iff]
  rw [e]
  exact (Matrix.posSemidef_gram ℝ _).add (Matrix.PosSemidef.diagonal fun l => hx (f l))

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- The array of a family is a measurable function of the family. -/
theorem measurable_gramArray : Measurable fun x : ι → H × ℝ => GramArray[x] :=
  measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => by
    refine Measurable.add (by fun_prop) ?_
    split_ifs <;> fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {η : Ω → Measure (H × ℝ)}
  [∀ ω, IsProbabilityMeasure (η ω)]

/-- **Converse of the Dovbysh–Sudakov theorem, exchangeability.**  If `x` is an i.i.d. sample from a
random probability measure `η` on `H × ℝ`, the law of the array `⟪h l, h l'⟫ + δ_{l, l'} a l` is
invariant under simultaneous permutations of the rows and columns.  More generally, the sub-array
along an injection `b : ι → κ` of index types has the law of the array indexed by `ι`. -/
theorem map_gramArray_bind_comp_injective {κ : Type*} [DecidableEq κ] (hη : Measurable η)
    {b : ι → κ} (hb : Function.Injective b) :
    ((P.bind fun ω => Measure.infinitePi fun _ : κ => η ω).map fun x => GramArray[x]).map
        (fun A l l' => A (b l) (b l')) =
      (P.bind fun ω => Measure.infinitePi fun _ : ι => η ω).map fun x => GramArray[x] :=
  (Measure.measurePreserving_array_comp (Measure.measurePreserving_comp_bind_infinitePi hη hb)
    measurable_gramArray measurable_gramArray fun x l l' => by simp [hb.eq_iff]).map_eq

/-- The statement of `map_gramArray_bind_comp_injective` for the array as a random variable on the
space of samples. -/
theorem identDistrib_gramArray_comp_injective {κ : Type*} [DecidableEq κ] (hη : Measurable η)
    {b : ι → κ} (hb : Function.Injective b) :
    IdentDistrib (fun (x : κ → H × ℝ) (l l' : ι) => (fun l l' => GramArray[x] l l') (b l) (b l'))
      (fun x => GramArray[x]) (P.bind fun ω => Measure.infinitePi fun _ : κ => η ω)
      (P.bind fun ω => Measure.infinitePi fun _ : ι => η ω) := by
  have hm : Measurable fun x : κ → H × ℝ => GramArray[x] := measurable_gramArray
  have hb' : Measurable fun (A : κ → κ → ℝ) (l l' : ι) => A (b l) (b l') := by fun_prop
  exact ⟨(hb'.comp hm).aemeasurable, measurable_gramArray.aemeasurable,
    (Measure.map_map hb' hm).symm.trans (map_gramArray_bind_comp_injective hη hb)⟩

/-- **Converse of the Dovbysh–Sudakov theorem, positivity.**  If `x` is an i.i.d. sample from a
random probability measure `η` on `H × ℝ` with `a ≥ 0` almost surely, the array
`⟪h l, h l'⟫ + δ_{l, l'} a l` is almost surely positive semidefinite. -/
theorem ae_posSemidef_map_gramArray_bind [Countable ι] (hη : Measurable η)
    (ha : ∀ᵐ ω ∂P, ∀ᵐ q ∂η ω, 0 ≤ q.2) :
    ∀ᵐ A ∂(P.bind fun ω => Measure.infinitePi fun _ : ι => η ω).map fun x => GramArray[x],
      ∀ J : Finset ι, (Matrix.of fun l l' : J => A l l').PosSemidef := by
  have hpos : ∀ᵐ x ∂P.bind fun ω => Measure.infinitePi fun _ : ι => η ω, ∀ l, 0 ≤ (x l).2 :=
    Measure.ae_bind_infinitePi_forall_mem (A := {q | 0 ≤ q.2}) hη
      (measurableSet_le measurable_const measurable_snd) ha
  refine (ae_map_iff measurable_gramArray.aemeasurable ?_).2
    (hpos.mono fun x hx J => posSemidef_gramArray hx Subtype.val_injective)
  simp_rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun J => (isClosed_setOfPred_posSemidef.preimage ?_).measurableSet
  fun_prop

end ProbabilityTheory
