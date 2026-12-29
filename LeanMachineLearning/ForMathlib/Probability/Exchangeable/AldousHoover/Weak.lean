/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Curried
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation

/-!
# Weakly exchangeable arrays and the Aldous–Hoover theorem (Panchenko §1.4)

A symmetric array `s : Sym2 T → Ω → E` is **weakly exchangeable** if `(s (c.map e))_c =_d (s c)_c`
for every permutation `e` of the vertices which moves finitely many of them.  Sub-arrays along
injections have the same law (Eq. (1.89)):
`ProbabilityTheory.identDistrib_sym2_map_injective_of_finite_perm`.  As for sequences no structure
is introduced: the hypothesis is the `IdentDistrib` statement itself. The representation theorem and
its converse hold for every infinite set `T` of vertices; the book has `T = ℕ`.

## Main declarations

* `ProbabilityTheory.condExp_comp_ae_eq_condExp_compl_of_weakly_exchangeable`: Lemma 1.6.
* `ProbabilityTheory.condExp_prod_comp_eq_prod_condExp_of_weakly_exchangeable`: Eq. (1.94),
  conditional independence of the entries given a set of cells.
* `ProbabilityTheory.exists_aldousHoover_representation`: Theorem 1.5. The converse is
  `ProbabilityTheory.identDistrib_aldousHoover_comp_injective`.

## Implementation notes

* The book derives Theorem 1.5 from Lemma 1.6 and (1.94). Here it follows from Tau Ceti's theorem on
  jointly exchangeable arrays, so the first two results are not used in its proof.
* The array is indexed by cells `Sym2 T`, so that symmetry holds by construction; the
  representation is stated for arrays indexed by `T × T`, which is the form used downstream.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4, Lemma 1.6,
  Theorem 1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

section Lemma16

/-- **Lemma 1.6** [Panchenko, 2013]. For a weakly exchangeable array over a countable set `T` of
vertices, an infinite set `V` of vertices containing the vertices of the cell `t`, and any set `C`
of cells that contains all the cells with both vertices in `V` except `t`, but not `t` itself,
knowing the entries in `C` is as good as knowing all the other entries for predicting `s t`:
`P[f (s t) | F_C] = P[f (s t) | F_{c ≠ t}]` almost surely, for every measurable `f` with `f (s t)`
integrable. The entries take values in an arbitrary measurable space. The book takes `t = {j, j'}`
with `j ≠ j'` and a bounded `f`; the diagonal cells are allowed here. -/
theorem condExp_comp_ae_eq_condExp_compl_of_weakly_exchangeable [IsFiniteMeasure P]
    {T : Type*} [Countable T] {s : Sym2 T → Ω → E}
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {V : Set T} (hV : V.Infinite) {t : Sym2 T} (ht : ∀ v ∈ t, v ∈ V)
    {C : Set (Sym2 T)} (hC : {c | c ≠ t ∧ ∀ v ∈ c, v ∈ V} ⊆ C) (hC' : t ∉ C)
    {f : E → ℝ} (hf : Measurable f) (hfi : Integrable (fun ω => f (s t ω)) P) :
    P[fun ω => f (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => f (s t ω) | ⨆ c ∈ ({t}ᶜ : Set (Sym2 T)), mE.comap (s c)] := by
  obtain ⟨ι, hι, hιt, hιC⟩ := hV.exists_injective_sym2_map_eq ht
  exact condExp_comp_ae_eq_compl_of_identDistrib hs
    (identDistrib_sym2_map_injective_of_finite_perm hs hexch hι) hιt (hιC.trans hC) hC' hf hfi

end Lemma16

section Decoupling

/-- **Eq. (1.94).** Let `K` be a set of cells and `l i ∉ K` distinct cells such that each `l i` is a
pair of vertices of an infinite vertex set `V` all of whose other cells lie in `K`.  For a weakly
exchangeable array over a countable vertex set the entries `s (l i)` are conditionally independent
given `F_K = σ(s c : c ∈ K)`: `P[∏ f i (s (l i)) | F_K] = ∏ P[f i (s (l i)) | F_K]` almost surely,
for bounded measurable `f i`. -/
theorem condExp_prod_comp_eq_prod_condExp_of_weakly_exchangeable [IsFiniteMeasure P]
    {T : Type*} [Countable T] {s : Sym2 T → Ω → E}
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {K : Set (Sym2 T)} {ι : Type*} (t : Finset ι) (l : ι → Sym2 T) (hl : InjOn l t)
    (hlK : ∀ i ∈ t, l i ∉ K)
    (hrich : ∀ i ∈ t, ∃ V : Set T, V.Infinite ∧ (∀ v ∈ l i, v ∈ V) ∧
      {c | c ≠ l i ∧ ∀ v ∈ c, v ∈ V} ⊆ K)
    (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, ∃ C, ∀ x, |f i x| ≤ C) :
    P[fun ω => ∏ i ∈ t, f i (s (l i) ω) | ⨆ c ∈ K, mE.comap (s c)] =ᵐ[P]
      fun ω => ∏ i ∈ t, P[fun ω' => f i (s (l i) ω') | ⨆ c ∈ K, mE.comap (s c)] ω := by
  refine condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib hs t l hl hlK
    (fun i hi => ?_) f hf hfb
  obtain ⟨V, hV, hlV, hVK⟩ := hrich i hi
  obtain ⟨ι', hι', hιi, hιV⟩ := hV.exists_injective_sym2_map_eq hlV
  exact ⟨_, identDistrib_sym2_map_injective_of_finite_perm hs hexch hι', hιi, hιV.trans hVK⟩

end Decoupling

section Representation

/-- **Aldous–Hoover representation of weakly exchangeable arrays** [Panchenko, 2013,
Theorem 1.5, Eq. (1.80)].  A weakly exchangeable array with values in a standard Borel space
is, in law, given by `s {l, l} = g (w, u_l)` and `s {l, l'} = f (w, u_l, u_{l'}, x_{l, l'})`
for `l ≠ l'`, where `g`, `f` are measurable, `f` is symmetric in its two middle arguments and
`w`, `(u_l)`, `(x_{l, l'})` are independent and uniform on `[0, 1]`.

The set `T` of vertices is any infinite type; the book has `T = ℕ`. This is
`ProbabilityTheory.exists_aldousHoover_representation_of_curried` for the array
`(s {l, l'})_{l, l'}`, which is symmetric by construction. -/
theorem exists_aldousHoover_representation [IsProbabilityMeasure P] [StandardBorelSpace E]
    {T : Type*} [Infinite T] [DecidableEq T] {s : Sym2 T → Ω → E}
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P) :
    ∃ (g : I × I → E) (f : I × I × I × I → E), Measurable g ∧ Measurable f ∧
      (∀ w u₁ u₂ y, f (w, u₁, u₂, y) = f (w, u₂, u₁, y)) ∧
      IdentDistrib (fun ω (p : T × T) => s s(p.1, p.2) ω)
        (fun (η : (I × (T → I)) × (Sym2 T → I)) (p : T × T) =>
          if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
          else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2))) P
        (((volume : Measure I).prod (Measure.infinitePi fun _ : T => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 T => (volume : Measure I))) := by
  exact exists_aldousHoover_representation_of_curried (R := fun ω l l' => s s(l, l') ω)
    (fun _ _ => hs _) (.of_forall fun ω l l' => by rw [Sym2.eq_swap]) fun e he =>
      (hexch e he).comp (u := fun (x : Sym2 T → E) (l l' : T) => x s(l, l')) (by fun_prop)

end Representation

end ProbabilityTheory
