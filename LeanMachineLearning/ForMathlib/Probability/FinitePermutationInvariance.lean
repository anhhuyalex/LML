/-
Copyright (c) 2026 Anh-Huy Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh-Huy Nguyen
-/
module

public import Mathlib.Data.Sym.Sym2.Finsupp
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Invariance in law under permutations of finitely many indices

Exchangeability of a sequence or of an array is usually defined by permutations of *finitely many*
indices. This file shows that the law is then invariant under every injection of the index set
(Mathlib's finite-dimensional laws determine the law of a family), so the definition by all
bijections is equivalent.

## Main statements

* `Function.Injective.exists_perm_finite_eqOn`: an injection agrees on a finite set with a
  permutation moving finitely many elements.
* `ProbabilityTheory.identDistrib_comp_of_forall_finset`: the general statement, for a family with
  an arbitrary index type and an arbitrary re-indexing.
* `ProbabilityTheory.identDistrib_comp_injective_of_finite_perm`: sequences.
* `ProbabilityTheory.identDistrib_sym2_map_injective_of_finite_perm`: arrays indexed by unordered
  pairs of vertices.
* `ProbabilityTheory.identDistrib_prodMap_injective_of_finite_perm`: arrays with separate row and
  column permutations.
* `ProbabilityTheory.identDistrib_diag_injective_of_finite_perm`: curried arrays with one
  permutation for both indices.
-/

@[expose] public section

open MeasureTheory Set Function

/-- An injection `ι : T → T` agrees on any finite set with a permutation of `T` which moves only
finitely many elements. (`Equiv.Perm.exists_extending_pair` gives a permutation without control on
the set of moved elements.) -/
theorem Function.Injective.exists_perm_finite_eqOn {T : Type*} {ι : T → T} (hι : Injective ι)
    (J : Finset T) : ∃ e : Equiv.Perm T, {t | e t ≠ t}.Finite ∧ ∀ t ∈ J, e t = ι t := by
  classical
  set K := J ∪ J.image ι with hK
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := K) (t := K) (by simp)
    (s := J.subtype (· ∈ K)) (f := fun t => ι t)
    (by
      intro t ht
      simp only [Finset.mem_image, Finset.mem_subtype] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
    (fun a _ b _ h => Subtype.ext (hι h))
  refine ⟨Equiv.Perm.ofSubtype (p := (· ∈ K)) g, K.finite_toSet.subset fun t ht => ?_,
    fun t ht => ?_⟩
  · by_contra h
    exact ht (Equiv.Perm.ofSubtype_apply_of_not_mem _ h)
  · have h : t ∈ K := Finset.mem_union_left _ ht
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ h]
    exact hg ⟨t, h⟩ (by simpa using ht)

namespace ProbabilityTheory

variable {Ω E κ T T₁ T₂ : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
  {P : Measure Ω} [IsFiniteMeasure P]

/-- **Invariance in law is a finite-dimensional property.** If, for every finite set `J` of
indices, the map `f : κ → κ` agrees on `J` with a re-indexing `g` which preserves the law of the
family `s`, then `f` preserves the law of `s`. -/
theorem identDistrib_comp_of_forall_finset {s : κ → Ω → E} (hs : ∀ c, Measurable (s c))
    {f : κ → κ} (h : ∀ J : Finset κ, ∃ g : κ → κ, (∀ c ∈ J, g c = f c) ∧
      IdentDistrib (fun ω c => s (g c) ω) (fun ω c => s c ω) P P) :
    IdentDistrib (fun ω c => s (f c) ω) (fun ω c => s c ω) P P := by
  refine (identDistrib_iff_forall_finset_identDistrib (X := fun c ω => s (f c) ω) (Y := s)
    (measurable_pi_iff.2 fun c => hs (f c)).aemeasurable
    (measurable_pi_iff.2 hs).aemeasurable).2 fun J => ?_
  obtain ⟨g, hg, hid⟩ := h J
  have hJ : (fun ω => J.restrict fun c => s (f c) ω) = fun ω => J.restrict fun c => s (g c) ω :=
    funext fun ω => funext fun c => by simp only [Finset.restrict, hg c c.2]
  rw [hJ]
  exact hid.comp (Finset.measurable_restrict J)

/-- **Sequences.** If the law of the family `(s t)_t` is invariant under the permutations of the
index set which move finitely many indices, then it is invariant under every injection of the index
set, in particular under every bijection. -/
theorem identDistrib_comp_injective_of_finite_perm {s : T → Ω → E} (hs : ∀ t, Measurable (s t))
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω t => s (e t) ω) (fun ω t => s t ω) P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω t => s (ι t) ω) (fun ω t => s t ω) P P :=
  identDistrib_comp_of_forall_finset hs fun J => by
    obtain ⟨e, he, h⟩ := hι.exists_perm_finite_eqOn J
    exact ⟨e, h, hexch e he⟩

/-- **Arrays indexed by unordered pairs.** If the law of `(s {l, l'})` is invariant under the
permutations of the vertices which move finitely many vertices, then it is invariant under every
injection of the vertex set. -/
theorem identDistrib_sym2_map_injective_of_finite_perm {s : Sym2 T → Ω → E}
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω c => s (Sym2.map ι c) ω) (fun ω c => s c ω) P P :=
  identDistrib_comp_of_forall_finset hs fun J => by
    classical
    obtain ⟨e, he, h⟩ := hι.exists_perm_finite_eqOn (J.biUnion Sym2.toFinset)
    exact ⟨Sym2.map e, fun c hc => Sym2.map_congr fun t ht =>
      h t (Finset.mem_biUnion.2 ⟨c, hc, Sym2.mem_toFinset.2 ht⟩), hexch e he⟩

/-- **Arrays with separate row and column indices.** If the law of `(s (l, l'))` is invariant
under permutations of the rows and of the columns which move finitely many indices, then it is
invariant under every pair of injections of the row and column index sets. -/
theorem identDistrib_prodMap_injective_of_finite_perm {s : T₁ × T₂ → Ω → E}
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {t | e₁ t ≠ t}.Finite →
      {t | e₂ t ≠ t}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {ι₁ : T₁ → T₁} {ι₂ : T₂ → T₂} (h₁ : Injective ι₁) (h₂ : Injective ι₂) :
    IdentDistrib (fun ω (p : T₁ × T₂) => s (ι₁ p.1, ι₂ p.2) ω) (fun ω p => s p ω) P P :=
  identDistrib_comp_of_forall_finset (f := fun p => (ι₁ p.1, ι₂ p.2)) hs fun J => by
    classical
    obtain ⟨e₁, he₁, h₁⟩ := h₁.exists_perm_finite_eqOn (J.image Prod.fst)
    obtain ⟨e₂, he₂, h₂⟩ := h₂.exists_perm_finite_eqOn (J.image Prod.snd)
    exact ⟨fun p => (e₁ p.1, e₂ p.2), fun p hp => Prod.ext
      (h₁ _ (Finset.mem_image_of_mem _ hp)) (h₂ _ (Finset.mem_image_of_mem _ hp)),
      hexch e₁ e₂ he₁ he₂⟩

/-- **Curried arrays under the diagonal action.** If the law of `(R l l')` is invariant under
`R ↦ (R (e l) (e l'))` for every permutation `e` which moves finitely many indices, then it is
invariant under `R ↦ (R (ι l) (ι l'))` for every injection `ι`. -/
theorem identDistrib_diag_injective_of_finite_perm {R : Ω → T → T → E}
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω l l' => R ω (ι l) (ι l')) R P P := by
  classical
  have hu : Measurable fun (x : T → T → E) (p : T × T) => x p.1 p.2 := by fun_prop
  have hc : Measurable fun (x : T × T → E) (l l' : T) => x (l, l') := by fun_prop
  refine (identDistrib_comp_of_forall_finset (s := fun (p : T × T) ω => R ω p.1 p.2)
    (f := fun p => (ι p.1, ι p.2)) (fun p => hR _ _) fun J => ?_).comp hc
  obtain ⟨e, he, h⟩ := hι.exists_perm_finite_eqOn (J.image Prod.fst ∪ J.image Prod.snd)
  exact ⟨fun p => (e p.1, e p.2), fun p hp => Prod.ext
    (h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
    (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))), (hexch e he).comp hu⟩

end ProbabilityTheory
