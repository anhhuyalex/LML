/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
public import Mathlib.Data.Sym.Sym2.Finsupp
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Invariance in law under permutations of finitely many indices

Exchangeability of a sequence or of an array is usually defined by permutations of *finitely many*
indices. This file shows that the law is then invariant under every injection of the index set
(Mathlib's finite-dimensional laws determine the law of a family), so the definition by all
bijections is equivalent.

## Main statements

* `Equiv.Perm.exists_extending_pair_of_finite`: two injections of a finite type are related by a
  permutation moving finitely many elements.
* `Function.Injective.exists_perm_finite_eqOn`: an injection agrees on a finite set with a
  permutation moving finitely many elements.
* `Function.Injective.exists_perm_comp_eq`: a permutation of `S` extends along an injection `S → T`
  to a permutation of `T`.
* `Set.Infinite.exists_perm_finite_mapsTo`: a permutation moving finitely many elements maps a given
  finite set into a given infinite set.
* `Set.Infinite.exists_injective_range_eq_of_finite_subset`: an infinite set is the range of an
  injection which fixes finitely many of its elements. `Set.Infinite.exists_injective_apply_eq`,
  `Set.Infinite.exists_injective_sym2_map_eq`, `Set.Infinite.exists_injective_prodMap_eq` and
  `Set.Infinite.exists_injective_piMap_eq` are the consequences for the indices of a sequence and
  for the cells of an array.
* `ProbabilityTheory.identDistrib_comp_of_forall_finset`: the general statement, for a family with
  an arbitrary index type and an arbitrary re-indexing.
* `ProbabilityTheory.identDistrib_of_identDistrib_comp`: two exchangeable families have the same law
  if they have the same law on an infinite part of the index set.
* `ProbabilityTheory.identDistrib_action_injective_of_finite_perm`: the statement for a family whose
  indices are built from finitely many elements of a set `T`, on which the permutations of `T` act.
  Special cases are:
  * `ProbabilityTheory.identDistrib_comp_injective_of_finite_perm`: sequences;
  * `ProbabilityTheory.identDistrib_sym2_map_injective_of_finite_perm`: arrays indexed by unordered
    pairs of vertices;
  * `ProbabilityTheory.identDistrib_comp_left_injective_of_finite_perm`: arrays with finitely many
    axes and one permutation for all of them;
  * `ProbabilityTheory.identDistrib_diag_injective_of_finite_perm`: curried arrays with one
    permutation for both indices;
  * `ProbabilityTheory.map_diag_eq_self_of_finite_perm`: the same for a law on arrays.
* `ProbabilityTheory.identDistrib_comp_of_finite_perm`: two finite re-indexings have the same law.
* `ProbabilityTheory.identDistrib_prodMap_injective_of_finite_perm`,
  `ProbabilityTheory.identDistrib_piMap_injective_of_finite_perm`: arrays with a separate
  permutation for each axis, for two axes and for any family of axes.
-/

@[expose] public section

open MeasureTheory Set Function

/-- For two injections `a, b` of a finite type into `T` there is a permutation of `T` which maps
`a i` to `b i` and moves only finitely many elements. This refines
`Equiv.Perm.exists_extending_pair`, which does not control the set of moved elements. -/
theorem Equiv.Perm.exists_extending_pair_of_finite {ι T : Type*} [Finite ι] {a b : ι → T}
    (ha : Injective a) (hb : Injective b) :
    ∃ σ : Equiv.Perm T, {t | σ t ≠ t}.Finite ∧ ∀ i, σ (a i) = b i := by
  classical
  have hK : (range a ∪ range b).Finite := (finite_range a).union (finite_range b)
  have : Finite ↥(range a ∪ range b) := hK
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i => (⟨a i, .inl ⟨i, rfl⟩⟩ : ↥(range a ∪ range b))) (fun i => ⟨b i, .inr ⟨i, rfl⟩⟩)
    (fun i j h => ha (congrArg Subtype.val h)) fun i j h => hb (congrArg Subtype.val h)
  refine ⟨Equiv.Perm.ofSubtype σ, hK.subset fun t ht => ?_, fun i => ?_⟩
  · by_contra h
    exact ht (Equiv.Perm.ofSubtype_apply_of_not_mem _ h)
  · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (show a i ∈ range a ∪ range b from .inl ⟨i, rfl⟩)]
    exact congrArg Subtype.val (hσ i)

/-- An injection `ι : T → T` agrees on any finite set with a permutation of `T` which moves only
finitely many elements. -/
theorem Function.Injective.exists_perm_finite_eqOn {T : Type*} {ι : T → T} (hι : Injective ι)
    (J : Finset T) : ∃ σ : Equiv.Perm T, {t | σ t ≠ t}.Finite ∧ ∀ t ∈ J, σ t = ι t := by
  obtain ⟨σ, hσ, h⟩ := Equiv.Perm.exists_extending_pair_of_finite (ι := J) (a := Subtype.val)
    Subtype.val_injective (hι.comp Subtype.val_injective)
  exact ⟨σ, hσ, fun t ht => h ⟨t, ht⟩⟩

/-- A permutation of `S` extends along an injection `a : S → T` to a permutation of `T`. -/
theorem Function.Injective.exists_perm_comp_eq {S T : Type*} {a : S → T} (ha : Injective a)
    (e : Equiv.Perm S) : ∃ e' : Equiv.Perm T, ∀ n, e' (a n) = a (e n) := by
  classical
  refine ⟨e.extendDomain (Equiv.ofInjective a ha), fun n => ?_⟩
  simpa using Equiv.Perm.extendDomain_apply_image e (Equiv.ofInjective a ha) n

/-- For a finite set `J` and an infinite set `V` there is a permutation which maps `J` into `V` and
moves only finitely many elements. -/
theorem Set.Infinite.exists_perm_finite_mapsTo {T : Type*} {V : Set T} (hV : V.Infinite)
    (J : Finset T) : ∃ σ : Equiv.Perm T, {t | σ t ≠ t}.Finite ∧ ∀ t ∈ J, σ t ∈ V := by
  obtain ⟨b, hb⟩ := Countable.exists_injective_nat J
  obtain ⟨σ, hσ, h⟩ := Equiv.Perm.exists_extending_pair_of_finite (ι := J) (a := Subtype.val)
    Subtype.val_injective (Subtype.val_injective.comp ((hV.natEmbedding V).injective.comp hb))
  exact ⟨σ, hσ, fun t ht => h ⟨t, ht⟩ ▸ (hV.natEmbedding V (b ⟨t, ht⟩)).property⟩

/-- An infinite subset `V` of a countable type is the range of an injection which fixes a given
finite subset of `V` pointwise. -/
theorem Set.Infinite.exists_injective_range_eq_of_finite_subset {T : Type*} [Countable T]
    {V F : Set T} (hV : V.Infinite) (hF : F.Finite) (hFV : F ⊆ V) :
    ∃ ι : T → T, Injective ι ∧ range ι = V ∧ ∀ x ∈ F, ι x = x := by
  classical
  have : Infinite T := (hV.mono (subset_univ V)).to_subtype |>.of_injective _
    (Equiv.Set.univ T).injective
  have : Infinite ↥Fᶜ := hF.infinite_compl.to_subtype
  have : Infinite ↥(V \ F) := (hV.sdiff hF).to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ↥Fᶜ) (β := ↥(V \ F))
  have h1 (x : T) (h : x ∉ F) : (e ⟨x, h⟩ : T) ∈ V \ F := (e ⟨x, h⟩).property
  refine ⟨fun x => if h : x ∈ F then x else e ⟨x, h⟩, fun x y hxy => ?_, ?_,
    fun x hx => dite_eq_left hx⟩
  · by_cases hx : x ∈ F <;> by_cases hy : y ∈ F <;> simp only [hx, hy, dite_true, dite_false] at hxy
    · exact hxy
    · exact absurd (hxy ▸ hx) (h1 y hy).2
    · exact absurd (hxy ▸ hy) (h1 x hx).2
    · exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩
      by_cases hy : y ∈ F
      · simpa [hy] using hFV hy
      · simpa [hy] using (h1 y hy).1
    · by_cases hxF : x ∈ F
      · exact ⟨x, dite_eq_left hxF⟩
      · refine ⟨e.symm ⟨x, hx, hxF⟩, ?_⟩
        have := (e.symm ⟨x, hx, hxF⟩).property
        simp only [mem_compl_iff] at this
        simp [this]

/-- For an infinite set `V` and any index `j` there is an injection of the index set which fixes `j`
and maps every other index to an element of `V` different from `j`. -/
theorem Set.Infinite.exists_injective_apply_eq {T : Type*} [Countable T] {V : Set T}
    (hV : V.Infinite) (j : T) :
    ∃ ι : T → T, Injective ι ∧ ι j = j ∧ ι '' {j}ᶜ ⊆ V \ {j} := by
  have hV' : (insert j V).Infinite := hV.mono (subset_insert j V)
  obtain ⟨ι, hι, hr, hιj⟩ := hV'.exists_injective_range_eq_of_finite_subset (finite_singleton j)
    (singleton_subset_iff.2 (mem_insert j V))
  have hj : ι j = j := hιj j rfl
  refine ⟨ι, hι, hj, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hne : ι x ≠ j := fun h => hx (hι (h.trans hj.symm))
  exact ⟨(hr ▸ mem_range_self x : ι x ∈ insert j V).resolve_left hne, hne⟩

/-- Let `t` be an unordered pair of elements of an infinite set `V`. There is an injection of the
index set which fixes `t` and maps every other unordered pair to a pair of elements of `V` different
from `t`. -/
theorem Set.Infinite.exists_injective_sym2_map_eq {T : Type*} [Countable T] {V : Set T}
    (hV : V.Infinite) {t : Sym2 T} (ht : ∀ v ∈ t, v ∈ V) :
    ∃ ι : T → T, Injective ι ∧ t.map ι = t ∧ Sym2.map ι '' {t}ᶜ ⊆ {c | c ≠ t ∧ ∀ v ∈ c, v ∈ V} := by
  classical
  obtain ⟨ι, hι, hr, hιt⟩ := hV.exists_injective_range_eq_of_finite_subset
    (F := {v | v ∈ t}) (t.toFinset.finite_toSet.subset fun v hv => by simpa using hv) ht
  have ht' : t.map ι = t := by
    rw [Sym2.map_congr (g := id) rfl hιt]; exact congrFun Sym2.map_id t
  refine ⟨ι, hι, ht', ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨fun h => hc (Sym2.map.injective hι (h.trans ht'.symm)), fun v hv => ?_⟩
  obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hv
  exact hr ▸ mem_range_self a

/-- Let `t` be a cell of an array with axes indexed by `d`, and let `V i` be an infinite set of
indices of the axis `i` that contains the coordinate `t i`. There are injections of the axes which
together fix `t` and map every other cell into the box `∏ i, V i`, without hitting `t`. -/
theorem Set.Infinite.exists_injective_piMap_eq {d : Type*} {T : d → Type*} [∀ i, Countable (T i)]
    {V : ∀ i, Set (T i)} (hV : ∀ i, (V i).Infinite) {t : ∀ i, T i} (ht : ∀ i, t i ∈ V i) :
    ∃ ι : ∀ i, T i → T i, (∀ i, Injective (ι i)) ∧ (fun i => ι i (t i)) = t ∧
      (fun c i => ι i (c i)) '' {t}ᶜ ⊆ {c | c ≠ t ∧ ∀ i, c i ∈ V i} := by
  choose ι hι hr hf using fun i => (hV i).exists_injective_range_eq_of_finite_subset
    (finite_singleton (t i)) (singleton_subset_iff.2 (ht i))
  have ht' : ∀ i, ι i (t i) = t i := fun i => hf i _ rfl
  refine ⟨ι, hι, funext ht', ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨fun h => hc (funext fun i => hι i ((congrFun h i).trans (ht' i).symm)),
    fun i => hr i ▸ mem_range_self _⟩

/-- Let `t` be a cell of an array with two axes, in a rectangle `V₁ × V₂` with infinite sides. There
are injections of the rows and of the columns which together fix `t` and map every other cell into
the rectangle, without hitting `t`. -/
theorem Set.Infinite.exists_injective_prodMap_eq {T₁ T₂ : Type*} [Countable T₁] [Countable T₂]
    {V₁ : Set T₁} {V₂ : Set T₂} (hV₁ : V₁.Infinite) (hV₂ : V₂.Infinite) {t : T₁ × T₂}
    (h₁ : t.1 ∈ V₁) (h₂ : t.2 ∈ V₂) :
    ∃ (ι₁ : T₁ → T₁) (ι₂ : T₂ → T₂), Injective ι₁ ∧ Injective ι₂ ∧ (ι₁ t.1, ι₂ t.2) = t ∧
      (fun c : T₁ × T₂ => (ι₁ c.1, ι₂ c.2)) '' {t}ᶜ ⊆ {c | c ≠ t ∧ c.1 ∈ V₁ ∧ c.2 ∈ V₂} := by
  obtain ⟨ι₁, hι₁, hr₁, hf₁⟩ := hV₁.exists_injective_range_eq_of_finite_subset
    (finite_singleton t.1) (singleton_subset_iff.2 h₁)
  obtain ⟨ι₂, hι₂, hr₂, hf₂⟩ := hV₂.exists_injective_range_eq_of_finite_subset
    (finite_singleton t.2) (singleton_subset_iff.2 h₂)
  have ht' : (ι₁ t.1, ι₂ t.2) = t := Prod.ext (hf₁ _ rfl) (hf₂ _ rfl)
  refine ⟨ι₁, ι₂, hι₁, hι₂, ht', ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨fun h => hc ((hι₁.prodMap hι₂) (h.trans ht'.symm)), hr₁ ▸ mem_range_self _,
    hr₂ ▸ mem_range_self _⟩

namespace ProbabilityTheory

variable {Ω E κ T T₁ T₂ : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E}
  {P : Measure Ω} [IsFiniteMeasure P]

/-- Two families of random variables, possibly on different probability spaces, have the same law if
all their finite subfamilies have the same law. -/
theorem identDistrib_of_forall_finset {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {X : κ → Ω → E} {Y : κ → Ω' → E} (hX : ∀ c, Measurable (X c))
    (hY : ∀ c, Measurable (Y c)) (h : ∀ J : Finset κ,
      IdentDistrib (fun ω (c : J) => X c ω) (fun ω (c : J) => Y c ω) P P') :
    IdentDistrib (fun ω c => X c ω) (fun ω c => Y c ω) P P' := by
  have hX' : Measurable fun ω c => X c ω := by fun_prop
  have hY' : Measurable fun ω c => Y c ω := by fun_prop
  refine ⟨hX'.aemeasurable, hY'.aemeasurable, ?_⟩
  refine IsProjectiveLimit.unique (P := fun J : Finset κ => (P.map fun ω c => X c ω).map J.restrict)
    (fun J => rfl) fun J => ?_
  dsimp only
  rw [Measure.map_map (Finset.measurable_restrict J) hX',
    Measure.map_map (Finset.measurable_restrict J) hY']
  exact (h J).map_eq.symm

/-- **Invariance in law is a finite-dimensional property.** If, for every finite set `J` of
indices, the map `f : κ → κ` agrees on `J` with a re-indexing `g` which preserves the law of the
family `s`, then `f` preserves the law of `s`. -/
theorem identDistrib_comp_of_forall_finset {s : κ → Ω → E} (hs : ∀ c, Measurable (s c))
    {f : κ → κ} (h : ∀ J : Finset κ, ∃ g : κ → κ, (∀ c ∈ J, g c = f c) ∧
      IdentDistrib (fun ω c => s (g c) ω) (fun ω c => s c ω) P P) :
    IdentDistrib (fun ω c => s (f c) ω) (fun ω c => s c ω) P P :=
  identDistrib_of_forall_finset (fun c => hs (f c)) hs fun J => by
    obtain ⟨g, hg, hid⟩ := h J
    simpa only [Function.comp_def, hg _ (Subtype.prop _)] using
      hid.comp (u := fun (x : κ → E) (c : J) => x c) (by fun_prop)

/-- **The law of an exchangeable family is determined by an infinite part of it.** Let two families
`X` and `Y` have the same law along a map `A` into their index set `κ`, and suppose that every
finite set of indices is mapped into the range of `A` by a re-indexing of `κ` which preserves both
laws. Then `X` and `Y` have the same law. This extends representation theorems from countable to
arbitrary infinite index types. -/
theorem identDistrib_of_identDistrib_comp {Ω' κ' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {X : κ → Ω → E} {Y : κ → Ω' → E}
    (hX : ∀ c, Measurable (X c)) (hY : ∀ c, Measurable (Y c)) {A : κ' → κ}
    (h : IdentDistrib (fun ω j => X (A j) ω) (fun ω j => Y (A j) ω) P P')
    (hg : ∀ J : Finset κ, ∃ g : κ → κ, (∀ c ∈ J, g c ∈ range A) ∧
      IdentDistrib (fun ω c => X (g c) ω) (fun ω c => X c ω) P P ∧
      IdentDistrib (fun ω c => Y (g c) ω) (fun ω c => Y c ω) P' P') :
    IdentDistrib (fun ω c => X c ω) (fun ω c => Y c ω) P P' :=
  identDistrib_of_forall_finset hX hY fun J => by
    obtain ⟨g, hgA, hXg, hYg⟩ := hg J
    choose a ha using fun c : J => hgA c c.property
    have h' := h.comp (u := fun (x : κ' → E) (c : J) => x (a c)) (by fun_prop)
    simp only [Function.comp_def, ha] at h'
    exact ((hXg.comp (Finset.measurable_restrict J)).symm.trans h').trans
      (hYg.comp (Finset.measurable_restrict J))

/-- If the law of `(s t)_t` is invariant under the permutations which move finitely many indices,
then `(s (a i))_i` and `(s (b i))_i` have the same law for any two injections `a, b` of a finite
type. No measurability of the variables is needed. -/
theorem identDistrib_comp_of_finite_perm {Ω E ι T : Type*} {mΩ : MeasurableSpace Ω}
    {mE : MeasurableSpace E} {P : Measure Ω} {s : T → Ω → E} [Finite ι]
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω t => s (e t) ω) (fun ω t => s t ω) P P)
    {a b : ι → T} (ha : Injective a) (hb : Injective b) :
    IdentDistrib (fun ω i => s (a i) ω) (fun ω i => s (b i) ω) P P := by
  obtain ⟨e, hfin, he⟩ := Equiv.Perm.exists_extending_pair_of_finite ha hb
  have h := (hexch e hfin).comp (u := fun (ξ : T → E) (i : ι) => ξ (a i)) (by fun_prop)
  simp only [Function.comp_def, he] at h
  exact h.symm

/-- **Families indexed by cells with finite support.** Let the maps `σ : T → T` act on a set `κ` of
cells through `F σ`, where `F σ c` depends only on the values of `σ` on the finite set `supp c` of
vertices of the cell `c`. If the law of the family `(s c)_c` is invariant under the permutations of
`T` which move finitely many elements, then it is invariant under every injection of `T`, in
particular under every bijection. Examples of cells are the elements of `T`, the unordered pairs,
the tuples `d → T` for a finite type `d` and the finite subsets of `T`. -/
theorem identDistrib_action_injective_of_finite_perm {F : (T → T) → κ → κ} {supp : κ → Finset T}
    (hF : ∀ (σ ι : T → T) (c : κ), (∀ v ∈ supp c, σ v = ι v) → F σ c = F ι c)
    {s : κ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω c => s (F e c) ω) (fun ω c => s c ω) P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω c => s (F ι c) ω) (fun ω c => s c ω) P P :=
  identDistrib_comp_of_forall_finset hs fun J => by
    classical
    obtain ⟨e, he, h⟩ := hι.exists_perm_finite_eqOn (J.biUnion supp)
    exact ⟨F e, fun c hc => hF _ _ _ fun v hv => h v (Finset.mem_biUnion.2 ⟨c, hc, hv⟩),
      hexch e he⟩

/-- **Sequences.** If the law of the family `(s t)_t` is invariant under the permutations of the
index set which move finitely many indices, then it is invariant under every injection of the index
set, in particular under every bijection. -/
theorem identDistrib_comp_injective_of_finite_perm {s : T → Ω → E} (hs : ∀ t, Measurable (s t))
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω t => s (e t) ω) (fun ω t => s t ω) P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω t => s (ι t) ω) (fun ω t => s t ω) P P :=
  identDistrib_action_injective_of_finite_perm (F := fun σ => σ) (supp := fun t => {t})
    (fun _ _ c h => h c (Finset.mem_singleton_self c)) hs hexch hι

/-- **Arrays indexed by unordered pairs.** If the law of `(s {l, l'})` is invariant under the
permutations of the vertices which move finitely many vertices, then it is invariant under every
injection of the vertex set. -/
theorem identDistrib_sym2_map_injective_of_finite_perm {s : Sym2 T → Ω → E}
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω c => s (Sym2.map ι c) ω) (fun ω c => s c ω) P P := by
  classical
  exact identDistrib_action_injective_of_finite_perm (F := Sym2.map) (supp := Sym2.toFinset)
    (fun _ _ _ h => Sym2.map_congr rfl fun v hv => h v (Sym2.mem_toFinset.2 hv)) hs hexch hι

/-- **Jointly exchangeable arrays with finitely many axes.** If the law of the array `(s c)`, with
`c : d → T` and `d` finite, is invariant under applying one permutation that moves finitely many
elements of `T` to all the coordinates, then it is invariant under applying one injection to all the
coordinates. -/
theorem identDistrib_comp_left_injective_of_finite_perm {d : Type*} [Finite d]
    {s : (d → T) → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm T, {t | e t ≠ t}.Finite →
      IdentDistrib (fun ω c => s (e ∘ c) ω) (fun ω c => s c ω) P P)
    {ι : T → T} (hι : Injective ι) :
    IdentDistrib (fun ω c => s (ι ∘ c) ω) (fun ω c => s c ω) P P := by
  classical
  have := Fintype.ofFinite d
  exact identDistrib_action_injective_of_finite_perm (F := fun σ c => σ ∘ c)
    (supp := fun c => Finset.univ.image c)
    (fun _ _ c h => funext fun i => h _ (Finset.mem_image_of_mem c (Finset.mem_univ i)))
    hs hexch hι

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

/-- **Arrays with a separate index type for each axis.** Let the cells of the array `s` be the
families `c : ∀ i, T i`, for an arbitrary set `d` of axes. If the law of `s` is invariant under
permutations of the axes, one for each axis, each of which moves finitely many indices, then it is
invariant under every family of injections of the axes. -/
theorem identDistrib_piMap_injective_of_finite_perm {d : Type*} {T : d → Type*}
    {s : (∀ i, T i) → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : ∀ i, Equiv.Perm (T i), (∀ i, {v | e i v ≠ v}.Finite) →
      IdentDistrib (fun ω c => s (fun i => e i (c i)) ω) (fun ω c => s c ω) P P)
    {ι : ∀ i, T i → T i} (hι : ∀ i, Injective (ι i)) :
    IdentDistrib (fun ω c => s (fun i => ι i (c i)) ω) (fun ω c => s c ω) P P :=
  identDistrib_comp_of_forall_finset (f := fun c i => ι i (c i)) hs fun J => by
    classical
    choose e he h using fun i => (hι i).exists_perm_finite_eqOn (J.image fun c => c i)
    exact ⟨fun c i => e i (c i), fun c hc => funext fun i => h i _ (Finset.mem_image_of_mem _ hc),
      hexch e he⟩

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
  exact (identDistrib_action_injective_of_finite_perm (F := fun σ (p : T × T) => (σ p.1, σ p.2))
    (supp := fun p => {p.1, p.2}) (fun _ _ p h => Prod.ext (h _ (by simp)) (h _ (by simp)))
    (s := fun p ω => R ω p.1 p.2) (fun p => hR _ _)
    (fun e he => (hexch e he).comp (u := fun (x : T → T → E) (p : T × T) => x p.1 p.2)
      (by fun_prop)) hι).comp (u := fun (x : T × T → E) (l l' : T) => x (l, l')) (by fun_prop)

/-- If a finite measure on arrays is invariant under `A ↦ (A (e l) (e l'))` for every permutation
`e` which moves finitely many indices, then it is invariant under `A ↦ (A (ι l) (ι l'))` for every
injection `ι` of the index set. This is `identDistrib_diag_injective_of_finite_perm` for a law. -/
theorem map_diag_eq_self_of_finite_perm {T E : Type*} [MeasurableSpace E]
    {Λ : Measure (T → T → E)} [IsFiniteMeasure Λ]
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      Λ.map (fun A l l' => A (e l) (e l')) = Λ)
    {ι : T → T} (hι : Function.Injective ι) : Λ.map (fun A l l' => A (ι l) (ι l')) = Λ :=
  (identDistrib_diag_injective_of_finite_perm (P := Λ) (R := id) (fun l l' => by fun_prop)
    (fun e he => MeasurePreserving.identDistrib ⟨by fun_prop, hexch e he⟩) hι).map_eq.trans
    Measure.map_id

end ProbabilityTheory
