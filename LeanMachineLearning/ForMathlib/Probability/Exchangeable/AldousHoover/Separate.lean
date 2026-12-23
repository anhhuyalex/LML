/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Weak
import TauCeti.Probability.ProductMeasure

/-!
# Separately exchangeable arrays and the Aldous–Hoover theorem (Panchenko §1.4, Theorem 1.4)

An array `s : T₁ × T₂ → Ω → E` is **separately exchangeable** if
`(s (e₁ l, e₂ l'))_{l, l'} =_d (s (l, l'))_{l, l'}` for every pair of permutations `e₁` of `T₁` and
`e₂` of `T₂` which move finitely many indices (Eq. (1.76)).  The book has `T₁ = T₂ = ℕ`; the
representation theorem and its converse hold for all infinite `T₁` and `T₂`.  Sub-arrays along
injections of the rows and of the columns have the same law:
`ProbabilityTheory.identDistrib_prodMap_injective_of_finite_perm`.  As
for sequences and weakly exchangeable arrays no structure is introduced: the hypothesis is the
`IdentDistrib` statement itself.

## Main declarations

* `ProbabilityTheory.condExp_comp_ae_eq_condExp_compl_of_separately_exchangeable`: the analogue of
  Lemma 1.6 for rectangles of cells;
  `ProbabilityTheory.condExp_comp_ae_eq_compl_of_separately_exchangeable_pi` is the same statement
  for arrays with any number of axes.
* `ProbabilityTheory.condExp_prod_comp_eq_prod_condExp_of_separately_exchangeable`: the analogue of
  Eq. (1.94).
* `ProbabilityTheory.identDistrib_vertexData_comp_inj`,
  `ProbabilityTheory.condExp_rowColData_ae_eq_integral`,
  `ProbabilityTheory.map_rowColData_eq_compProd`: for an array with rows `A₁ ⊕ B₁` and columns
  `A₂ ⊕ B₂`, the row vertex arrays `S a` and the column vertex arrays `T b` are exchangeable, and
  given them the entries on `A₁ × A₂` are independent with law `ν (S a, T b)`.
* `ProbabilityTheory.map_rowColData_eq_coded`: the vertex arrays are driven by independent row and
  column noise (de Finetti for the pairs `(S k, T k)`, then disjoint sub-families).
* `ProbabilityTheory.exists_aldousHoover_representation_separately`: Theorem 1.4.
* `ProbabilityTheory.identDistrib_aldousHoover_separately_comp_injective`: the converse
  (Eq. (1.77)).

## Implementation notes

The proofs reuse the shared statements of the weakly exchangeable case: the invariance principle
`ProbabilityTheory.condExp_comp_ae_eq_compl_of_identDistrib` and the cell decoupling
`ProbabilityTheory.condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib`. As there, the rows and
the columns are split into two infinite sets by means of sum types, where the book takes the odd and
the even numbers, and the local notations `κ[a]`, `S[a, ω]` and `T[b, ω]` denote the vertex maps and
the row and column vertex arrays.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4, Theorem 1.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

section Lemma16

/-- **The analogue of Lemma 1.6 for separately exchangeable arrays.**  Let `V₁, V₂` be infinite sets
of rows and columns which contain the row and the column of the cell `t`, and let `C` be a set of
cells which contains all the cells of `V₁ × V₂` other than `t` but not `t` itself.  Then knowing the
entries in `C` is as good as knowing all the other entries for predicting `s t`:
`P[f (s t) | F_C] = P[f (s t) | F_{c ≠ t}]` almost surely, for every measurable `f` with
`f (s t)` integrable. The rows and the columns may be indexed by two different countable types, and
the entries take values in an arbitrary measurable space. -/
theorem condExp_comp_ae_eq_condExp_compl_of_separately_exchangeable [IsFiniteMeasure P]
    {T₁ T₂ : Type*} [Countable T₁] [Countable T₂]
    {s : T₁ × T₂ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {V₁ : Set T₁} {V₂ : Set T₂} (hV₁ : V₁.Infinite) (hV₂ : V₂.Infinite) {t : T₁ × T₂}
    (h₁ : t.1 ∈ V₁) (h₂ : t.2 ∈ V₂) {C : Set (T₁ × T₂)}
    (hC : {c | c ≠ t ∧ c.1 ∈ V₁ ∧ c.2 ∈ V₂} ⊆ C) (hC' : t ∉ C)
    {f : E → ℝ} (hf : Measurable f) (hfi : Integrable (fun ω => f (s t ω)) P) :
    P[fun ω => f (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => f (s t ω) | ⨆ c ∈ ({t}ᶜ : Set (T₁ × T₂)), mE.comap (s c)] := by
  obtain ⟨ι₁, ι₂, hι₁, hι₂, hιt, hιC⟩ := hV₁.exists_injective_prodMap_eq hV₂ h₁ h₂
  exact condExp_comp_ae_eq_compl_of_identDistrib hs (a := fun p => (ι₁ p.1, ι₂ p.2))
    (identDistrib_prodMap_injective_of_finite_perm hs hexch hι₁ hι₂) hιt (hιC.trans hC) hC' hf hfi

/-- **Lemma 1.6 for arrays with any number of axes.**  Let the cells of the array `s` be the
families `c : ∀ i, T i`, where `i` runs over an arbitrary set `d` of axes, and let the law of `s` be
invariant under permutations of the axes, one for each axis, each of which moves finitely many
indices.  Let `V i` be an infinite set of indices of the axis `i` that contains the coordinate `t i`
of the cell `t`, and let `C` be a set of cells which contains all the cells of the box `∏ i, V i`
other than `t`, but not `t` itself.  Then knowing the entries in `C` is as good as knowing all the
other entries for predicting `s t`. -/
theorem condExp_comp_ae_eq_compl_of_separately_exchangeable_pi [IsFiniteMeasure P] {d : Type*}
    {T : d → Type*} [∀ i, Countable (T i)] {s : (∀ i, T i) → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : ∀ i, Equiv.Perm (T i), (∀ i, {v | e i v ≠ v}.Finite) →
      IdentDistrib (fun ω c => s (fun i => e i (c i)) ω) (fun ω c => s c ω) P P)
    {V : ∀ i, Set (T i)} (hV : ∀ i, (V i).Infinite) {t : ∀ i, T i} (ht : ∀ i, t i ∈ V i)
    {C : Set (∀ i, T i)} (hC : {c | c ≠ t ∧ ∀ i, c i ∈ V i} ⊆ C) (hC' : t ∉ C)
    {f : E → ℝ} (hf : Measurable f) (hfi : Integrable (fun ω => f (s t ω)) P) :
    P[fun ω => f (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => f (s t ω) | ⨆ c ∈ ({t}ᶜ : Set (∀ i, T i)), mE.comap (s c)] := by
  obtain ⟨ι, hι, hιt, hιC⟩ := Set.Infinite.exists_injective_piMap_eq hV ht
  exact condExp_comp_ae_eq_compl_of_identDistrib hs (a := fun c i => ι i (c i))
    (identDistrib_piMap_injective_of_finite_perm hs hexch hι) hιt (hιC.trans hC) hC' hf hfi

end Lemma16

section Decoupling

/-- **The analogue of Eq. (1.94) for separately exchangeable arrays.**  Let `K` be a set of cells
and `l i ∉ K` distinct cells such that each `l i` is a corner `(j, j')` of a rectangle `V₁ × V₂`
with infinite sides all of whose other cells lie in `K`.  Then the entries `s (l i)` are
conditionally independent given `F_K = σ(s c : c ∈ K)`:
`P[∏ f i (s (l i)) | F_K] = ∏ P[f i (s (l i)) | F_K]` almost surely, for bounded measurable
`f i`. -/
theorem condExp_prod_comp_eq_prod_condExp_of_separately_exchangeable [IsFiniteMeasure P]
    {T₁ T₂ : Type*} [Countable T₁] [Countable T₂]
    {s : T₁ × T₂ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {K : Set (T₁ × T₂)} {ι : Type*} (t : Finset ι) (l : ι → T₁ × T₂) (hl : InjOn l t)
    (hlK : ∀ i ∈ t, l i ∉ K)
    (hrich : ∀ i ∈ t, ∃ (V₁ : Set T₁) (V₂ : Set T₂), V₁.Infinite ∧ V₂.Infinite ∧ (l i).1 ∈ V₁ ∧
      (l i).2 ∈ V₂ ∧ {c | c ≠ l i ∧ c.1 ∈ V₁ ∧ c.2 ∈ V₂} ⊆ K)
    (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, ∃ C, ∀ x, |f i x| ≤ C) :
    P[fun ω => ∏ i ∈ t, f i (s (l i) ω) | ⨆ c ∈ K, mE.comap (s c)] =ᵐ[P]
      fun ω => ∏ i ∈ t, P[fun ω' => f i (s (l i) ω') | ⨆ c ∈ K, mE.comap (s c)] ω := by
  refine condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib hs t l hl hlK
    (fun i hi => ?_) f hf hfb
  obtain ⟨V₁, V₂, hV₁, hV₂, hj, hj', hVK⟩ := hrich i hi
  obtain ⟨ι₁, ι₂, hι₁, hι₂, hιi, hιV⟩ := hV₁.exists_injective_prodMap_eq hV₂ hj hj'
  exact ⟨fun p => (ι₁ p.1, ι₂ p.2), identDistrib_prodMap_injective_of_finite_perm hs hexch hι₁ hι₂,
    hιi, hιV.trans hVK⟩

end Decoupling

section VertexData

variable {A₁ A₂ B₁ B₂ : Type*} {s : (A₁ ⊕ B₁) × (A₂ ⊕ B₂) → Ω → E}

/-- The rows (or columns) of the vertex array of `a`: `none` is sent to `a`, and `some b` to `b`. -/
local notation "κ[" a "]" => fun o => Option.elim o (Sum.inl a) Sum.inr

/-- The row vertex array of `a`: the entries on the rows `a` and `B₁` and the columns `B₂`. -/
local notation "S[" a ", " ω "]" => fun p : Option B₁ × B₂ => s (Prod.map κ[a] Sum.inr p) ω

/-- The column vertex array of `b`: the entries on the rows `B₁` and the columns `b` and `B₂`. -/
local notation "T[" b ", " ω "]" => fun p : B₁ × Option B₂ => s (Prod.map Sum.inr κ[b] p) ω

/-- **Exchangeability of the vertex data.**  Let the rows of a separately exchangeable array be the
elements of `A₁` and `B₁`, and the columns those of `A₂` and `B₂`.  The row vertex array of `a : A₁`
consists of the entries on the rows `a` and `B₁` and the columns `B₂`; the column vertex array of
`b : A₂` consists of the entries on the rows `B₁` and the columns `b` and `B₂`.  Re-indexing `A₁`
and `A₂` by injections `ι₁` and `ι₂` re-indexes the vertex arrays and the entries on `A₁ × A₂`
accordingly, without changing their joint law. -/
theorem identDistrib_vertexData_comp_inj [IsFiniteMeasure P] (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm (A₁ ⊕ B₁)) (e₂ : Equiv.Perm (A₂ ⊕ B₂)), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite → IdentDistrib (fun ω p => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {ι₁ : A₁ → A₁} {ι₂ : A₂ → A₂} (h₁ : Injective ι₁) (h₂ : Injective ι₂) :
    IdentDistrib
      (fun ω => ((fun a => S[ι₁ a, ω], fun b => T[ι₂ b, ω]),
        fun c : A₁ × A₂ => s (Sum.inl (ι₁ c.1), Sum.inl (ι₂ c.2)) ω))
      (fun ω => ((fun a => S[a, ω], fun b => T[b, ω]),
        fun c : A₁ × A₂ => s (Sum.inl c.1, Sum.inl c.2) ω)) P P := by
  have h := (identDistrib_prodMap_injective_of_finite_perm hs hexch (h₁.sumMap injective_id)
    (h₂.sumMap injective_id)).comp
    (u := fun ξ : (A₁ ⊕ B₁) × (A₂ ⊕ B₂) → E =>
      ((fun a (p : Option B₁ × B₂) => ξ (Prod.map κ[a] Sum.inr p),
        fun b (p : B₁ × Option B₂) => ξ (Prod.map Sum.inr κ[b] p)),
        fun c : A₁ × A₂ => ξ (Sum.inl c.1, Sum.inl c.2))) (by fun_prop)
  have hκ₁ : ∀ a o, Sum.map ι₁ id (Option.elim o (Sum.inl a) Sum.inr : A₁ ⊕ B₁) = κ[ι₁ a] o :=
    fun a o => by cases o <;> rfl
  have hκ₂ : ∀ b o, Sum.map ι₂ id (Option.elim o (Sum.inl b) Sum.inr : A₂ ⊕ B₂) = κ[ι₂ b] o :=
    fun b o => by cases o <;> rfl
  simpa only [comp_def, Prod.map, hκ₁, hκ₂, Sum.map_inl, Sum.map_inr, id] using h

/-- **All pairs of a row and a column behave alike.** The row vertex array of `a`, the column vertex
array of `b` and the entry `(a, b)` have the same joint law as those of `a₀`, `b₀` and
`(a₀, b₀)`. -/
theorem identDistrib_rowColPair [IsFiniteMeasure P] (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm (A₁ ⊕ B₁)) (e₂ : Equiv.Perm (A₂ ⊕ B₂)), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite → IdentDistrib (fun ω p => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    (a a₀ : A₁) (b b₀ : A₂) :
    IdentDistrib (fun ω => ((S[a, ω], T[b, ω]), s (Sum.inl a, Sum.inl b) ω))
      (fun ω => ((S[a₀, ω], T[b₀, ω]), s (Sum.inl a₀, Sum.inl b₀) ω)) P P := by
  classical
  have h := (identDistrib_vertexData_comp_inj hs hexch (Equiv.swap a₀ a).injective
    (Equiv.swap b₀ b).injective).comp
    (u := fun x : ((A₁ → Option B₁ × B₂ → E) × (A₂ → B₁ × Option B₂ → E)) × (A₁ × A₂ → E) =>
      ((x.1.1 a₀, x.1.2 b₀), x.2 (a₀, b₀))) (by fun_prop)
  simpa only [comp_def, Equiv.swap_apply_left] using h

/-- The σ-algebra generated by all the vertex arrays is generated by the cells of their
sub-arrays. -/
theorem comap_rowColData :
    MeasurableSpace.comap (fun ω => (fun a => S[a, ω], fun b => T[b, ω])) inferInstance =
      ⨆ c ∈ (⋃ a, range (Prod.map κ[a] Sum.inr)) ∪ ⋃ b, range (Prod.map Sum.inr κ[b]),
        mE.comap (s c) := by
  refine (MeasurableSpace.comap_prodMk (fun ω a => S[a, ω]) (fun ω b => T[b, ω])).trans ?_
  rw [iSup_union, iSup_iUnion, iSup_iUnion, MeasurableSpace.comap_pi, MeasurableSpace.comap_pi]
  exact congrArg₂ _ (iSup_congr fun a => MeasurableSpace.comap_pi_range (Prod.map κ[a] Sum.inr) s)
    (iSup_congr fun b => MeasurableSpace.comap_pi_range (Prod.map Sum.inr κ[b]) s)

/-- **The cells revealed by the vertex arrays.**  For `a : A₁` and `b : A₂` the cell `(a, b)` is not
revealed by any vertex array, the other cells with row `a` or in `B₁` and column `b` or in `B₂` are
revealed by the row vertex array of `a` and the column vertex array of `b`, and a fortiori by all
the vertex arrays. -/
theorem cells_rowColData (a : A₁) (b : A₂) :
    (Sum.inl a, Sum.inl b) ∉ (⋃ a, range (Prod.map κ[a] (Sum.inr : B₂ → A₂ ⊕ B₂))) ∪
      ⋃ b, range (Prod.map (Sum.inr : B₁ → A₁ ⊕ B₁) κ[b]) ∧
    {c | c ≠ (Sum.inl a, Sum.inl b) ∧ c.1 ∈ insert (Sum.inl a) (range Sum.inr) ∧
        c.2 ∈ insert (Sum.inl b) (range Sum.inr)} ⊆
      range (Prod.map κ[a] (Sum.inr : B₂ → A₂ ⊕ B₂)) ∪
        range (Prod.map (Sum.inr : B₁ → A₁ ⊕ B₁) κ[b]) ∧
    range (Prod.map κ[a] (Sum.inr : B₂ → A₂ ⊕ B₂)) ∪
        range (Prod.map (Sum.inr : B₁ → A₁ ⊕ B₁) κ[b]) ⊆
      (⋃ a, range (Prod.map κ[a] Sum.inr)) ∪ ⋃ b, range (Prod.map Sum.inr κ[b]) := by
  refine ⟨by simp, ?_, union_subset_union (subset_iUnion (fun a => range (Prod.map κ[a] Sum.inr)) a)
    (subset_iUnion (fun b => range (Prod.map Sum.inr κ[b])) b)⟩
  rintro ⟨x | x, y | y⟩ ⟨hne, hx, hy⟩ <;> simp_all [Option.exists]

variable [Countable A₁] [Countable A₂] [Countable B₁] [Countable B₂] [Infinite B₁] [Infinite B₂]

/-- **The entry of a row and a column, given all the vertex arrays.**  The conditional law of the
entry `(a, b)` given all the vertex arrays depends only on the row vertex array of `a` and the
column vertex array of `b`, through the same kernel `ν` for every pair `(a, b)` (second half of the
analogue of Eq. (1.94)). -/
theorem condExp_rowColData_ae_eq_integral [IsFiniteMeasure P] [StandardBorelSpace E]
    [Nonempty E] (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm (A₁ ⊕ B₁)) (e₂ : Equiv.Perm (A₂ ⊕ B₂)), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite → IdentDistrib (fun ω p => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {ν : Kernel ((Option B₁ × B₂ → E) × (B₁ × Option B₂ → E)) E} {a₀ : A₁} {b₀ : A₂}
    (hν : ν = condDistrib (s (Sum.inl a₀, Sum.inl b₀)) (fun ω => (S[a₀, ω], T[b₀, ω])) P)
    (a : A₁) (b : A₂) {g : E → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    P[fun ω => g (s (Sum.inl a, Sum.inl b) ω) |
        MeasurableSpace.comap (fun ω => (fun a => S[a, ω], fun b => T[b, ω])) inferInstance] =ᵐ[P]
      fun ω => ∫ y, g y ∂ν (S[a, ω], T[b, ω]) := by
  have hint : Integrable (fun ω => g (s (Sum.inl a, Sum.inl b) ω)) P :=
    integrable_of_measurable_bound (hg.comp (hs _)) fun _ => hgb.choose_spec _
  obtain ⟨hn, hsub, hle⟩ := cells_rowColData (B₁ := B₁) (B₂ := B₂) a b
  have h₁ := (infinite_range_of_injective (Sum.inr_injective (α := A₁) (β := B₁))).mono
    (subset_insert (Sum.inl a) _)
  have h₂ := (infinite_range_of_injective (Sum.inr_injective (α := A₂) (β := B₂))).mono
    (subset_insert (Sum.inl b) _)
  rw [hν]
  refine condExp_ae_eq_integral_condDistrib_of_identDistrib (by fun_prop) (hs _).aemeasurable
    hg.stronglyMeasurable hint ?_ (identDistrib_rowColPair hs hexch a a₀ b b₀)
  have hσ : MeasurableSpace.comap (fun ω => (S[a, ω], T[b, ω])) inferInstance =
      ⨆ c ∈ range (Prod.map κ[a] Sum.inr) ∪ range (Prod.map Sum.inr κ[b]), mE.comap (s c) := by
    rw [iSup_union, ← MeasurableSpace.comap_pi_range, ← MeasurableSpace.comap_pi_range]
    exact MeasurableSpace.comap_prodMk _ _
  rw [hσ, comap_rowColData]
  exact (condExp_comp_ae_eq_condExp_compl_of_separately_exchangeable hs hexch h₁ h₂
    (mem_insert _ _) (mem_insert _ _) (hsub.trans hle) hn hg hint).trans
    (condExp_comp_ae_eq_condExp_compl_of_separately_exchangeable hs hexch h₁ h₂
      (mem_insert _ _) (mem_insert _ _) hsub (fun h => hn (hle h)) hg hint).symm

/-- **The analogue of Eq. (1.94) for the vertex arrays.**  Given all the row vertex arrays `S a` and
column vertex arrays `T b`, the entries on `A₁ × A₂` are independent, and the entry `(a, b)` has the
law `ν (S a, T b)`: the joint law of `((S, T), Q)`, where `Q` is the family of these entries, is
`P.map (S, T) ⊗ₘ K`, where `K (x, y)` is the product over the cells `(a, b)` of `ν (x a, y b)`. -/
theorem map_rowColData_eq_compProd [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm (A₁ ⊕ B₁)) (e₂ : Equiv.Perm (A₂ ⊕ B₂)), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite → IdentDistrib (fun ω p => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {ν : Kernel ((Option B₁ × B₂ → E) × (B₁ × Option B₂ → E)) E} {a₀ : A₁} {b₀ : A₂}
    (hν : ν = condDistrib (s (Sum.inl a₀, Sum.inl b₀)) (fun ω => (S[a₀, ω], T[b₀, ω])) P)
    (K : Kernel ((A₁ → Option B₁ × B₂ → E) × (A₂ → B₁ × Option B₂ → E)) (A₁ × A₂ → E))
    [IsMarkovKernel K] (hK : ∀ x, K x = Measure.infinitePi fun c => ν (x.1 c.1, x.2 c.2)) :
    P.map (fun ω => ((fun a => S[a, ω], fun b => T[b, ω]),
        fun c : A₁ × A₂ => s (Sum.inl c.1, Sum.inl c.2) ω)) =
      (P.map fun ω => (fun a => S[a, ω], fun b => T[b, ω])) ⊗ₘ K := by
  have : IsMarkovKernel ν := by rw [hν]; infer_instance
  refine map_prodMk_eq_compProd_infinitePi
    (fun c : A₁ × A₂ => ν.comap (fun x : (A₁ → Option B₁ × B₂ → E) × (A₂ → B₁ × Option B₂ → E) =>
      (x.1 c.1, x.2 c.2)) (by fun_prop)) K hK (by fun_prop) (fun c => hs _)
    (fun c g hg hgb => condExp_rowColData_ae_eq_integral hs hexch hν c.1 c.2 hg hgb)
    (fun t f hf hfb => ?_)
  rw [comap_rowColData]
  exact condExp_prod_comp_eq_prod_condExp_of_separately_exchangeable hs hexch t
    (fun c : A₁ × A₂ => (Sum.inl c.1, Sum.inl c.2))
    (Sum.inl_injective.prodMap Sum.inl_injective).injOn
    (fun c _ => (cells_rowColData c.1 c.2).1) (fun c _ => ⟨_, _,
      (infinite_range_of_injective Sum.inr_injective).mono (subset_insert _ _),
      (infinite_range_of_injective Sum.inr_injective).mono (subset_insert _ _),
      mem_insert _ _, mem_insert _ _,
      (cells_rowColData c.1 c.2).2.1.trans (cells_rowColData c.1 c.2).2.2⟩) f hf hfb

end VertexData

section Representation

/-- **The law of the vertex data from de Finetti's theorem.**  Let `(S a)` and `(T b)` be families
such that the family of pairs `(S k, T k)` is represented by `G (w, u_k)` (de Finetti) and such that
the sub-families `(S (f a))_a`, `(T (g b))_b` have the law of `((S a)_a, (T b)_b)`, where `f` and
`g` are injections with disjoint ranges.  Then `((S a)_a, (T b)_b)` has the law of
`((X (w, u_a))_a, (Y (w, v_b))_b)`, where `G = (X, Y)` and `w ∼ μ` and `u_a, v_b ∼ ν` are
independent: the row and column vertex variables are driven by independent noise, because the two
sub-families use disjoint sets of the i.i.d. variables. The laws are arbitrary, `ν` a probability
measure; the application uses uniform noise. -/
theorem map_rowColData_eq_coded {F₁ F₂ A α γ : Type*} [MeasurableSpace F₁] [MeasurableSpace F₂]
    [MeasurableSpace α] [MeasurableSpace γ] {S : A → Ω → F₁} {T : A → Ω → F₂} {μ : Measure α}
    {ν : Measure γ} [IsProbabilityMeasure ν] {G : α × γ → F₁ × F₂} (hG : Measurable G)
    {f g : A → A} (hf : Injective f) (hg : Injective g) (hfg : Disjoint (range f) (range g))
    (hinj : IdentDistrib (fun ω => (fun a => S (f a) ω, fun b => T (g b) ω))
      (fun ω => (fun a => S a ω, fun b => T b ω)) P P)
    (hid : IdentDistrib (fun ω k => (S k ω, T k ω)) (fun (p : α × (A → γ)) k => G (p.1, p.2 k))
      P (μ.prod (Measure.infinitePi fun _ : A => ν))) :
    IdentDistrib (fun ω => (fun a => S a ω, fun b => T b ω))
      (fun q : α × ((A → γ) × (A → γ)) =>
        (fun a => (G (q.1, q.2.1 a)).1, fun b => (G (q.1, q.2.2 b)).2)) P
      (μ.prod ((Measure.infinitePi fun _ : A => ν).prod (Measure.infinitePi fun _ : A => ν))) :=
  (hinj.symm.trans (hid.comp (u := fun z => (fun a => (z (f a)).1, fun b => (z (g b)).2))
    (by fun_prop))).trans (MeasurePreserving.identDistrib_comp
      ⟨by fun_prop, Measure.map_prod_infinitePi_pair_of_disjoint μ (fun _ => ν) hf hg hfg⟩
      (T := fun q : α × ((A → γ) × (A → γ)) =>
        (fun a => (G (q.1, q.2.1 a)).1, fun b => (G (q.1, q.2.2 b)).2)) (by fun_prop))

/-- **The converse of the Aldous–Hoover theorem for separately exchangeable arrays** [Panchenko,
2013, Eq. (1.77)]. The array `(l, l') ↦ τ (w, u_l, v_{l'}, x_{l, l'})`, with `w ∼ μ`, `u_l ∼ ν₁`,
`v_{l'} ∼ ν₂` and `x_{l, l'} ∼ ρ` all independent, keeps its law when its rows and its columns are
relabelled along injections `b₁` and `b₂`. For permutations `b₁` and `b₂` this says that the array
is separately exchangeable: relabelling the rows and columns relabels the noise `(u_l)`, `(v_{l'})`
and `(x_{l, l'})`, whose law is invariant
(`TauCeti.measurePreserving_infinitePi_comp_of_injective`). The row and column index types and the
four laws are arbitrary (`μ` s-finite, the others probability measures); Panchenko's statement is
the case of `ℕ` and uniform noise. -/
theorem identDistrib_aldousHoover_separately_comp_injective {α γ₁ γ₂ δ ι₁ ι₁' ι₂ ι₂' : Type*}
    [MeasurableSpace α] [MeasurableSpace γ₁] [MeasurableSpace γ₂] [MeasurableSpace δ]
    {μ : Measure α} [SFinite μ] {ν₁ : Measure γ₁} [IsProbabilityMeasure ν₁] {ν₂ : Measure γ₂}
    [IsProbabilityMeasure ν₂] {ρ : Measure δ} [IsProbabilityMeasure ρ] {τ : α × γ₁ × γ₂ × δ → E}
    (hτ : Measurable τ) {b₁ : ι₁' → ι₁} (hb₁ : Injective b₁) {b₂ : ι₂' → ι₂} (hb₂ : Injective b₂) :
    IdentDistrib
      (fun (η : (α × ((ι₁ → γ₁) × (ι₂ → γ₂))) × (ι₁ × ι₂ → δ)) (p : ι₁' × ι₂') =>
        τ (η.1.1, η.1.2.1 (b₁ p.1), η.1.2.2 (b₂ p.2), η.2 (b₁ p.1, b₂ p.2)))
      (fun (η : (α × ((ι₁' → γ₁) × (ι₂' → γ₂))) × (ι₁' × ι₂' → δ)) (p : ι₁' × ι₂') =>
        τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p))
      ((μ.prod ((Measure.infinitePi fun _ : ι₁ => ν₁).prod
        (Measure.infinitePi fun _ : ι₂ => ν₂))).prod (Measure.infinitePi fun _ : ι₁ × ι₂ => ρ))
      ((μ.prod ((Measure.infinitePi fun _ : ι₁' => ν₁).prod
        (Measure.infinitePi fun _ : ι₂' => ν₂))).prod
        (Measure.infinitePi fun _ : ι₁' × ι₂' => ρ)) :=
  (((MeasurePreserving.id μ).prod
    ((TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν₁) hb₁).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν₂) hb₂))).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ρ)
      (hb₁.prodMap hb₂))).identDistrib_comp
    (T := fun (η : (α × ((ι₁' → γ₁) × (ι₂' → γ₂))) × (ι₁' × ι₂' → δ)) (p : ι₁' × ι₂') =>
      τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) (by fun_prop)

/-- The Aldous–Hoover representation of the sub-array on `ℕ × ℕ` of a separately exchangeable array
with rows `ℕ ⊕ B₁` and columns `ℕ ⊕ B₂`, for countably infinite `B₁` and `B₂`;
`exists_aldousHoover_representation_separately` is the statement for a whole array.

The proof follows the book.  The pairs `(S_k, T_k)` of the row vertex array and the column vertex
array of `k : ℕ` form an exchangeable sequence, hence are coded by de Finetti's theorem.  Along two
disjoint sets of indices the rows and the columns use disjoint sets of the i.i.d. variables
(`map_rowColData_eq_coded`); this is what makes the row noise `(u_a)` and the column noise `(v_b)`
independent.  Given all the vertex arrays, the entries on `ℕ × ℕ` are conditionally independent with
a law depending only on the two adjacent vertex arrays (`map_rowColData_eq_compProd`), and the
kernel is coded by a uniform variable. -/
private theorem exists_aldousHoover_representation_separately_inl [IsProbabilityMeasure P]
    [StandardBorelSpace E] [Nonempty E] {B₁ B₂ : Type*} [Countable B₁] [Countable B₂]
    [Infinite B₁] [Infinite B₂] {s : (ℕ ⊕ B₁) × (ℕ ⊕ B₂) → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm (ℕ ⊕ B₁)) (e₂ : Equiv.Perm (ℕ ⊕ B₂)), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω p => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P) :
    ∃ τ : I × I × I × I → E, Measurable τ ∧
      IdentDistrib (fun ω (p : ℕ × ℕ) => s (Sum.inl p.1, Sum.inl p.2) ω)
        (fun (η : (I × ((ℕ → I) × (ℕ → I))) × (ℕ × ℕ → I)) (p : ℕ × ℕ) =>
          τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) P
        (((volume : Measure I).prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
          (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => (volume : Measure I))) := by
  -- the vertex arrays, and de Finetti's theorem for the sequence of pairs
  let S : ℕ → Ω → Option B₁ × B₂ → E := fun a ω p =>
    s (Prod.map (fun o => Option.elim o (Sum.inl a) Sum.inr) Sum.inr p) ω
  let T : ℕ → Ω → B₁ × Option B₂ → E := fun b ω p =>
    s (Prod.map Sum.inr (fun o => Option.elim o (Sum.inl b) Sum.inr) p) ω
  have hSm : ∀ a, Measurable (S a) := fun a => measurable_pi_iff.2 fun p => hs _
  have hTm : ∀ b, Measurable (T b) := fun b => measurable_pi_iff.2 fun p => hs _
  have hinj : ∀ {ι₁ ι₂ : ℕ → ℕ}, Injective ι₁ → Injective ι₂ →
      IdentDistrib (fun ω => (fun a => S (ι₁ a) ω, fun b => T (ι₂ b) ω))
        (fun ω => (fun a => S a ω, fun b => T b ω)) P P := fun h₁ h₂ =>
    (identDistrib_vertexData_comp_inj hs hexch h₁ h₂).comp measurable_fst
  obtain ⟨G, hG, hid⟩ := exists_de_finetti_representation (s := fun k ω => (S k ω, T k ω))
    (fun k => (hSm k).prodMk (hTm k)) fun e _ => (hinj e.injective e.injective).comp
      (u := fun x : (ℕ → Option B₁ × B₂ → E) × (ℕ → B₁ × Option B₂ → E) =>
        fun k => (x.1 k, x.2 k)) (by fun_prop)
  -- the kernel `ν` of an entry given the two adjacent vertex arrays, and its uniform coding `H`
  obtain ⟨ν, hν⟩ : ∃ ν, ν = condDistrib (s (Sum.inl 0, Sum.inl 0)) (fun ω => (S 0 ω, T 0 ω)) P :=
    ⟨_, rfl⟩
  have : IsMarkovKernel ν := by rw [hν]; infer_instance
  obtain ⟨H, hHm, hHν⟩ := Kernel.exists_measurable_map_eq_unitInterval ν
  obtain ⟨K, _, hK⟩ := exists_kernel_infinitePi
    (ν := fun (c : ℕ × ℕ) (x : (ℕ → Option B₁ × B₂ → E) × (ℕ → B₁ × Option B₂ → E)) =>
      ν (x.1 c.1, x.2 c.2)) fun c => by fun_prop
  -- the vertex arrays with independent row and column noise
  let e := Equiv.natSumNatEquivNat
  have hΛ := map_rowColData_eq_coded hG (e.injective.comp Sum.inl_injective)
    (e.injective.comp Sum.inr_injective)
    (by rw [range_comp, range_comp, disjoint_image_iff e.injective]
        exact isCompl_range_inl_range_inr.disjoint)
    (hinj (e.injective.comp Sum.inl_injective) (e.injective.comp Sum.inr_injective)) hid
  -- the vertex arrays and the entries, and their coded versions, have the same law
  let τ : I × I × I × I → E := fun p => H ((G (p.1, p.2.1)).1, (G (p.1, p.2.2.1)).2) p.2.2.2
  have hτ : Measurable τ := by fun_prop
  have hcoded := map_codedCells_eq_compProd (μ := (volume : Measure I).prod
      ((Measure.infinitePi fun _ => volume).prod (Measure.infinitePi fun _ => volume)))
    (ν := (volume : Measure I))
    (fun q : I × ((ℕ → I) × (ℕ → I)) =>
      (fun a => (G (q.1, q.2.1 a)).1, fun b => (G (q.1, q.2.2 b)).2)) (by fun_prop)
    (fun (c : ℕ × ℕ) r => τ (r.1.1, r.1.2.1 c.1, r.1.2.2 c.2, r.2)) (fun c => by fun_prop) K
    (Filter.Eventually.of_forall fun q => by rw [hK]; simp only [τ, hHν])
  have hjoint := (map_rowColData_eq_compProd hs hexch hν K hK).trans
    ((congrArg (· ⊗ₘ K) hΛ.map_eq).trans hcoded.symm)
  exact ⟨τ, hτ, IdentDistrib.comp ⟨by fun_prop, by fun_prop, hjoint⟩ measurable_snd⟩

/-- **Aldous–Hoover representation of separately exchangeable arrays** [Panchenko, 2013,
Theorem 1.4, Eq. (1.77)].  A separately exchangeable array with values in a standard Borel space
is, in law, `τ (w, u_l, v_{l'}, x_{l, l'})` for a measurable `τ`, where `w`, `(u_l)`, `(v_{l'})`,
`(x_{l, l'})` are independent and uniform on `[0, 1]`.

The rows and the columns are indexed by any two infinite types `T₁` and `T₂`; the book has
`T₁ = T₂ = ℕ`. Choose two disjoint copies of `ℕ` inside `T₁` and two inside `T₂`, and condition on
the entries that involve a row or a column of the second copies. The representation of the array on
the first copies represents the whole array, because both laws are invariant under permutations
that move given finite sets of rows and columns into these copies
(`ProbabilityTheory.identDistrib_of_identDistrib_comp`). -/
theorem exists_aldousHoover_representation_separately [IsProbabilityMeasure P]
    [StandardBorelSpace E] [Nonempty E] {T₁ T₂ : Type*} [Infinite T₁] [Infinite T₂]
    {s : T₁ × T₂ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P) :
    ∃ τ : I × I × I × I → E, Measurable τ ∧
      IdentDistrib (fun ω (p : T₁ × T₂) => s p ω)
        (fun (η : (I × ((T₁ → I) × (T₂ → I))) × (T₁ × T₂ → I)) (p : T₁ × T₂) =>
          τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) P
        (((volume : Measure I).prod ((Measure.infinitePi fun _ : T₁ => (volume : Measure I)).prod
          (Measure.infinitePi fun _ : T₂ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : T₁ × T₂ => (volume : Measure I))) := by
  classical
  let a₁ : ℕ ⊕ ℕ ↪ T₁ := Equiv.natSumNatEquivNat.toEmbedding.trans (Infinite.natEmbedding T₁)
  let a₂ : ℕ ⊕ ℕ ↪ T₂ := Equiv.natSumNatEquivNat.toEmbedding.trans (Infinite.natEmbedding T₂)
  have ha₁ : Injective (a₁ ∘ Sum.inl) := a₁.injective.comp Sum.inl_injective
  have ha₂ : Injective (a₂ ∘ Sum.inl) := a₂.injective.comp Sum.inl_injective
  obtain ⟨τ, hτ, hid⟩ := exists_aldousHoover_representation_separately_inl
    (s := fun p => s (a₁ p.1, a₂ p.2)) (fun _ => hs _) fun e₁ e₂ _ _ => by
      obtain ⟨e₁', h₁⟩ := a₁.injective.exists_perm_comp_eq e₁
      obtain ⟨e₂', h₂⟩ := a₂.injective.exists_perm_comp_eq e₂
      have h := (identDistrib_prodMap_injective_of_finite_perm hs hexch e₁'.injective
        e₂'.injective).comp (u := fun (x : T₁ × T₂ → E) (p : (ℕ ⊕ ℕ) × (ℕ ⊕ ℕ)) =>
          x (a₁ p.1, a₂ p.2)) (by fun_prop)
      simpa only [comp_def, h₁, h₂] using h
  refine ⟨τ, hτ, identDistrib_of_identDistrib_comp
    (A := fun p : ℕ × ℕ => (a₁ (Sum.inl p.1), a₂ (Sum.inl p.2))) hs (fun p => by fun_prop)
    (hid.trans (identDistrib_aldousHoover_separately_comp_injective hτ ha₁ ha₂).symm) fun J => ?_⟩
  obtain ⟨e₁, he₁, hJ₁⟩ := (infinite_range_of_injective ha₁).exists_perm_finite_mapsTo
    (J.image Prod.fst)
  obtain ⟨e₂, he₂, hJ₂⟩ := (infinite_range_of_injective ha₂).exists_perm_finite_mapsTo
    (J.image Prod.snd)
  refine ⟨fun p => (e₁ p.1, e₂ p.2), fun p hp => ?_, hexch e₁ e₂ he₁ he₂,
    identDistrib_aldousHoover_separately_comp_injective hτ e₁.injective e₂.injective⟩
  obtain ⟨m, hm⟩ := hJ₁ p.1 (Finset.mem_image_of_mem _ hp)
  obtain ⟨n, hn⟩ := hJ₂ p.2 (Finset.mem_image_of_mem _ hp)
  exact ⟨(m, n), Prod.ext hm hn⟩

end Representation

end ProbabilityTheory
