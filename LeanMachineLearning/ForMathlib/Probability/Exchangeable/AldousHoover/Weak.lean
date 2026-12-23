/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Data.Sym.Sym2
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DeFinetti
import TauCeti.Probability.ProductMeasure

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
* `ProbabilityTheory.condExp_vertexData_ae_eq_integral`,
  `ProbabilityTheory.map_vertexData_eq_compProd`: for an array with vertex set `A ⊕ B`, the entries
  on the pairs of elements of `A` are conditionally independent given the vertex arrays, with a law
  `ν (S a, S b)` of an entry that depends only on the two adjacent vertex arrays.
* `ProbabilityTheory.map_codedArray_eq_compProd`: the coded array has the same joint law with the
  vertex data.
* `ProbabilityTheory.exists_aldousHoover_representation`: Theorem 1.5.
* `ProbabilityTheory.identDistrib_aldousHoover_comp_injective`: the converse (the representation
  is weakly exchangeable).

## Implementation notes

* The vertices are split into two infinite sets: the representation is proved for the sub-array on
  `A`, and the vertices in `B` carry the information on which one conditions. The book takes the odd
  and the even numbers. Here the vertex set is the sum type `A ⊕ B`, which needs no arithmetic.
* The vertex array of `a : A` in Eq. (1.91) is the sub-array on the vertices `a` and `B`. It is
  indexed by `Sym2 (Option B)`, where `none` stands for `a`. The local notations `κ[a]` and
  `S[a, ω]` denote the vertex map `Option B → A ⊕ B` and the vertex array.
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

section VertexData

variable {A B : Type*} {s : Sym2 (A ⊕ B) → Ω → E}

/-- The vertices of the sub-array of `a`: `none` is sent to `a`, and `some b` to `b`. -/
local notation "κ[" a "]" => fun o : Option B => Option.elim o (Sum.inl a : A ⊕ B) Sum.inr

/-- The vertex array of `a` in Eq. (1.91): the entries on the cells spanned by `a` and `B`. -/
local notation "S[" a ", " ω "]" => fun c : Sym2 (Option B) => s (Sym2.map κ[a] c) ω

/-- **Exchangeability of the vertex data.**  Let the vertices of a weakly exchangeable array be the
elements of `A` and of `B`.  The vertex array of `a : A` consists of the entries on the cells
spanned by `a` and `B` (Eq. (1.91)).  Re-indexing `A` by an injection `π` re-indexes the vertex
arrays and the entries on the pairs of elements of `A` accordingly, without changing their joint
law. -/
theorem identDistrib_vertexData_sym2_comp_injective [IsFiniteMeasure P]
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm (A ⊕ B), {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {π : A → A} (hπ : Injective π) :
    IdentDistrib (fun ω => (fun a => S[π a, ω], fun c => s (Sym2.map Sum.inl (Sym2.map π c)) ω))
      (fun ω => (fun a => S[a, ω], fun c => s (Sym2.map Sum.inl c) ω)) P P := by
  have h := (identDistrib_sym2_map_injective_of_finite_perm hs hexch
    (ι := Sum.map π id) (hπ.sumMap injective_id)).comp
    (u := fun ξ : Sym2 (A ⊕ B) → E => (fun a c => ξ (Sym2.map κ[a] c),
      fun c => ξ (Sym2.map Sum.inl c))) (by fun_prop)
  have hκ : ∀ a, (fun o => Sum.map π id (κ[a] o)) = κ[π a] := fun a =>
    funext fun o => by cases o <;> rfl
  simp only [comp_def, Sym2.map_map, hκ, Sum.map_inl] at h ⊢
  exact h

/-- **All pairs of vertex arrays behave alike.** For `a ≠ b` and `a₀ ≠ b₀`, the vertex arrays of `a`
and `b` together with the entry `{a, b}` have the same law as the vertex arrays of `a₀` and `b₀`
together with the entry `{a₀, b₀}`. -/
theorem identDistrib_vertexPair [IsFiniteMeasure P] (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm (A ⊕ B), {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {a b a₀ b₀ : A} (hab : a ≠ b) (h₀ : a₀ ≠ b₀) :
    IdentDistrib (fun ω => ((S[a, ω], S[b, ω]), s s(Sum.inl a, Sum.inl b) ω))
      (fun ω => ((S[a₀, ω], S[b₀, ω]), s s(Sum.inl a₀, Sum.inl b₀) ω)) P P := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair ![a₀, b₀] ![a, b]
    (Matrix.injective_pair_iff_ne.2 h₀) (Matrix.injective_pair_iff_ne.2 hab)
  have hπ0 : π a₀ = a := hπ 0
  have hπ1 : π b₀ = b := hπ 1
  have h := (identDistrib_vertexData_sym2_comp_injective hs hexch π.injective).comp
    (u := fun p : (A → Sym2 (Option B) → E) × (Sym2 A → E) => ((p.1 a₀, p.1 b₀), p.2 s(a₀, b₀)))
    (by fun_prop)
  simpa only [comp_def, Sym2.map_mk, hπ0, hπ1] using h

/-- A cell `{x, y}` lies in the image of `Sym2.map f` iff both its vertices lie in the range
of `f`. -/
theorem mk_mem_range_map {α β : Type*} {f : α → β} {x y : β} :
    s(x, y) ∈ range (Sym2.map f) ↔ x ∈ range f ∧ y ∈ range f := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨⟨n, hn⟩, ⟨n', hn'⟩⟩ => ⟨s(n, n'), by simp [Sym2.map_mk, hn, hn']⟩⟩
  induction c using Sym2.ind with
  | mk n n' =>
    rcases Sym2.eq_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨n, h1⟩, ⟨n', h2⟩⟩
    · exact ⟨⟨n', h2⟩, ⟨n, h1⟩⟩

/-- An orientation of an off-diagonal cell has distinct endpoints. -/
lemma ne_of_mk_eq {α : Type*} {c : Sym2 α} (hc : ¬ c.IsDiag) {p : α × α} (hp : s(p.1, p.2) = c) :
    p.1 ≠ p.2 := fun h => hc (by rw [← hp, h]; exact Sym2.mk_isDiag_iff.2 rfl)

/-- The σ-algebra of all the vertex arrays is generated by the cells of their sub-arrays. -/
theorem comap_vertexData_iSup :
    MeasurableSpace.pi.comap (fun ω a => S[a, ω]) =
      ⨆ c ∈ ⋃ a, range (Sym2.map κ[a]), mE.comap (s c) := by
  rw [MeasurableSpace.comap_pi, iSup_iUnion]
  exact iSup_congr fun a => MeasurableSpace.comap_pi_range (Sym2.map κ[a]) s

/-- **The cells revealed by the vertex arrays.**  For distinct `a, b : A` the cell `{a, b}` is not
revealed by any vertex array, while all the other cells spanned by `a`, `b` and `B` are revealed by
the vertex arrays of `a` and `b`, and a fortiori by all the vertex arrays. -/
theorem cells_vertexData {a b : A} (hab : a ≠ b) :
    s(Sum.inl a, Sum.inl b) ∉ ⋃ a', range (Sym2.map κ[a']) ∧
    {c | c ≠ s(Sum.inl a, Sum.inl b) ∧ ∀ v ∈ c, v ∈ range Sum.inr ∪ {Sum.inl a, Sum.inl b}} ⊆
      range (Sym2.map κ[a]) ∪ range (Sym2.map κ[b]) ∧
    range (Sym2.map κ[a]) ∪ range (Sym2.map κ[b]) ⊆ ⋃ a', range (Sym2.map κ[a']) := by
  have hr : ∀ a', range κ[a'] = insert (Sum.inl a') (range Sum.inr) := fun a' => by
    ext x; simp [Option.exists, eq_comm]
  refine ⟨?_, ?_, union_subset (subset_iUnion (fun a' => range (Sym2.map κ[a'])) a)
    (subset_iUnion (fun a' => range (Sym2.map κ[a'])) b)⟩
  · simp only [mem_iUnion, mk_mem_range_map, hr, not_exists]
    rintro a' ⟨h1, h2⟩
    simp_all
  · intro c ⟨hct, hcv⟩
    induction c using Sym2.ind with
    | mk x y =>
      have hx := hcv x (Sym2.mem_mk_left x y)
      have hy := hcv y (Sym2.mem_mk_right x y)
      simp only [mem_union, mk_mem_range_map, hr]
      rcases x with x | x <;> rcases y with y | y <;> simp_all; grind

variable [Countable A] [Countable B] [Infinite B]

/-- **The entry of a pair of vertices, given all the vertex arrays.**  For distinct `a, b : A`, the
conditional law of the entry `{a, b}` given all the vertex arrays depends only on the vertex arrays
of `a` and `b`, through the same kernel `ν` for every pair (second half of Eq. (1.94)). -/
theorem condExp_vertexData_ae_eq_integral [IsFiniteMeasure P] [StandardBorelSpace E]
    [Nonempty E] (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm (A ⊕ B), {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {ν : Kernel ((Sym2 (Option B) → E) × (Sym2 (Option B) → E)) E} {a₀ b₀ : A} (h₀ : a₀ ≠ b₀)
    (hν : ν = condDistrib (s s(Sum.inl a₀, Sum.inl b₀)) (fun ω => (S[a₀, ω], S[b₀, ω])) P)
    {a b : A} (hab : a ≠ b) {g : E → ℝ} (hg : Measurable g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    P[fun ω => g (s s(Sum.inl a, Sum.inl b) ω) |
        MeasurableSpace.pi.comap fun ω a => S[a, ω]] =ᵐ[P]
      fun ω => ∫ y, g y ∂ν (S[a, ω], S[b, ω]) := by
  have hint : Integrable (fun ω => g (s s(Sum.inl a, Sum.inl b) ω)) P :=
    integrable_of_measurable_bound (hg.comp (hs _)) fun _ => hgb.choose_spec _
  obtain ⟨hn, hsub, hle⟩ := cells_vertexData (B := B) hab
  have hV : (range Sum.inr ∪ {Sum.inl a, Sum.inl b} : Set (A ⊕ B)).Infinite :=
    (infinite_range_of_injective Sum.inr_injective).mono subset_union_left
  have hv : ∀ v ∈ s(Sum.inl a, Sum.inl b), v ∈ (range Sum.inr ∪ {Sum.inl a, Sum.inl b} :
      Set (A ⊕ B)) := by simp
  rw [hν]
  refine condExp_ae_eq_integral_condDistrib_of_identDistrib (by fun_prop) (hs _).aemeasurable
    hg.stronglyMeasurable hint ?_ (identDistrib_vertexPair hs hexch hab h₀)
  have hσ : MeasurableSpace.comap (fun ω => (S[a, ω], S[b, ω])) Prod.instMeasurableSpace =
      ⨆ c ∈ range (Sym2.map κ[a]) ∪ range (Sym2.map κ[b]), mE.comap (s c) := by
    rw [iSup_union, ← MeasurableSpace.comap_pi_range, ← MeasurableSpace.comap_pi_range]
    exact MeasurableSpace.comap_prodMk _ _
  rw [hσ, comap_vertexData_iSup]
  exact (condExp_comp_ae_eq_condExp_compl_of_weakly_exchangeable hs hexch hV hv (hsub.trans hle)
    hn hg hint).trans (condExp_comp_ae_eq_condExp_compl_of_weakly_exchangeable hs hexch hV hv hsub
      (fun h => hn (hle h)) hg hint).symm

/-- **Eq. (1.94) for the vertex arrays.**  Given the vertex arrays `S a` of all `a : A`, the entries
on the pairs of distinct elements of `A` are independent, and the entry of the pair `{a, b}` has the
law `ν (S a, S b)`: the joint law of the vertex arrays and these entries is `P.map S ⊗ₘ K`, where
`K x` is the product over the off-diagonal cells `c = {a, b}` of `ν (x a, x b)`.  (Here
`ori c = (a, b)` is an arbitrary orientation of the cell `c`.) -/
theorem map_vertexData_eq_compProd [IsProbabilityMeasure P] [StandardBorelSpace E] [Nonempty E]
    (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm (A ⊕ B), {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P)
    {ν : Kernel ((Sym2 (Option B) → E) × (Sym2 (Option B) → E)) E} {a₀ b₀ : A} (h₀ : a₀ ≠ b₀)
    (hν : ν = condDistrib (s s(Sum.inl a₀, Sum.inl b₀)) (fun ω => (S[a₀, ω], S[b₀, ω])) P)
    (ori : {c : Sym2 A // ¬ c.IsDiag} → A × A) (hori : ∀ c, s((ori c).1, (ori c).2) = c.val)
    (K : Kernel (A → Sym2 (Option B) → E) ({c : Sym2 A // ¬ c.IsDiag} → E)) [IsMarkovKernel K]
    (hK : ∀ x, K x = Measure.infinitePi fun c => ν (x (ori c).1, x (ori c).2)) :
    P.map (fun ω => (fun a => S[a, ω],
        fun c : {c : Sym2 A // ¬ c.IsDiag} => s (Sym2.map Sum.inl c.val) ω)) =
      (P.map fun ω a => S[a, ω]) ⊗ₘ K := by
  have : IsMarkovKernel ν := by rw [hν]; infer_instance
  have hne : ∀ c : {c : Sym2 A // ¬ c.IsDiag}, (ori c).1 ≠ (ori c).2 := fun c =>
    ne_of_mk_eq c.property (hori c)
  have hl : ∀ c : {c : Sym2 A // ¬ c.IsDiag},
      (Sym2.map Sum.inl c.val : Sym2 (A ⊕ B)) = s(Sum.inl (ori c).1, Sum.inl (ori c).2) :=
    fun c => by rw [← hori c]; rfl
  refine map_prodMk_eq_compProd_infinitePi
    (fun c => ν.comap (fun x : A → Sym2 (Option B) → E => (x (ori c).1, x (ori c).2))
      (by fun_prop)) K hK (by fun_prop) (fun c => hs _) (fun c g hg hgb => ?_)
    (fun t f hf hfb => ?_)
  · rw [hl c]
    exact condExp_vertexData_ae_eq_integral hs hexch h₀ hν (hne c) hg hgb
  · rw [comap_vertexData_iSup]
    refine condExp_prod_comp_eq_prod_condExp_of_weakly_exchangeable hs hexch t
      (fun i => Sym2.map Sum.inl i.val) (fun i _ j _ h => Subtype.ext
        (Sym2.map.injective Sum.inl_injective h)) (fun i _ => ?_) (fun i _ => ?_) f hf hfb
    · rw [hl i]
      exact (cells_vertexData (hne i)).1
    · rw [hl i]
      exact ⟨_, (infinite_range_of_injective Sum.inr_injective).mono subset_union_left, by simp,
        (cells_vertexData (hne i)).2.1.trans (cells_vertexData (hne i)).2.2⟩

end VertexData

section Coding

variable {V D F : Type*} [MeasurableSpace V] [MeasurableSpace F]

/-- **Coded cells given the vertex data.**  Let `Θ q` be the vertex data attached to a parameter
`q ~ μ`, and let the cells `c` be coded by i.i.d. noise `y_c ~ ν`, independent of `q`, through
`g c (q, y_c)`.  If, for almost every `q`, the law of the cell `c` coded from `y` is the `c`-th
coordinate law of a Markov kernel `K (Θ q)` (the product over `c` of these laws), then the vertex
data and the coded cells have the joint law `μ.map Θ ⊗ₘ K`. -/
theorem map_codedCells_eq_compProd {α γ Ξ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace Ξ] {μ : Measure α} [SFinite μ] {ν : Measure γ}
    [IsProbabilityMeasure ν] (Θ : α → Ξ) (hΘ : Measurable Θ) (g : D → α × γ → F)
    (hg : ∀ c, Measurable (g c)) (K : Kernel Ξ (D → F)) [IsMarkovKernel K]
    (hae : ∀ᵐ q ∂μ, Measure.infinitePi (fun c => ν.map fun y => g c (q, y)) = K (Θ q)) :
    (μ.prod (Measure.infinitePi fun _ : D => ν)).map
      (fun r => (Θ r.1, fun c => g c (r.1, r.2 c))) = μ.map Θ ⊗ₘ K := by
  obtain ⟨K', _, hK'⟩ := exists_kernel_infinitePi (ι := D)
    (ν := fun c q => ν.map fun y => g c (q, y)) fun c => Measure.measurable_map_curry (hg c) _
  have h1 := Measure.map_prod_infinitePi_eq_compProd (μ := μ) (ν := ν) (g := g) hg K' hK'
  have h2 : μ ⊗ₘ K' = μ ⊗ₘ K.comap Θ hΘ := Measure.compProd_congr
    (hae.mono fun q hq => (hK' q).trans hq)
  rw [← Measure.map_compProd_comap μ K hΘ, ← h2, ← h1, Measure.map_map (by fun_prop)
    (by fun_prop)]
  rfl

/-- **The coded array has the law prescribed by the kernel.**  Let `X : I × I → V` code the vertex
data, `ν` be a Markov kernel from pairs of vertex data to the entries, `H` code `ν` by a uniform
variable, and `f(w, u₁, u₂, y)` be `H (X(w,u₁), X(w,u₂), y)` for `u₁ ≤ u₂` and the same with
the arguments swapped otherwise.  If `ν` is symmetric in law-almost every pair, then the vertex
data `(X(w, u_a))_a`, together with the entries `f(w, u_a, u_b, y_c)` at the cells `c = {a, b}`
(`y_c` i.i.d. uniform), have the joint law `μ ⊗ₘ K`, where `μ` is the law of the vertex data and
`K x` is the product over the cells of `ν (x a, x b)`. -/
theorem map_codedArray_eq_compProd [Countable D] {A : Type*} (X : I × I → V) (hX : Measurable X)
    (ν : Kernel (V × V) F) (H : (V × V) × I → F)
    (hHν : ∀ p, (volume : Measure I).map (fun y => H (p, y)) = ν p)
    (f : I × I × I × I → F) (hfm : Measurable f)
    (hf : ∀ w u₁ u₂ y, f (w, u₁, u₂, y) =
      if u₁ ≤ u₂ then H ((X (w, u₁), X (w, u₂)), y) else H ((X (w, u₂), X (w, u₁)), y))
    (ori : D → A × A) (hne : ∀ c, (ori c).1 ≠ (ori c).2)
    (hsymm : ∀ a b, a ≠ b → ∀ᵐ q ∂(volume : Measure I).prod
      (Measure.infinitePi fun _ : A => (volume : Measure I)),
      ν (X (q.1, q.2 b), X (q.1, q.2 a)) = ν (X (q.1, q.2 a), X (q.1, q.2 b)))
    (K : Kernel (A → V) (D → F)) [IsMarkovKernel K]
    (hK : ∀ x, K x = Measure.infinitePi fun c => ν (x (ori c).1, x (ori c).2)) :
    (((volume : Measure I).prod (Measure.infinitePi fun _ : A => (volume : Measure I))).prod
      (Measure.infinitePi fun _ : D => (volume : Measure I))).map
      (fun r => (fun a => X (r.1.1, r.1.2 a), fun c => f (r.1.1, r.1.2 (ori c).1,
        r.1.2 (ori c).2, r.2 c))) =
    (((volume : Measure I).prod (Measure.infinitePi fun _ : A => (volume : Measure I))).map
      fun q a => X (q.1, q.2 a)) ⊗ₘ K := by
  set Q0 := (volume : Measure I).prod (Measure.infinitePi fun _ : A => (volume : Measure I))
    with hQ0
  set Xh : I × (A → I) → A → V := fun q a => X (q.1, q.2 a) with hXh
  have hXh_m : Measurable Xh := Measure.measurable_pi_curry hX
  set g : D → (I × (A → I)) × I → F := fun c r =>
    f (r.1.1, r.1.2 (ori c).1, r.1.2 (ori c).2, r.2) with hg
  have hgm : ∀ c, Measurable (g c) := fun c => hfm.comp (by fun_prop)
  refine map_codedCells_eq_compProd Xh hXh_m g hgm K ?_
  have : ∀ c : D, ∀ᵐ q ∂Q0, (volume : Measure I).map (fun y => g c (q, y)) =
      ν (Xh q (ori c).1, Xh q (ori c).2) := fun c => by
    filter_upwards [hsymm _ _ (hne c)] with q hq
    by_cases hle : q.2 (ori c).1 ≤ q.2 (ori c).2
    · simp only [hg, hf, hle, ↓reduceIte, hXh]
      exact hHν _
    · simp only [hg, hf, hle, ↓reduceIte, hXh]
      rw [hHν, hq]
  filter_upwards [ae_all_iff.2 this] with q hq
  rw [hK]
  exact congrArg Measure.infinitePi (funext hq)

end Coding

section Representation

/-- **The converse of the Aldous–Hoover theorem.**  The array
`(l, l') ↦ if l = l' then g (w, u_l) else f (w, u_l, u_{l'}, x_{l, l'})`, with `w ∼ μ`, `u_l ∼ ν`
and `x_c ∼ ρ` all independent, keeps its law when its vertices are relabelled along an injection
`b : ι' → ι`. For a permutation `b` of `ι` this says that the array is weakly exchangeable:
relabelling the vertices relabels the noise `(u_l)` and `(x_c)`, whose law is invariant
(`TauCeti.measurePreserving_infinitePi_comp_of_injective`). The vertex types and the three laws are
arbitrary (`μ` s-finite, `ν` and `ρ` probability measures), and `f` need not be symmetric;
Panchenko's statement is the case of `ℕ` and uniform noise. -/
theorem identDistrib_aldousHoover_comp_injective {α γ δ ι ι' : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace δ] [DecidableEq ι] [DecidableEq ι'] {μ : Measure α}
    [SFinite μ] {ν : Measure γ} [IsProbabilityMeasure ν] {ρ : Measure δ} [IsProbabilityMeasure ρ]
    {g : α × γ → E} {f : α × γ × γ × δ → E} (hg : Measurable g) (hf : Measurable f)
    {b : ι' → ι} (hb : Injective b) :
    IdentDistrib
      (fun (η : (α × (ι → γ)) × (Sym2 ι → δ)) (p : ι' × ι') =>
        if b p.1 = b p.2 then g (η.1.1, η.1.2 (b p.1))
        else f (η.1.1, η.1.2 (b p.1), η.1.2 (b p.2), η.2 s(b p.1, b p.2)))
      (fun (η : (α × (ι' → γ)) × (Sym2 ι' → δ)) (p : ι' × ι') =>
        if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
        else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2)))
      ((μ.prod (Measure.infinitePi fun _ : ι => ν)).prod (Measure.infinitePi fun _ : Sym2 ι => ρ))
      ((μ.prod (Measure.infinitePi fun _ : ι' => ν)).prod
        (Measure.infinitePi fun _ : Sym2 ι' => ρ)) := by
  simp only [hb.eq_iff]
  exact (((MeasurePreserving.id μ).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν) hb)).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ρ)
      (Sym2.map.injective hb))).identDistrib_comp
    (T := fun (η : (α × (ι' → γ)) × (Sym2 ι' → δ)) (p : ι' × ι') =>
      if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
      else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2)))
    (measurable_pi_iff.2 fun p => by split_ifs <;> fun_prop)

/-- The Aldous–Hoover representation of the sub-array on `A` of a weakly exchangeable array with
vertex set `A ⊕ B`, for countably infinite `A` and `B`; `exists_aldousHoover_representation` is the
statement for a whole array.

The proof follows the book.  The vertex arrays of the elements of `A` are exchangeable, hence coded
by de Finetti's theorem (`ProbabilityTheory.exists_de_finetti_representation`).  Given them, the
entries on the pairs of elements of `A` are conditionally independent (Eq. (1.94), from Lemma 1.6)
with a law `ν` depending only on the two adjacent vertex arrays; coding `ν` by a uniform variable
gives `f`, which is made symmetric by ordering the two vertex variables. -/
private theorem exists_aldousHoover_representation_inl [IsProbabilityMeasure P]
    [StandardBorelSpace E] [Nonempty E] {A B : Type*} [Countable A] [Countable B] [Infinite A]
    [Infinite B] [DecidableEq A] {s : Sym2 (A ⊕ B) → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : Equiv.Perm (A ⊕ B), {v | e v ≠ v}.Finite →
      IdentDistrib (fun ω c => s (Sym2.map e c) ω) (fun ω c => s c ω) P P) :
    ∃ (g : I × I → E) (f : I × I × I × I → E), Measurable g ∧ Measurable f ∧
      (∀ w u₁ u₂ y, f (w, u₁, u₂, y) = f (w, u₂, u₁, y)) ∧
      IdentDistrib (fun ω (p : A × A) => s s(Sum.inl p.1, Sum.inl p.2) ω)
        (fun (η : (I × (A → I)) × (Sym2 A → I)) (p : A × A) =>
          if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
          else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2))) P
        (((volume : Measure I).prod (Measure.infinitePi fun _ : A => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 A => (volume : Measure I))) := by
  obtain ⟨a₀, b₀, h₀⟩ := exists_pair_ne A
  -- the vertex arrays, and de Finetti's theorem for them
  let S : A → Ω → Sym2 (Option B) → E := fun a ω c =>
    s (Sym2.map (fun o => Option.elim o (Sum.inl a) Sum.inr) c) ω
  have hSm : ∀ a, Measurable (S a) := fun a => measurable_pi_iff.2 fun c => hs _
  obtain ⟨X, hXm, hXid⟩ := exists_de_finetti_representation (s := S) hSm fun π _ =>
    (identDistrib_vertexData_sym2_comp_injective hs hexch π.injective).comp measurable_fst
  -- the kernel `ν` of an entry given the two adjacent vertex arrays, and its uniform coding `H`
  obtain ⟨ν, hν⟩ : ∃ ν, ν = condDistrib (s s(Sum.inl a₀, Sum.inl b₀))
    (fun ω => (S a₀ ω, S b₀ ω)) P := ⟨_, rfl⟩
  have : IsMarkovKernel ν := by rw [hν]; infer_instance
  obtain ⟨H, hHm, hHν⟩ := Kernel.exists_measurable_map_eq_unitInterval ν
  -- the coded entry, symmetrised by ordering the two vertex variables
  let f : I × I × I × I → E := fun p =>
    if p.2.1 ≤ p.2.2.1 then H (X (p.1, p.2.1), X (p.1, p.2.2.1)) p.2.2.2
    else H (X (p.1, p.2.2.1), X (p.1, p.2.1)) p.2.2.2
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  have hfsymm : ∀ w u₁ u₂ y, f (w, u₁, u₂, y) = f (w, u₂, u₁, y) := fun w u₁ u₂ y => by
    rcases lt_trichotomy u₁ u₂ with h | rfl | h
    · simp [f, h.le, h.not_ge]
    · rfl
    · simp [f, h.le, h.not_ge]
  -- an orientation of every off-diagonal cell, and the kernel of the entries
  let ori : {c : Sym2 A // ¬ c.IsDiag} → A × A := fun c => Quot.out c.val
  have hori : ∀ c, s((ori c).1, (ori c).2) = c.val := fun c => Quot.out_eq c.val
  obtain ⟨K, _, hK⟩ := exists_kernel_infinitePi
    (ν := fun (c : {c : Sym2 A // ¬ c.IsDiag}) (x : A → Sym2 (Option B) → E) =>
      ν (x (ori c).1, x (ori c).2)) fun c => by fun_prop
  -- the kernel `ν` is symmetric at the coded vertex arrays
  have hsymm : ∀ a b, a ≠ b → ∀ᵐ q ∂(volume : Measure I).prod
      (Measure.infinitePi fun _ : A => (volume : Measure I)),
      ν (X (q.1, q.2 b), X (q.1, q.2 a)) = ν (X (q.1, q.2 a), X (q.1, q.2 b)) := fun a b hab => by
    have hswap : ∀ᵐ pq ∂P.map (fun ω => (S a₀ ω, S b₀ ω)), ν pq.swap = ν pq := by
      have h := identDistrib_vertexPair hs hexch h₀.symm h₀
      rw [Sym2.eq_swap (a := Sum.inl b₀)] at h
      exact hν ▸ condDistrib_swap_ae_eq (hSm a₀) (hSm b₀) (hs _) h
    have hlaw := (hXid.comp
      (u := fun x : A → Sym2 (Option B) → E => (x a, x b)) (by fun_prop)).symm.trans
      ((identDistrib_vertexPair hs hexch hab h₀).comp measurable_fst)
    exact ae_of_ae_map hlaw.aemeasurable_fst (hlaw.map_eq ▸ hswap)
  -- the vertex arrays and the entries on `A`, and their coded versions, have the same law
  have hF : Measurable fun r : (I × (A → I)) × ({c : Sym2 A // ¬ c.IsDiag} → I) =>
      (fun a => X (r.1.1, r.1.2 a),
        fun c => f (r.1.1, r.1.2 (ori c).1, r.1.2 (ori c).2, r.2 c)) := by fun_prop
  have hSZ : IdentDistrib (fun ω => (fun a => S a ω,
      fun c : {c : Sym2 A // ¬ c.IsDiag} => s (Sym2.map Sum.inl c.val) ω)) _ P _ :=
    ⟨by fun_prop, hF.aemeasurable, by
      rw [map_codedArray_eq_compProd X hXm ν (uncurry H) hHν f hfm (fun _ _ _ _ => rfl) ori
        (fun c => ne_of_mk_eq c.property (hori c)) hsymm K hK, ← hXid.map_eq]
      exact map_vertexData_eq_compProd hs hexch h₀ hν ori hori K hK⟩
  -- assemble the array on `A` from the vertex arrays and the entries
  let Φ : (A → Sym2 (Option B) → E) × ({c : Sym2 A // ¬ c.IsDiag} → E) → A × A → E := fun xz p =>
    if h : p.1 = p.2 then xz.1 p.1 s(none, none)
    else xz.2 ⟨s(p.1, p.2), fun h' => h (Sym2.mk_isDiag_iff.1 h')⟩
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun p => by
    dsimp only [Φ]
    split_ifs <;> fun_prop
  have key := (hSZ.trans (((MeasurePreserving.id _).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => (volume : Measure I))
      (Subtype.val_injective (p := fun c : Sym2 A => ¬ c.IsDiag)))).identDistrib_comp hF).symm).comp
    hΦ
  refine ⟨fun q => X q s(none, none), f, by fun_prop, hfm, hfsymm, ?_⟩
  convert key using 1
  · funext ω p
    by_cases h : p.1 = p.2 <;> simp [Φ, S, h]
  · funext η p
    by_cases h : p.1 = p.2
    · simp [Φ, h]
    · rcases Sym2.eq_iff.1 (hori ⟨s(p.1, p.2), fun h' => h (Sym2.mk_isDiag_iff.1 h')⟩) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Φ, h, h1, h2, hfsymm _ (η.1.2 p.1)]

/-- **Aldous–Hoover representation of weakly exchangeable arrays** [Panchenko, 2013,
Theorem 1.5, Eq. (1.80)].  A weakly exchangeable array with values in a standard Borel space
is, in law, given by `s {l, l} = g (w, u_l)` and `s {l, l'} = f (w, u_l, u_{l'}, x_{l, l'})`
for `l ≠ l'`, where `g`, `f` are measurable, `f` is symmetric in its two middle arguments and
`w`, `(u_l)`, `(x_{l, l'})` are independent and uniform on `[0, 1]`.

The set `T` of vertices is any infinite type; the book has `T = ℕ`. Choose two disjoint copies of
`ℕ` inside `T` and condition on the entries that involve the second copy, as in the book, where the
two copies are the odd and the even numbers. The representation of the array on the first copy
represents the whole array, because both laws are invariant under permutations that move a given
finite set of vertices into this copy
(`ProbabilityTheory.identDistrib_of_identDistrib_comp`). -/
theorem exists_aldousHoover_representation [IsProbabilityMeasure P] [StandardBorelSpace E]
    [Nonempty E] {T : Type*} [Infinite T] [DecidableEq T] {s : Sym2 T → Ω → E}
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
  let a : ℕ ⊕ ℕ ↪ T := Equiv.natSumNatEquivNat.toEmbedding.trans (Infinite.natEmbedding T)
  have ha : Injective (a ∘ Sum.inl) := a.injective.comp Sum.inl_injective
  obtain ⟨g, f, hg, hf, hfs, hid⟩ := exists_aldousHoover_representation_inl
    (s := fun c => s (Sym2.map a c)) (fun _ => hs _) fun e _ => by
      obtain ⟨e', he'⟩ := a.injective.exists_perm_comp_eq e
      have h := (identDistrib_sym2_map_injective_of_finite_perm hs hexch e'.injective).comp
        (u := fun (x : Sym2 T → E) (c : Sym2 (ℕ ⊕ ℕ)) => x (Sym2.map a c)) (by fun_prop)
      simpa only [comp_def, Sym2.map_map, he'] using h
  refine ⟨g, f, hg, hf, hfs, identDistrib_of_identDistrib_comp
    (X := fun (p : T × T) ω => s s(p.1, p.2) ω)
    (A := fun p : ℕ × ℕ => (a (Sum.inl p.1), a (Sum.inl p.2)))
    (fun p => hs _) (fun p => by split_ifs <;> fun_prop)
    (hid.trans (identDistrib_aldousHoover_comp_injective hg hf ha).symm) fun J => ?_⟩
  obtain ⟨e, he, hJ⟩ := (infinite_range_of_injective ha).exists_perm_finite_mapsTo
    (J.image Prod.fst ∪ J.image Prod.snd)
  refine ⟨fun p => (e p.1, e p.2), fun p hp => ?_, (hexch e he).comp
    (u := fun (x : Sym2 T → E) (p : T × T) => x s(p.1, p.2)) (by fun_prop),
    identDistrib_aldousHoover_comp_injective hg hf e.injective⟩
  obtain ⟨m, hm⟩ := hJ p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  obtain ⟨n, hn⟩ := hJ p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  exact ⟨(m, n), Prod.ext hm hn⟩

end Representation

end ProbabilityTheory
