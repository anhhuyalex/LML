/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PathLabel
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Random permutations of the leaves of a tree

Every vertex `v` of the tree with leaves `Fin r → V` carries independent data `s v`, whose law
depends only on the level of `v`. The data determine labels of the children of `v`, which may also
depend on the labels on the path from the root to `v` (`SpinGlasses.pathLabel`). The data and the
labels on the path determine a permutation of the children of `v`. These local permutations are
glued from the root downwards: the child `n` of the root goes to `σ n`, and the tree below `n` goes
to the tree below `σ n`, permuted by the permutation glued from the data below `σ n`. The result is
a permutation of the leaves that preserves the common prefixes.

If at every vertex the local permutation takes the family of the labels `F` of the children to a
family with the law of the labels `G`, then the glued permutation does so for the labels on all the
paths from the root to the leaves, jointly. The reason is that the data below the children are
i.i.d. and independent of the permutation of the children
(`MeasureTheory.Measure.measurePreserving_prodMk_comp_infinitePi`). Given the labels of the
children, the laws of the families below them agree by induction
(`MeasureTheory.Measure.map_prod_infinitePi_eq_of_forall_map_eq`).

For a Ruelle cascade with marks, the local permutation is the one of Theorem 2.6 of Panchenko's
book, which puts the points multiplied by a function of the marks in decreasing order.

## Main results

* `SpinGlasses.gluedPerm`: the permutation of the leaves that is glued from a permutation of the
  children of the root and permutations of the leaves below them.
* `SpinGlasses.exists_perm_identDistrib_pathLabel`: local permutations glue to a permutation of the
  leaves.
* `SpinGlasses.exists_perm_identDistrib_cascade_pathMark`: the application to a Ruelle cascade with
  marks that are generated from the root and a change of density that depends on the marks on the
  path.
* `SpinGlasses.exists_perm_identDistrib_cascade_marks`: the case of independent marks.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3, the proof of
  Theorem 2.11, Eqs. (2.89)–(2.93), and Section 4.2, Theorem 4.3.
-/

universe u

@[expose] public section

open MeasureTheory ProbabilityTheory Fin Function
open scoped ENNReal

namespace SpinGlasses

section Gluing

variable {V 𝒟 𝒟' : Type*} {E : Type u} [MeasurableSpace 𝒟] [MeasurableSpace 𝒟'] [MeasurableSpace E]
  [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The map that appends a parameter `x` to the path below it is measurable. -/
private lemma measurable_cons_parameter {A : Type*} [MeasurableSpace A] (p : ℕ) :
    Measurable fun q : (A × E) × (Fin p → E) × 𝒟 =>
      (q.1.1, ((Fin.cons q.1.2 q.2.1 : Fin (p + 1) → E), q.2.2)) :=
  measurable_fst.fst.prodMk (((measurable_fin_cons_pair (α := fun _ => E)).comp
    (measurable_fst.snd.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

private lemma measurable_cons_snd (p : ℕ) : Measurable fun q : E × (Fin p → E) × 𝒟 =>
    ((Fin.cons q.1 q.2.1 : Fin (p + 1) → E), q.2.2) :=
  measurable_snd.comp ((measurable_cons_parameter p).comp
    (f := fun q : E × (Fin p → E) × 𝒟 => ((q.1, q.1), q.2)) (by fun_prop))

/-- The permutation of the leaves of a tree of depth `r + 1` that is glued from a permutation `σ` of
the children of the root and, for every child `n`, a permutation `π n` of the leaves of a tree of
depth `r`: it moves the tree below `n` to the tree below `σ n` and permutes it by `π n`. -/
def gluedPerm {r : ℕ} (σ : Equiv.Perm V) (π : V → Equiv.Perm (Fin r → V)) :
    Equiv.Perm (Fin (r + 1) → V) :=
  (Fin.consEquiv fun _ : Fin (r + 1) => V).symm.trans
    ((Equiv.prodShear σ π).trans (Fin.consEquiv fun _ : Fin (r + 1) => V))

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
lemma gluedPerm_def {r : ℕ} (σ : Equiv.Perm V) (π : V → Equiv.Perm (Fin r → V)) :
    gluedPerm σ π = (Fin.consEquiv fun _ : Fin (r + 1) => V).symm.trans
      ((Equiv.prodShear σ π).trans (Fin.consEquiv fun _ : Fin (r + 1) => V)) := rfl

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
@[simp]
lemma gluedPerm_cons {r : ℕ} (σ : Equiv.Perm V) (π : V → Equiv.Perm (Fin r → V)) (n : V)
    (β : Fin r → V) : gluedPerm σ π (Fin.cons n β) = Fin.cons (σ n) (π n β) := rfl

omit [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- If the permutations below the children preserve the common prefixes, then so does the glued
permutation. -/
lemma prefixOverlap_gluedPerm [DecidableEq V] {r : ℕ} (σ : Equiv.Perm V)
    {π : V → Equiv.Perm (Fin r → V)}
    (h : ∀ n α β, prefixOverlap (π n α) (π n β) = prefixOverlap α β) (α β : Fin (r + 1) → V) :
    prefixOverlap (gluedPerm σ π α) (gluedPerm σ π β) = prefixOverlap α β := by
  obtain ⟨n, α, rfl⟩ : ∃ n α', α = Fin.cons n α' := ⟨_, _, (Fin.cons_self_tail α).symm⟩
  obtain ⟨m, β, rfl⟩ : ∃ m β', β = Fin.cons m β' := ⟨_, _, (Fin.cons_self_tail β).symm⟩
  refine Fin.ext ?_
  rw [gluedPerm_cons, gluedPerm_cons, prefixOverlap_cons, prefixOverlap_cons]
  simp only [σ.injective.eq_iff]
  split_ifs with h0
  · rw [h0, h]
  · rfl

omit [Countable V] [MeasurableSingletonClass V] in
lemma measurable_gluedPerm {Ω : Type*} [MeasurableSpace Ω] {r : ℕ} {σ : Ω → Equiv.Perm V}
    {π : Ω → V → Equiv.Perm (Fin r → V)} (hσ : Measurable fun ω n => σ ω n)
    (hπ : ∀ n, Measurable fun ω β => π ω n β) : Measurable fun ω α => gluedPerm (σ ω) (π ω) α :=
  measurable_pi_iff.2 fun α => measurable_pi_iff.2 fun i => by
    refine Fin.consCases (fun n β => ?_) α
    simp only [gluedPerm_cons]
    cases i using Fin.cases with
    | zero => exact hσ.eval
    | succ j => exact (hπ n).eval.eval

/-- The labels along the leaves permuted by a random permutation are measurable, also in a
parameter. -/
private lemma measurable_pathLabel_perm {A : Type*} [MeasurableSpace A] {r : ℕ}
    {F : (p : ℕ) → A → (Fin p → E) → 𝒟 → V → E}
    (hF : ∀ p, Measurable fun q : A × (Fin p → E) × 𝒟 => F p q.1 q.2.1 q.2.2)
    {π : A → ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin r → V)}
    (hπ : Measurable fun (q : A × ((Σ p : ℕ, Fin p → V) → 𝒟)) α => π q.1 q.2 α) :
    Measurable (uncurry fun a s α => pathLabel (fun p => F p a) s r (π a s α)) :=
  measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun i => Measurable.apply_countable_index
    (f := fun γ (q : A × ((Σ p : ℕ, Fin p → V) → 𝒟)) => pathLabel (fun p => F p q.1) q.2 r γ i)
    (fun γ => (measurable_pathLabel hF r γ).eval) hπ.eval

/-- The law of the labels on the paths for a glued permutation. If the permutation `σ` of the
children of the root changes the labels `F 0` into labels with the law of `G 0`, and if, for every
label `x` of a child, the permutation `π x` of the leaves below this child does so for the labels
below it, then the glued permutation does so for the labels on all the paths. -/
private lemma map_pathLabel_gluedPerm {r : ℕ} (𝔡 : ℕ → Measure 𝒟) [∀ p, IsProbabilityMeasure (𝔡 p)]
    (𝔡' : ℕ → Measure 𝒟') [∀ p, IsProbabilityMeasure (𝔡' p)]
    {F : (p : ℕ) → (Fin p → E) → 𝒟 → V → E} {G : (p : ℕ) → (Fin p → E) → 𝒟' → V → E}
    (hF : ∀ p, Measurable fun q : (Fin p → E) × 𝒟 => F p q.1 q.2)
    (hG : ∀ p, Measurable fun q : (Fin p → E) × 𝒟' => G p q.1 q.2)
    {σ : 𝒟 → Equiv.Perm V} (hσ : Measurable fun d n => σ d n)
    {π : E → ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin r → V)}
    (hπ : Measurable fun (q : E × ((Σ p : ℕ, Fin p → V) → 𝒟)) α => π q.1 q.2 α)
    (h0 : (𝔡 0).map (fun d n => F 0 Fin.elim0 d (σ d n)) = (𝔡' 0).map (G 0 Fin.elim0))
    (h : ∀ x, (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)).map
          (fun s α => pathLabel (fun p y => F (p + 1) (Fin.cons x y)) s r (π x s α)) =
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡' (v.1 + 1)).map
          (fun s α => pathLabel (fun p y => G (p + 1) (Fin.cons x y)) s r α)) :
    (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1).map
        (fun s α => pathLabel F s (r + 1) (gluedPerm (σ (s ⟨0, Fin.elim0⟩)) (fun n =>
          π (F 0 Fin.elim0 (s ⟨0, Fin.elim0⟩) (σ (s ⟨0, Fin.elim0⟩) n))
            fun v => s ⟨v.1 + 1, Fin.cons (σ (s ⟨0, Fin.elim0⟩) n) v.2⟩) α)) =
      (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡' v.1).map
        (fun s α => pathLabel G s (r + 1) α) := by
  have hΦ := measurable_pathLabel_perm (F := fun p x y => F (p + 1) (Fin.cons x y))
    (fun p => (hF (p + 1)).comp (measurable_cons_snd p)) hπ
  have hΨ := measurable_pathLabel_perm (r := r) (F := fun p x y => G (p + 1) (Fin.cons x y))
    (fun p => (hG (p + 1)).comp (measurable_cons_snd p)) (π := fun _ _ => 1) (by fun_prop)
  have hℓ : Measurable fun d n => F 0 Fin.elim0 d (σ d n) := measurable_pi_iff.2 fun n =>
    Measurable.apply_countable_index (f := fun k d => F 0 Fin.elim0 d k)
      (fun k => ((hF 0).comp measurable_prodMk_left).eval) hσ.eval
  have hG₀ : Measurable (G 0 Fin.elim0) := (hG 0).comp measurable_prodMk_left
  -- the labels of the children and the labels below them
  have key := Measure.map_prod_infinitePi_eq_of_forall_map_eq hℓ hG₀ hΦ hΨ h0 h
  have hR := (Measure.measurePreserving_prodMk_comp_infinitePi (𝔡 0)
    (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)) hσ
    (.of_forall fun d => (σ d).injective)).comp (measurePreserving_root_subtrees 𝔡)
  have hR' := measurePreserving_root_subtrees (V := V) 𝔡'
  have hm1 := (hΦ.prodMk_uncurry_apply (V := V)).comp (hℓ.prodMap measurable_id)
  have hm2 := (hΨ.prodMk_uncurry_apply (V := V)).comp (hG₀.prodMap measurable_id)
  have hglue : Measurable fun (p : (V → E) × (V → (Fin r → V) → Fin r → E)) (α : Fin (r + 1) → V) =>
      (Fin.cons (p.1 (α 0)) (p.2 (α 0) (Fin.tail α)) : Fin (r + 1) → E) :=
    measurable_pi_iff.2 fun α => (measurable_fin_cons_pair (α := fun _ => E)).comp
      (f := fun p : (V → E) × (V → (Fin r → V) → Fin r → E) =>
        (p.1 (α 0), p.2 (α 0) (Fin.tail α))) (by fun_prop)
  rw [← hR.map_eq, ← hR'.map_eq] at key
  have key' := (Measure.map_map hglue (hm1.comp hR.measurable)).symm.trans
    ((congrArg (Measure.map _) ((Measure.map_map hm1 hR.measurable).symm.trans
      (key.trans (Measure.map_map hm2 hR'.measurable)))).trans
        (Measure.map_map hglue (hm2.comp hR'.measurable)))
  convert key' using 2 <;>
  · funext s α
    refine Fin.consCases (fun n β => ?_) α
    simp only [gluedPerm_cons, pathLabel_cons]
    rfl

/-- The gluing theorem for functions that depend on a parameter `a`. The induction uses it for the
trees below the children of the root, where the label of the child is an additional parameter. -/
private theorem exists_perm_map_pathLabel_eq {A : Type u} [MeasurableSpace A] [DecidableEq V]
    (r : ℕ) (𝔡 : ℕ → Measure 𝒟) [∀ p, IsProbabilityMeasure (𝔡 p)] (𝔡' : ℕ → Measure 𝒟')
    [∀ p, IsProbabilityMeasure (𝔡' p)]
    {F : (p : ℕ) → A → (Fin p → E) → 𝒟 → V → E} {G : (p : ℕ) → A → (Fin p → E) → 𝒟' → V → E}
    (hF : ∀ p, Measurable fun q : A × (Fin p → E) × 𝒟 => F p q.1 q.2.1 q.2.2)
    (hG : ∀ p, Measurable fun q : A × (Fin p → E) × 𝒟' => G p q.1 q.2.1 q.2.2)
    {σ : (p : ℕ) → A → (Fin p → E) → 𝒟 → Equiv.Perm V}
    (hσ : ∀ p, Measurable fun (q : A × (Fin p → E) × 𝒟) n => σ p q.1 q.2.1 q.2.2 n)
    (h : ∀ p < r, ∀ a x, (𝔡 p).map (fun d n => F p a x d (σ p a x d n)) = (𝔡' p).map (G p a x)) :
    ∃ π : A → ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin r → V),
      (Measurable fun (q : A × ((Σ p : ℕ, Fin p → V) → 𝒟)) α => π q.1 q.2 α) ∧
      (∀ a s α β, prefixOverlap (π a s α) (π a s β) = prefixOverlap α β) ∧
      ∀ a, (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1).map
          (fun s α => pathLabel (fun p => F p a) s r (π a s α)) =
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡' v.1).map
          (fun s α => pathLabel (fun p => G p a) s r α) := by
  induction r generalizing A 𝔡 𝔡' with
  | zero =>
    refine ⟨fun _ _ => 1, by fun_prop, fun _ _ _ _ => rfl, fun a => ?_⟩
    simp [pathLabel_zero]
  | succ r ih =>
    -- the tree below a child of the root: the label of the child is a new parameter
    obtain ⟨π', hπ'm, hπ'o, hπ'⟩ := ih (A := A × E) (fun p => 𝔡 (p + 1)) (fun p => 𝔡' (p + 1))
      (F := fun p b x => F (p + 1) b.1 (Fin.cons b.2 x))
      (G := fun p b x => G (p + 1) b.1 (Fin.cons b.2 x))
      (σ := fun p b x => σ (p + 1) b.1 (Fin.cons b.2 x))
      (fun p => (hF (p + 1)).comp (measurable_cons_parameter p))
      (fun p => (hG (p + 1)).comp (measurable_cons_parameter p))
      (fun p => (hσ (p + 1)).comp (measurable_cons_parameter p))
      fun p hp b x => h (p + 1) (by omega) b.1 _
    have hroot {S : Type _} [MeasurableSpace S] : Measurable fun q : A × S =>
        (q.1, ((Fin.elim0 : Fin 0 → E), q.2)) := by fun_prop
    have hσ₀ : Measurable fun (q : A × 𝒟) n => σ 0 q.1 Fin.elim0 q.2 n := (hσ 0).comp hroot
    refine ⟨fun a s => gluedPerm (σ 0 a Fin.elim0 (s ⟨0, Fin.elim0⟩)) fun n =>
      π' (a, F 0 a Fin.elim0 (s ⟨0, Fin.elim0⟩) (σ 0 a Fin.elim0 (s ⟨0, Fin.elim0⟩) n))
        fun v => s ⟨v.1 + 1, Fin.cons (σ 0 a Fin.elim0 (s ⟨0, Fin.elim0⟩) n) v.2⟩, ?_,
      fun a s => prefixOverlap_gluedPerm _ fun n => hπ'o _ _, fun a => ?_⟩
    · have hs : Measurable fun q : A × ((Σ p : ℕ, Fin p → V) → 𝒟) => (q.1, q.2 ⟨0, Fin.elim0⟩) := by
        fun_prop
      refine measurable_gluedPerm (hσ₀.comp hs) fun n => measurable_pi_iff.2 fun β => ?_
      exact Measurable.apply_countable_index
        (f := fun k (q : A × ((Σ p : ℕ, Fin p → V) → 𝒟)) =>
          π' (q.1, F 0 q.1 Fin.elim0 (q.2 ⟨0, Fin.elim0⟩) k)
            (fun v => q.2 ⟨v.1 + 1, Fin.cons k v.2⟩)
            β)
        (fun k => (hπ'm.comp ((measurable_fst.prodMk (((hF 0).comp hroot).eval.comp hs)).prodMk
          (measurable_pi_iff.2 fun v => by fun_prop))).eval) (hσ₀.eval.comp hs)
    · exact map_pathLabel_gluedPerm 𝔡 𝔡' (F := fun p => F p a) (G := fun p => G p a)
        (fun p => (hF p).comp measurable_prodMk_left) (fun p => (hG p).comp measurable_prodMk_left)
        (hσ₀.comp measurable_prodMk_left) (π := fun x => π' (a, x))
        (hπ'm.comp (f := fun q : E × ((Σ p : ℕ, Fin p → V) → 𝒟) => ((a, q.1), q.2)) (by fun_prop))
        (h 0 r.succ_pos a Fin.elim0) fun x => hπ' (a, x)

/-- **Local permutations glue to a permutation of the leaves.** Let the data of the vertices of the
tree be independent, with the law `𝔡 p` at level `p`. Let `F p x d n` be a label of the child `n` of
a vertex of level `p` with the data `d`, where `x` is the family of the labels on the path to this
vertex, and let `σ p x d` be a permutation of the children. Suppose that, for `p < r` and for every
`x`, the permuted family `n ↦ F p x d (σ p x d n)` has the law of a family `n ↦ G p x d' n`, where
`d'` has the law `𝔡' p`. There is a random permutation `π` of the leaves that preserves the number
of common vertices of two leaves, such that the labels generated by `F` on the paths to the leaves
`π α`, for all the leaves `α` jointly, have the law of the labels generated by `G` on the paths to
the leaves `α`, for independent data with the laws `𝔡'`. -/
theorem exists_perm_identDistrib_pathLabel [DecidableEq V] (r : ℕ) (𝔡 : ℕ → Measure 𝒟)
    [∀ p, IsProbabilityMeasure (𝔡 p)] (𝔡' : ℕ → Measure 𝒟') [∀ p, IsProbabilityMeasure (𝔡' p)]
    {F : (p : ℕ) → (Fin p → E) → 𝒟 → V → E} {G : (p : ℕ) → (Fin p → E) → 𝒟' → V → E}
    (hF : ∀ p, Measurable fun q : (Fin p → E) × 𝒟 => F p q.1 q.2)
    (hG : ∀ p, Measurable fun q : (Fin p → E) × 𝒟' => G p q.1 q.2)
    {σ : (p : ℕ) → (Fin p → E) → 𝒟 → Equiv.Perm V}
    (hσ : ∀ p, Measurable fun (q : (Fin p → E) × 𝒟) n => σ p q.1 q.2 n)
    (h : ∀ p < r, ∀ x, IdentDistrib (fun d n => F p x d (σ p x d n)) (G p x) (𝔡 p) (𝔡' p)) :
    ∃ π : ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin r → V),
      (Measurable fun s α => π s α) ∧
      (∀ s α β, prefixOverlap (π s α) (π s β) = prefixOverlap α β) ∧
      IdentDistrib (fun s α => pathLabel F s r (π s α)) (fun s α => pathLabel G s r α)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡' v.1) := by
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_map_pathLabel_eq (A := PUnit.{u + 1}) r 𝔡 𝔡'
    (F := fun p _ => F p) (G := fun p _ => G p) (σ := fun p _ => σ p)
    (fun p => (hF p).comp measurable_snd) (fun p => (hG p).comp measurable_snd)
    (fun p => (hσ p).comp measurable_snd) fun p hp _ x => (h p hp x).map_eq
  have hπm' : Measurable fun s α => π ⟨⟩ s α := hπm.comp measurable_prodMk_left
  refine ⟨π ⟨⟩, hπm', hπo _, Measurable.aemeasurable ?_, Measurable.aemeasurable ?_, hπ _⟩
  · exact (measurable_pathLabel_perm (F := fun p _ => F p) (fun p => (hF p).comp measurable_snd)
      hπm).comp (measurable_prodMk_left (x := PUnit.unit))
  · exact measurable_pi_iff.2 fun α => (measurable_pathLabel (A := PUnit.{u + 1})
      (F := fun p _ => G p) (fun p => (hG p).comp measurable_snd) r α).comp
        (measurable_prodMk_left (x := PUnit.unit))

end Gluing

section PathMark

variable {Ω T S X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  [MeasurableSpace X] {P : Measure Ω} (r : ℕ) {ζ : ℕ → ℝ} {τ : ℕ → Measure T}
  [∀ p, IsProbabilityMeasure (τ p)] {τ' : ℕ → Measure S} [∀ p, IsProbabilityMeasure (τ' p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

private lemma measurable_snd_comp_prodMk {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {p : ℕ} : Measurable fun q : (Fin p → ℝ≥0∞ × X) × T => (Prod.snd ∘ q.1, q.2) :=
  (measurable_pi_iff.2 fun i => by simp only [Function.comp_apply]; fun_prop).prodMk measurable_snd

private lemma measurable_snd_comp_prodMk_eval {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {p : ℕ} (n : ℕ) : Measurable
    fun q : (Fin p → ℝ≥0∞ × X) × ((ℕ → ℝ≥0∞) × (ℕ → T)) => (Prod.snd ∘ q.1, q.2.2 n) :=
  measurable_snd_comp_prodMk.comp (f := fun q : (Fin p → ℝ≥0∞ × X) × ((ℕ → ℝ≥0∞) × (ℕ → T)) =>
    (q.1, q.2.2 n)) (by fun_prop)

/-- **The points and the marks of a cascade after a change of density**, when the marks are
generated from the root. Let `u` be the points of a Ruelle cascade whose vertices have children with
independent labels `t`, with the law `τ p` at level `p`. The mark of a child is `F p x t`, where `x`
is the family of the marks on the path to its parent. For `p < r` and every `x` let `W p x > 0`, and
let `F p x` map the measure with density `W p x ^ ζ p` with respect to `τ p` to the image of a
probability measure `τ' p` under a function `F' p x`. There is a random permutation `π` of the
leaves that preserves the number of common vertices of two leaves, such that the pairs
`(u * W p x t, mark)` on the paths to the leaves `π α` have, jointly for all the leaves `α` and all
the levels, the law of the pairs of points and marks on the paths to the leaves `α` in a cascade
with the same parameters, the laws `τ' p` of the labels and the functions `F' p` for the marks. -/
theorem exists_perm_identDistrib_cascade_pathMark (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    {W : (p : ℕ) → (Fin p → X) → T → ℝ≥0∞} (hW : ∀ p, Measurable (uncurry (W p)))
    (hW0 : ∀ p < r, ∀ x, ∀ᵐ t ∂τ p, 0 < W p x t)
    {F : (p : ℕ) → (Fin p → X) → T → X} (hF : ∀ p, Measurable (uncurry (F p)))
    {F' : (p : ℕ) → (Fin p → X) → S → X} (hF' : ∀ p, Measurable (uncurry (F' p)))
    (hτ : ∀ p < r, ∀ x, ((τ p).withDensity fun t => W p x t ^ ζ p).map (F p x) =
      (τ' p).map (F' p x))
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), (AEMeasurable (fun ω α => π ω α) P) ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α (i : Fin r) => (leafLabel (u ω) (π ω α) i *
            W i (fun j => pathMark(F, η ω) (π ω α) (Fin.castLE i.isLt.le j))
              (leafLabel (η ω) (π ω α) i),
          pathMark(F, η ω) (π ω α) i))
        (fun z α (i : Fin r) => (leafLabel z.1 α i, pathMark(F', z.2) α i)) P
        (cascadeLaw(ζ).prod labelLaw(τ')) := by
  -- the permutation of the children of a vertex of level `p`
  have hloc : ∀ p, ∃ σ : (Fin p → X) → (ℕ → ℝ≥0∞) × (ℕ → T) → Equiv.Perm ℕ,
      (Measurable fun (q : (Fin p → X) × (ℕ → ℝ≥0∞) × (ℕ → T)) n => σ q.1 q.2 n) ∧
      (p < r → ∀ x, IdentDistrib
        (fun d n => (d.1 (σ x d n) * W p x (d.2 (σ x d n)), F p x (d.2 (σ x d n))))
        (fun (d : (ℕ → ℝ≥0∞) × (ℕ → S)) n => (d.1 n, F' p x (d.2 n)))
        ((rankedZetaPoissonLaw (ζ p)).prod (Measure.infinitePi fun _ : ℕ => τ p))
        ((rankedZetaPoissonLaw (ζ p)).prod (Measure.infinitePi fun _ : ℕ => τ' p))) := by
    intro p
    by_cases hp : p < r
    · exact (exists_perm_identDistrib_ranked_marks_parameter (hζ0 p hp) (hζ1 p hp) (hW p) (hW0 p hp)
        (hF p) (hF' p) (hτ p hp)).imp fun σ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨fun _ _ => 1, by fun_prop, fun h => absurd h hp⟩
  choose σ hσ hloc using hloc
  -- the labels are the pairs of the points and the marks, and the points are not used
  let A : (p : ℕ) → (Fin p → ℝ≥0∞ × X) → (ℕ → ℝ≥0∞) × (ℕ → T) → ℕ → ℝ≥0∞ × X := fun p x d n =>
    (d.1 n * W p (Prod.snd ∘ x) (d.2 n), F p (Prod.snd ∘ x) (d.2 n))
  let B : (p : ℕ) → (Fin p → ℝ≥0∞ × X) → (ℕ → ℝ≥0∞) × (ℕ → S) → ℕ → ℝ≥0∞ × X := fun p x d n =>
    (d.1 n, F' p (Prod.snd ∘ x) (d.2 n))
  have hA : ∀ p, Measurable fun q : (Fin p → ℝ≥0∞ × X) × (ℕ → ℝ≥0∞) × (ℕ → T) => A p q.1 q.2 :=
    fun p => measurable_pi_iff.2 fun n => .prodMk
      (.mul (by fun_prop) ((hW p).comp (measurable_snd_comp_prodMk_eval n)))
      ((hF p).comp (measurable_snd_comp_prodMk_eval n))
  have hB : ∀ p, Measurable fun q : (Fin p → ℝ≥0∞ × X) × (ℕ → ℝ≥0∞) × (ℕ → S) => B p q.1 q.2 :=
    fun p => measurable_pi_iff.2 fun n =>
      .prodMk (by fun_prop) ((hF' p).comp (measurable_snd_comp_prodMk_eval n))
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_pathLabel r _ _ hA hB
    (σ := fun p x => σ p (Prod.snd ∘ x)) (fun p => (hσ p).comp measurable_snd_comp_prodMk)
    fun p hp x => hloc p hp (Prod.snd ∘ x)
  have hz := hasLaw_cascade_zip h
  -- the marks in the labels on a path
  have hsnd (s : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → T)) (α : Fin r → ℕ) :
      Prod.snd ∘ pathLabel A s r α = pathMark(F, fun v => (s v).2) α :=
    pathLabel_comp Prod.snd Prod.snd (fun _ _ _ _ => rfl) s r α
  refine ⟨fun ω => π fun v => (u ω v, η ω v), hπm.comp_aemeasurable hz.aemeasurable,
    fun ω => hπo _, ?_⟩
  have hl := HasLaw.comp (Y := fun s α => pathLabel A s r (π s α)) ⟨hπ.aemeasurable_fst, rfl⟩ hz
  have hl' := HasLaw.comp (Y := fun s α => pathLabel B s r α)
    ⟨hπ.aemeasurable_snd, hπ.map_eq.symm⟩ (hasLaw_cascade_zip (ζ := ζ) (τ := τ') HasLaw.id)
  convert hl.identDistrib hl' using 1
  · funext ω α i
    have h2 := hsnd (fun v => (u ω v, η ω v)) (π (fun v => (u ω v, η ω v)) α)
    refine Prod.ext (.trans ?_ (congrArg Prod.fst (pathLabel_apply ..).symm)) (congrFun h2 i).symm
    exact congrArg (fun y => _ * W i y _) (funext fun j => congrFun h2.symm _)
  · funext z α i
    exact Prod.ext (congrArg Prod.fst (pathLabel_apply B (fun v => (z.1 v, z.2 v)) α i)).symm
      (congrFun (pathLabel_comp Prod.snd Prod.snd (fun _ _ _ _ => rfl)
        (fun v => (z.1 v, z.2 v)) r α) i).symm

end PathMark

section Cascade

variable {Ω T S : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S] {P : Measure Ω}
  (r : ℕ) {ζ : ℕ → ℝ} {τ : ℕ → Measure T} [∀ p, IsProbabilityMeasure (τ p)] {τ' : ℕ → Measure S}
  [∀ p, IsProbabilityMeasure (τ' p)] {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
  {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- **The points and the labels on the paths of a cascade** (Panchenko, Eq. (2.93)). Let `u` be the
points of a Ruelle cascade whose vertices have children with independent labels, with the law `τ p`
at level `p`. For `p < r` let `X p > 0`, and let `Φ p` map the measure with
density `X p ^ ζ p` with respect to `τ p` to `c p ^ ζ p • τ' p`. There is a random permutation `π`
of the leaves that preserves the number of common vertices of two leaves, such that the pairs
`(u * X p (label) / c p, Φ p (label))` on the paths to the leaves `π α` have, jointly for all the
leaves `α` and all the levels, the law of the pairs of points and labels on the paths to the leaves
`α` in a cascade with the same parameters and the laws `τ' p` of the labels. -/
theorem exists_perm_identDistrib_cascade_marks (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    {X : ℕ → T → ℝ≥0∞} (hX : ∀ p, Measurable (X p)) (hX0 : ∀ p < r, ∀ᵐ y ∂τ p, 0 < X p y)
    {Φ : ℕ → T → S} (hΦ : ∀ p, Measurable (Φ p))
    {c : ℕ → ℝ≥0∞} (hc0 : ∀ p < r, c p ≠ 0) (hc : ∀ p < r, c p ≠ ∞)
    (hτ : ∀ p < r, ((τ p).withDensity fun y => X p y ^ ζ p).map (Φ p) = c p ^ ζ p • τ' p)
    (h : HasLaw (fun ω => (u ω, η ω)) (cascadeLaw(ζ).prod labelLaw(τ)) P) :
    ∃ π : Ω → Equiv.Perm (Fin r → ℕ), (AEMeasurable (fun ω α => π ω α) P) ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib
        (fun ω α (i : Fin r) => (leafLabel (u ω) (π ω α) i * X i (leafLabel (η ω) (π ω α) i) / c i,
          Φ i (leafLabel (η ω) (π ω α) i)))
        (fun z α (i : Fin r) => (leafLabel z.1 α i, leafLabel z.2 α i)) P
        (cascadeLaw(ζ).prod labelLaw(τ')) := by
  have hτ1 : ∀ p < r, ((τ p).withDensity fun t => (X p t / c p) ^ ζ p).map (Φ p) =
      (τ' p).map fun t => t := fun p hp => by
    have hs := withDensity_smul (μ := τ p) (c p ^ ζ p)⁻¹ ((hX p).pow_const (ζ p))
    have : (fun t => (X p t / c p) ^ ζ p) = (c p ^ ζ p)⁻¹ • fun t => X p t ^ ζ p :=
        funext fun t => by
          rw [ENNReal.div_rpow_of_nonneg _ _ (hζ0 p hp).le, div_eq_mul_inv, mul_comm]; rfl
    have hcζ : (c p ^ ζ p)⁻¹ * c p ^ ζ p = 1 := ENNReal.inv_mul_cancel
      (by simp [ENNReal.rpow_eq_zero_iff, hc0 p hp, hc p hp])
      (by simp [ENNReal.rpow_eq_top_iff, hc0 p hp, hc p hp])
    rw [this, hs, Measure.map_smul _ (hΦ p).aemeasurable, hτ p hp]
    rw [smul_smul, hcζ, one_smul, Measure.map_id']
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_cascade_pathMark r (τ' := τ') hζ0 hζ1
    (W := fun p _ t => X p t / c p) (F := fun p _ t => Φ p t) (F' := fun _ _ t => t)
    (fun p => ((hX p).comp measurable_snd).div_const (c p))
    (fun p hp _ => (hX0 p hp).mono fun t ht => ENNReal.div_pos ht.ne' (hc p hp))
    (fun p => (hΦ p).comp measurable_snd) (fun p => measurable_snd) (fun p hp _ => hτ1 p hp) h
  refine ⟨π, hπm, hπo, ?_⟩
  simp only [mul_div_assoc]
  convert hπ using 5
  · exact (congrFun (pathLabel_eq_leafLabel (η _) (fun p (d : ℕ → T) n => Φ p (d n)) r _) _).symm
  · exact (congrFun (pathLabel_eq_leafLabel _ (fun _ (d : ℕ → S) n => d n) r _) _).symm

end Cascade

end SpinGlasses
