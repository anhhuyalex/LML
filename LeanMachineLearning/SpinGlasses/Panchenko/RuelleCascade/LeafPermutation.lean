/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsMarks
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.PathLabel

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
    let o : Σ p : ℕ, Fin p → V := ⟨0, Fin.elim0⟩
    let below : V → ((Σ p : ℕ, Fin p → V) → 𝒟) → (Σ p : ℕ, Fin p → V) → 𝒟 :=
      fun n s v => s ⟨v.1 + 1, Fin.cons n v.2⟩
    let e := Fin.consEquiv fun _ : Fin (r + 1) => V
    let σ₀ : A → 𝒟 → Equiv.Perm V := fun a d => σ 0 a Fin.elim0 d
    let ℓ : A → 𝒟 → V → E := fun a d n => F 0 a Fin.elim0 d (σ₀ a d n)
    let π : A → ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin (r + 1) → V) := fun a s =>
      e.symm.trans ((Equiv.prodShear (σ₀ a (s o)) fun n =>
        π' (a, ℓ a (s o) n) (below (σ₀ a (s o) n) s)).trans e)
    have hπ : ∀ a s n β, π a s (Fin.cons n β) = Fin.cons (σ₀ a (s o) n)
      (π' (a, ℓ a (s o) n) (below (σ₀ a (s o) n) s) β) := fun a s n β => rfl
    have hσ₀ : Measurable fun (q : A × 𝒟) n => σ₀ q.1 q.2 n :=
      (hσ 0).comp (f := fun q : A × 𝒟 => (q.1, (Fin.elim0, q.2))) (by fun_prop)
    have hF₀ : ∀ k, Measurable fun q : A × 𝒟 => F 0 q.1 Fin.elim0 q.2 k := fun k =>
      ((hF 0).comp (f := fun q : A × 𝒟 => (q.1, (Fin.elim0, q.2))) (by fun_prop)).eval
    have hℓ : Measurable fun (q : A × 𝒟) n => ℓ q.1 q.2 n := measurable_pi_iff.2 fun n =>
      Measurable.apply_countable_index (f := fun k (q : A × 𝒟) => F 0 q.1 Fin.elim0 q.2 k) hF₀
        hσ₀.eval
    have hroot : Measurable fun q : A × ((Σ p : ℕ, Fin p → V) → 𝒟) => (q.1, q.2 o) := by fun_prop
    have hb : ∀ n, Measurable (below n) := fun n => by fun_prop
    refine ⟨π, ?_, fun a s α α' => Fin.ext ?_, fun a => ?_⟩
    · refine measurable_pi_iff.2 fun α => measurable_pi_iff.2 fun i => ?_
      obtain ⟨n, β, rfl⟩ : ∃ n β, α = Fin.cons n β := ⟨_, _, (Fin.cons_self_tail α).symm⟩
      simp only [hπ]
      cases i using Fin.cases with
      | zero => exact hσ₀.eval.comp hroot
      | succ j =>
        exact Measurable.apply_countable_index
          (f := fun k (q : A × ((Σ p : ℕ, Fin p → V) → 𝒟)) =>
            π' (q.1, ℓ q.1 (q.2 o) n) (below k q.2) β j)
          (fun k => ((hπ'm.comp (f := fun q : A × ((Σ p : ℕ, Fin p → V) → 𝒟) =>
            ((q.1, ℓ q.1 (q.2 o) n), below k q.2)) ((measurable_fst.prodMk
              (hℓ.eval.comp hroot)).prodMk ((hb k).comp measurable_snd))).eval (a := β)).eval)
          (hσ₀.eval.comp hroot)
    · obtain ⟨n, β, rfl⟩ : ∃ n β, α = Fin.cons n β := ⟨_, _, (Fin.cons_self_tail α).symm⟩
      obtain ⟨m, γ, rfl⟩ : ∃ m γ, α' = Fin.cons m γ := ⟨_, _, (Fin.cons_self_tail α').symm⟩
      rw [hπ, hπ, prefixOverlap_cons, prefixOverlap_cons]
      simp only [(σ₀ a (s o)).injective.eq_iff]
      split_ifs with h0
      · rw [h0, hπ'o]
      · rfl
    · let Φ : E → ((Σ p : ℕ, Fin p → V) → 𝒟) → (Fin r → V) → Fin r → E := fun x s β =>
        pathLabel (fun p y => F (p + 1) a (Fin.cons x y)) s r (π' (a, x) s β)
      let Ψ : E → ((Σ p : ℕ, Fin p → V) → 𝒟') → (Fin r → V) → Fin r → E := fun x s β =>
        pathLabel (fun p y => G (p + 1) a (Fin.cons x y)) s r β
      have hΨ : Measurable (uncurry Ψ) := measurable_pi_iff.2 fun β =>
        measurable_pathLabel (A := E) (F := fun p x y => G (p + 1) a (Fin.cons x y))
          (fun p => (hG (p + 1)).comp ((measurable_cons_parameter p).comp
            (f := fun q : E × (Fin p → E) × 𝒟' => ((a, q.1), q.2)) (by fun_prop))) r β
      have hΦ : Measurable (uncurry Φ) := measurable_pi_iff.2 fun β => measurable_pi_iff.2 fun i =>
        Measurable.apply_countable_index (f := fun γ (q : E × ((Σ p : ℕ, Fin p → V) → 𝒟)) =>
          pathLabel (fun p y => F (p + 1) a (Fin.cons q.1 y)) q.2 r γ i)
          (fun γ => (measurable_pathLabel (A := E) (F := fun p x y => F (p + 1) a (Fin.cons x y))
            (fun p => (hF (p + 1)).comp ((measurable_cons_parameter p).comp
              (f := fun q : E × (Fin p → E) × 𝒟 => ((a, q.1), q.2)) (by fun_prop))) r γ).eval)
          (hπ'm.comp (f := fun q : E × ((Σ p : ℕ, Fin p → V) → 𝒟) => ((a, q.1), q.2))
            (by fun_prop)).eval
      have hσa : Measurable fun d n => σ₀ a d n := hσ₀.comp measurable_prodMk_left
      have hℓa : Measurable (ℓ a) := hℓ.comp measurable_prodMk_left
      have hGa : Measurable (G 0 a Fin.elim0) :=
        (hG 0).comp (f := fun d : 𝒟' => (a, (Fin.elim0, d))) (by fun_prop)
      have key := Measure.map_prod_infinitePi_eq_of_forall_map_eq hℓa hGa hΦ hΨ
        (h 0 r.succ_pos a Fin.elim0) fun x => hπ' (a, x)
      have hR := (Measure.measurePreserving_prodMk_comp_infinitePi (𝔡 0)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)) hσa
        (.of_forall fun d => (σ₀ a d).injective)).comp (measurePreserving_root_subtrees 𝔡)
      have hR' := measurePreserving_root_subtrees (V := V) 𝔡'
      have hglue : Measurable fun (p : (V → E) × (V → (Fin r → V) → Fin r → E))
          (α : Fin (r + 1) → V) => (Fin.cons (p.1 (α 0)) (p.2 (α 0) (Fin.tail α)) :
            Fin (r + 1) → E) := measurable_pi_iff.2 fun α =>
          (measurable_fin_cons_pair (α := fun _ => E)).comp
          (f := fun p : (V → E) × (V → (Fin r → V) → Fin r → E) =>
            (p.1 (α 0), p.2 (α 0) (Fin.tail α))) (by fun_prop)
      have hm1 : Measurable fun p : 𝒟 × (V → (Σ p : ℕ, Fin p → V) → 𝒟) =>
          (ℓ a p.1, fun n => Φ (ℓ a p.1 n) (p.2 n)) :=
        (hΦ.prodMk_uncurry_apply).comp (hℓa.prodMap measurable_id)
      have hm2 : Measurable fun p : 𝒟' × (V → (Σ p : ℕ, Fin p → V) → 𝒟') =>
          (G 0 a Fin.elim0 p.1, fun n => Ψ (G 0 a Fin.elim0 p.1 n) (p.2 n)) :=
        (hΨ.prodMk_uncurry_apply).comp (hGa.prodMap measurable_id)
      rw [← hR.map_eq, ← hR'.map_eq, Measure.map_map hm1 hR.measurable,
        Measure.map_map hm2 hR'.measurable] at key
      have key' := congrArg (Measure.map fun (p : (V → E) × (V → (Fin r → V) → Fin r → E))
          (α : Fin (r + 1) → V) => (Fin.cons (p.1 (α 0)) (p.2 (α 0) (Fin.tail α)) :
            Fin (r + 1) → E)) key
      rw [Measure.map_map hglue (hm1.comp hR.measurable),
        Measure.map_map hglue (hm2.comp hR'.measurable)] at key'
      convert key' using 2
      · funext s α
        obtain ⟨n, β, rfl⟩ : ∃ n β, α = Fin.cons n β := ⟨_, _, (Fin.cons_self_tail α).symm⟩
        rw [hπ, pathLabel_cons]
        rfl
      · funext s α
        obtain ⟨n, β, rfl⟩ : ∃ n β, α = Fin.cons n β := ⟨_, _, (Fin.cons_self_tail α).symm⟩
        rw [pathLabel_cons]
        rfl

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
  · refine measurable_pi_iff.2 fun α => measurable_pi_iff.2 fun i => ?_
    exact Measurable.apply_countable_index
      (f := fun γ (s : (Σ p : ℕ, Fin p → V) → 𝒟) => pathLabel F s r γ i)
      (fun γ => ((measurable_pathLabel (A := PUnit.{u + 1}) (F := fun p _ => F p)
        (fun p => (hF p).comp measurable_snd) r γ).comp
          (measurable_prodMk_left (x := PUnit.unit))).eval) hπm'.eval
  · exact measurable_pi_iff.2 fun α => (measurable_pathLabel (A := PUnit.{u + 1})
      (F := fun p _ => G p) (fun p => (hG p).comp measurable_snd) r α).comp
        (measurable_prodMk_left (x := PUnit.unit))

end Gluing

section PathMark

variable {Ω T S X : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  [MeasurableSpace X] {P : Measure Ω} (r : ℕ) {ζ : ℕ → ℝ} {τ : ℕ → Measure T}
  [∀ p, IsProbabilityMeasure (τ p)] {τ' : ℕ → Measure S} [∀ p, IsProbabilityMeasure (τ' p)]
  {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

private lemma measurable_snd_comp_prodMk_eval {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {p : ℕ} (n : ℕ) : Measurable
    fun q : (Fin p → ℝ≥0∞ × X) × ((ℕ → ℝ≥0∞) × (ℕ → T)) => (Prod.snd ∘ q.1, q.2.2 n) :=
  (measurable_pi_iff.2 fun i => by simp only [Function.comp_apply]; fun_prop).prodMk
    (by fun_prop)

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
    · obtain ⟨σ, hσ, hlaw⟩ := exists_perm_identDistrib_ranked_marks_parameter (hζ0 p hp) (hζ1 p hp)
        (hW p) (hW0 p hp) (hF p) (hF' p) (hτ p hp)
      exact ⟨σ, hσ, fun _ => hlaw⟩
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
    (σ := fun p x => σ p (Prod.snd ∘ x)) (fun p => (hσ p).comp
      (f := fun q : (Fin p → ℝ≥0∞ × X) × (ℕ → ℝ≥0∞) × (ℕ → T) => (Prod.snd ∘ q.1, q.2))
      ((measurable_pi_iff.2 fun i => by simp only [Function.comp_apply]; fun_prop).prodMk
        measurable_snd)) fun p hp x => hloc p hp (Prod.snd ∘ x)
  have hz := hasLaw_cascade_zip h
  -- the marks in the labels on a path
  have hsnd (s : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → T)) (α : Fin r → ℕ) :
      Prod.snd ∘ pathLabel A s r α = pathMark(F, fun v => (s v).2) α :=
    pathLabel_comp Prod.snd Prod.snd (fun _ _ _ _ => rfl) s r α
  have hsnd' (s : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → S)) (α : Fin r → ℕ) :
      Prod.snd ∘ pathLabel B s r α = pathMark(F', fun v => (s v).2) α :=
    pathLabel_comp Prod.snd Prod.snd (fun _ _ _ _ => rfl) s r α
  refine ⟨fun ω => π fun v => (u ω v, η ω v), hπm.comp_aemeasurable hz.aemeasurable,
    fun ω => hπo _, ?_⟩
  have hl := HasLaw.comp (Y := fun s α => pathLabel A s r (π s α)) ⟨hπ.aemeasurable_fst, rfl⟩ hz
  have hl' := HasLaw.comp (Y := fun s α => pathLabel B s r α)
    ⟨hπ.aemeasurable_snd, hπ.map_eq.symm⟩ (hasLaw_cascade_zip (ζ := ζ) (τ := τ') HasLaw.id)
  convert hl.identDistrib hl' using 1
  · funext ω α i
    have h2 := hsnd (fun v => (u ω v, η ω v)) (π (fun v => (u ω v, η ω v)) α)
    refine Prod.ext ?_ (congrFun h2 i).symm
    simp only [Function.comp_apply]
    rw [pathLabel_apply]
    exact congrArg (fun y => _ * W i y _) (funext fun j => congrFun h2.symm _)
  · funext z α i
    refine Prod.ext ?_ (congrFun (hsnd' (fun v => (z.1 v, z.2 v)) α) i).symm
    simp only [Function.comp_apply]
    rw [pathLabel_apply]
    rfl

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
    rw [this, hs, Measure.map_smul, hτ p hp, smul_smul, ENNReal.inv_mul_cancel
      (by simp [ENNReal.rpow_eq_zero_iff, hc0 p hp, hc p hp])
      (by simp [ENNReal.rpow_eq_top_iff, hc0 p hp, hc p hp]), one_smul, Measure.map_id']
    exact (hΦ p).aemeasurable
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
