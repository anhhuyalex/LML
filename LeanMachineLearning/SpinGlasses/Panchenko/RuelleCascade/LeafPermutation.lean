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

/-!
# Random permutations of the leaves of a tree

Every vertex `v` of the tree with leaves `Fin r → V` carries independent data `s v`, whose law
depends only on the level of `v`. The data determine a permutation of the children of `v`. These
local permutations are glued from the root downwards: the child `n` of the root goes to `σ n`, and
the tree below `n` goes to the tree below `σ n`, permuted by the permutation glued from the data
below `σ n`. The result is a permutation of the leaves that preserves the common prefixes.

If at every vertex the local permutation takes the family of the labels `f` of the children to a
family with the law of the labels `g`, then the glued permutation does so for the labels on all the
paths from the root to the leaves, jointly. The reason is that the data below the children are
i.i.d. and independent of the permutation of the children
(`MeasureTheory.Measure.measurePreserving_prodMk_comp_infinitePi`).

For a Ruelle cascade with labels, the local permutation is the one of Theorem 2.6 of Panchenko's
book, which puts the points multiplied by a function of the labels in decreasing order.

## Main results

* `SpinGlasses.exists_perm_identDistrib_leafLabel`: local permutations glue to a permutation of the
  leaves.
* `SpinGlasses.exists_perm_identDistrib_cascade_marks`: the application to a Ruelle cascade with
  labels.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.3, the proof of
  Theorem 2.11, Eqs. (2.89)–(2.93).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Fin
open scoped ENNReal

namespace SpinGlasses

section Gluing

variable {V 𝒟 𝒟' E : Type*} [MeasurableSpace 𝒟] [MeasurableSpace 𝒟'] [MeasurableSpace E]
  [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The labels on the path to a leaf that depends on the data in a measurable way are measurable
functions of the data. -/
theorem measurable_leafLabel_comp {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {lab : Ω → (Σ p : ℕ, Fin p → V) → V → E} (hlab : Measurable lab)
    {π : Ω → (Fin r → V) → Fin r → V} (hπ : Measurable π) :
    Measurable fun ω α => leafLabel (lab ω) (π ω α) :=
  measurable_pi_iff.2 fun _ => Measurable.apply_countable_index
    (f := fun γ ω => leafLabel (lab ω) γ) (fun γ => measurable_leafLabel hlab γ) hπ.eval

/-- **Local permutations glue to a permutation of the leaves.** Let the data of the vertices of the
tree be independent, with the law `𝔡 p` at level `p`. Let `f p d n` be a label of the child `n` of a
vertex of level `p` with the data `d`, and let `σ p d` be a permutation of the children. Suppose
that, for `p < r`, the permuted family `n ↦ f p d (σ p d n)` has the law of a family `n ↦ g p d' n`,
where `d'` has the law `𝔡' p`. There is a random permutation `π` of the leaves that preserves the
number of common vertices of two leaves, such that the labels `f` on the paths to the leaves `π α`,
for all the leaves `α` jointly, have the law of the labels `g` on the paths to the leaves `α`, for
independent data with the laws `𝔡'`. -/
theorem exists_perm_identDistrib_leafLabel [DecidableEq V] (r : ℕ) (𝔡 : ℕ → Measure 𝒟)
    [∀ p, IsProbabilityMeasure (𝔡 p)] (𝔡' : ℕ → Measure 𝒟') [∀ p, IsProbabilityMeasure (𝔡' p)]
    {f : ℕ → 𝒟 → V → E} {g : ℕ → 𝒟' → V → E} (hf : ∀ p, Measurable (f p))
    (hg : ∀ p, Measurable (g p)) {σ : ℕ → 𝒟 → Equiv.Perm V}
    (hσ : ∀ p, Measurable fun d n => σ p d n)
    (h : ∀ p < r, IdentDistrib (fun d n => f p d (σ p d n)) (g p) (𝔡 p) (𝔡' p)) :
    ∃ π : ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin r → V),
      (Measurable fun s α => π s α) ∧
      (∀ s α β, prefixOverlap (π s α) (π s β) = prefixOverlap α β) ∧
      IdentDistrib (fun s α => leafLabel (fun v => f v.1 (s v)) (π s α))
        (fun s α => leafLabel (fun v => g v.1 (s v)) α)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡' v.1) := by
  induction r generalizing 𝔡 𝔡' f g σ with
  | zero =>
    refine ⟨fun _ => 1, by fun_prop, fun _ _ _ => rfl, ?_⟩
    have e (lab : (Σ p : ℕ, Fin p → V) → V → E) : leafLabel (r := 0) lab = fun _ => Fin.elim0 :=
      Subsingleton.elim _ _
    simp only [e]
    exact ⟨by fun_prop, by fun_prop, by simp⟩
  | succ r ih =>
    obtain ⟨π', hπ'm, hπ'o, hπ'⟩ := ih (fun p => 𝔡 (p + 1)) (fun p => 𝔡' (p + 1))
      (fun p => hf (p + 1)) (fun p => hg (p + 1)) (fun p => hσ (p + 1))
      fun p hp => h (p + 1) (by omega)
    -- the root, the data below the root child `n`, and the glued permutation
    let o : Σ p : ℕ, Fin p → V := ⟨0, Fin.elim0⟩
    let below : V → ((Σ p : ℕ, Fin p → V) → 𝒟) → (Σ p : ℕ, Fin p → V) → 𝒟 :=
      fun n s v => s ⟨v.1 + 1, Fin.cons n v.2⟩
    let e := Fin.consEquiv fun _ : Fin (r + 1) => V
    let π : ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin (r + 1) → V) := fun s =>
      e.symm.trans ((Equiv.prodShear (σ 0 (s o)) fun n => π' (below (σ 0 (s o) n) s)).trans e)
    have hπ : ∀ s α, π s α = Fin.cons (σ 0 (s o) (α 0))
      (π' (below (σ 0 (s o) (α 0)) s) (Fin.tail α)) := fun s α => rfl
    have hσm : ∀ n, Measurable fun s : (Σ p : ℕ, Fin p → V) → 𝒟 => σ 0 (s o) n := fun n =>
      (hσ 0).eval.comp (measurable_pi_apply o)
    have hπm : Measurable fun s α => π s α := by
      refine measurable_pi_iff.2 fun α => measurable_pi_iff.2 fun i => ?_
      simp only [hπ]
      cases i using Fin.cases with
      | zero => exact hσm (α 0)
      | succ j =>
        have hb : ∀ n, Measurable (below n) := fun n =>
          measurable_pi_iff.2 fun v => measurable_pi_apply _
        exact Measurable.apply_countable_index (f := fun n s => π' (below n s) (Fin.tail α) j)
          (fun n => ((hπ'm.comp (hb n)).eval (a := Fin.tail α)).eval) (hσm (α 0))
    refine ⟨π, hπm, fun s α β => Fin.ext ?_, ?_⟩
    · rw [hπ, hπ, prefixOverlap_cons, ← Fin.cons_self_tail α, ← Fin.cons_self_tail β,
        prefixOverlap_cons]
      simp only [Fin.cons_zero, Fin.tail_cons, (σ 0 (s o)).injective.eq_iff]
      split_ifs with h0
      · rw [h0, hπ'o]
      · rfl
    -- the labels at the root and the families of the labels below the children of the root
    have hF := measurable_leafLabel_comp (lab := fun (s : (Σ p : ℕ, Fin p → V) → 𝒟)
      (v : Σ p : ℕ, Fin p → V) => f (v.1 + 1) (s v)) (measurable_pi_iff.2 fun v =>
        (hf (v.1 + 1)).comp (measurable_pi_apply v)) hπ'm
    have hG := measurable_leafLabel_comp (r := r) (lab := fun (s : (Σ p : ℕ, Fin p → V) → 𝒟')
      (v : Σ p : ℕ, Fin p → V) => g (v.1 + 1) (s v)) (π := fun _ α => α)
        (measurable_pi_iff.2 fun v => (hg (v.1 + 1)).comp (measurable_pi_apply v)) measurable_const
    have hl1 := hasLaw_root_subtrees_map (V := V) 𝔡 measurable_id hF
    have hl2 := hasLaw_root_subtrees_map (V := V) 𝔡' (hg 0) hG
    have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.infinitePi
      fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)) hF.aemeasurable).2 inferInstance
    rw [Measure.map_id] at hl1
    rw [← hπ'.map_eq, ← (h 0 r.succ_pos).map_eq] at hl2
    have hf0 : Measurable fun d n => f 0 d (σ 0 d n) := measurable_pi_iff.2 fun n =>
      Measurable.apply_countable_index (f := fun k d => f 0 d k) (fun k => (hf 0).eval)
        (hσ 0).eval
    have hl3 := ((hf0.measurePreserving (𝔡 0)).prod (.id _) |>.comp
      (Measure.measurePreserving_prodMk_comp_infinitePi (𝔡 0) _ (hσ 0)
        (.of_forall fun d => (σ 0 d).injective))).hasLaw.comp hl1
    have hglue : Measurable fun (p : (V → E) × (V → (Fin r → V) → Fin r → E))
        (α : Fin (r + 1) → V) => (Fin.cons (p.1 (α 0)) (p.2 (α 0) (Fin.tail α)) :
          Fin (r + 1) → E) :=
      measurable_pi_iff.2 fun α => (measurable_fin_cons_pair (α := fun _ => E)).comp
        (f := fun p : (V → E) × (V → (Fin r → V) → Fin r → E) =>
          (p.1 (α 0), p.2 (α 0) (Fin.tail α))) (by fun_prop)
    convert (hl3.identDistrib hl2).comp hglue using 1
    · funext s α
      rw [hπ, leafLabel_cons]
      rfl
    · funext s α
      obtain ⟨n, β, rfl⟩ : ∃ n β, α = Fin.cons n β := ⟨_, _, (Fin.cons_self_tail α).symm⟩
      rw [leafLabel_cons]
      rfl

end Gluing

section Cascade

variable {Ω T S : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S] {P : Measure Ω}
  (r : ℕ) {ζ : ℕ → ℝ} {τ : ℕ → Measure T} [∀ p, IsProbabilityMeasure (τ p)] {τ' : ℕ → Measure S}
  [∀ p, IsProbabilityMeasure (τ' p)] {u : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
  {η : Ω → (Σ p : ℕ, Fin p → ℕ) → ℕ → T}

/-- **The points and the labels on the paths of a cascade** (Panchenko, Eq. (2.93)). Let `u` be the
points of a Ruelle cascade whose vertices have children with independent labels, with the law `τ p`
at level `p`. For `p < r` let `X p` have values in `(0, ∞)`, and let `Φ p` map the measure with
density `X p ^ ζ p` with respect to `τ p` to `c p ^ ζ p • τ' p`. There is a random permutation `π`
of the leaves that preserves the number of common vertices of two leaves, such that the pairs
`(u * X p (label) / c p, Φ p (label))` on the paths to the leaves `π α` have, jointly for all the
leaves `α` and all the levels, the law of the pairs of points and labels on the paths to the leaves
`α` in a cascade with the same parameters and the laws `τ' p` of the labels. -/
theorem exists_perm_identDistrib_cascade_marks (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    {X : ℕ → T → ℝ≥0∞} (hX : ∀ p, Measurable (X p)) (hX0 : ∀ p < r, ∀ᵐ y ∂τ p, 0 < X p y)
    (hXt : ∀ p < r, ∀ᵐ y ∂τ p, X p y < ∞) {Φ : ℕ → T → S} (hΦ : ∀ p, Measurable (Φ p))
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
  -- the permutation of the children of a vertex of level `p`
  have hloc : ∀ p, ∃ σ : (ℕ → ℝ≥0∞) × (ℕ → T) → Equiv.Perm ℕ, (Measurable fun d n => σ d n) ∧
      (p < r → IdentDistrib
        (fun d n => (d.1 (σ d n) * X p (d.2 (σ d n)) / c p, Φ p (d.2 (σ d n))))
        (fun (d : (ℕ → ℝ≥0∞) × (ℕ → S)) n => (d.1 n, d.2 n))
        ((rankedZetaPoissonLaw (ζ p)).prod (Measure.infinitePi fun _ : ℕ => τ p))
        ((rankedZetaPoissonLaw (ζ p)).prod (Measure.infinitePi fun _ : ℕ => τ' p))) := by
    intro p
    by_cases hp : p < r
    · obtain ⟨σ, hσ, -, hlaw⟩ := exists_perm_hasLaw_ranked_marks (hζ0 p hp) (hζ1 p hp) (hX p)
        (hX0 p hp) (hXt p hp) (hΦ p) (hc0 p hp) (hc p hp) (hτ p hp)
        (HasLaw.id (μ := (rankedZetaPoissonLaw (ζ p)).prod (Measure.infinitePi fun _ : ℕ => τ p)))
      exact ⟨σ, measurable_pi_iff.2 fun n => measurable_to_countable' fun m => hσ n m, fun _ =>
        (hlaw.identDistrib HasLaw.id).comp
          (u := fun (x : (ℕ → ℝ≥0∞) × (ℕ → S)) n => (x.1 n, x.2 n)) (by fun_prop)⟩
    · exact ⟨fun _ => 1, by fun_prop, fun h => absurd h hp⟩
  choose σ hσ hloc using hloc
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_leafLabel r _ _
    (f := fun p d n => (d.1 n * X p (d.2 n) / c p, Φ p (d.2 n)))
    (g := fun _ (d : (ℕ → ℝ≥0∞) × (ℕ → S)) n => (d.1 n, d.2 n))
    (fun p => by have := hX p; have := hΦ p; fun_prop) (fun p => by fun_prop) hσ hloc
  have hz := hasLaw_cascade_zip h
  have hz' := hasLaw_cascade_zip (ζ := ζ) (τ := τ') HasLaw.id
  have hm : Measurable fun (s : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → T)) α =>
      leafLabel (fun v n => ((s v).1 n * X v.1 ((s v).2 n) / c v.1, Φ v.1 ((s v).2 n))) (π s α) :=
    measurable_leafLabel_comp (measurable_pi_iff.2 fun v => by
      have := hX v.1; have := hΦ v.1; fun_prop) hπm
  have hm' : Measurable fun (s : (Σ p : ℕ, Fin p → ℕ) → (ℕ → ℝ≥0∞) × (ℕ → S))
      (α : Fin r → ℕ) => leafLabel (fun v n => ((s v).1 n, (s v).2 n)) α := by fun_prop
  exact ⟨fun ω => π fun v => (u ω v, η ω v), hπm.comp_aemeasurable hz.aemeasurable,
    fun ω => hπo _, ((hz.identDistrib HasLaw.id).comp hm).trans
      (hπ.trans ((hz'.identDistrib HasLaw.id).comp hm').symm)⟩

end Cascade

end SpinGlasses
