/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiCompInjective
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeData
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeTree

/-!
# Gluing random permutations of the children to a random permutation of the leaves

Every vertex `v` of the tree with leaves `Fin r → V` carries independent data `s v`, whose law
depends on the level of `v` only.  The data determine a permutation of the children of `v`.  These
local permutations are glued from the root downwards: the root child `n` goes to `σ n`, and the
subtree below `n` goes to the subtree below `σ n`, permuted by the permutation glued from the data
below `σ n`.  The result is a permutation of the leaves that preserves the common prefixes.

If at every vertex the local permutation takes the family of the labels `f` of the children to a
family with the law of the labels `g`, then the glued permutation does so for the labels on all the
paths from the root to the leaves, jointly.  The reason is that the data below the children are
i.i.d. and independent of the permutation of the children
(`MeasureTheory.Measure.measurePreserving_prodMk_comp_infinitePi`).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4, the proof of
  Theorem 2.11, Eqs. (2.89)–(2.93).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {V 𝒟 E : Type*} [MeasurableSpace 𝒟] [MeasurableSpace E] [Countable V] [MeasurableSpace V]
  [MeasurableSingletonClass V]

/-- The labels on the path to a leaf that depends on the vertex data in a measurable way are
measurable functions of the data. -/
theorem measurable_leafLabel_data {r : ℕ} {f : ℕ → 𝒟 → V → E} (hf : ∀ p, Measurable (f p))
    {π : ((Σ p : ℕ, Fin p → V) → 𝒟) → (Fin r → V) → Fin r → V} (hπ : Measurable π) :
    Measurable fun (s : (Σ p : ℕ, Fin p → V) → 𝒟) α =>
      leafLabel (fun p γ => f p (s ⟨p, γ⟩)) (π s α) := by
  refine measurable_pi_iff.2 fun α => measurable_pi_iff.2 fun i => ?_
  refine Measurable.apply_countable_index (f := fun γ (s : (Σ p : ℕ, Fin p → V) → 𝒟) =>
    leafLabel (fun p γ => f p (s ⟨p, γ⟩)) γ i) (fun γ => ?_) ((measurable_pi_apply α).comp hπ)
  simp only [leafLabel_def]
  have := hf i
  fun_prop

/-- **Local permutations glue to a permutation of the leaves.**  Let the data of the vertices of the
tree be independent, with the law `𝔡 p` at level `p`.  Let `f p d n` and `g p d n` be two labels of
the child `n` of a vertex of level `p` with data `d`, and let `σ p d` be a permutation of the
children.  Suppose that the permuted family `n ↦ f p d (σ p d n)` has the law of `n ↦ g p d n`.
There is a random permutation `π` of the leaves that preserves the number of common vertices of two
leaves, such that the labels `f` on the paths to the leaves `π α`, for all the leaves `α` jointly,
have the law of the labels `g` on the paths to the leaves `α`. -/
theorem exists_perm_identDistrib_leafLabel [DecidableEq V] (r : ℕ) (𝔡 : ℕ → Measure 𝒟)
    [∀ p, IsProbabilityMeasure (𝔡 p)] {f g : ℕ → 𝒟 → V → E} (hf : ∀ p, Measurable (f p))
    (hg : ∀ p, Measurable (g p)) {σ : ℕ → 𝒟 → Equiv.Perm V}
    (hσ : ∀ p, Measurable fun d n => σ p d n)
    (h : ∀ p, IdentDistrib (fun d n => f p d (σ p d n)) (g p) (𝔡 p) (𝔡 p)) :
    ∃ π : ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin r → V),
      (Measurable fun s α => π s α) ∧
      (∀ s α β, prefixOverlap (π s α) (π s β) = prefixOverlap α β) ∧
      IdentDistrib (fun s α => leafLabel (fun p γ => f p (s ⟨p, γ⟩)) (π s α))
        (fun s α => leafLabel (fun p γ => g p (s ⟨p, γ⟩)) α)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1) := by
  induction r generalizing 𝔡 f g σ with
  | zero =>
    exact ⟨fun _ => 1, by fun_prop, fun _ _ _ => rfl, .of_ae_eq
      (measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun i => i.elim0).aemeasurable
      (.of_forall fun s => funext fun α => funext fun i => i.elim0)⟩
  | succ r ih =>
    obtain ⟨π', hπ'm, hπ'o, hπ'⟩ := ih (fun p => 𝔡 (p + 1)) (fun p => hf (p + 1))
      (fun p => hg (p + 1)) (fun p => hσ (p + 1)) fun p => h (p + 1)
    -- the root, the data below the root child `n`, and the glued permutation
    let o : Σ p : ℕ, Fin p → V := ⟨0, fun i => i.elim0⟩
    let below : V → ((Σ p : ℕ, Fin p → V) → 𝒟) → (Σ p : ℕ, Fin p → V) → 𝒟 :=
      fun n s v => s ⟨v.1 + 1, Fin.cons n v.2⟩
    let e := Fin.consEquiv fun _ : Fin (r + 1) => V
    let π : ((Σ p : ℕ, Fin p → V) → 𝒟) → Equiv.Perm (Fin (r + 1) → V) := fun s =>
      e.symm.trans ((Equiv.prodShear (σ 0 (s o)) fun n => π' (below (σ 0 (s o) n) s)).trans e)
    have hπ : ∀ s α, π s α = Fin.cons (σ 0 (s o) (α 0))
      (π' (below (σ 0 (s o) (α 0)) s) (Fin.tail α)) := fun s α => rfl
    have hσm : ∀ n, Measurable fun s : (Σ p : ℕ, Fin p → V) → 𝒟 => σ 0 (s o) n := fun n =>
      (measurable_pi_apply n).comp ((hσ 0).comp (measurable_pi_apply o))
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
    -- the labels at the root and the families of the labels below the root children
    have hF := measurable_leafLabel_data (fun p => hf (p + 1)) hπ'm
    have hG := measurable_leafLabel_data (r := r) (fun p => hg (p + 1)) (π := fun _ α => α)
      measurable_const
    have hind : iIndepFun (fun v (s : (Σ p : ℕ, Fin p → V) → 𝒟) => s v)
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1) :=
      iIndepFun_infinitePi (X := fun _ d => d) fun _ => measurable_id
    have hlaw := fun v : Σ p : ℕ, Fin p → V =>
      (measurePreserving_eval_infinitePi (fun v : Σ p : ℕ, Fin p → V => 𝔡 v.1) v).hasLaw
    have hl1 := hasLaw_cascadeRoot_subtreeMap _ measurable_pi_apply hind 𝔡 hlaw
      (measurable_id (α := 𝒟)) hF
    have hl2 := hasLaw_cascadeRoot_subtreeMap _ measurable_pi_apply hind 𝔡 hlaw (hg 0) hG
    have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.infinitePi
      fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)) hF.aemeasurable).2 inferInstance
    rw [Measure.map_id] at hl1
    rw [← hπ'.map_eq, ← (h 0).map_eq] at hl2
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

/-- **Local permutations glue to a permutation of the leaves**, for random vertex data.  This is
`exists_perm_identDistrib_leafLabel` for independent data `D v` on any probability space. -/
theorem exists_perm_identDistrib_leafLabel_of_iIndepFun [DecidableEq V] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (r : ℕ) (𝔡 : ℕ → Measure 𝒟)
    [∀ p, IsProbabilityMeasure (𝔡 p)] {D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟}
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    {f g : ℕ → 𝒟 → V → E} (hf : ∀ p, Measurable (f p)) (hg : ∀ p, Measurable (g p))
    {σ : ℕ → 𝒟 → Equiv.Perm V} (hσ : ∀ p, Measurable fun d n => σ p d n)
    (h : ∀ p, IdentDistrib (fun d n => f p d (σ p d n)) (g p) (𝔡 p) (𝔡 p)) :
    ∃ π : Ω → Equiv.Perm (Fin r → V), (Measurable fun ω α => π ω α) ∧
      (∀ ω α β, prefixOverlap (π ω α) (π ω β) = prefixOverlap α β) ∧
      IdentDistrib (fun ω α => leafLabel (fun p γ => f p (D ⟨p, γ⟩ ω)) (π ω α))
        (fun ω α => leafLabel (fun p γ => g p (D ⟨p, γ⟩ ω)) α) P P := by
  obtain ⟨π, hπm, hπo, hπ⟩ := exists_perm_identDistrib_leafLabel r 𝔡 hf hg hσ h
  have hDm' : Measurable fun ω v => D v ω := measurable_pi_iff.2 hDm
  have hmp := (hD.hasLaw_infinitePi hDlaw hDm'.aemeasurable).measurePreserving hDm'
  exact ⟨fun ω => π fun v => D v ω, hπm.comp hDm', fun ω => hπo _,
    (hmp.identDistrib_comp (measurable_leafLabel_data hf hπm)).trans (hπ.trans
      (hmp.identDistrib_comp (measurable_leafLabel_data hg (π := fun _ α => α)
        measurable_const)).symm)⟩

end SpinGlasses
