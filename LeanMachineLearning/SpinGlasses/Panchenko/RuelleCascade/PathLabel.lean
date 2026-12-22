/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafLabel
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Labels along the paths of a tree that depend on the labels above them

In `SpinGlasses.leafLabel` the label of a child `n` of a vertex `γ` is a function of the data of
`γ` and of `n`. Here it may also depend on the labels on the path from the root to `γ`. The labels
on the path to a vertex are defined by recursion over the levels. If the data are independent, this
generates the labels from the root with transition functions, as for the sequence `z` in
Panchenko's book, Eqs. (4.28)–(4.31).

## Main definitions and results

* `SpinGlasses.pathLabel`: the labels on the path to a vertex.
* `SpinGlasses.pathLabel_snoc`, `SpinGlasses.pathLabel_cons`: the recursions from the last level
  and from the root.
* `SpinGlasses.pathLabel_apply`: the label at one level as a function of the labels above it.
* `SpinGlasses.pathLabel_eq_leafLabel`: without dependence on the path, the labels are those of
  `leafLabel`.
* `SpinGlasses.measurable_pathLabel`: measurability in the data and in a parameter.
* `SpinGlasses.exists_measurable_pathMark_eq`: the marks on a path are a function of the labels on
  the path.
* `pathMark(F, η) α`, a notation: the marks on the path to `α`, when the mark of a child is the
  function `F p` of the marks above it and of its own label in the family `η`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.2.
-/

@[expose] public section

open MeasureTheory Function

namespace SpinGlasses

variable {V 𝒟 E : Type*}

/-- The labels on the path from the root to the vertex `α`, when the label of a child depends on the
labels on the path to its parent: the child `n` of the vertex `γ` of level `p` has the label
`F p x (s γ) n`, where `x` is the family of the labels on the path to `γ` and `s γ` is the data of
the vertex `γ`. -/
def pathLabel (F : (p : ℕ) → (Fin p → E) → 𝒟 → V → E) (s : (Σ p : ℕ, Fin p → V) → 𝒟) :
    (r : ℕ) → (Fin r → V) → Fin r → E
  | 0, _ => Fin.elim0
  | r + 1, α => Fin.snoc (pathLabel F s r (Fin.init α))
      (F r (pathLabel F s r (Fin.init α)) (s ⟨r, Fin.init α⟩) (α (Fin.last r)))

variable (F : (p : ℕ) → (Fin p → E) → 𝒟 → V → E) (s : (Σ p : ℕ, Fin p → V) → 𝒟)

/-- The path to the root has no labels. -/
theorem pathLabel_zero (α : Fin 0 → V) : pathLabel F s 0 α = Fin.elim0 := rfl

/-- The labels on the path to the child `n` of the vertex `α`. -/
theorem pathLabel_snoc {r : ℕ} (α : Fin r → V) (n : V) :
    pathLabel F s (r + 1) (Fin.snoc α n) =
      Fin.snoc (pathLabel F s r α) (F r (pathLabel F s r α) (s ⟨r, α⟩) n) := by
  simp only [pathLabel, Fin.init_snoc, Fin.snoc_last]

/-- The labels on the path through the child `n` of the root to the vertex `β` below it. -/
theorem pathLabel_cons {r : ℕ} (n : V) (β : Fin r → V) :
    pathLabel F s (r + 1) (Fin.cons n β) =
      Fin.cons (F 0 Fin.elim0 (s ⟨0, Fin.elim0⟩) n)
        (pathLabel (fun p x => F (p + 1) (Fin.cons (F 0 Fin.elim0 (s ⟨0, Fin.elim0⟩) n) x))
          (fun v => s ⟨v.1 + 1, Fin.cons n v.2⟩) r β) := by
  induction r with
  | zero =>
    obtain rfl : β = Fin.elim0 := Subsingleton.elim _ _
    have h : (Fin.cons n Fin.elim0 : Fin 1 → V) = Fin.snoc Fin.elim0 n := by
      funext i; rw [Fin.fin_one_eq_zero i]; rfl
    rw [h, pathLabel_snoc]
    funext i; rw [Fin.fin_one_eq_zero i]; rfl
  | succ r ih =>
    obtain ⟨γ, m, rfl⟩ : ∃ γ m, β = Fin.snoc γ m := ⟨_, _, (Fin.snoc_init_self β).symm⟩
    rw [Fin.cons_snoc_eq_snoc_cons, pathLabel_snoc, ih, pathLabel_snoc, Fin.cons_snoc_eq_snoc_cons]

/-- If the labels of the children do not depend on the path, `pathLabel` is `leafLabel`. -/
theorem pathLabel_eq_leafLabel (f : ℕ → 𝒟 → V → E) (r : ℕ) (α : Fin r → V) :
    pathLabel (fun p _ => f p) s r α = leafLabel (fun v => f v.1 (s v)) α := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    obtain ⟨γ, m, rfl⟩ : ∃ γ m, α = Fin.snoc γ m := ⟨_, _, (Fin.snoc_init_self α).symm⟩
    rw [pathLabel_snoc, leafLabel_snoc, ih]

/-- The label at level `i` on the path to `α` is a function of the labels at the lower levels. -/
theorem pathLabel_apply {r : ℕ} (α : Fin r → V) (i : Fin r) :
    pathLabel F s r α i = F i (fun j => pathLabel F s r α (Fin.castLE i.isLt.le j))
      (s ⟨i, Fin.take i i.isLt.le α⟩) (α i) := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    obtain ⟨γ, m, rfl⟩ : ∃ γ m, α = Fin.snoc γ m := ⟨_, _, (Fin.snoc_init_self α).symm⟩
    have h (k : ℕ) (hk : k ≤ r) : Fin.take k (hk.trans r.le_succ)
        (Fin.snoc γ m : Fin (r + 1) → V) = Fin.take k hk γ := by
      rw [← Fin.take_init k hk, Fin.init_snoc]
    have h' (k : ℕ) (hk : k ≤ r) : (fun j : Fin k => pathLabel F s (r + 1) (Fin.snoc γ m)
        (Fin.castLE (hk.trans r.le_succ) j)) = fun j => pathLabel F s r γ (Fin.castLE hk j) :=
      funext fun j => by
        rw [pathLabel_snoc]
        exact Fin.snoc_castSucc (α := fun _ => E) _ _ (Fin.castLE hk j)
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [h' r le_rfl, h r le_rfl, pathLabel_snoc, Fin.snoc_last, Fin.snoc_last]
      rfl
    | cast i =>
      simp only [Fin.val_castSucc]
      rw [h' i i.isLt.le, h i i.isLt.le, pathLabel_snoc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ih γ i

/-- A map of the labels that is compatible with the recursion maps the labels on every path. -/
theorem pathLabel_comp {𝒟' E' : Type*} {F : (p : ℕ) → (Fin p → E) → 𝒟 → V → E}
    {G : (p : ℕ) → (Fin p → E') → 𝒟' → V → E'} (g : E → E') (h : 𝒟 → 𝒟')
    (hg : ∀ p x d n, g (F p x d n) = G p (g ∘ x) (h d) n) (s : (Σ p : ℕ, Fin p → V) → 𝒟) (r : ℕ)
    (α : Fin r → V) : (g ∘ pathLabel F s r α) = pathLabel G (fun v => h (s v)) r α := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    obtain ⟨γ, m, rfl⟩ : ∃ γ m, α = Fin.snoc γ m := ⟨_, _, (Fin.snoc_init_self α).symm⟩
    rw [pathLabel_snoc, pathLabel_snoc, Fin.comp_snoc, hg, ih]

/-- The labels on a path are measurable functions of a parameter and of the data. -/
theorem measurable_pathLabel {A : Type*} [MeasurableSpace 𝒟] [MeasurableSpace E]
    [MeasurableSpace A] {F : (p : ℕ) → A → (Fin p → E) → 𝒟 → V → E}
    (hF : ∀ p, Measurable fun q : A × (Fin p → E) × 𝒟 => F p q.1 q.2.1 q.2.2) (r : ℕ)
    (α : Fin r → V) : Measurable fun q : A × ((Σ p : ℕ, Fin p → V) → 𝒟) =>
      pathLabel (fun p => F p q.1) q.2 r α := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    obtain ⟨γ, m, rfl⟩ : ∃ γ m, α = Fin.snoc γ m := ⟨_, _, (Fin.snoc_init_self α).symm⟩
    simp only [pathLabel_snoc]
    refine measurable_pi_iff.2 fun i => ?_
    have h := ((hF r).comp (f := fun q : A × ((Σ p : ℕ, Fin p → V) → 𝒟) =>
      (q.1, (pathLabel (fun p => F p q.1) q.2 r γ, q.2 ⟨r, γ⟩)))
      (measurable_fst.prodMk ((ih γ).prodMk (by fun_prop)))).eval (a := m)
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Function.comp_def] using h
    | cast i => simpa only [Fin.snoc_castSucc] using (ih γ).eval (a := i)

/-! ### Marks generated from independent labels -/

/-- The marks on the path to a vertex: the mark of a child is the function `F p` of the marks on the
path to its parent and of the label of the child in the family `η`. If the labels are independent
with the laws `τ p`, the marks are generated from the root with the transition functions
`x ↦ (τ p).map (F p x)`. -/
scoped notation "pathMark(" F ", " η ")" =>
  pathLabel (fun p x (d : _ → _) n => F p x (d n)) η _

/-- The marks on a path are measurable functions of the labels. -/
theorem measurable_pathMark {T : Type*} [MeasurableSpace T] [MeasurableSpace E]
    {F : (p : ℕ) → (Fin p → E) → T → E} (hF : ∀ p, Measurable (uncurry (F p))) {r : ℕ}
    (α : Fin r → V) :
    Measurable fun v : (Σ p : ℕ, Fin p → V) → V → T => pathMark(F, v) α :=
  (measurable_pathLabel (A := Unit) (F := fun p _ x (d : V → T) n => F p x (d n)) (fun p =>
    measurable_pi_iff.2 fun n => (hF p).comp (f := fun q : Unit × (Fin p → E) × (V → T) =>
      (q.2.1, q.2.2 n)) (by fun_prop)) r α).comp (measurable_prodMk_left (x := ()))

/-- **The marks on a path are a function of the labels on the path.** There is one measurable
function `Θ r a` of the labels for each depth `r`, also measurable in the parameter `a`. The last
mark is the transition function applied to the earlier marks and the last label. -/
theorem exists_measurable_pathMark_eq {A T E : Type*} [MeasurableSpace A] [MeasurableSpace T]
    [MeasurableSpace E] {F : (p : ℕ) → A → (Fin p → E) → T → E}
    (hF : ∀ p, Measurable fun q : A × (Fin p → E) × T => F p q.1 q.2.1 q.2.2) :
    ∃ Θ : (r : ℕ) → A → (Fin r → T) → Fin r → E, (∀ r, Measurable (uncurry (Θ r))) ∧
      (∀ r a θ t, Θ (r + 1) a (Fin.snoc θ t) = Fin.snoc (Θ r a θ) (F r a (Θ r a θ) t)) ∧
      ∀ (r : ℕ) {V : Type*} (a : A) (v : (Σ p : ℕ, Fin p → V) → V → T) (α : Fin r → V),
        pathMark((fun p => F p a), v) α = Θ r a (leafLabel v α) := by
  let Θ : (r : ℕ) → A → (Fin r → T) → Fin r → E := fun r => Nat.rec (fun _ _ => Fin.elim0)
    (fun r Θ a θ => Fin.snoc (Θ a (Fin.init θ)) (F r a (Θ a (Fin.init θ)) (θ (Fin.last r)))) r
  have hs (r a θ t) : Θ (r + 1) a (Fin.snoc θ t) = Fin.snoc (Θ r a θ) (F r a (Θ r a θ) t) := by
    change Fin.snoc (α := fun _ => E) (Θ r a (Fin.init (Fin.snoc θ t : Fin (r + 1) → T)))
      (F r a (Θ r a (Fin.init (Fin.snoc θ t : Fin (r + 1) → T)))
        ((Fin.snoc θ t : Fin (r + 1) → T) (Fin.last r))) = _
    rw [Fin.init_snoc, Fin.snoc_last]
  refine ⟨Θ, fun r => ?_, hs, fun r => ?_⟩
  · induction r with
    | zero => exact measurable_const
    | succ r ih =>
      have hi : Measurable fun q : A × (Fin (r + 1) → T) => Θ r q.1 (Fin.init q.2) :=
        ih.comp (f := fun q : A × (Fin (r + 1) → T) => (q.1, Fin.init q.2))
          (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
            (measurable_pi_apply i.castSucc).comp measurable_snd))
      exact (measurable_fin_snoc_pair (α := fun _ => E)).comp (hi.prodMk ((hF r).comp
        (f := fun q : A × (Fin (r + 1) → T) => (q.1, Θ r q.1 (Fin.init q.2), q.2 (Fin.last r)))
          (measurable_fst.prodMk (hi.prodMk (by fun_prop)))))
  · induction r with
    | zero => exact fun a v α => Subsingleton.elim _ _
    | succ r ih =>
      intro V a v α
      obtain ⟨γ, m, rfl⟩ : ∃ γ m, α = Fin.snoc γ m := ⟨_, _, (Fin.snoc_init_self α).symm⟩
      simp only [pathLabel_snoc, leafLabel_snoc, hs, ih]


end SpinGlasses
