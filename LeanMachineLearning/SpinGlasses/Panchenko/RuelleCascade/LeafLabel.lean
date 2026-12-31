/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Fin.Tuple.Take

/-!
# Labels along the paths of a tree

Let the children of every vertex of a tree be labelled by a type `V`, for example `V = ℕ`. A vertex
of level `p` is a function `γ : Fin p → V`, so the set of all vertices is `Σ p : ℕ, Fin p → V`. The
leaves of the tree of depth `r` are the functions `α : Fin r → V`. Let `lab v n` be a label of the
child `n` of the vertex `v`. Then `leafLabel lab α` is the family of the labels on the path from the
root to the leaf `α`.

For the Ruelle probability cascades (Panchenko, Section 2.3) the points `u v n` are such labels, and
the weight of the leaf `α` is the product `∏ i, leafLabel u α i`.

## Main results

* `SpinGlasses.leafLabel_cons`, `SpinGlasses.leafLabel_snoc`: the labels on a path through a child
  of the root, and on a path that is continued by one step.
* `SpinGlasses.tsum_prod_leafLabel_mul_cons`: a sum over the leaves as a sum over the children of
  the root of the sums over the leaves below them.
-/

@[expose] public section

open scoped ENNReal

namespace SpinGlasses

variable {V T : Type*} {r : ℕ}

/-- The labels on the path from the root to the leaf `α`: the label at level `i` is the label of the
child `α i` of the vertex `(α 0, …, α (i - 1))`. -/
def leafLabel (lab : (Σ p : ℕ, Fin p → V) → V → T) (α : Fin r → V) (i : Fin r) : T :=
  lab ⟨i, Fin.take i i.isLt.le α⟩ (α i)

/-- The defining formula of `leafLabel`, for rewriting. -/
theorem leafLabel_def (lab : (Σ p : ℕ, Fin p → V) → V → T) (α : Fin r → V) (i : Fin r) :
    leafLabel lab α i = lab ⟨i, Fin.take i i.isLt.le α⟩ (α i) := rfl

/-- The labels on the path through the child `n` of the root to the leaf `β` below it: the label of
`n`, followed by the labels in the tree below `n`. -/
theorem leafLabel_cons (lab : (Σ p : ℕ, Fin p → V) → V → T) (n : V) (β : Fin r → V) :
    leafLabel lab (Fin.cons n β : Fin (r + 1) → V) = Fin.cons (lab ⟨0, Fin.elim0⟩ n)
      (leafLabel (fun v => lab ⟨v.1 + 1, Fin.cons n v.2⟩) β) := by
  funext i
  cases i using Fin.cases with
  | zero => exact congrArg (fun γ : Fin 0 → V => lab ⟨0, γ⟩ n) (Subsingleton.elim _ _)
  | succ i =>
    exact congrArg (fun γ : Fin (i + 1) → V => lab ⟨i + 1, γ⟩ (β i))
      (Fin.take_succ_cons n β i i.isLt.le)

/-- The labels on the path to the child `n` of the vertex `α`. -/
theorem leafLabel_snoc (lab : (Σ p : ℕ, Fin p → V) → V → T) (α : Fin r → V) (n : V) :
    leafLabel lab (Fin.snoc α n : Fin (r + 1) → V) =
      Fin.snoc (leafLabel lab α) (lab ⟨r, α⟩ n) := by
  have h (i : ℕ) (hi : i ≤ r) : Fin.take i (hi.trans r.le_succ) (Fin.snoc α n : Fin (r + 1) → V) =
      Fin.take i hi α := funext fun j => by
    have hj : j.val < r := j.isLt.trans_le hi
    simp [Fin.take, Fin.snoc, Fin.castLE, hj]
  funext i
  cases i using Fin.lastCases with
  | last =>
    simp only [leafLabel_def, Fin.snoc_last]
    exact congrArg (fun γ : Fin r → V => lab ⟨r, γ⟩ n) (h r le_rfl)
  | cast i =>
    simp only [leafLabel_def, Fin.snoc_castSucc]
    exact congrArg (fun γ : Fin i → V => lab ⟨i, γ⟩ (α i)) (h i i.isLt.le)

/-- **Summation over the leaves below the children of the root.** Here `u` and `lab` are two
families of labels, and the leaf `α` has the weight `∏ i, leafLabel u α i`. -/
theorem tsum_prod_leafLabel_mul_cons (u : (Σ p : ℕ, Fin p → V) → V → ℝ≥0∞)
    (lab : (Σ p : ℕ, Fin p → V) → V → T) (F : (Fin (r + 1) → T) → ℝ≥0∞) :
    ∑' α : Fin (r + 1) → V, (∏ i, leafLabel u α i) * F (leafLabel lab α) =
      ∑' n, u ⟨0, Fin.elim0⟩ n *
        ∑' β : Fin r → V, (∏ i, leafLabel (fun v => u ⟨v.1 + 1, Fin.cons n v.2⟩) β i) *
          F (Fin.cons (lab ⟨0, Fin.elim0⟩ n)
            (leafLabel (fun v => lab ⟨v.1 + 1, Fin.cons n v.2⟩) β)) := by
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => V).tsum_eq, tsum_prod']
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun β => ?_
  simp only [Fin.consEquiv_apply, leafLabel_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc]

/-- The labels on a path are measurable functions of the family of all labels. -/
@[fun_prop]
theorem measurable_leafLabel {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {lab : Ω → (Σ p : ℕ, Fin p → V) → V → T} (h : Measurable lab) (α : Fin r → V) :
    Measurable fun ω => leafLabel (lab ω) α := by
  simp only [measurable_pi_iff, leafLabel_def]
  fun_prop

end SpinGlasses
