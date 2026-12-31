/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PartitioningScheme

/-!
# Packing trees

The chaining functional `γ_α(T)` is an infimum over multiscale partitions of `T`. The dual
quantity is a supremum over multiscale packings: a *packing tree* starts from a set `A`, chooses a
finite set `N` of points of `A` at mutual distance more than some `ε`, and continues with the sets
`A ∩ B(s, α ε)`, `s ∈ N`. Its value is the smallest sum of the numbers `ε √(log |N|)` along a
branch.

The supremum of the values, as a functional of `A`, is the smallest functional which satisfies
the growth condition of Talagrand's partitioning scheme with the constant `1`. This gives both
halves of the duality: every functional with the growth condition is bounded below by it, and by
the partitioning scheme it bounds the chaining functional.

## Main definitions

* `Metric.HasPackingTree`: a set has a packing tree of a given value.
* `Metric.packingFunctional`: the supremum of the values.

## Main results

* `Metric.hasSeparatedGrowthAt_packingFunctional`: the growth condition.
* `Metric.mul_packingFunctional_le`: the lower bound for functionals with the growth condition.
* `Metric.chainingFunctional_le_packingFunctional`: the upper bound for the chaining functional.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Definitions 6.34 and 6.35 and Theorem 6.36.
* M. Talagrand, *Upper and Lower Bounds for Stochastic Processes*, second edition, Springer, 2021,
  Chapter 3.
-/

open Set
open scoped ENNReal NNReal

public section

namespace Metric

variable {T : Type*} [PseudoMetricSpace T] {F : Set T → ℝ≥0∞} {c α : ℝ} {A B : Set T} {b : ℝ≥0∞}

/-- **Packing trees.** `HasPackingTree α A b` means that there is a finite packing tree with the
root `A` and the value `b`. A single node has the value `0`. If `N ⊆ A` is a finite set of points at
mutual distance more than `ε`, and the sets `A ∩ B(s, α ε)` have trees of the values `b s`, `s ∈ N`,
then together they form a tree of the value `ε √(log |N|) + min_s b s`. -/
inductive HasPackingTree (α : ℝ) : Set T → ℝ≥0∞ → Prop
  | leaf (A : Set T) : HasPackingTree α A 0
  | node {A : Set T} {ε : ℝ} (hε : 0 < ε) {N : Finset T} (hN : N.Nonempty) (hNA : (N : Set T) ⊆ A)
      (hsep : (N : Set T).Pairwise fun s t => ε < dist s t) {b : T → ℝ≥0∞}
      (h : ∀ s ∈ N, HasPackingTree α (A ∩ closedBall s (α * ε)) (b s)) :
      HasPackingTree α A (ENNReal.ofReal (ε * √(Real.log N.card)) + ⨅ s ∈ N, b s)

/-- A packing tree of a set is a packing tree of every larger set. -/
theorem HasPackingTree.mono (h : HasPackingTree α A b) (hAB : A ⊆ B) : HasPackingTree α B b := by
  induction h generalizing B with
  | leaf A => exact .leaf B
  | node hε hN hNA hsep _ ih =>
    exact .node hε hN (hNA.trans hAB) hsep fun s hs => ih s hs (inter_subset_inter_left _ hAB)

/-- The value of a packing tree is a lower bound for every functional with the growth condition. -/
theorem HasPackingTree.mul_le (h : HasPackingTree α A b) (hc : 0 ≤ c)
    (hF : ∀ ε, 0 < ε → HasSeparatedGrowthAt F c α ε) : ENNReal.ofReal c * b ≤ F A := by
  induction h with
  | leaf A => simp
  | node hε hN hNA hsep _ ih =>
    rw [mul_add, ← ENNReal.ofReal_mul hc, ← mul_assoc]
    exact hF _ hε _ _ hN hNA hsep _ fun s hs =>
      (mul_le_mul_right (iInf₂_le s hs) _).trans (ih s hs)

/-- **The dual of the chaining functional**: the supremum of the values of the packing trees of
`A`. -/
noncomputable def packingFunctional (α : ℝ) (A : Set T) : ℝ≥0∞ :=
  ⨆ (b : ℝ≥0∞) (_ : HasPackingTree α A b), b

theorem packingFunctional_def (α : ℝ) (A : Set T) :
    packingFunctional α A = ⨆ (b : ℝ≥0∞) (_ : HasPackingTree α A b), b := by
  rw [packingFunctional]

theorem packingFunctional_mono (α : ℝ) : Monotone (packingFunctional α : Set T → ℝ≥0∞) := by
  intro _ _ hAB
  simp only [packingFunctional_def]
  exact iSup₂_le fun b hb => le_iSup₂_of_le b (hb.mono hAB) le_rfl

/-- The packing functional satisfies the growth condition with the constant `1`, by joining trees at
a new root. -/
theorem hasSeparatedGrowthAt_packingFunctional {ε : ℝ} (hε : 0 < ε) :
    HasSeparatedGrowthAt (packingFunctional α : Set T → ℝ≥0∞) 1 α ε := by
  intro A N hN hNA hsep b hb
  rw [one_mul]
  have key (b' : T → ℝ≥0∞) (h : ∀ s ∈ N, HasPackingTree α (A ∩ closedBall s (α * ε)) (b' s))
      {a : ℝ≥0∞} (ha : ∀ s ∈ N, a ≤ b' s) :
      ENNReal.ofReal (ε * √(Real.log N.card)) + a ≤ packingFunctional α A := by
    rw [packingFunctional_def]
    refine le_iSup₂_of_le _ (.node hε hN hNA hsep h) ?_
    gcongr
    exact le_iInf₂ ha
  rcases eq_or_ne b 0 with rfl | hb0
  · exact key 0 (fun s _ => .leaf _) fun _ _ => le_rfl
  rw [← ENNReal.iSup_lt_eq_self b,
    ENNReal.add_biSup' (p := fun a => a < b) ⟨0, pos_iff_ne_zero.2 hb0⟩]
  refine iSup₂_le fun a ha => ?_
  have h (s : T) : ∃ b', s ∈ N → HasPackingTree α (A ∩ closedBall s (α * ε)) b' ∧ a ≤ b' := by
    by_cases hs : s ∈ N
    · have h1 := ha.trans_le (hb s hs)
      simp only [packingFunctional_def, lt_iSup_iff] at h1
      obtain ⟨b', hb', hab⟩ := h1
      exact ⟨b', fun _ => ⟨hb', hab.le⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose b' hb' using h
  exact key b' (fun s hs => (hb' s hs).1) fun s hs => (hb' s hs).2

/-- The packing functional is the smallest functional with the growth condition, up to the constant
in this condition. -/
theorem mul_packingFunctional_le (hc : 0 ≤ c) (hF : ∀ ε, 0 < ε → HasSeparatedGrowthAt F c α ε)
    (A : Set T) : ENNReal.ofReal c * packingFunctional α A ≤ F A := by
  simp only [packingFunctional_def, ENNReal.mul_iSup]
  exact iSup₂_le fun b hb => hb.mul_le hc hF

/-- **Duality** (van Handel, Theorem 6.36): the chaining functional is bounded by the packing trees
of the whole space. -/
theorem chainingFunctional_le_packingFunctional {α : ℝ≥0} (hα : 0 < α) (hα2 : α ≤ 1 / 2) :
    chainingFunctional α T ≤ ENNReal.ofReal (2 + 4 / α) * packingFunctional α (univ : Set T) := by
  simpa using chainingFunctional_le_of_hasSeparatedGrowthAt (packingFunctional_mono (α : ℝ))
    one_pos hα hα2 fun ε hε => hasSeparatedGrowthAt_packingFunctional hε

end Metric

end
