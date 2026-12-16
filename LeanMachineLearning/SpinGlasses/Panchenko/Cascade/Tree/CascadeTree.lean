/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.Basic
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Nat.Find

/-!
# Prefix trees and deterministic cascade branch weights

The children of every vertex are labelled by an arbitrary type `V` (`V = ℕ` for the Ruelle
cascade). Leaves at depth `r` are functions `Fin r → V`. A vertex of depth `p` is a function
`Fin p → V`. No ordering of Poisson atoms is needed for the deterministic results.
-/

@[expose] public section

namespace SpinGlasses

open ENNReal ProbabilityTheory

/-- The longest common prefix, with values from `0` through `r`. -/
def prefixOverlap {ι : Type*} [DecidableEq ι] {r : ℕ} (α β : Fin r → ι) : Fin (r + 1) :=
  ⟨Nat.findGreatest (fun p => ∀ i : Fin r, i.val < p → α i = β i) r,
    Nat.lt_succ_of_le (Nat.findGreatest_le r)⟩

/-- The defining formula of `prefixOverlap`, for rewriting. -/
theorem prefixOverlap_def {ι : Type*} [DecidableEq ι] {r : ℕ} (α β : Fin r → ι) :
    prefixOverlap α β =
      ⟨Nat.findGreatest (fun p => ∀ i : Fin r, i.val < p → α i = β i) r,
      Nat.lt_succ_of_le (Nat.findGreatest_le r)⟩ := rfl

variable {V ι : Type*} [DecidableEq ι]

/-- All coordinates before the overlap agree. -/
theorem prefixOverlap_agree {r : ℕ} (α β : Fin r → ι) (i : Fin r)
    (hi : i.val < (prefixOverlap α β).val) : α i = β i :=
  Nat.findGreatest_spec (P := fun p => ∀ j : Fin r, j.val < p → α j = β j)
    (Nat.zero_le r) (by simp) i hi

/-- An agreeing prefix is no longer than the maximal agreeing prefix. -/
theorem le_prefixOverlap {r : ℕ} (α β : Fin r → ι) (p : ℕ) (hp : p ≤ r)
    (h : ∀ i : Fin r, i.val < p → α i = β i) : p ≤ (prefixOverlap α β).val :=
  Nat.le_findGreatest hp h

@[simp] theorem prefixOverlap_self {r : ℕ} (α : Fin r → ι) :
    prefixOverlap α α = Fin.last r :=
  Fin.ext <| Nat.le_antisymm (Nat.findGreatest_le r)
    (le_prefixOverlap α α r le_rfl (by simp))

theorem prefixOverlap_comm {r : ℕ} (α β : Fin r → ι) :
    prefixOverlap α β = prefixOverlap β α := by
  refine Fin.ext (Nat.le_antisymm ?_ ?_)
  · exact le_prefixOverlap β α _ (Fin.le_last _) fun i hi =>
      (prefixOverlap_agree α β i hi).symm
  · exact le_prefixOverlap α β _ (Fin.le_last _) fun i hi =>
      (prefixOverlap_agree β α i hi).symm

/-- Common-prefix depth obeys the reverse ultrametric triangle inequality. -/
theorem prefixOverlap_min_le {r : ℕ} (α β γ : Fin r → ι) :
    min (prefixOverlap α γ) (prefixOverlap β γ) ≤ prefixOverlap α β := by
  refine Fin.le_iff_val_le_val.mpr
    (le_prefixOverlap α β _ (le_trans (Nat.min_le_left _ _) (Fin.le_last _)) fun i hi => ?_)
  exact (prefixOverlap_agree α γ i (hi.trans_le (Nat.min_le_left _ _))).trans
    (prefixOverlap_agree β γ i (hi.trans_le (Nat.min_le_right _ _))).symm

/-- The first `p` coordinates of two leaves agree precisely when `p` does not exceed
their overlap. -/
theorem take_eq_take_iff_le_prefixOverlap {r p : ℕ} (hp : p ≤ r) (α β : Fin r → ι) :
    Fin.take p hp α = Fin.take p hp β ↔ p ≤ (prefixOverlap α β).val := by
  refine ⟨fun h => le_prefixOverlap α β p hp fun i hi => congrFun h ⟨i.val, hi⟩, fun h => ?_⟩
  exact funext fun i => prefixOverlap_agree α β _ (i.isLt.trans_le h)

/-- The overlap of two leaves below the children `n`, `n'` of the root. -/
theorem prefixOverlap_cons {r : ℕ} (n n' : ι) (β β' : Fin r → ι) :
    (prefixOverlap (Fin.cons n β : Fin (r + 1) → ι) (Fin.cons n' β')).val =
      if n = n' then (prefixOverlap β β').val + 1 else 0 := by
  simp only [prefixOverlap_def]
  by_cases h : n = n'
  · subst h
    simp only [ite_true]
    set k := Nat.findGreatest (fun p => ∀ i : Fin r, i.val < p → β i = β' i) r with hk
    have hk_le : k ≤ r := Nat.findGreatest_le r
    have hspec : ∀ i : Fin r, i.val < k → β i = β' i := fun i hi =>
      Nat.findGreatest_spec (P := fun p => ∀ j : Fin r, j.val < p → β j = β' j)
        (Nat.zero_le r) (by simp) i hi
    change Nat.findGreatest (fun p => ∀ i : Fin (r + 1), i.val < p →
      (Fin.cons n β : Fin (r + 1) → ι) i = (Fin.cons n β' : Fin (r + 1) → ι) i) (r + 1) = k + 1
    refine Nat.findGreatest_eq_iff.2 ⟨Nat.succ_le_succ hk_le, fun _ i hi => ?_,
      fun p hp hpr hP => ?_⟩
    · cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        simp only [Fin.cons_succ]
        exact hspec j (by simpa using hi)
    · refine Nat.findGreatest_is_greatest (P := fun p => ∀ j : Fin r, j.val < p → β j = β' j)
        (n := r) (k := p - 1) (by omega) (by omega) fun j hj => ?_
      simpa using hP j.succ (by simp; omega)
  · simp only [h, ite_false]
    refine Nat.findGreatest_eq_zero_iff.2 fun p hp hpr hP => h ?_
    simpa using hP 0 hp

/-- The first `k + 1` coordinates of `cons n β` are `n` followed by the first `k` of `β`, for
tuples in any type. -/
theorem take_succ_cons {α : Type*} {r : ℕ} (n : α) (β : Fin r → α) (k : ℕ) (hk' : k ≤ r) :
    Fin.take (k + 1) (Nat.succ_le_succ hk') (Fin.cons n β : Fin (r + 1) → α) =
      Fin.cons n (Fin.take k hk' β) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.take, Fin.cons]
  | succ i => simp [Fin.take, Fin.cons, Fin.castLE]

/-- The label of the child `α i` of the vertex `α|_i`. -/
def leafLabel {V T : Type*} {r : ℕ} (lab : (p : ℕ) → (Fin p → V) → V → T) (α : Fin r → V)
    (i : Fin r) : T :=
  lab i (Fin.take i i.isLt.le α) (α i)

/-- The defining formula of `leafLabel`, for rewriting. -/
theorem leafLabel_def {V T : Type*} {r : ℕ} (lab : (p : ℕ) → (Fin p → V) → V → T) (α : Fin r → V)
    (i : Fin r) : leafLabel lab α i = lab i (Fin.take i i.isLt.le α) (α i) := rfl

/-- The label of the root child on a path through it. -/
@[simp] theorem leafLabel_cons_zero {V T : Type*} {r : ℕ} (lab : (p : ℕ) → (Fin p → V) → V → T)
    (n : V) (β : Fin r → V) :
    leafLabel lab (Fin.cons n β : Fin (r + 1) → V) 0 = lab 0 (fun i => i.elim0) n :=
  congrArg (fun γ : Fin 0 → V => lab 0 γ n) (Subsingleton.elim _ _)

/-- The labels below the root child are the labels of the subtree. -/
theorem leafLabel_cons_succ {V T : Type*} {r : ℕ} (lab : (p : ℕ) → (Fin p → V) → V → T) (n : V)
    (β : Fin r → V) (i : Fin r) :
    leafLabel lab (Fin.cons n β : Fin (r + 1) → V) i.succ =
      leafLabel (fun p γ k => lab (p + 1) (Fin.cons n γ) k) β i :=
  congrArg (fun γ : Fin (i + 1) → V => lab (i + 1) γ (β i)) (take_succ_cons n β i i.isLt.le)

/-- The labels on a path through the child `n` of the root: the label of `n`, followed by the labels
in the subtree below `n`. -/
theorem leafLabel_cons {V T : Type*} {r : ℕ} (lab : (p : ℕ) → (Fin p → V) → V → T) (n : V)
    (β : Fin r → V) :
    leafLabel lab (Fin.cons n β : Fin (r + 1) → V) = Fin.cons (lab 0 (fun i => i.elim0) n)
      (leafLabel (fun p γ k => lab (p + 1) (Fin.cons n γ) k) β) :=
  funext <| Fin.cases (leafLabel_cons_zero lab n β) (leafLabel_cons_succ lab n β)

/-- Branch products with one multiplier for each parent and child label. -/
noncomputable def cascadeBranchWeight (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    {r : ℕ} (α : Fin r → V) : ENNReal :=
  Finset.univ.prod (fun i : Fin r => u i.val (Fin.take i.val i.isLt.le α) (α i))

/-- The defining formula of `cascadeBranchWeight`, for rewriting. -/
theorem cascadeBranchWeight_def (u : (p : ℕ) → (Fin p → V) → V → ENNReal) {r : ℕ}
    (α : Fin r → V) :
    cascadeBranchWeight u α =
      Finset.univ.prod (fun i : Fin r => u i.val (Fin.take i.val i.isLt.le α) (α i)) := rfl

@[simp] theorem cascadeBranchWeight_zero
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal) (α : Fin 0 → V) :
    cascadeBranchWeight u α = 1 := by
  simp [cascadeBranchWeight]

/-- Appending a child multiplies its parent's weight by the corresponding branch mass. -/
theorem cascadeBranchWeight_snoc
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    {r : ℕ} (α : Fin r → V) (n : V) :
    cascadeBranchWeight u (Fin.snoc α n) = cascadeBranchWeight u α * u r α n := by
  simp only [cascadeBranchWeight, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    · funext j
      have hj : j.val < r := j.isLt.trans_le i.isLt.le
      simp [Fin.take, Fin.snoc, Fin.castLE, hj]
    · simp
  · congr 1
    · funext j
      simp [Fin.take, Fin.snoc, Fin.castLE]
    · simp

/-- Peeling the first edge of a branch leaves the branch weight in the chosen subtree. -/
theorem cascadeBranchWeight_cons
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    {r : ℕ} (n : V) (β : Fin r → V) :
    cascadeBranchWeight u (Fin.cons n β) =
      u 0 (fun i : Fin 0 => i.elim0) n *
        cascadeBranchWeight (fun p γ m => u (p + 1) (Fin.cons n γ) m) β := by
  simp only [cascadeBranchWeight_def, ← leafLabel_def, Fin.prod_univ_succ, leafLabel_cons_zero,
    leafLabel_cons_succ]
  rfl

/-- The first-level total is the root-child-weighted sum of subtree totals. -/
theorem tsum_cascadeBranchWeight_cons
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal) (r : ℕ) :
    ∑' α : Fin (r + 1) → V, cascadeBranchWeight u α =
      ∑' n : V, u 0 (fun i : Fin 0 => i.elim0) n *
        (∑' β : Fin r → V,
          cascadeBranchWeight (fun p γ m => u (p + 1) (Fin.cons n γ) m) β) := by
  rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => V)).tsum_eq]
  change (∑' c : V × (Fin r → V), cascadeBranchWeight u (Fin.cons c.1 c.2)) = _
  simp_rw [cascadeBranchWeight_cons]
  rw [tsum_prod']
  exact tsum_congr fun n => ENNReal.tsum_mul_left
    (f := fun β => cascadeBranchWeight (fun p γ m => u (p + 1) (Fin.cons n γ) m) β)
    (a := u 0 (fun i : Fin 0 => i.elim0) n)

/-- Strictly positive, finite branch masses give strictly positive, finite leaf weights. -/
theorem cascadeBranchWeight_pos_finite
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    (hu_pos : ∀ p α n, u p α n ≠ 0)
    (hu_fin : ∀ p α n, u p α n ≠ ∞)
    {r : ℕ} (α : Fin r → V) :
    cascadeBranchWeight u α ≠ 0 ∧ cascadeBranchWeight u α ≠ ∞ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => hu_pos _ _ _,
    ENNReal.prod_ne_top fun _ _ => hu_fin _ _ _⟩

/-- The depth-zero cascade has unit total mass. -/
theorem tsum_cascadeBranchWeight_zero
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal) :
    ∑' α : Fin 0 → V, cascadeBranchWeight u α = 1 := by
  simp [cascadeBranchWeight_zero]

/-- Positive branch masses give a nonzero total mass (finiteness is not needed). -/
theorem tsum_cascadeBranchWeight_ne_zero [Nonempty V]
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    (hu_pos : ∀ p α n, u p α n ≠ 0) (r : ℕ) :
    ∑' α : Fin r → V, cascadeBranchWeight u α ≠ 0 := fun h =>
  (Finset.prod_ne_zero_iff.mpr fun _ _ => hu_pos _ _ _ : cascadeBranchWeight u
    (fun _ : Fin r => Classical.arbitrary V) ≠ 0)
    (nonpos_iff_eq_zero.mp (h ▸ le_tsum (f := cascadeBranchWeight u) _))

/-- The last-level total mass is the parent-weighted sum of its children's masses. -/
theorem tsum_cascadeBranchWeight_succ
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal) (r : ℕ) :
    ∑' α : Fin (r + 1) → V, cascadeBranchWeight u α =
      ∑' α : Fin r → V, cascadeBranchWeight u α * (∑' n, u r α n) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (r + 1) => V)).tsum_eq]
  change (∑' c : V × (Fin r → V), cascadeBranchWeight u (Fin.snoc c.2 c.1)) = _
  simp_rw [cascadeBranchWeight_snoc]
  rw [tsum_prod', tsum_comm]
  exact tsum_congr fun α =>
    ENNReal.tsum_mul_left (f := fun n => u r α n) (a := cascadeBranchWeight u α)

/-- Finite, nonzero total mass normalizes the leaf weights to a probability vector. -/
theorem tsum_cascadeBranchWeight_div
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal) (r : ℕ)
    (hfinite : ∑' α : Fin r → V, cascadeBranchWeight u α ≠ ∞)
    (hpos : ∑' α : Fin r → V, cascadeBranchWeight u α ≠ 0) :
    (∑' α : Fin r → V, cascadeBranchWeight u α /
      ∑' β : Fin r → V, cascadeBranchWeight u β) = 1 := by
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel hpos hfinite

/-- If every branch mass is positive and finite, finite total mass makes every
normalized leaf weight positive and finite. -/
theorem cascadeBranchWeight_div_pos_finite [Nonempty V]
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    (hu_pos : ∀ p α n, u p α n ≠ 0)
    (hu_fin : ∀ p α n, u p α n ≠ ∞)
    (r : ℕ) (hfinite : ∑' α : Fin r → V, cascadeBranchWeight u α ≠ ∞) (α : Fin r → V) :
    cascadeBranchWeight u α / (∑' β : Fin r → V, cascadeBranchWeight u β) ≠ 0 ∧
      cascadeBranchWeight u α / (∑' β : Fin r → V, cascadeBranchWeight u β) ≠ ∞ := by
  have hw := cascadeBranchWeight_pos_finite u hu_pos hu_fin α
  exact ⟨ENNReal.div_ne_zero.mpr ⟨hw.1, hfinite⟩,
    ENNReal.div_ne_top hw.2 (tsum_cascadeBranchWeight_ne_zero u hu_pos r)⟩

/-- Positive finite branch masses and finite total mass give a probability vector
with strictly positive entries. -/
theorem cascadeBranchWeight_div_probability [Nonempty V]
    (u : (p : ℕ) → (Fin p → V) → V → ENNReal)
    (hu_pos : ∀ p α n, u p α n ≠ 0)
    (hu_fin : ∀ p α n, u p α n ≠ ∞)
    (r : ℕ) (hfinite : ∑' α : Fin r → V, cascadeBranchWeight u α ≠ ∞) :
    (∑' α : Fin r → V, cascadeBranchWeight u α /
        ∑' β : Fin r → V, cascadeBranchWeight u β) = 1 ∧
      ∀ α : Fin r → V, cascadeBranchWeight u α /
        (∑' β : Fin r → V, cascadeBranchWeight u β) ≠ 0 :=
  ⟨tsum_cascadeBranchWeight_div u r hfinite (tsum_cascadeBranchWeight_ne_zero u hu_pos r),
    fun α => (cascadeBranchWeight_div_pos_finite u hu_pos hu_fin r hfinite α).1⟩

/-- Measurability of the total mass of an arbitrary measurable vertex-indexed family. -/
theorem measurable_tsum_cascadeBranchWeight [Countable V]
    {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω → (p : ℕ) → (Fin p → V) → V → ENNReal)
    (hu : ∀ p α n, Measurable fun ω => u ω p α n) (r : ℕ) :
    Measurable fun ω => ∑' α : Fin r → V, cascadeBranchWeight (u ω) α :=
  Measurable.tsum fun _ => Finset.measurable_prod _ fun i _ => hu i.val _ _

/-- Almost-sure finiteness and positive finite branch masses give almost-sure
normalization. This separates the deterministic conclusion of Lemma 2.4 from its
still-needed probabilistic finiteness and positivity inputs. -/
theorem ae_cascadeBranchWeight_div_probability [Nonempty V]
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    (u : Ω → (p : ℕ) → (Fin p → V) → V → ENNReal) (r : ℕ)
    (hfinite : ∀ᵐ ω ∂P, ∑' α : Fin r → V, cascadeBranchWeight (u ω) α < ∞)
    (hpos : ∀ᵐ ω ∂P, ∀ p α n, u ω p α n ≠ 0)
    (hbranch : ∀ᵐ ω ∂P, ∀ p α n, u ω p α n ≠ ∞) :
    ∀ᵐ ω ∂P,
      (∑' α : Fin r → V, cascadeBranchWeight (u ω) α /
          ∑' β : Fin r → V, cascadeBranchWeight (u ω) β) = 1 ∧
        ∀ α : Fin r → V, cascadeBranchWeight (u ω) α /
          (∑' β : Fin r → V, cascadeBranchWeight (u ω) β) ≠ 0 := by
  filter_upwards [hfinite, hpos, hbranch] with ω hf hp hb
  exact cascadeBranchWeight_div_probability (u ω) hp hb r hf.ne

end SpinGlasses
