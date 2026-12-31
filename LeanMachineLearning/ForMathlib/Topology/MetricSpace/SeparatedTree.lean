/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PackingTree
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.DisjointFamily
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.MajorizingMeasure

/-!
# Separated trees

A *separated tree* starts from a set `A`, chooses finitely many subsets `C i` of `A` at mutual
distance at least some `δ`, and continues with the sets `C i` and with separations of at most
`α δ`. Its value is the smallest sum of the numbers `δ √(log n)` along a branch, where `n` is the
number of subsets. In contrast to a packing tree (`Metric.HasPackingTree`), nothing is assumed about
the diameters of the subsets.

Nevertheless the supremum of the values is equivalent to the supremum for the packing trees and to
the chaining functional. A packing tree is a separated tree, up to constants. Conversely, let `μ` be
a probability measure. The sets of points at distance less than `δ / 2` from the sets `C i` are
disjoint, so one of them has mass at most `1 / n`. Following these sets one finds a branch of the
tree and a point `t` such that the value of the tree is at most a constant times
`∫ √(log (1 / μ (B(t, ε)))) dε`. So the separated trees are bounded by the majorizing measures.

## Main definitions

* `Metric.HasSeparatedTree`: a set has a separated tree of a given value.
* `Metric.separatedFunctional`: the supremum of the values.

## Main results

* `Metric.packingFunctional_le_separatedFunctional`: packing trees are separated trees.
* `Metric.separatedFunctional_le_iSup_lintegral_sqrt_log_measure`: the bound by any probability
  measure.
* `Metric.separatedFunctional_le_chainingFunctional`: the bound by the chaining functional.
* `Metric.separatedFunctional_le_packingFunctional`: the bound by the packing trees.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.12.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

public section

namespace Metric

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {T : Type*} [PseudoMetricSpace T] {α ε : ℝ} {A B : Set T} {b : ℝ≥0∞}

/-- **Separated trees.** `HasSeparatedTree α A ε b` means that there is a finite separated tree with
the root `A`, the value `b` and separations of at most `ε`. A nonempty node has the value `0`. If
the subsets `C i`, `i < n`, of `A` have mutual distances of at least `δ`, where `0 < δ ≤ ε`, and
have trees of the values `b i` with separations of at most `α δ`, then together they form a tree of
the value `δ √(log n) + min_i b i`. -/
inductive HasSeparatedTree (α : ℝ) : Set T → ℝ → ℝ≥0∞ → Prop
  | leaf {A : Set T} (hA : A.Nonempty) (ε : ℝ) : HasSeparatedTree α A ε 0
  | node {A : Set T} {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) {n : ℕ} (hn : 0 < n)
      {C : Fin n → Set T} (hCA : ∀ i, C i ⊆ A)
      (hsep : Pairwise fun i j => ∀ x ∈ C i, ∀ y ∈ C j, δ ≤ dist x y)
      {b : Fin n → ℝ≥0∞} (h : ∀ i, HasSeparatedTree α (C i) (α * δ) (b i)) :
      HasSeparatedTree α A ε (ENNReal.ofReal (δ * √(Real.log n)) + ⨅ i, b i)

/-- A separated tree of a set is a separated tree of every larger set, for every larger bound of
the separations. -/
theorem HasSeparatedTree.mono (h : HasSeparatedTree α A ε b) (hAB : A ⊆ B) {ε' : ℝ} (hε : ε ≤ ε') :
    HasSeparatedTree α B ε' b := by
  cases h with
  | leaf hA => exact .leaf (hA.mono hAB) ε'
  | node hδ hδε hn hCA hsep h =>
    exact .node hδ (hδε.trans hε) hn (fun i => (hCA i).trans hAB) hsep h

/-- The supremum of the values of the separated trees of `A`. -/
noncomputable def separatedFunctional (α : ℝ) (A : Set T) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (b : ℝ≥0∞) (_ : HasSeparatedTree α A ε b), b

theorem separatedFunctional_def (α : ℝ) (A : Set T) :
    separatedFunctional α A = ⨆ (ε : ℝ) (b : ℝ≥0∞) (_ : HasSeparatedTree α A ε b), b := by
  rw [separatedFunctional]

theorem HasSeparatedTree.le_separatedFunctional (h : HasSeparatedTree α A ε b) :
    b ≤ separatedFunctional α A := by
  rw [separatedFunctional_def]
  exact le_iSup_of_le ε (le_iSup₂_of_le b h le_rfl)

theorem separatedFunctional_mono (α : ℝ) :
    Monotone (separatedFunctional α : Set T → ℝ≥0∞) := by
  intro A B hAB
  rw [separatedFunctional_def α A]
  exact iSup_le fun ε => iSup₂_le fun b hb => (hb.mono hAB le_rfl).le_separatedFunctional

/-- **Packing trees are separated trees.** For the packing trees of a nonempty set `A` of radius
`ρ`, the separations are at most `2 (1 - 2 α) ρ`. -/
theorem HasPackingTree.hasSeparatedTree (h : HasPackingTree α A b) (hα0 : 0 ≤ α) (hα : α < 1 / 2)
    (hA : A.Nonempty) :
    (∃ ε, HasSeparatedTree (2 * α) A ε (ENNReal.ofReal (1 - 2 * α) * b)) ∧
      ∀ (x : T) (ρ : ℝ), A ⊆ closedBall x ρ →
        HasSeparatedTree (2 * α) A (2 * (1 - 2 * α) * ρ) (ENNReal.ofReal (1 - 2 * α) * b) := by
  have h1α : 0 < 1 - 2 * α := by linarith
  induction h with
  | leaf A => simpa using ⟨⟨0, HasSeparatedTree.leaf hA 0⟩, fun x ρ _ => .leaf hA _⟩
  | @node A ε hε N hN hNA hsep b _ ih =>
    have hne {s : T} (hs : s ∈ N) : (A ∩ closedBall s (α * ε)).Nonempty :=
      ⟨s, hNA hs, mem_closedBall_self (by positivity)⟩
    rcases hN.exists_eq_singleton_or_nontrivial with ⟨s, rfl⟩ | hN2
    · have hs := Finset.mem_singleton_self s
      have hval : ENNReal.ofReal (ε * √(Real.log ({s} : Finset T).card)) +
          ⨅ s' ∈ ({s} : Finset T), b s' = b s := by simp
      rw [hval]
      exact ⟨(ih s hs (hne hs)).1.imp fun _ h => h.mono inter_subset_left le_rfl,
        fun x ρ hx => ((ih s hs (hne hs)).2 x ρ (inter_subset_left.trans hx)).mono
          inter_subset_left le_rfl⟩
    have key {ε' : ℝ} (hε' : (1 - 2 * α) * ε ≤ ε') : HasSeparatedTree (2 * α) A ε'
        (ENNReal.ofReal (1 - 2 * α) *
          (ENNReal.ofReal (ε * √(Real.log N.card)) + ⨅ s ∈ N, b s)) := by
      let e := N.equivFin.symm
      have h1 := HasSeparatedTree.node (α := 2 * α) (A := A)
        (by positivity : 0 < (1 - 2 * α) * ε) hε' hN.card_pos
        (C := fun i => A ∩ closedBall (e i : T) (α * ε)) (fun i => inter_subset_left)
        (fun i j hij x hx y hy => ?_) (b := fun i => ENNReal.ofReal (1 - 2 * α) * b (e i)) fun i =>
          ((ih _ (e i).property (hne (e i).property)).2 _ _ inter_subset_right).mono Subset.rfl
            (le_of_eq (by ring))
      · convert h1 using 1
        rw [mul_add, ← ENNReal.ofReal_mul h1α.le, ← mul_assoc,
          ← ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 h1α).ne' ENNReal.ofReal_ne_top]
        congr 2
        rw [iInf_subtype', ← e.iInf_comp]
      · have h2 := hsep (e i).property (e j).property
          (Subtype.val_injective.ne (e.injective.ne hij))
        have h3 := dist_triangle4 (e i : T) x y (e j)
        have h4 := mem_closedBall'.1 hx.2
        have h5 := mem_closedBall.1 hy.2
        linarith
    refine ⟨⟨_, key le_rfl⟩, fun x ρ hx => key ?_⟩
    obtain ⟨s, hs, t, ht, hst⟩ := hN2
    have h2 := hsep hs ht hst
    have h3 := dist_triangle_right s t x
    have h4 := mem_closedBall.1 (hx (hNA hs))
    have h5 := mem_closedBall.1 (hx (hNA ht))
    nlinarith only [h2, h3, h4, h5, h1α]

/-- **Packing trees are bounded by separated trees** (van Handel, Problem 6.12(a)). -/
theorem packingFunctional_le_separatedFunctional (hα0 : 0 ≤ α) (hα : α < 1 / 2) (A : Set T) :
    ENNReal.ofReal (1 - 2 * α) * packingFunctional α A ≤ separatedFunctional (2 * α) A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have h0 : packingFunctional α (∅ : Set T) = 0 := by
      rw [packingFunctional_def]
      refine nonpos_iff_eq_zero.1 (iSup₂_le fun b hb => ?_)
      cases hb with
      | leaf => exact le_rfl
      | node hε hN hNA => exact absurd hN (by simpa using hNA)
    simp [h0]
  simp only [packingFunctional_def, ENNReal.mul_iSup]
  refine iSup₂_le fun b hb => ?_
  obtain ⟨ε, h⟩ := (hb.hasSeparatedTree hα0 hα hA).1
  exact h.le_separatedFunctional

section Measure

variable [MeasurableSpace T] [OpensMeasurableSpace T] {μ : Measure T}

/-- Of `n` sets with mutual distances of at least `δ`, one has a `δ / 2`-neighbourhood of mass at
most `1 / n`. -/
private lemma exists_measure_thickening_le (hμ : μ univ ≤ 1) {δ : ℝ} {n : ℕ} (hn : 0 < n)
    {C : Fin n → Set T} (hsep : Pairwise fun i j => ∀ x ∈ C i, ∀ y ∈ C j, δ ≤ dist x y) :
    ∃ i, μ (thickening (δ / 2) (C i)) ≤ (n : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i => thickening (δ / 2) (C i)) :=
    fun i j hij => disjoint_left.2 fun z hzi hzj => by
      obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.1 hzi
      obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.1 hzj
      linarith [hsep hij x hx y hy, dist_triangle_left x y z]
  obtain ⟨i, hi⟩ := exists_measure_le_measure_univ_div_card (μ := μ)
    (fun i => isOpen_thickening.measurableSet.nullMeasurableSet) fun i j hij =>
      (hdisj hij).aedisjoint
  refine ⟨i, hi.trans ?_⟩
  rw [Fintype.card_fin, ← one_div]
  exact ENNReal.div_le_div_right hμ _

/-- **A separated tree and a measure**: for every measure `μ` of mass at most `1` there is a point
`t` for which the value of the tree is at most `2 / (1 - α) ∫₀^{ε/2} √(log (1 / μ (B(t, x)))) dx`.
-/
theorem HasSeparatedTree.exists_mul_le_lintegral (h : HasSeparatedTree α A ε b) (hα0 : 0 ≤ α)
    (hα : α ≤ 1) (hμ : μ univ ≤ 1) :
    ∃ t ∈ A, ENNReal.ofReal ((1 - α) / 2) * b ≤
      ∫⁻ x in Ioo 0 (ε / 2), sqrtLog((μ (closedBall t x))⁻¹) := by
  induction h with
  | leaf hA ε => exact hA.imp fun t ht => ⟨ht, by simp⟩
  | @node A ε δ hδ hδε n hn C hCA hsep b _ ih =>
    obtain ⟨i, hi⟩ := exists_measure_thickening_le hμ hn hsep
    obtain ⟨t, ht, hle⟩ := ih i
    refine ⟨t, hCA i ht, ?_⟩
    have hlog (x : ℝ) (hx : x ∈ Ioo (α * δ / 2) (δ / 2)) :
        ENNReal.ofReal √(Real.log n) ≤ sqrtLog((μ (closedBall t x))⁻¹) := by
      rw [← ENNReal.sqrt_log_natCast hn]
      refine ENNReal.monotone_sqrt_log (ENNReal.le_inv_iff_le_inv.2 ((measure_mono ?_).trans hi))
      exact fun y hy => mem_thickening_iff.2 ⟨t, ht, (mem_closedBall.1 hy).trans_lt hx.2⟩
    have hαδ : α * δ / 2 ≤ δ / 2 := by nlinarith only [hδ, hα]
    have hsub : Ioo (α * δ / 2) (δ / 2) ∪ Ioo 0 (α * δ / 2) ⊆ Ioo 0 (ε / 2) :=
      union_subset (Ioo_subset_Ioo (by positivity) (by linarith))
        (Ioo_subset_Ioo le_rfl (by linarith))
    have hdisj : Disjoint (Ioo (α * δ / 2) (δ / 2)) (Ioo 0 (α * δ / 2)) :=
      disjoint_left.2 fun x hx hx' => hx.1.not_gt hx'.2
    calc _ ≤ ENNReal.ofReal √(Real.log n) * ENNReal.ofReal (δ / 2 - α * δ / 2) +
          ENNReal.ofReal ((1 - α) / 2) * b i := by
          rw [mul_add, ← ENNReal.ofReal_mul (by linarith),
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          refine add_le_add (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) ?_
          exact mul_le_mul_right (iInf_le b i) _
      _ ≤ (∫⁻ x in Ioo (α * δ / 2) (δ / 2), sqrtLog((μ (closedBall t x))⁻¹)) +
          ∫⁻ x in Ioo 0 (α * δ / 2), sqrtLog((μ (closedBall t x))⁻¹) := by
          refine add_le_add ?_ hle
          rw [← Real.volume_Ioo, ← setLIntegral_const]
          exact setLIntegral_mono' measurableSet_Ioo hlog
      _ = ∫⁻ x in Ioo (α * δ / 2) (δ / 2) ∪ Ioo 0 (α * δ / 2),
          sqrtLog((μ (closedBall t x))⁻¹) := (lintegral_union measurableSet_Ioo hdisj).symm
      _ ≤ _ := lintegral_mono_set hsub

/-- **Separated trees and majorizing measures**: the values of the separated trees are at most
`2 / (1 - α) sup_t ∫₀^∞ √(log (1 / μ (B(t, x)))) dx`, for every measure `μ` of mass at most `1`. -/
theorem separatedFunctional_le_iSup_lintegral_sqrt_log_measure (hα0 : 0 ≤ α) (hα : α ≤ 1)
    (hμ : μ univ ≤ 1) (A : Set T) :
    ENNReal.ofReal ((1 - α) / 2) * separatedFunctional α A ≤
      ⨆ t ∈ A, ∫⁻ x in Ioi (0 : ℝ), sqrtLog((μ (closedBall t x))⁻¹) := by
  simp only [separatedFunctional_def, ENNReal.mul_iSup]
  refine iSup_le fun ε => iSup₂_le fun b hb => ?_
  obtain ⟨t, ht, h⟩ := hb.exists_mul_le_lintegral hα0 hα hμ
  exact le_iSup₂_of_le t ht (h.trans (lintegral_mono_set Ioo_subset_Ioi_self))

end Measure

/-- **Separated trees are bounded by the chaining functional** (van Handel, Problem 6.12(b)). The
two parameters `α` and `β` need not be related. -/
theorem separatedFunctional_le_chainingFunctional {β : ℝ≥0} (hα0 : 0 ≤ α) (hα : α < 1)
    (hβ0 : 0 < β) (hβ : β < 1) (A : Set T) :
    separatedFunctional α A ≤ ENNReal.ofReal (6 / (1 - α)) * chainingFunctional β T := by
  rcases isEmpty_or_nonempty T with hT | hT
  · rw [separatedFunctional_def]
    refine iSup_le fun ε => iSup₂_le fun b hb => ?_
    borelize T
    obtain ⟨t, -⟩ := hb.exists_mul_le_lintegral (μ := (0 : Measure T)) hα0 hα.le (by simp)
    exact hT.elim t
  borelize T
  have h1α : 0 < 1 - α := sub_pos.2 hα
  have h1 : ENNReal.ofReal ((1 - α) / 2) * separatedFunctional α A ≤ 3 * chainingFunctional β T :=
    (le_iInf₂ fun μ (hμ : IsProbabilityMeasure μ) =>
      (separatedFunctional_le_iSup_lintegral_sqrt_log_measure hα0 hα.le
        (measure_univ (μ := μ)).le A).trans (iSup₂_le fun t _ => le_iSup_of_le t le_rfl)).trans
        (iInf_iSup_lintegral_sqrt_log_measure_le_chainingFunctional hβ0 hβ)
  calc separatedFunctional α A = ENNReal.ofReal (2 / (1 - α)) *
        (ENNReal.ofReal ((1 - α) / 2) * separatedFunctional α A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        field_simp
        simp
    _ ≤ ENNReal.ofReal (2 / (1 - α)) * (3 * chainingFunctional β T) := mul_le_mul_right h1 _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **Separated trees and packing trees** (van Handel, Problem 6.12(c)): the values of the separated
trees are bounded by a constant times the values of the packing trees. The converse is
`Metric.packingFunctional_le_separatedFunctional`. -/
theorem separatedFunctional_le_packingFunctional {β : ℝ≥0} (hα0 : 0 ≤ α) (hα : α < 1)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) (A : Set T) :
    separatedFunctional α A ≤ ENNReal.ofReal (6 / (1 - α) * (2 + 4 / β)) *
      packingFunctional β (univ : Set T) := by
  have hβ1 : β < 1 := hβ.trans_lt (by rw [← NNReal.coe_lt_coe]; norm_num)
  have h1α : 0 < 1 - α := sub_pos.2 hα
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  exact (separatedFunctional_le_chainingFunctional hα0 hα hβ0 hβ1 A).trans
    (mul_le_mul_right (chainingFunctional_le_packingFunctional hβ0 hβ) _)

end Metric

end
