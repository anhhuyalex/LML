/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import LeanMachineLearning.ForMathlib.Analysis.Convex.Thickening
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Finitely many brackets for the convex sets

Let `μ` be a finite measure on a finite-dimensional space, such that the boundary of every compact
convex set is a null set, e.g. a measure with a density. For every `ε > 0` there are finitely many
pairs `(L, U)` of measurable sets with `μ (U \ L) ≤ ε` such that every convex set `D` satisfies
`L ⊆ interior D` and `closure D ⊆ U` for one of the pairs. This follows from the compactness of the
space of compact convex subsets of a ball in the Hausdorff metric.

## Main results

* `MeasureTheory.exists_pos_measureReal_thickening_inter_thickening_compl_lt`: the points close to a
  set and to its complement have small measure if the boundary is a null set.
* `MeasureTheory.exists_finset_brackets_convex`: the brackets.
* `MeasureTheory.measure_frontier_eq_zero_of_convex`: the boundary of every convex set is a null
  set, if this holds for the compact ones.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.10(f)–(h),
  where the brackets come from a partition into small cubes.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

/-- If the boundary of `C` is a null set, the points within distance `r` of both `C` and its
complement have measure less than `ε`, for some `r > 0`. -/
theorem exists_pos_measureReal_thickening_inter_thickening_compl_lt {X : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {C : Set X} (hC : μ (frontier C) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, μ.real (thickening r C ∩ thickening r Cᶜ) < ε := by
  have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => thickening r C ∩ thickening r Cᶜ)
    (a := 0) (fun r _ => (isOpen_thickening.inter isOpen_thickening).nullMeasurableSet)
    (fun i j _ hij => inter_subset_inter (thickening_mono hij _) (thickening_mono hij _))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hinter : ⋂ r > (0 : ℝ), thickening r C ∩ thickening r Cᶜ = frontier C := by
    rw [frontier_eq_closure_inter_closure, closure_eq_iInter_thickening,
      closure_eq_iInter_thickening Cᶜ]
    simp only [gt_iff_lt, iInter_inter_distrib]
  rw [hinter, hC] at h
  have hev := (h.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).and self_mem_nhdsWithin
  obtain ⟨r, hr, hr0⟩ := hev.exists
  exact ⟨r, hr0, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 hr⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]

/-- The brackets for the nonempty convex subsets of a compact set. -/
private theorem exists_finset_brackets_convex_subset
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset (Set E × Set E),
      (∀ b ∈ B, MeasurableSet b.1 ∧ MeasurableSet b.2 ∧ μ.real (b.2 \ b.1) ≤ ε) ∧
        ∀ D ⊆ K, D.Nonempty → Convex ℝ D → ∃ b ∈ B, b.1 ⊆ interior D ∧ closure D ⊆ b.2 := by
  set S := {L : NonemptyCompacts E | (L : Set E) ⊆ K ∧ Convex ℝ (L : Set E)}
  have hS : IsCompact S := NonemptyCompacts.isCompact_setOf_subset_convex hK
  have hr (C : NonemptyCompacts E) (hC : C ∈ S) :
      ∃ r > 0, μ.real (thickening r (C : Set E) ∩ thickening r (C : Set E)ᶜ) < ε :=
    exists_pos_measureReal_thickening_inter_thickening_compl_lt (hμ C C.isCompact hC.2) hε
  choose! r hr0 hr using hr
  obtain ⟨t, htS, ht⟩ := hS.elim_nhds_subcover (fun C => ball C (r C / 2)) fun C hC =>
    ball_mem_nhds C (half_pos (hr0 C hC))
  refine ⟨t.image fun C => ((thickening (r C) (C : Set E)ᶜ)ᶜ, thickening (r C) (C : Set E)),
    ?_, fun D hDK hDne hD => ?_⟩
  · simp only [Finset.mem_image, forall_exists_index, and_imp]
    rintro _ C hC rfl
    refine ⟨isOpen_thickening.measurableSet.compl, isOpen_thickening.measurableSet, ?_⟩
    rw [sdiff_eq, compl_compl]
    exact (hr C (htS C hC)).le
  let D' : NonemptyCompacts E :=
    ⟨⟨closure D, hK.of_isClosed_subset isClosed_closure (closure_minimal hDK hK.isClosed)⟩,
      hDne.closure⟩
  obtain ⟨C, hC, hDC⟩ := mem_iUnion₂.1 (ht (show D' ∈ S from
    ⟨closure_minimal hDK hK.isClosed, hD.closure⟩))
  have hr' := half_pos (hr0 C (htS C hC))
  have hdist : hausdorffDist (closure D) (C : Set E) < r C / 2 := by
    rw [mem_ball, TopologicalSpace.NonemptyCompacts.dist_eq] at hDC
    exact hDC
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded D'.nonempty C.nonempty
    D'.isCompact.isBounded C.isCompact.isBounded
  refine ⟨_, Finset.mem_image_of_mem _ hC, ?_, fun x hx => ?_⟩
  · have h := hD.compl_thickening_compl_subset_interior (C := (C : Set E)) hr' fun x hx => by
      rw [← thickening_closure]
      obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt' hx hdist hfin
      exact mem_thickening_iff.2 ⟨y, hy, by rwa [dist_comm]⟩
    rwa [mul_div_cancel₀ _ two_ne_zero] at h
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt hx hdist hfin
  exact mem_thickening_iff.2 ⟨y, hy, hxy.trans (half_lt_self (hr0 C (htS C hC)))⟩

/-- **Finitely many brackets for the convex sets**: if the boundaries of the compact convex sets are
null sets of the finite measure `μ`, then for every `ε > 0` there are finitely many pairs `(L, U)`
of measurable sets with `μ (U \ L) ≤ ε` such that every convex set `D` satisfies
`L ⊆ interior D` and `closure D ⊆ U` for one of them. -/
theorem exists_finset_brackets_convex
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset (Set E × Set E),
      (∀ b ∈ B, MeasurableSet b.1 ∧ MeasurableSet b.2 ∧ μ.real (b.2 \ b.1) ≤ ε) ∧
        ∀ D, Convex ℝ D → ∃ b ∈ B, b.1 ⊆ interior D ∧ closure D ⊆ b.2 := by
  -- a ball with a complement of measure at most `ε / 2`
  obtain ⟨K, -, hK, hKε⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := μ)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have hRε : μ.real (ball (0 : E) R)ᶜ ≤ ε / 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (le_trans (measure_mono ?_) hKε.le)
    exact fun x hx => ⟨mem_univ x, fun hxK => hx (hR hxK)⟩
  obtain ⟨B, hB1, hB2⟩ := exists_finset_brackets_convex_subset hμ
    (isCompact_closedBall (0 : E) R) (half_pos hε)
  have hball : MeasurableSet (ball (0 : E) R)ᶜ := isOpen_ball.measurableSet.compl
  refine ⟨insert (∅, (ball 0 R)ᶜ) (B.image fun b => (b.1, b.2 ∪ (ball 0 R)ᶜ)), ?_,
    fun D hD => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index, and_imp]
    refine ⟨⟨.empty, hball, by rw [sdiff_empty]; linarith only [hRε, hε]⟩, ?_⟩
    rintro _ b hb rfl
    obtain ⟨h1, h2, h3⟩ := hB1 b hb
    refine ⟨h1, h2.union hball, ?_⟩
    rw [union_sdiff_distrib]
    refine (measureReal_union_le _ _).trans ?_
    linarith only [h3, hRε, measureReal_mono (μ := μ) (sdiff_subset (s := (ball (0 : E) R)ᶜ)
      (t := b.1))]
  have hsub : closure D ⊆ closure (D ∩ closedBall 0 R) ∪ (ball 0 R)ᶜ := fun x hx => by
    by_cases hxR : x ∈ ball 0 R
    · refine .inl (closure_mono (inter_subset_inter_right D ball_subset_closedBall) ?_)
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨hxR, hx⟩
    · exact .inr hxR
  rcases (D ∩ closedBall 0 R).eq_empty_or_nonempty with hne | hne
  · refine ⟨_, Finset.mem_insert_self _ _, empty_subset _, ?_⟩
    rwa [hne, closure_empty, empty_union] at hsub
  obtain ⟨b, hb, hbL, hbU⟩ := hB2 _ inter_subset_right hne (hD.inter (convex_closedBall 0 R))
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb),
    hbL.trans (interior_mono inter_subset_left), hsub.trans (union_subset_union_left _ hbU)⟩

/-- If the boundaries of the compact convex sets are null sets, so are the boundaries of all convex
sets. -/
theorem measure_frontier_eq_zero_of_convex
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) {D : Set E}
    (hD : Convex ℝ D) : μ (frontier D) = 0 := by
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  obtain ⟨B, hB1, hB2⟩ := exists_finset_brackets_convex hμ hε
  obtain ⟨b, hb, hL, hU⟩ := hB2 D hD
  rw [zero_add]
  exact (measureReal_mono (sdiff_subset_sdiff hU hL)).trans (hB1 b hb).2.2

end MeasureTheory
