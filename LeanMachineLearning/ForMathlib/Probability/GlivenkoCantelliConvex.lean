/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Probability.HasLaw
public import TauCeti.Combinatorics.SetFamily.VCDimSet

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexBrackets
import LeanMachineLearning.ForMathlib.Probability.BracketingStrongLaw
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The Glivenko–Cantelli theorem for convex sets

Let `μ` be a probability measure on a finite-dimensional space such that the boundary of every
compact convex set is a null set, e.g. a measure with a density. The empirical frequencies of all
convex sets converge almost surely to their probabilities, uniformly over the convex sets, although
in dimension at least two this class has infinite VC dimension. The frequencies of the boundaries
tend to zero uniformly as well. So only `o(n)` of the first `n` sample points can be in convex
position, i.e. none of them is a convex combination of the others.

## Main results

* `ProbabilityTheory.ae_tendstoUniformlyOn_inv_mul_sum_indicator_convex`: the uniform law of large
  numbers for the convex sets.
* `ProbabilityTheory.ae_tendstoUniformlyOn_inv_mul_sum_indicator_frontier`: the same for their
  boundaries.
* `convexIndependent_iff_forall_exists_isCompact_convex`: a finite family of points is shattered by
  the compact convex sets if and only if it is in convex position.
* `ProbabilityTheory.ae_forall_eventually_card_le_of_convexIndependent`: sample points in convex
  position.
* `ProbabilityTheory.ae_forall_eventually_vcDimSet_le`: the VC dimension of the traces of the convex
  sets on the sample is `o(n)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.10(d)–(i).
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

section ConvexPosition

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]

/-- **A finite family of points is shattered by the compact convex sets if and only if it is in
convex position** (van Handel, Problem 7.10(d)). -/
theorem convexIndependent_iff_forall_exists_isCompact_convex {ι : Type*} {p : ι → E}
    {I : Finset ι} :
    ConvexIndependent ℝ (fun i : I => p i) ↔
      ∀ J ⊆ I, ∃ C : Set E, (IsCompact C ∧ Convex ℝ C) ∧ ∀ i ∈ I, p i ∈ C ↔ i ∈ J := by
  refine ⟨fun h J hJ => ?_, fun h s x hx => ?_⟩
  · refine ⟨convexHull ℝ (p '' J), ⟨(J.finite_toSet.image p).isCompact_convexHull ℝ,
      convex_convexHull ℝ _⟩, fun i hi => ?_⟩
    have himage : p '' J = (fun i : I => p i) '' {i | (i : ι) ∈ J} := by
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hJ hj⟩, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, rfl⟩
    rw [himage]
    exact h.mem_convexHull_iff {i | (i : ι) ∈ J} ⟨i, hi⟩
  obtain ⟨C, ⟨-, hC⟩, hCJ⟩ := h ((s.toFinite.toFinset).map (Function.Embedding.subtype _))
    fun i hi => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact j.property
  have hsub : (fun i : I => p i) '' s ⊆ C := by
    rintro _ ⟨i, hi, rfl⟩
    exact (hCJ i i.property).2 (mem_map_of_mem _ (s.toFinite.mem_toFinset.2 hi))
  obtain ⟨j, hj, hjx⟩ := mem_map.1 ((hCJ x x.property).1 (convexHull_min hsub hC hx))
  rw [Set.Finite.mem_toFinset] at hj
  rwa [← Subtype.ext hjx]

/-- The points of a finite family in convex position are extreme points of their convex hull. -/
theorem ConvexIndependent.mem_extremePoints_convexHull [T2Space E] [LocallyConvexSpace ℝ E]
    {ι : Type*} [Finite ι] {p : ι → E} (hp : ConvexIndependent ℝ p) (i : ι) :
    p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
  by_contra hi
  have hK := (Set.finite_range p).isCompact_convexHull ℝ
  have hsub : (convexHull ℝ (Set.range p)).extremePoints ℝ ⊆ p '' {i}ᶜ := fun x hx => by
    obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨j, fun hj => hi (Set.mem_singleton_iff.1 hj ▸ hx), rfl⟩
  have hmem : p i ∈ closure (convexHull ℝ (p '' {i}ᶜ)) := by
    refine closure_mono (convexHull_mono hsub) ?_
    rw [closure_convexHull_extremePoints hK (convex_convexHull ℝ _)]
    exact subset_convexHull ℝ _ (Set.mem_range_self i)
  rw [((Set.toFinite _).isClosed_convexHull ℝ).closure_eq] at hmem
  exact hp _ _ hmem rfl

end ConvexPosition

namespace ProbabilityTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {Y : ℕ → Ω → E}

/-- **The Glivenko–Cantelli theorem for convex sets** (van Handel, Problem 7.10): if the boundaries
of the compact convex sets are null sets, the empirical frequencies of the convex sets converge
almost surely to their probabilities, uniformly over all convex sets. -/
theorem ae_tendstoUniformlyOn_inv_mul_sum_indicator_convex
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun (n : ℕ) (D : Set E) => (n : ℝ)⁻¹ * ∑ i ∈ range n, D.indicator 1 (Y i ω)) μ.real atTop
        {D | Convex ℝ D} := by
  simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  refine ae_tendstoUniformly_inv_mul_sum_indicator_of_brackets hY hindep
    (A := fun D : {D : Set E | Convex ℝ D} => (D : Set E))
    (fun D => nullMeasurableSet_of_null_frontier (measure_frontier_eq_zero_of_convex hμ D.property))
    fun ε hε => ?_
  obtain ⟨B, hB1, hB2⟩ := exists_finset_brackets_convex hμ hε
  refine ⟨B, hB1, fun D => ?_⟩
  obtain ⟨b, hb, hL, hU⟩ := hB2 D D.property
  exact ⟨b, hb, hL.trans interior_subset, subset_closure.trans hU⟩

/-- **The Glivenko–Cantelli theorem for convex sets and laws with a density** (van Handel, Problem
7.10): the boundary of a convex set is a null set for every measure which is absolutely continuous
with respect to a Haar measure. -/
theorem ae_tendstoUniformlyOn_inv_mul_sum_indicator_convex_of_absolutelyContinuous {ν : Measure E}
    [ν.IsAddHaarMeasure] (hμ : μ ≪ ν) (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun (n : ℕ) (D : Set E) => (n : ℝ)⁻¹ * ∑ i ∈ range n, D.indicator 1 (Y i ω)) μ.real atTop
        {D | Convex ℝ D} :=
  ae_tendstoUniformlyOn_inv_mul_sum_indicator_convex (fun _ _ hC => hμ (hC.addHaar_frontier ν)) hY
    hindep

/-- **The boundaries of convex sets contain few sample points**: under the same condition the
empirical frequencies of the boundaries tend to zero almost surely, uniformly over all convex
sets. -/
theorem ae_tendstoUniformlyOn_inv_mul_sum_indicator_frontier
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun (n : ℕ) (D : Set E) => (n : ℝ)⁻¹ * ∑ i ∈ range n, (frontier D).indicator 1 (Y i ω)) 0
        atTop {D | Convex ℝ D} := by
  have h := ae_tendstoUniformly_inv_mul_sum_indicator_of_brackets hY hindep
    (A := fun D : {D : Set E | Convex ℝ D} => frontier (D : Set E))
    (fun D => isClosed_frontier.nullMeasurableSet) fun ε hε => by
      obtain ⟨B, hB1, hB2⟩ := exists_finset_brackets_convex hμ hε
      refine ⟨B.image fun b => (∅, b.2 \ b.1), ?_, fun D => ?_⟩
      · simp only [mem_image, forall_exists_index, and_imp]
        rintro _ b hb rfl
        obtain ⟨h1, h2, h3⟩ := hB1 b hb
        exact ⟨.empty, MeasurableSet.diff h2 h1, by rwa [Set.sdiff_empty]⟩
      obtain ⟨b, hb, hL, hU⟩ := hB2 D D.property
      exact ⟨_, mem_image_of_mem _ hb, Set.empty_subset _, Set.sdiff_subset_sdiff hU hL⟩
  have h0 (D : {D : Set E | Convex ℝ D}) : μ.real (frontier (D : Set E)) = 0 := by
    rw [measureReal_def, measure_frontier_eq_zero_of_convex hμ D.property, ENNReal.toReal_zero]
  simp only [h0] at h
  simp only [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact h

/-- **Few sample points are in convex position**: if the boundaries of the compact convex sets are
null sets, almost surely for every `ε > 0` and all large `n` at most `ε n` of the first `n` sample
points are in convex position. -/
theorem ae_forall_eventually_card_le_of_convexIndependent
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ I ⊆ range n,
      ConvexIndependent ℝ (fun i : I => Y i ω) → (#I : ℝ) ≤ ε * n := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · refine ae_of_all _ fun ω ε hε => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 1]
      with n hn I _ hI
    refine le_trans ?_ hn
    exact_mod_cast card_le_one.2 fun i hi j hj => congr_arg Subtype.val
      (hI.injective (Subsingleton.elim (Y (⟨i, hi⟩ : I) ω) (Y (⟨j, hj⟩ : I) ω)))
  filter_upwards [ae_tendstoUniformlyOn_inv_mul_sum_indicator_frontier hμ hY hindep] with ω hω ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hω ε hε, eventually_gt_atTop 0] with n hn hn0 I hI
    hconv
  have h := hn (convexHull ℝ (Set.range fun i : I => Y i ω)) (convex_convexHull ℝ _)
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans h.le
  rw [inv_mul_le_iff₀ (Nat.cast_pos.2 hn0), mul_comm] at h'
  refine le_trans ?_ h'
  rw [← nsmul_one, ← sum_const]
  refine le_trans (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg hI fun i _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hext := hconv.mem_extremePoints_convexHull ⟨i, hi⟩
  rw [Set.indicator_of_mem, Pi.one_apply]
  exact ⟨subset_closure (extremePoints_subset hext),
    fun hint => (Set.disjoint_left.1 (disjoint_interior_extremePoints _)) hint hext⟩

/-- **The convex sets shatter few sample points** (van Handel, Problem 7.10(i)): if the boundaries
of the compact convex sets are null sets, the VC dimension of the traces of the compact convex sets
on the first `n` sample points is almost surely `o(n)`. -/
theorem ae_forall_eventually_vcDimSet_le
    (hμ : ∀ C : Set E, IsCompact C → Convex ℝ C → μ (frontier C) = 0) (hY : ∀ i, HasLaw (Y i) μ P)
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y)) :
    ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (((fun i : Fin n => Y i ω) ⁻¹' ·) '' {C | IsCompact C ∧ Convex ℝ C}).vcDimSet ≤
        ENNReal.ofReal (ε * n) := by
  filter_upwards [ae_forall_eventually_card_le_of_convexIndependent hμ hY hindep] with ω hω ε hε
  filter_upwards [hω ε hε] with n hn
  refine (ENat.toENNReal_le.2 (Set.vcDimSet_le_iff.2 fun I hI => Nat.cast_le.2 (Nat.le_floor
    (a := ε * n) ?_))).trans ?_
  · have hconv : ConvexIndependent ℝ fun i : I => Y i ω :=
      convexIndependent_iff_forall_exists_isCompact_convex (p := fun i : Fin n => Y i ω) |>.2
        fun J hJ => by
          obtain ⟨_, ⟨C, hC, rfl⟩, h⟩ := hI J hJ
          exact ⟨C, hC, h⟩
    have h := hn (I.map Fin.valEmbedding) (fun i hi => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hi
      exact mem_range.2 j.isLt) ?_
    · rwa [card_map] at h
    convert hconv.comp_embedding (I.equivMap Fin.valEmbedding).symm.toEmbedding using 1
    funext i
    exact congr_arg (fun j => Y j ω) (congr_arg Subtype.val
      ((I.equivMap Fin.valEmbedding).apply_symm_apply i)).symm
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))

/-! ### Laws on a sphere -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
/-- **Points on a sphere are contained in a compact convex null set** of every measure on
the sphere without point masses, if the norm is strictly convex: their convex hull meets the sphere
in no other point. -/
theorem exists_isCompact_convex_measure_eq_zero [StrictConvexSpace ℝ E] [Nontrivial E]
    [NullSingletonClass μ] (hμ : μ (Metric.sphere 0 1)ᶜ = 0) {ι : Type*} [Finite ι] {x : ι → E}
    (hx : ∀ i, x i ∈ Metric.sphere 0 1) :
    ∃ C : Set E, IsCompact C ∧ Convex ℝ C ∧ (∀ i, x i ∈ C) ∧ μ C = 0 := by
  have hfin := Set.finite_range x
  refine ⟨convexHull ℝ (Set.range x), hfin.isCompact_convexHull ℝ, convex_convexHull ℝ _,
    fun i => subset_convexHull ℝ _ (Set.mem_range_self i), ?_⟩
  refine measure_mono_null (t := Set.range x ∪ (Metric.sphere 0 1)ᶜ) (fun y hy => ?_)
    (measure_union_null (hfin.measure_zero μ) hμ)
  by_cases hyS : y ∈ Metric.sphere (0 : E) 1
  · refine .inl (extremePoints_convexHull_subset (𝕜 := ℝ) ?_)
    have hsub : convexHull ℝ (Set.range x) ⊆ Metric.closedBall 0 1 :=
      convexHull_min (Set.range_subset_iff.2 fun i => Metric.sphere_subset_closedBall (hx i))
        (convex_closedBall 0 1)
    refine inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hy, ?_⟩
    rwa [StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  · exact .inr hyS

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ] in
/-- **The uniform law of large numbers fails for the convex sets and laws on a sphere without point
masses** (van Handel, Problem 7.10(c)): each sample is contained in a compact convex null set. So
the assumption on the boundaries cannot be omitted. -/
theorem ae_not_tendstoUniformlyOn_inv_mul_sum_indicator_convex [StrictConvexSpace ℝ E]
    [Nontrivial E] [NullSingletonClass μ]
    (hμ : μ (Metric.sphere 0 1)ᶜ = 0) (hY : ∀ i, HasLaw (Y i) μ P) :
    ∀ᵐ ω ∂P, ¬ TendstoUniformlyOn
      (fun (n : ℕ) (D : Set E) => (n : ℝ)⁻¹ * ∑ i ∈ range n, D.indicator 1 (Y i ω)) μ.real atTop
        {D | IsCompact D ∧ Convex ℝ D} := by
  have hS : ∀ᵐ ω ∂P, ∀ i, Y i ω ∈ Metric.sphere (0 : E) 1 :=
    ae_all_iff.2 fun i => ae_of_ae_map (hY i).aemeasurable (by rwa [(hY i).map_eq])
  filter_upwards [hS] with ω hω h
  obtain ⟨n, hn, hn0⟩ := ((Metric.tendstoUniformlyOn_iff.1 h 1 one_pos).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨C, hC, hCc, hmem, h0⟩ := exists_isCompact_convex_measure_eq_zero hμ
    fun i : Fin n => hω i
  refine (hn C ⟨hC, hCc⟩).ne ?_
  have hsum : ∑ i ∈ range n, C.indicator (1 : E → ℝ) (Y i ω) = n := by
    rw [sum_congr (g := fun _ => (1 : ℝ)) rfl fun i hi =>
      Set.indicator_of_mem (hmem ⟨i, mem_range.1 hi⟩) _]
    simp
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn0.ne'), measureReal_def, h0]
  simp

/-- There is a probability measure on the unit circle without point masses. -/
theorem exists_isProbabilityMeasure_nullSingletonClass_sphere :
    ∃ μ : Measure ℂ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
      μ (Metric.sphere 0 1)ᶜ = 0 := by
  have hm : Measurable fun t : unitInterval => Complex.exp (t * Complex.I) :=
    (by fun_prop : Continuous fun t : unitInterval => Complex.exp (t * Complex.I)).measurable
  have hinj : Function.Injective fun t : unitInterval => Complex.exp (t * Complex.I) := by
    intro s t hst
    have him (u : unitInterval) : -Real.pi < ((u : ℂ) * Complex.I).im ∧
        ((u : ℂ) * Complex.I).im ≤ Real.pi := by
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      exact ⟨by linarith only [unitInterval.nonneg u, Real.pi_pos],
        by linarith only [unitInterval.le_one u, Real.pi_gt_three]⟩
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (him s).1 (him s).2 (him t).1 (him t).2 hst
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h))
  refine ⟨volume.map fun t : unitInterval => Complex.exp (t * Complex.I),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ⟨fun z => ?_⟩, ?_⟩
  · rw [Measure.map_apply hm (measurableSet_singleton z)]
    exact (Set.subsingleton_singleton.preimage hinj).measure_zero _
  · rw [Measure.map_apply hm Metric.isClosed_sphere.measurableSet.compl]
    convert measure_empty (μ := volume)
    ext t
    simp [Complex.norm_exp_ofReal_mul_I]

end ProbabilityTheory
