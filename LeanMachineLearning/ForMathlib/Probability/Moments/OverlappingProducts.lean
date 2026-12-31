/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun

/-!
# Moments of products of independent variables over overlapping index sets

Let `ξ e` be independent random variables with values in `[0, 1]` and means `p e`, let `E i` be
finite sets of indices, and `Y i = ∏ e ∈ E i, ξ e`. An example is the number of copies of a
graph in a random graph: `ξ e` is the indicator of the edge `e`, and `E i` is the set of edges of
the `i`-th copy. The variables `Y i` are dependent if the sets `E i` overlap, but all their joint
moments are bounded by the product of the `p e` over the union of the sets.

## Main results

* `Finset.prod_prod_le_prod_biUnion`: `∏ i, ∏ e ∈ E i, x e ≤ ∏ e ∈ ⋃ i, E i, x e` for numbers `x e`
  in `[0, 1]`, in any ordered commutative monoid with zero.
* `ProbabilityTheory.iIndepFun.indepFun_finset_prod_of_disjoint`: families of products over
  disjoint groups of sets are independent.
* `ProbabilityTheory.iIndepFun.integral_prod_prod_le`,
  `ProbabilityTheory.iIndepFun.integral_prod_abs_sub_le`: the joint moments of the `Y i` and of the
  centred variables `|Y i - 𝔼 Y i|`.
* `ProbabilityTheory.iIndepFun.covariance_prod_prod_eq`,
  `ProbabilityTheory.iIndepFun.variance_sum_prod_eq`: the exact covariance of `Y i` and `Y j` and
  the exact variance of `∑ i, Y i`, for variables with values `0` and `1`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.8.
-/

open MeasureTheory Finset

public section

namespace Finset

variable {ι κ R : Type*} [DecidableEq ι] [CommMonoidWithZero R] [PartialOrder R]
  [ZeroLEOneClass R] [PosMulMono R]

/-- For numbers in `[0, 1]`, the product over a union is at least the product of the products. -/
theorem prod_mul_prod_le_prod_union {s t : Finset ι} {x : ι → R} (h0 : ∀ e ∈ s ∪ t, 0 ≤ x e)
    (h1 : ∀ e ∈ s ∪ t, x e ≤ 1) :
    (∏ e ∈ s, x e) * ∏ e ∈ t, x e ≤ ∏ e ∈ s ∪ t, x e := by
  have hsub : s ∩ t ⊆ s ∪ t := inter_subset_left.trans subset_union_left
  rw [← prod_union_inter]
  exact mul_le_of_le_one_right (prod_nonneg h0)
    (prod_le_one₀ (fun e he ↦ h0 e (hsub he)) fun e he ↦ h1 e (hsub he))

/-- For numbers in `[0, 1]`, the product over a union of finitely many sets is at least the
product of the products over the sets. -/
theorem prod_prod_le_prod_biUnion {A : Finset κ} {E : κ → Finset ι} {x : ι → R}
    (h0 : ∀ e ∈ A.biUnion E, 0 ≤ x e) (h1 : ∀ e ∈ A.biUnion E, x e ≤ 1) :
    ∏ i ∈ A, ∏ e ∈ E i, x e ≤ ∏ e ∈ A.biUnion E, x e := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [biUnion_insert] at h0 h1 ⊢
    rw [prod_insert ha]
    refine le_trans ?_ (prod_mul_prod_le_prod_union h0 h1)
    exact mul_le_mul_of_nonneg_left
      (ih (fun e he ↦ h0 e (mem_union_right _ he)) fun e he ↦ h1 e (mem_union_right _ he))
      (prod_nonneg fun e he ↦ h0 e (mem_union_left _ he))

end Finset

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ξ : ι → Ω → ℝ}

/-- **Products over disjoint groups of index sets are independent**: if no `E i` with `i ∈ A` meets
an `E j` with `j ∈ B`, then the families `(∏ e ∈ E i, ξ e)`, for `i ∈ A` and for `i ∈ B`, are
independent. -/
theorem iIndepFun.indepFun_finset_prod_of_disjoint {M : Type*} [CommMonoid M] [MeasurableSpace M]
    [MeasurableMul₂ M] {η : ι → Ω → M} (hη : iIndepFun η P) (hm : ∀ e, AEMeasurable (η e) P)
    {E : κ → Finset ι} {A B : Finset κ} (h : ∀ i ∈ A, ∀ j ∈ B, Disjoint (E i) (E j)) :
    IndepFun (fun ω (i : A) ↦ ∏ e ∈ E i, η e ω) (fun ω (j : B) ↦ ∏ e ∈ E j, η e ω) P := by
  classical
  have hdisj : Disjoint (A.biUnion E) (B.biUnion E) :=
    (disjoint_biUnion_left _ _ _).2 fun i hi ↦ (disjoint_biUnion_right _ _ _).2 (h i hi)
  let φ (C : Finset κ) (u : C.biUnion E → M) (i : C) : M :=
    ∏ e : E i, u ⟨e, mem_biUnion.2 ⟨i, i.property, e.property⟩⟩
  have hφ (C : Finset κ) : Measurable (φ C) :=
    .of_eval fun i ↦ Finset.measurable_fun_prod _ fun e _ ↦ measurable_pi_apply _
  have hcomp (C : Finset κ) : (fun ω (i : C) ↦ ∏ e ∈ E i, η e ω) =
      φ C ∘ fun ω (e : C.biUnion E) ↦ η e ω :=
    funext fun ω ↦ funext fun i ↦ (prod_coe_sort (E i) fun e ↦ η e ω).symm
  rw [hcomp A, hcomp B]
  exact (hη.indepFun_finset₀ _ _ hdisj hm).comp (hφ A) (hφ B)

/-- A product of variables with values in `[0, 1]` has values in `[0, 1]`. -/
theorem ae_prod_mem_Icc {s : Finset ι} (h01 : ∀ e ∈ s, ∀ᵐ ω ∂P, ξ e ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∏ e ∈ s, ξ e ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [(Filter.eventually_all_finset s).2 h01] with ω h
  exact ⟨prod_nonneg fun e he ↦ (h e he).1, prod_le_one₀ (fun e he ↦ (h e he).1)
    fun e he ↦ (h e he).2⟩

/-- A product of variables with values in `[0, 1]` has moments of all orders. -/
theorem memLp_prod_of_mem_Icc [IsFiniteMeasure P] {s : Finset ι} {q : ENNReal}
    (hm : ∀ e ∈ s, AEMeasurable (ξ e) P) (h01 : ∀ e ∈ s, ∀ᵐ ω ∂P, ξ e ω ∈ Set.Icc (0 : ℝ) 1) :
    MemLp (fun ω ↦ ∏ e ∈ s, ξ e ω) q P :=
  .of_bound (Finset.aestronglyMeasurable_fun_prod _ fun e he ↦ (hm e he).aestronglyMeasurable) 1
    ((ae_prod_mem_Icc h01).mono fun ω h ↦ by rw [Real.norm_of_nonneg h.1]; exact h.2)

variable [DecidableEq ι] {E : κ → Finset ι} [IsProbabilityMeasure P]

/-- **Products over overlapping sets**: for independent variables `ξ e` with values in `[0, 1]`,
the mean of `∏ i, ∏ e ∈ E i, ξ e` is at most the product of the means over the union of the
sets `E i`. -/
theorem iIndepFun.integral_prod_prod_le (hξ : iIndepFun ξ P) (hm : ∀ e, AEMeasurable (ξ e) P)
    (h01 : ∀ e, ∀ᵐ ω ∂P, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (A : Finset κ) :
    ∫ ω, ∏ i ∈ A, ∏ e ∈ E i, ξ e ω ∂P ≤ ∏ e ∈ A.biUnion E, P[ξ e] := by
  rw [← hξ.integral_finsetProd _ fun e _ ↦ hm e]
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards [(Filter.eventually_all_finset A).2 fun i _ ↦
      ae_prod_mem_Icc fun e (_ : e ∈ E i) ↦ h01 e]
      with ω h using prod_nonneg fun i hi ↦ (h i hi).1
  · exact memLp_one_iff_integrable.1 (memLp_prod_of_mem_Icc (fun e _ ↦ hm e) fun e _ ↦ h01 e)
  · filter_upwards [(Filter.eventually_all_finset (A.biUnion E)).2 fun e _ ↦ h01 e] with ω h
    exact prod_prod_le_prod_biUnion (fun e he ↦ (h e he).1) fun e he ↦ (h e he).2

omit [IsProbabilityMeasure P] in
/-- **The mean of two products over overlapping sets**, for independent variables with values `0`
and `1`: it is the product of the means over the union of the sets. -/
theorem iIndepFun.integral_prod_mul_prod_eq (hξ : iIndepFun ξ P) {s t : Finset ι}
    (hm : ∀ e ∈ s ∪ t, AEMeasurable (ξ e) P)
    (h01 : ∀ e ∈ s ∪ t, ∀ᵐ ω ∂P, ξ e ω = 0 ∨ ξ e ω = 1) :
    ∫ ω, (∏ e ∈ s, ξ e ω) * ∏ e ∈ t, ξ e ω ∂P = ∏ e ∈ s ∪ t, P[ξ e] := by
  rw [← hξ.integral_finsetProd _ hm]
  refine integral_congr_ae ?_
  filter_upwards [(Filter.eventually_all_finset (s ∪ t)).2 h01] with ω h
  by_cases h0 : ∃ e ∈ s ∪ t, ξ e ω = 0
  · obtain ⟨e, he, h0⟩ := h0
    rw [prod_eq_zero he h0]
    exact mul_eq_zero.2 ((mem_union.1 he).imp (prod_eq_zero · h0) (prod_eq_zero · h0))
  · have h1 : ∀ e ∈ s ∪ t, ξ e ω = 1 := fun e he ↦ (h e he).resolve_left fun h ↦ h0 ⟨e, he, h⟩
    rw [prod_eq_one h1, prod_eq_one fun e he ↦ h1 e (mem_union_left _ he),
      prod_eq_one fun e he ↦ h1 e (mem_union_right _ he), one_mul]

/-- **The covariance of two products over overlapping sets**, for independent variables with values
`0` and `1` and means `p e`: it is `∏ e ∈ s ∪ t, p e - (∏ e ∈ s, p e) * ∏ e ∈ t, p e`. -/
theorem iIndepFun.covariance_prod_prod_eq (hξ : iIndepFun ξ P) {s t : Finset ι}
    (hm : ∀ e ∈ s ∪ t, AEMeasurable (ξ e) P)
    (h01 : ∀ e ∈ s ∪ t, ∀ᵐ ω ∂P, ξ e ω = 0 ∨ ξ e ω = 1) :
    cov[fun ω ↦ ∏ e ∈ s, ξ e ω, fun ω ↦ ∏ e ∈ t, ξ e ω; P] =
      ∏ e ∈ s ∪ t, P[ξ e] - (∏ e ∈ s, P[ξ e]) * ∏ e ∈ t, P[ξ e] := by
  have hms : ∀ e ∈ s, AEMeasurable (ξ e) P := fun e he ↦ hm e (mem_union_left _ he)
  have hmt : ∀ e ∈ t, AEMeasurable (ξ e) P := fun e he ↦ hm e (mem_union_right _ he)
  have hL {u : Finset ι} (hu : u ⊆ s ∪ t) : MemLp (fun ω ↦ ∏ e ∈ u, ξ e ω) 2 P :=
    memLp_prod_of_mem_Icc (fun e he ↦ hm e (hu he)) fun e he ↦
      (h01 e (hu he)).mono fun ω h ↦ by rcases h with h | h <;> simp [h]
  rw [covariance_eq_sub (hL subset_union_left) (hL subset_union_right),
    hξ.integral_finsetProd s hms, hξ.integral_finsetProd t hmt]
  simp only [Pi.mul_apply, hξ.integral_prod_mul_prod_eq hm h01]

/-- **The variance of a sum of products over overlapping sets**, for independent variables with
values `0` and `1` and means `p e`: it is
`∑ i, ∑ j, (∏ e ∈ E i ∪ E j, p e - (∏ e ∈ E i, p e) * ∏ e ∈ E j, p e)`. -/
theorem iIndepFun.variance_sum_prod_eq (hξ : iIndepFun ξ P) (hm : ∀ e, AEMeasurable (ξ e) P)
    (h01 : ∀ e, ∀ᵐ ω ∂P, ξ e ω = 0 ∨ ξ e ω = 1) (A : Finset κ) :
    Var[fun ω ↦ ∑ i ∈ A, ∏ e ∈ E i, ξ e ω; P] =
      ∑ i ∈ A, ∑ j ∈ A, (∏ e ∈ E i ∪ E j, P[ξ e] -
        (∏ e ∈ E i, P[ξ e]) * ∏ e ∈ E j, P[ξ e]) := by
  rw [variance_fun_sum' fun i _ ↦ memLp_prod_of_mem_Icc (fun e _ ↦ hm e) fun e _ ↦
    (h01 e).mono fun ω h ↦ by rcases h with h | h <;> simp [h]]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
    hξ.covariance_prod_prod_eq (fun e _ ↦ hm e) fun e _ ↦ h01 e

/-- **Centred products over overlapping sets**: for independent variables `ξ e` with values in
`[0, 1]` and `Y i = ∏ e ∈ E i, ξ e`, the mean of `∏ i ∈ A, |Y i - 𝔼 Y i|` is at most `2 ^ |A|`
times the product of the means of the `ξ e` over the union of the sets `E i`. -/
theorem iIndepFun.integral_prod_abs_sub_le (hξ : iIndepFun ξ P) (hm : ∀ e, AEMeasurable (ξ e) P)
    (h01 : ∀ e, ∀ᵐ ω ∂P, ξ e ω ∈ Set.Icc (0 : ℝ) 1) (A : Finset κ) :
    ∫ ω, ∏ i ∈ A, |∏ e ∈ E i, ξ e ω - ∏ e ∈ E i, P[ξ e]| ∂P ≤
      2 ^ #A * ∏ e ∈ A.biUnion E, P[ξ e] := by
  classical
  have hp0 (e : ι) : 0 ≤ P[ξ e] := integral_nonneg_of_ae ((h01 e).mono fun ω h ↦ h.1)
  have hp1 (e : ι) : P[ξ e] ≤ 1 := by
    simpa using integral_mono_of_nonneg ((h01 e).mono fun ω h ↦ h.1) (integrable_const (1 : ℝ))
      ((h01 e).mono fun ω h ↦ h.2)
  have hY : ∀ᵐ ω ∂P, ∀ i ∈ A, ∏ e ∈ E i, ξ e ω ∈ Set.Icc (0 : ℝ) 1 :=
    (Filter.eventually_all_finset A).2 fun i _ ↦ ae_prod_mem_Icc fun e _ ↦ h01 e
  have hint (B : Finset κ) (hB : B ⊆ A) :
      Integrable (fun ω ↦ ∏ i ∈ B, ∏ e ∈ E i, ξ e ω) P := by
    refine .of_bound (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦
      Finset.aestronglyMeasurable_fun_prod _ fun e _ ↦ (hm e).aestronglyMeasurable) 1 ?_
    filter_upwards [hY] with ω h
    rw [Real.norm_of_nonneg (prod_nonneg fun i hi ↦ (h i (hB hi)).1)]
    exact prod_le_one₀ (fun i hi ↦ (h i (hB hi)).1) fun i hi ↦ (h i (hB hi)).2
  have hint' : ∀ B ∈ A.powerset, Integrable (fun ω ↦ (∏ i ∈ B, ∏ e ∈ E i, ξ e ω) *
      ∏ i ∈ A \ B, ∏ e ∈ E i, P[ξ e]) P :=
    fun B hB ↦ (hint B (mem_powerset.1 hB)).mul_const _
  calc _ ≤ ∫ ω, ∑ B ∈ A.powerset, (∏ i ∈ B, ∏ e ∈ E i, ξ e ω) *
          ∏ i ∈ A \ B, ∏ e ∈ E i, P[ξ e] ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ prod_nonneg fun i _ ↦ abs_nonneg _)
          (integrable_finsetSum _ hint') ?_
        filter_upwards [hY] with ω h
        rw [← prod_add]
        refine prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
        have h0 : 0 ≤ ∏ e ∈ E i, P[ξ e] := prod_nonneg fun e _ ↦ hp0 e
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith [(h i hi).1]⟩
    _ = ∑ B ∈ A.powerset, (∫ ω, ∏ i ∈ B, ∏ e ∈ E i, ξ e ω ∂P) *
          ∏ i ∈ A \ B, ∏ e ∈ E i, P[ξ e] := by
        rw [integral_finsetSum _ hint']
        exact sum_congr rfl fun B _ ↦ integral_mul_const _ _
    _ ≤ ∑ B ∈ A.powerset, ∏ e ∈ A.biUnion E, P[ξ e] := by
        refine sum_le_sum fun B hB ↦ ?_
        have hU : B.biUnion E ∪ (A \ B).biUnion E = A.biUnion E := by
          rw [← union_biUnion, union_sdiff_of_subset (mem_powerset.1 hB)]
        rw [← hU]
        exact (mul_le_mul (hξ.integral_prod_prod_le hm h01 B)
          (prod_prod_le_prod_biUnion (fun e _ ↦ hp0 e) fun e _ ↦ hp1 e)
          (prod_nonneg fun i _ ↦ prod_nonneg fun e _ ↦ hp0 e) (prod_nonneg fun e _ ↦ hp0 e)).trans
          (prod_mul_prod_le_prod_union (fun e _ ↦ hp0 e) fun e _ ↦ hp1 e)
    _ = _ := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; rfl

end ProbabilityTheory
