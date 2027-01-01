/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference
import Mathlib.Logic.Equiv.Bool
import TauCeti.Logic.Equiv.BitFlip
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ConvexIntegrable

/-!
# The contraction principle for Rademacher processes

For independent uniform signs `σ i`, the average of `Φ (⨆ t, ∑ i, σ i * u t i)`, where `Φ` is
convex and increasing, does not decrease if the coefficients `u` are replaced by coefficients `v`
with larger increments and larger absolute values. The typical case is `u t i = φ i (v t i)` with
1-Lipschitz functions `φ i` that vanish at `0`.

For `Φ x = x` the condition on the absolute values is not needed; this is
`TauCeti.sum_iSup_sum_labelSign_mul_le`.

## Main results

* `ConvexOn.sum_comp_iSup_sum_labelSign_mul_le`: the contraction principle for a convex increasing
  function of the supremum.
* `ConvexOn.sum_comp_iSup_abs_sum_labelSign_mul_le`: the same for the supremum of the absolute
  values, which costs a factor `2`.
* `ConvexOn.sum_comp_iSup_abs_sum_labelSign_mul_le_two_mul`: for a nonnegative function, the factor
  `2` can be put in front of the average instead of into the argument.
* `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le_of_abs_sub_le`: symmetrization combined
  with contraction.
* `ProbabilityTheory.integral_iSup_sum_indicator_sq_sub_integral_le`,
  `ProbabilityTheory.integral_iSup_sum_sq_sub_integral_le`: the empirical process of the squares of
  a class that is bounded on given sets, or everywhere.
* `ProbabilityTheory.integral_iSup_sum_indicator_sq_le_add`: the mean of the largest sum of squares
  is bounded by the wimpy variance and the Rademacher sums.
* `ProbabilityTheory.integral_iSup_sum_indicator_sq_le`,
  `ProbabilityTheory.integral_iSup_sum_sq_le`: the weak variance is bounded by the wimpy variance
  and the mean of the supremum.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.4.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), cited there for the contraction
  principle.
-/

public section

open MeasureTheory TauCeti Set

variable {T ι : Type*} {Φ : ℝ → ℝ}

/-- **Weak majorization of two points**: a convex increasing function satisfies
`Φ x + Φ y ≤ Φ z + Φ w` if `x + y ≤ z + w` and `max x y ≤ max z w`. -/
theorem ConvexOn.add_le_add_of_le_max (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) {x y z w : ℝ}
    (hx : x ≤ max z w) (hy : y ≤ max z w) (h : x + y ≤ z + w) : Φ x + Φ y ≤ Φ z + Φ w := by
  wlog hwz : w ≤ z generalizing z w
  · rw [add_comm (Φ z)]
    exact this (by rwa [max_comm]) (by rwa [max_comm]) (by rwa [add_comm w]) (le_of_not_ge hwz)
  rw [max_eq_left hwz] at hx hy
  rcases le_total x w with hxw | hxw
  · linarith [hm hxw, hm hy]
  · have h1 := hc.add_le_add_of_add_eq (mem_univ w) (mem_univ z) hxw hx
      (add_sub_cancel x (w + z))
    linarith [hm (show y ≤ w + z - x by linarith)]

/-- The contraction principle for one sign, with an offset `a`. -/
theorem ConvexOn.add_comp_iSup_le (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) {a u v : T → ℝ}
    (ha : BddAbove (range a)) (hv : BddAbove (range fun t => |v t|))
    (h : ∀ s t, |u s - u t| ≤ |v s - v t|) (h0 : ∀ t, |u t| ≤ |v t|) :
    Φ (⨆ t, (a t + u t)) + Φ (⨆ t, (a t - u t)) ≤
      Φ (⨆ t, (a t + v t)) + Φ (⨆ t, (a t - v t)) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  obtain ⟨A, hA⟩ := ha
  obtain ⟨V, hV⟩ := hv
  have hb1 : BddAbove (range fun t => a t + v t) := ⟨A + V, by
    rintro _ ⟨t, rfl⟩
    exact add_le_add (hA ⟨t, rfl⟩) ((le_abs_self _).trans (hV ⟨t, rfl⟩))⟩
  have hb2 : BddAbove (range fun t => a t - v t) := ⟨A + V, by
    rintro _ ⟨t, rfl⟩
    linarith [hA ⟨t, rfl⟩, neg_abs_le (v t), hV ⟨t, rfl⟩]⟩
  have hmax (t : T) : a t + |u t| ≤ max (⨆ t, (a t + v t)) (⨆ t, (a t - v t)) := by
    refine (add_le_add_right (h0 t) (a t)).trans ?_
    rcases abs_cases (v t) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact (le_ciSup hb1 t).trans (le_max_left _ _)
    · exact (le_ciSup hb2 t).trans (le_max_right _ _)
  refine hc.add_le_add_of_le_max hm (ciSup_le fun t => ?_) (ciSup_le fun t => ?_) ?_
  · linarith [hmax t, le_abs_self (u t)]
  · linarith [hmax t, neg_abs_le (u t)]
  · rw [← le_sub_iff_add_le]
    refine ciSup_le fun s => ?_
    rw [le_sub_comm]
    refine ciSup_le fun t => ?_
    have h1 := (le_abs_self _).trans (h s t)
    rcases abs_cases (v s - v t) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] at h1
    · linarith [le_ciSup hb1 s, le_ciSup hb2 t]
    · linarith [le_ciSup hb1 t, le_ciSup hb2 s]

/-- Twice a sum over a finite type is the sum over the pairs of a point and its image under a
permutation. -/
theorem Equiv.Perm.two_mul_sum_eq_sum_add {α R : Type*} [Fintype α] [NonAssocSemiring R]
    (e : Equiv.Perm α) (F : α → R) : 2 * ∑ x, F x = ∑ x, (F x + F (e x)) := by
  rw [Finset.sum_add_distrib, two_mul, Equiv.sum_comp]

/-- **The contraction principle for Rademacher processes** for a convex
increasing function `Φ` of the supremum: if `|u s i - u t i| ≤ |v s i - v t i|` and
`|u t i| ≤ |v t i|`, then the average over all signs of `Φ (⨆ t, ∑ i, σ i * u t i)` is at most the
same average for `v`. -/
theorem ConvexOn.sum_comp_iSup_sum_labelSign_mul_le [Fintype ι] [DecidableEq ι]
    (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) {u v : T → ι → ℝ}
    (hv : ∀ i, BddAbove (range fun t => |v t i|))
    (h : ∀ i s t, |u s i - u t i| ≤ |v s i - v t i|) (h0 : ∀ i t, |u t i| ≤ |v t i|) :
    ∑ σ : ι → Bool, Φ (⨆ t, ∑ i, labelSign (σ i) * u t i) ≤
      ∑ σ : ι → Bool, Φ (⨆ t, ∑ i, labelSign (σ i) * v t i) := by
  -- replace the coordinates one at a time
  suffices hS : ∀ S : Finset ι, ∑ σ : ι → Bool, Φ (⨆ t, ∑ i, labelSign (σ i) *
      if i ∈ S then u t i else v t i) ≤ ∑ σ : ι → Bool, Φ (⨆ t, ∑ i, labelSign (σ i) * v t i) by
    simpa using hS Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    refine le_trans ?_ ih
    choose V hV using hv
    -- the sum over the other coordinates
    set a : (ι → Bool) → T → ℝ := fun σ t => ∑ i ∈ Finset.univ.erase j, labelSign (σ i) *
      if i ∈ S then u t i else v t i with haDef
    have ha (σ : ι → Bool) : BddAbove (range (a σ)) := ⟨∑ i ∈ Finset.univ.erase j, V i, by
      rintro _ ⟨t, rfl⟩
      refine (le_abs_self _).trans (Finset.abs_sum_le_sum_of_abs_le _ fun i _ => ?_)
      rw [abs_mul, abs_labelSign, one_mul]
      split_ifs
      · exact (h0 i t).trans (hV i ⟨t, rfl⟩)
      · exact hV i ⟨t, rfl⟩⟩
    have hins (σ : ι → Bool) (t : T) : ∑ i, labelSign (σ i) *
        (if i ∈ insert j S then u t i else v t i) = a σ t + labelSign (σ j) * u t j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ite_eq_left (Finset.mem_insert_self j S)]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
      simp [Finset.mem_insert, Finset.ne_of_mem_erase hi]
    have hold (σ : ι → Bool) (t : T) : ∑ i, labelSign (σ i) *
        (if i ∈ S then u t i else v t i) = a σ t + labelSign (σ j) * v t j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ite_eq_right hj]
    simp only [hins, hold]
    have hpair (w : T → ℝ) : 2 * ∑ σ, Φ (⨆ t, (a σ t + labelSign (σ j) * w t)) =
        ∑ σ : ι → Bool, (Φ (⨆ t, (a σ t + labelSign (σ j) * w t)) +
          Φ (⨆ t, (a σ t - labelSign (σ j) * w t))) := by
      rw [(bitFlip j).two_mul_sum_eq_sum_add]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 (t : T) : a (bitFlip j σ) t = a σ t :=
        Finset.sum_congr rfl fun i hi => by rw [bitFlip_apply_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [h1, bitFlip_apply_self, labelSign_not, neg_mul, ← sub_eq_add_neg]
    refine le_of_mul_le_mul_left ?_ (two_pos (α := ℝ))
    rw [hpair, hpair]
    refine Finset.sum_le_sum fun σ _ => hc.add_comp_iSup_le hm (ha σ) ?_ ?_ ?_
    · simpa [abs_mul] using ⟨V j, hV j⟩
    · simpa [← mul_sub, abs_mul] using h j
    · simpa [abs_mul] using h0 j

/-- The supremum of a bounded family and of `0` is between `0` and the largest absolute value. -/
private theorem iSup_option_elim_zero_bounds [Nonempty T] {S : T → ℝ}
    (hS : BddAbove (range fun t => |S t|)) :
    0 ≤ ⨆ o : Option T, o.elim 0 S ∧ (∀ t, S t ≤ ⨆ o : Option T, o.elim 0 S) ∧
      ⨆ o : Option T, o.elim 0 S ≤ ⨆ t, |S t| := by
  have hle (o : Option T) : o.elim 0 S ≤ ⨆ t, |S t| := by
    rcases o with _ | t
    · exact Real.iSup_nonneg fun t => abs_nonneg _
    · exact (le_abs_self _).trans (le_ciSup hS t)
  have hb : BddAbove (range fun o : Option T => o.elim 0 S) := ⟨_, forall_mem_range.2 hle⟩
  exact ⟨le_ciSup hb none, fun t => le_ciSup hb (some t), ciSup_le hle⟩

/-- The contraction principle for the supremum of the process and of `0`. -/
private theorem ConvexOn.sum_comp_iSup_option_le [Fintype ι] [DecidableEq ι]
    (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) {u v : T → ι → ℝ}
    (hv : ∀ i, BddAbove (range fun t => |v t i|))
    (h : ∀ i s t, |u s i - u t i| ≤ |v s i - v t i|) (h0 : ∀ i t, |u t i| ≤ |v t i|) :
    ∑ σ : ι → Bool, Φ (⨆ o : Option T, o.elim 0 fun t => ∑ i, labelSign (σ i) * u t i) ≤
      ∑ σ : ι → Bool, Φ (⨆ o : Option T, o.elim 0 fun t => ∑ i, labelSign (σ i) * v t i) := by
  have key := hc.sum_comp_iSup_sum_labelSign_mul_le hm
    (u := fun (o : Option T) => o.elim 0 u) (v := fun (o : Option T) => o.elim 0 v)
    (fun i => ?_) ?_ ?_
  · have hz (w : T → ι → ℝ) (σ : ι → Bool) (o : Option T) :
        ∑ i, labelSign (σ i) * (o.elim 0 w : ι → ℝ) i =
          o.elim 0 fun t => ∑ i, labelSign (σ i) * w t i := by cases o <;> simp
    simpa only [hz] using key
  · obtain ⟨V, hV⟩ := hv i
    refine ⟨max V 0, forall_mem_range.2 ?_⟩
    rintro (_ | t)
    · simp
    · exact (hV ⟨t, rfl⟩).trans (le_max_left _ _)
  · rintro i (_ | s) (_ | t)
    · simp
    · simpa using h0 i t
    · simpa using h0 i s
    · exact h i s t
  · rintro i (_ | t)
    · simp
    · exact h0 i t

/-- **The contraction principle for the largest absolute value** of a Rademacher process (Boucheron,
Lugosi and Massart, Theorem 11.6, second inequality): if `|u s i - u t i| ≤ |v s i - v t i|` and
`|u t i| ≤ |v t i|`, then the average over all signs of `Φ (2⁻¹ * ⨆ t, |∑ i, σ i * u t i|)` is at
most the average of `Φ (⨆ t, |∑ i, σ i * v t i|)`. -/
theorem ConvexOn.sum_comp_iSup_abs_sum_labelSign_mul_le [Nonempty T] [Fintype ι] [DecidableEq ι]
    (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) {u v : T → ι → ℝ}
    (hv : ∀ i, BddAbove (range fun t => |v t i|))
    (h : ∀ i s t, |u s i - u t i| ≤ |v s i - v t i|) (h0 : ∀ i t, |u t i| ≤ |v t i|) :
    ∑ σ : ι → Bool, Φ (2⁻¹ * ⨆ t, |∑ i, labelSign (σ i) * u t i|) ≤
      ∑ σ : ι → Bool, Φ (⨆ t, |∑ i, labelSign (σ i) * v t i|) := by
  let M (w : T → ι → ℝ) (σ : ι → Bool) : ℝ :=
    ⨆ o : Option T, o.elim 0 fun t => ∑ i, labelSign (σ i) * w t i
  choose V hV using hv
  have hV' (i : ι) (t : T) : |v t i| ≤ V i := hV i ⟨t, rfl⟩
  have hbdd {w : T → ι → ℝ} (hw : ∀ i t, |w t i| ≤ V i) (σ : ι → Bool) :=
    iSup_option_elim_zero_bounds (S := fun t => ∑ i, labelSign (σ i) * w t i)
      ⟨∑ i, V i, forall_mem_range.2 fun t => Finset.abs_sum_le_sum_of_abs_le _ fun i _ => by
        rw [abs_mul, abs_labelSign, one_mul]
        exact hw i t⟩
  have hu := hbdd fun i t => (h0 i t).trans (hV' i t)
  have hhalf (σ : ι → Bool) : Φ (2⁻¹ * ⨆ t, |∑ i, labelSign (σ i) * u t i|) ≤
      2⁻¹ * Φ (M u σ) + 2⁻¹ * Φ (M u fun i => !σ i) := by
    refine (hm ?_).trans (hc.2 (mem_univ (M u σ)) (mem_univ (M u fun i => !σ i))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    simp only [smul_eq_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left (ciSup_le fun t => abs_le'.2 ⟨?_, ?_⟩) (by norm_num)
    · exact ((hu σ).2.1 t).trans (le_add_of_nonneg_right (hu _).1)
    · refine le_trans ?_ (((hu fun i => !σ i).2.1 t).trans (le_add_of_nonneg_left (hu _).1))
      simp [labelSign_not]
  have hnot : ∑ σ : ι → Bool, Φ (M u fun i => !σ i) = ∑ σ, Φ (M u σ) :=
    (Equiv.arrowCongr (Equiv.refl ι) Equiv.boolNot).sum_comp fun σ => Φ (M u σ)
  calc _ ≤ ∑ σ : ι → Bool, (2⁻¹ * Φ (M u σ) + 2⁻¹ * Φ (M u fun i => !σ i)) :=
        Finset.sum_le_sum fun σ _ => hhalf σ
    _ = ∑ σ, Φ (M u σ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnot]
        ring
    _ ≤ ∑ σ, Φ (M v σ) := hc.sum_comp_iSup_option_le hm (fun i => ⟨V i, hV i⟩) h h0
    _ ≤ _ := Finset.sum_le_sum fun σ _ => hm (hbdd hV' σ).2.2

/-- **The contraction principle for the largest absolute value**, with the factor `2` in front of
the average: if `Φ` is nonnegative, convex and increasing, `|u s i - u t i| ≤ |v s i - v t i|` and
`|u t i| ≤ |v t i|`, then the average over all signs of `Φ (⨆ t, |∑ i, σ i * u t i|)` is at most
twice the average of `Φ (⨆ t, |∑ i, σ i * v t i|)`. For `Φ x = exp (l * x)` with large `l` this is
much better than the factor `2` in the argument. -/
theorem ConvexOn.sum_comp_iSup_abs_sum_labelSign_mul_le_two_mul [Nonempty T] [Fintype ι]
    [DecidableEq ι] (hc : ConvexOn ℝ univ Φ) (hm : Monotone Φ) (hΦ : ∀ x, 0 ≤ Φ x)
    {u v : T → ι → ℝ} (hv : ∀ i, BddAbove (range fun t => |v t i|))
    (h : ∀ i s t, |u s i - u t i| ≤ |v s i - v t i|) (h0 : ∀ i t, |u t i| ≤ |v t i|) :
    ∑ σ : ι → Bool, Φ (⨆ t, |∑ i, labelSign (σ i) * u t i|) ≤
      2 * ∑ σ : ι → Bool, Φ (⨆ t, |∑ i, labelSign (σ i) * v t i|) := by
  choose V hV using hv
  have hV' (i : ι) (t : T) : |v t i| ≤ V i := hV i ⟨t, rfl⟩
  have hbdd {w : T → ι → ℝ} (hw : ∀ i t, |w t i| ≤ V i) (σ : ι → Bool) (t : T) :
      |∑ i, labelSign (σ i) * w t i| ≤ ∑ i, V i :=
    Finset.abs_sum_le_sum_of_abs_le _ fun i _ => by
      rw [abs_mul, abs_labelSign, one_mul]
      exact hw i t
  have hu := hbdd fun i t => (h0 i t).trans (hV' i t)
  let M (w : T → ι → ℝ) (σ : ι → Bool) : ℝ := ⨆ t, ∑ i, labelSign (σ i) * w t i
  have hle (σ : ι → Bool) (t : T) : ∑ i, labelSign (σ i) * u t i ≤ M u σ :=
    le_ciSup (f := fun t => ∑ i, labelSign (σ i) * u t i)
      ⟨_, forall_mem_range.2 fun t => (le_abs_self _).trans (hu σ t)⟩ t
  have hsplit (σ : ι → Bool) : Φ (⨆ t, |∑ i, labelSign (σ i) * u t i|) ≤
      Φ (M u σ) + Φ (M u fun i => !σ i) := by
    have hmax : ⨆ t, |∑ i, labelSign (σ i) * u t i| ≤ max (M u σ) (M u fun i => !σ i) :=
      ciSup_le fun t => abs_le'.2 ⟨(hle σ t).trans (le_max_left _ _),
        le_trans (by simp [labelSign_not]) ((hle (fun i => !σ i) t).trans (le_max_right _ _))⟩
    refine (hm hmax).trans ((hm.map_max).trans_le ?_)
    exact max_le_add_of_nonneg (hΦ _) (hΦ _)
  have hnot : ∑ σ : ι → Bool, Φ (M u fun i => !σ i) = ∑ σ, Φ (M u σ) :=
    (Equiv.arrowCongr (Equiv.refl ι) Equiv.boolNot).sum_comp fun σ => Φ (M u σ)
  calc _ ≤ ∑ σ : ι → Bool, (Φ (M u σ) + Φ (M u fun i => !σ i)) :=
        Finset.sum_le_sum fun σ _ => hsplit σ
    _ = 2 * ∑ σ, Φ (M u σ) := by rw [Finset.sum_add_distrib, hnot, two_mul]
    _ ≤ 2 * ∑ σ, Φ (M v σ) := by
        gcongr 2 * ?_
        exact hc.sum_comp_iSup_sum_labelSign_mul_le hm (fun i => ⟨V i, hV i⟩) h h0
    _ ≤ _ := by
        gcongr 2 * ?_
        exact Finset.sum_le_sum fun σ _ => hm (ciSup_mono
          ⟨_, forall_mem_range.2 (hbdd hV' σ)⟩ fun t => le_abs_self _)

namespace ProbabilityTheory

variable [Fintype ι] {Z : Type*} [MeasurableSpace Z] (μ : ι → Measure Z)
  [∀ i, IsProbabilityMeasure (μ i)] [Countable T] [Nonempty T] {f g : T → ι → Z → ℝ}
  {F : ι → Z → ℝ}

omit [Countable T] in
/-- A signed sum of smaller terms is bounded by the signed sums of the larger terms. -/
private lemma comp_iSup_sum_labelSign_mul_le_sum_abs [DecidableEq ι] (hm : Monotone Φ)
    {u v : T → ι → ℝ} (hv : ∀ i, BddAbove (range fun t => |v t i|)) (h0 : ∀ i t, |u t i| ≤ |v t i|)
    (σ : ι → Bool) : Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * u t i) ≤
      ∑ τ : ι → Bool, |Φ (2 * ⨆ t, ∑ i, labelSign (τ i) * v t i)| := by
  choose V hV using hv
  have hb (τ : ι → Bool) : BddAbove (range fun t => ∑ i, labelSign (τ i) * v t i) :=
    ⟨∑ i, V i, by
      rintro _ ⟨t, rfl⟩
      refine (le_abs_self _).trans (Finset.abs_sum_le_sum_of_abs_le _ fun i _ => ?_)
      rw [abs_mul, abs_labelSign, one_mul]
      exact hV i ⟨t, rfl⟩⟩
  obtain ⟨τ, hτ⟩ := Finite.exists_max fun τ : ι → Bool => ⨆ t, ∑ i, labelSign (τ i) * v t i
  have h1 : (⨆ t, ∑ i, labelSign (σ i) * u t i) ≤ ⨆ t, ∑ i, labelSign (τ i) * v t i := by
    refine ciSup_le fun t => le_trans ?_ ((le_ciSup (hb fun i => decide (0 ≤ v t i)) t).trans
      (hτ _))
    refine Finset.sum_le_sum fun i _ => ?_
    calc labelSign (σ i) * u t i ≤ |labelSign (σ i) * u t i| := le_abs_self _
      _ ≤ |v t i| := by rw [abs_mul, abs_labelSign, one_mul]; exact h0 i t
      _ = labelSign (decide (0 ≤ v t i)) * v t i := by
        rcases le_or_gt 0 (v t i) with h | h
        · simp [h, abs_of_nonneg]
        · simp [h.not_ge, abs_of_neg h]
  exact (hm (mul_le_mul_of_nonneg_left h1 zero_le_two)).trans <| (le_abs_self _).trans <|
    Finset.single_le_sum (f := fun τ : ι → Bool => |Φ (2 * ⨆ t, ∑ i, labelSign (τ i) * v t i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)

/-- **Symmetrization and contraction**: let `f` and `g` be countable families with
`|f s i x - f t i x| ≤ |g s i x - g t i x|` and `|f t i x| ≤ |g t i x|`, where `g` has integrable
envelopes. For a convex increasing `Φ` and independent samples, the mean of `Φ` of the supremum of
the centered sums of `f` is at most the mean of `Φ` of twice the supremum of the sums of `g` with
independent uniform signs. -/
theorem integral_comp_iSup_sum_sub_integral_le_of_abs_sub_le [DecidableEq ι]
    (hfm : ∀ t i, Measurable (f t i)) (hF : ∀ i, Integrable (F i) (μ i))
    (hg : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |g t i x| ≤ F i x)
    (h : ∀ i, ∀ᵐ x ∂μ i, ∀ s t, |f s i x - f t i x| ≤ |g s i x - g t i x|)
    (h0 : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ |g t i x|)
    (hΦc : ConvexOn ℝ univ Φ) (hΦm : Monotone Φ)
    (hΦi : ∀ σ : ι → Bool, Integrable
      (fun z => Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * g t i (z i))) (Measure.pi μ)) :
    ∫ z, Φ (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ∂Measure.pi μ ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * g t i (z i)) ∂Measure.pi μ := by
  have hf (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x := by
    filter_upwards [hg i, h0 i] with x h1 h2 t using (h2 t).trans (h1 t)
  have hall {p : ι → Z → Prop} (hp : ∀ i, ∀ᵐ x ∂μ i, p i x) :
      ∀ᵐ z ∂Measure.pi μ, ∀ i, p i (z i) :=
    Filter.eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hp i)
  have hΦ2 : ConvexOn ℝ univ fun x => Φ (2 * x) :=
    hΦc.comp_linearMap (LinearMap.mulLeft ℝ (2 : ℝ))
  have hbdd : ∀ᵐ z ∂Measure.pi μ, ∀ i, BddAbove (range fun t => |g t i (z i)|) := by
    filter_upwards [hall hg] with z hz i
    exact ⟨F i (z i), by rintro _ ⟨t, rfl⟩; exact hz i t⟩
  have hfi (σ : ι → Bool) : Integrable
      (fun z => Φ (2 * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i))) (Measure.pi μ) := by
    refine hΦ2.integrable_comp_of_le (continuousOn_univ.1 (hΦ2.continuousOn isOpen_univ))
      (integrable_iSup_sum_labelSign_mul μ hfm hF hf σ)
      (integrable_finsetSum Finset.univ fun τ _ => (hΦi τ).abs) ?_
    filter_upwards [hbdd, hall h0] with z h1 h2
    exact comp_iSup_sum_labelSign_mul_le_sum_abs hΦm h1 h2 σ
  refine (integral_comp_iSup_sum_sub_integral_le μ hfm hF hf hΦc hΦm hfi).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← integral_finsetSum _ fun σ _ => hfi σ, ← integral_finsetSum _ fun σ _ => hΦi σ]
  refine integral_mono_ae (integrable_finsetSum _ fun σ _ => hfi σ)
    (integrable_finsetSum _ fun σ _ => hΦi σ) ?_
  filter_upwards [hbdd, hall h, hall h0] with z h1 h2 h3
  exact hΦ2.sum_comp_iSup_sum_labelSign_mul_le
    (fun _ _ hxy => hΦm (mul_le_mul_of_nonneg_left hxy zero_le_two)) h1 h2 h3

/-- **The empirical process of the squares of a class that is bounded on sets `S i`**: if
`|f t i x| ≤ M` for `x ∈ S i`, and `f` has integrable envelopes, then the mean of
`⨆ t, ∑ i, (f t i (x i) ^ 2 1_{S i}(x i) - 𝔼 f t i (x i) ^ 2 1_{S i}(x i))` is at most
`4 M 𝔼 ⨆ t, ∑ i, σ i * f t i (x i)` for independent samples and independent uniform signs. -/
theorem integral_iSup_sum_indicator_sq_sub_integral_le [DecidableEq ι] {M : ℝ} {S : ι → Set Z}
    (hS : ∀ i, MeasurableSet (S i)) (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (hfS : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i → ∀ t, |f t i x| ≤ M) (hM : 0 ≤ M) :
    ∫ z, (⨆ t, ∑ i, ((S i).indicator (fun x => f t i x ^ 2) (z i) -
        ∫ x, (S i).indicator (fun x => f t i x ^ 2) x ∂μ i)) ∂Measure.pi μ ≤
      4 * M * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ) := by
  have h2 (z : ι → Z) (σ : ι → Bool) : ⨆ t, ∑ i, labelSign (σ i) * (2 * M * f t i (z i)) =
      2 * M * ⨆ t, ∑ i, labelSign (σ i) * f t i (z i) := by
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    exact iSup_congr fun t => by simp only [Finset.mul_sum, mul_left_comm]
  have h := integral_comp_iSup_sum_sub_integral_le_of_abs_sub_le μ
    (f := fun t i => (S i).indicator fun x => f t i x ^ 2) (g := fun t i x => 2 * M * f t i x)
    (F := fun i x => 2 * M * F i x) (Φ := id)
    (fun t i => ((hfm t i).pow_const 2).indicator (hS i)) (fun i => (hF i).const_mul _)
    (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (convexOn_id convex_univ) monotone_id fun σ => ?_
  · refine h.trans_eq ?_
    simp only [id_eq, h2, integral_const_mul, ← Finset.mul_sum]
    ring
  · filter_upwards [hf i] with x hx t
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
    exact mul_le_mul_of_nonneg_left (hx t) (by positivity)
  · filter_upwards [hfS i] with x hx s t
    by_cases hxS : x ∈ S i
    · simp only [indicator_of_mem hxS, sq_sub_sq, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      linarith [hx hxS s, hx hxS t]
    · simp [indicator_of_notMem hxS]
  · filter_upwards [hfS i] with x hx t
    by_cases hxS : x ∈ S i
    · rw [indicator_of_mem hxS, sq]
      simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * M)]
      exact mul_le_mul_of_nonneg_right ((hx hxS t).trans (by linarith)) (abs_nonneg _)
    · rw [indicator_of_notMem hxS, abs_zero]
      exact abs_nonneg _
  · simp only [id_eq, h2]
    exact ((integrable_iSup_sum_labelSign_mul μ hfm hF hf σ).const_mul _).const_mul _

/-- **The empirical process of the squares of a bounded class**: if `|f t i x| ≤ M`, then
`𝔼 ⨆ t, ∑ i, (f t i (x i) ^ 2 - 𝔼 f t i (x i) ^ 2) ≤ 4 M 𝔼 ⨆ t, ∑ i, σ i * f t i (x i)` for
independent samples and independent uniform signs. -/
theorem integral_iSup_sum_sq_sub_integral_le [DecidableEq ι] {M : ℝ}
    (hfm : ∀ t i, Measurable (f t i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ M) (hM : 0 ≤ M) :
    ∫ z, (⨆ t, ∑ i, (f t i (z i) ^ 2 - ∫ x, f t i x ^ 2 ∂μ i)) ∂Measure.pi μ ≤
      4 * M * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ) := by
  simpa only [indicator_univ] using integral_iSup_sum_indicator_sq_sub_integral_le μ
    (S := fun _ => univ) (fun _ => MeasurableSet.univ) hfm (fun _ => integrable_const M) hf
    (fun i => (hf i).mono fun _ hx _ => hx) hM

/-- **The largest sum of squares over sets where a class is bounded**: let `f` have integrable
envelopes, let `|f t i x| ≤ M` for `x ∈ S i`, and let `∑ i, 𝔼 f t i (x i) ^ 2 1_{S i}(x i) ≤ v` for
all `t`. Then the mean of `⨆ t, ∑ i, f t i (x i) ^ 2 1_{S i}(x i)` is at most
`4 M 𝔼 ⨆ t, ∑ i, σ i * f t i (x i) + v`, with independent uniform signs `σ`. The class need not be
centered. -/
theorem integral_iSup_sum_indicator_sq_le_add [DecidableEq ι] {M v : ℝ} {S : ι → Set Z}
    (hS : ∀ i, MeasurableSet (S i)) (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (hfS : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i → ∀ t, |f t i x| ≤ M) (hM : 0 ≤ M)
    (hv : ∀ t, ∑ i, ∫ x, (S i).indicator (fun x => f t i x ^ 2) x ∂μ i ≤ v) :
    ∫ z, (⨆ t, ∑ i, (S i).indicator (fun x => f t i x ^ 2) (z i)) ∂Measure.pi μ ≤
      4 * M * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ∫ z, (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ) + v := by
  set g : T → ι → Z → ℝ := fun t i => (S i).indicator fun x => f t i x ^ 2
  have hgm (t : T) (i : ι) : Measurable (g t i) := ((hfm t i).pow_const 2).indicator (hS i)
  have hg0 (t : T) (i : ι) (x : Z) : 0 ≤ g t i x := indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hsq (i : ι) : ∀ᵐ x ∂μ i, ∀ t, |g t i x| ≤ M ^ 2 := (hfS i).mono fun x hx t => by
    rw [abs_of_nonneg (hg0 t i x)]
    exact indicator_apply_le' (fun hxS => sq_le_sq' (abs_le.1 (hx hxS t)).1
      (abs_le.1 (hx hxS t)).2) fun _ => sq_nonneg M
  have hc := integrable_comp_iSup_sum_sub_integral μ hgm
    (fun _ => integrable_const _) hsq (convexOn_id convex_univ) monotone_id fun σ =>
      (integrable_iSup_sum_labelSign_mul μ hgm (fun _ => integrable_const _) hsq σ).const_mul 2
  refine le_trans ?_ (add_le_add_left (integral_iSup_sum_indicator_sq_sub_integral_le μ hS hfm hF
    hf hfS hM) v)
  rw [← sub_le_iff_le_add]
  have hi := integrable_iSup_sum_labelSign_mul μ hgm (fun _ => integrable_const _) hsq fun _ => true
  simp only [labelSign_true, one_mul] at hi
  rw [show v = ∫ _z, v ∂Measure.pi μ by simp, ← integral_sub hi (integrable_const _)]
  refine integral_mono_ae (hi.sub (integrable_const _)) hc ?_
  filter_upwards [Measure.ae_pi_of_ae hsq] with z hz
  refine sub_le_iff_le_add.2 (ciSup_le fun t => ?_)
  have hb : BddAbove (range fun t => ∑ i, (g t i (z i) - ∫ x, g t i x ∂μ i)) :=
    ⟨∑ _i : ι, M ^ 2, forall_mem_range.2 fun t => Finset.sum_le_sum fun i _ =>
      (sub_le_self _ (integral_nonneg (hg0 t i))).trans ((le_abs_self _).trans (hz i t))⟩
  have h1 := le_ciSup hb t
  have h2 := hv t
  simp only [Finset.sum_sub_distrib] at h1 ⊢
  linarith

/-- **The weak and the wimpy variance on sets where a process is bounded**: let the `f t i` be
centered with integrable envelopes, let `|f t i x| ≤ M` for `x ∈ S i`, and let
`∑ i, 𝔼 f t i (x i) ^ 2 1_{S i}(x i) ≤ v` for all `t`. Then the mean of
`⨆ t, ∑ i, f t i (x i) ^ 2 1_{S i}(x i)` is at most
`4 M (𝔼 ⨆ t, ∑ i, f t i (x i) + 𝔼 ⨆ t, ∑ i, -f t i (x i)) + v`. -/
theorem integral_iSup_sum_indicator_sq_le {M v : ℝ} {S : ι → Set Z}
    (hS : ∀ i, MeasurableSet (S i)) (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x)
    (hfS : ∀ i, ∀ᵐ x ∂μ i, x ∈ S i → ∀ t, |f t i x| ≤ M) (hM : 0 ≤ M)
    (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0)
    (hv : ∀ t, ∑ i, ∫ x, (S i).indicator (fun x => f t i x ^ 2) x ∂μ i ≤ v) :
    ∫ z, (⨆ t, ∑ i, (S i).indicator (fun x => f t i x ^ 2) (z i)) ∂Measure.pi μ ≤
      4 * M * (∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
        ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ) + v := by
  classical
  have hrad : ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
      ∫ z, (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ ≤
        ∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
          ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => integral_iSup_sum_labelSign_mul_le μ hfm
      hF hf h0 σ).trans_eq ?_
    simp [mul_add]
  exact (integral_iSup_sum_indicator_sq_le_add μ hS hfm hF hf hfS hM hv).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hrad (by positivity)) v)

/-- **The weak and the wimpy variance of a bounded process**: if `|f t i x| ≤ M`, the `f t i` are
centered and `∑ i, 𝔼 f t i (x i) ^ 2 ≤ v` for all `t`, then `𝔼 ⨆ t, ∑ i, f t i (x i) ^ 2` is at most
`4 M (𝔼 ⨆ t, ∑ i, f t i (x i) + 𝔼 ⨆ t, ∑ i, -f t i (x i)) + v`. -/
theorem integral_iSup_sum_sq_le {M v : ℝ} (hfm : ∀ t i, Measurable (f t i))
    (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ M) (hM : 0 ≤ M) (h0 : ∀ t i, ∫ x, f t i x ∂μ i = 0)
    (hv : ∀ t, ∑ i, ∫ x, f t i x ^ 2 ∂μ i ≤ v) :
    ∫ z, (⨆ t, ∑ i, f t i (z i) ^ 2) ∂Measure.pi μ ≤
      4 * M * (∫ z, (⨆ t, ∑ i, f t i (z i)) ∂Measure.pi μ +
        ∫ z, (⨆ t, ∑ i, -f t i (z i)) ∂Measure.pi μ) + v := by
  simpa only [indicator_univ] using integral_iSup_sum_indicator_sq_le μ (v := v)
    (S := fun _ => univ) (fun _ => MeasurableSet.univ) hfm (fun _ => integrable_const M) hf
    (fun i => (hf i).mono fun _ hx _ => hx) hM h0 (by simpa only [indicator_univ] using hv)

end ProbabilityTheory
