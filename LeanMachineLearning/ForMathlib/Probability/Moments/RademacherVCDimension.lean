/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGeneralization
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimComposition
import LeanMachineLearning.ForMathlib.Probability.Concentration.VapnikChervonenkis

/-!
# The Rademacher complexity of classes of sets and the VC theorem

The Rademacher complexity of a class of functions on a sample depends only on the vectors of values
on the sample. If there are at most `N` such vectors, then Massart's lemma bounds the complexity by
`√(2 * log N)`, up to the size of the vectors. For the indicators of the sets of a class of VC
dimension `d` and a sample of size `n` one can take `N = (n + 1) ^ d`.

A set `A` predicts the label of a point. The sample points which are classified wrongly form the
symmetric difference of `A` with the set `B` of the points with the positive label. This symmetric
difference with a fixed set does not change the Rademacher complexity. So the probability of an
error is at most the proportion of errors on the sample plus a multiple of `√(d * log (n + 1) / n)`,
for all sets of the class at the same time.

## Main results

* `TauCeti.empiricalRademacherComplexity_le_of_encard_range_le`: Massart's lemma for classes with
  finitely many vectors of values.
* `TauCeti.empiricalRademacherComplexity_indicator_symmDiff`: symmetric differences with a fixed
  set.
* `TauCeti.empiricalRademacherComplexity_indicator_le_of_vcDimSet_le`: the complexity of a class of
  sets of VC dimension at most `d`.
* `ProbabilityTheory.measureReal_not_forall_symmDiff_le_of_vcDimSet_le`: the VC theorem.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Theorem 17.1 and Lemma 17.1.
-/

public section

open MeasureTheory Set
open scoped symmDiff

namespace TauCeti

variable {T Z : Type*} {n : ℕ}

/-- **Massart's lemma** for a class with finitely many vectors of values on the sample. If there are
at most `N` vectors `(f t (z i))_i`, and each has Euclidean norm at most `r`, then the empirical
Rademacher complexity is at most `r * √(2 * log N) / n`. -/
theorem empiricalRademacherComplexity_le_of_encard_range_le {f : T → Z → ℝ} {z : Fin n → Z} {N : ℕ}
    {r : ℝ} (hN : (range fun t i ↦ f t (z i)).encard ≤ N) (hr : ∀ t, √(∑ i, f t (z i) ^ 2) ≤ r) :
    empiricalRademacherComplexity f z ≤ ((r * √(2 * Real.log N) / n : ℝ) : EReal) := by
  cases isEmpty_or_nonempty T with
  | inl _ => simp
  | inr _ =>
    have hfin : (range fun t i ↦ f t (z i)).Finite := finite_of_encard_le_coe hN
    have := hfin.fintype
    have hr₀ : 0 ≤ r := (Real.sqrt_nonneg _).trans (hr (Classical.arbitrary T))
    have hle : empiricalRademacherComplexity f z ≤ empiricalRademacherComplexity
        (fun (v : range fun t i ↦ f t (z i)) (i : Fin n) ↦ v.val i) id := by
      simp only [empiricalRademacherComplexity_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ iSup_le fun t ↦ ?_)
        (EReal.coe_nonneg.2 (by positivity))
      exact le_iSup_of_le ⟨_, mem_range_self t⟩ le_rfl
    refine hle.trans ((empiricalRademacherComplexity_le_massart _ _ r ?_).trans ?_)
    · rintro ⟨_, t, rfl⟩
      exact hr t
    · have hcard : Fintype.card (range fun t i ↦ f t (z i)) ≤ N := by
        rwa [← Nat.cast_le (α := ℕ∞), ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          hfin.cast_ncard_eq]
      have hpos : 0 < Fintype.card (range fun t i ↦ f t (z i)) := Fintype.card_pos
      refine EReal.coe_le_coe_iff.2 ?_
      gcongr

/-- Taking the symmetric difference of all sets of a class with a fixed set `B` does not change the
empirical Rademacher complexity. If `B` consists of the points with a positive label, then the
symmetric differences are the sets of the wrongly classified points. -/
theorem empiricalRademacherComplexity_indicator_symmDiff (A : T → Set Z) (B : Set Z)
    (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t ↦ (A t ∆ B).indicator 1) z =
      empiricalRademacherComplexity (fun t ↦ (A t).indicator 1) z := by
  have hle (A : T → Set Z) : empiricalRademacherComplexity (fun t ↦ (A t ∆ B).indicator 1) z ≤
      empiricalRademacherComplexity (fun t ↦ (A t).indicator 1) z := by
    have h := empiricalRademacherComplexity_comp_le (fun t ↦ (A t).indicator (1 : Z → ℝ))
      (fun w u ↦ |u - B.indicator 1 w|) 1 (fun w ↦ .of_dist_le_mul fun u v ↦ ?_) z
    · have heq (t : T) (w : Z) : (A t ∆ B).indicator (1 : Z → ℝ) w =
          |(A t).indicator 1 w - B.indicator 1 w| := by
        by_cases hA : w ∈ A t <;> by_cases hB : w ∈ B <;> simp [mem_symmDiff, hA, hB]
      rw [NNReal.coe_one, EReal.coe_one, one_mul] at h
      rwa [funext fun t ↦ funext (heq t)]
    · rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact (abs_abs_sub_abs_le _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  refine (hle A).antisymm ?_
  simpa only [symmDiff_symmDiff_cancel_right] using hle fun t ↦ A t ∆ B

/-- A class of sets which has at most `N` traces on the sample has empirical Rademacher complexity
at most `√(2 * log N / n)`. -/
theorem empiricalRademacherComplexity_indicator_le_of_encard_le {C : Set (Set Z)} {z : Fin n → Z}
    {N : ℕ} (hN : ((fun A : Set Z ↦ z ⁻¹' A) '' C).encard ≤ N) :
    empiricalRademacherComplexity (fun A : C ↦ A.val.indicator 1) z ≤
      ((√(2 * Real.log N / n) : ℝ) : EReal) := by
  have h := empiricalRademacherComplexity_le_of_encard_range_le (r := √n)
    (f := fun A : C ↦ A.val.indicator (1 : Z → ℝ)) (z := z)
    ((ProbabilityTheory.encard_range_indicator z).trans_le hN) fun A ↦ Real.sqrt_le_sqrt ?_
  · refine h.trans_eq (congrArg _ ?_)
    rw [mul_div_right_comm, Real.sqrt_div_self', one_div_mul_eq_div,
      ← Real.sqrt_div' _ n.cast_nonneg]
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans_eq (by simp)
    by_cases hi : z i ∈ A.val <;> simp [hi]

/-- The Rademacher complexity of a class of sets of VC dimension at most `d`, for a sample of size
`n`, is at most `√(2 * d * log (n + 1) / n)`. -/
theorem empiricalRademacherComplexity_indicator_le_of_vcDimSet_le {C : Set (Set Z)} {d : ℕ}
    (hC : C.vcDimSet ≤ d) (z : Fin n → Z) :
    empiricalRademacherComplexity (fun A : C ↦ A.val.indicator 1) z ≤
      ((√(2 * (d * Real.log (n + 1)) / n) : ℝ) : EReal) := by
  have h := empiricalRademacherComplexity_indicator_le_of_encard_le
    (encard_image_preimage_le_pow_of_vcDimSet_le hC z)
  rwa [Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_succ] at h

end TauCeti

namespace ProbabilityTheory

/-- An extended real number which is at most the nonnegative real number `b` has a real part of at
most `b`. -/
private theorem toReal_le_of_le_coe {a : EReal} {b : ℝ} (hb : 0 ≤ b) (h : a ≤ b) :
    a.toReal ≤ b := by
  induction a with
  | bot => simpa using hb
  | coe a => exact EReal.coe_le_coe_iff.1 h
  | top => exact absurd h (EReal.coe_lt_top b).not_ge

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}

/-- **The VC theorem.** Let `C` be a countable class of measurable sets in `X` of VC dimension at
most `d`, let `g : Z → X` be measurable and let `B` be a measurable set in `Z`. For example `Z`
consists of the points of `X` with labels, `g` forgets the label, and `B` is the set of the points
with a positive label; then `g ⁻¹' A ∆ B` is the set of the points which are classified wrongly
by `A`. Let `z i` be `n > 0` independent points with the laws `μ i`. With probability at least
`1 - δ`, for every `A ∈ C` the mean of the probabilities of this set is at most the proportion of
the points `z i` in it, plus `2 * √(2 * d * log (n + 1) / n) + 3 * √(log (1 / δ) / (2 * n))`. -/
theorem measureReal_not_forall_symmDiff_le_of_vcDimSet_le {C : Set (Set X)} (hC : C.Countable)
    (hCm : ∀ A ∈ C, MeasurableSet A) {d : ℕ} (hd : C.vcDimSet ≤ d) {g : Z → X} (hg : Measurable g)
    {B : Set Z} (hB : MeasurableSet B) (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi μ).real {z | ¬∀ A ∈ C, (n : ℝ)⁻¹ * ∑ i, (μ i).real ((g ⁻¹' A) ∆ B) ≤
      (n : ℝ)⁻¹ * ∑ i, ((g ⁻¹' A) ∆ B).indicator 1 (z i) +
        2 * √(2 * (d * Real.log (n + 1)) / n) + 3 * √(Real.log (1 / δ) / (2 * n))} ≤ δ := by
  have := hC.to_subtype
  rcases isEmpty_or_nonempty C with hempty | hne
  · simpa [isEmpty_coe_sort.1 hempty] using hδ.le
  have hm (A : C) : MeasurableSet ((g ⁻¹' A.val) ∆ B) := (hg (hCm A.val A.property)).symmDiff hB
  have h := measureReal_not_forall_gap_le_le (μ := μ) (a := 0) (b := 1)
    (f := fun A : C ↦ ((g ⁻¹' A.val) ∆ B).indicator 1)
    (fun A ↦ measurable_one.indicator (hm A))
    (fun A z ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) z,
      indicator_le_self' (fun _ _ ↦ zero_le_one) z⟩) one_pos hn hδ hδ1
  refine (measureReal_mono ?_).trans h
  intro z hz hgap
  refine hz fun A hA ↦ ?_
  have hR : (TauCeti.empiricalRademacherComplexity
      (fun A : C ↦ ((g ⁻¹' A.val) ∆ B).indicator 1) z).toReal ≤
      √(2 * (d * Real.log (n + 1)) / n) := by
    rw [TauCeti.empiricalRademacherComplexity_indicator_symmDiff fun A : C ↦ g ⁻¹' A.val]
    have h' := TauCeti.empiricalRademacherComplexity_indicator_le_of_vcDimSet_le hd fun i ↦ g (z i)
    rw [← TauCeti.empiricalRademacherComplexity_comp_right] at h'
    exact toReal_le_of_le_coe (Real.sqrt_nonneg _) h'
  have hA' := hgap ⟨A, hA⟩
  simp only [integral_indicator_one (hm ⟨A, hA⟩), Finset.sum_sub_distrib, mul_sub] at hA'
  linarith

end ProbabilityTheory
