/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ConstantSum
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.VCDimImage
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpTailMean
import LeanMachineLearning.ForMathlib.Probability.Concentration.WeightedSupremum
import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialUniformLaw
import Mathlib.Probability.Moments.Variance

/-!
# Fast rates for empirical risk minimization over a VC class

Let `C` be a countable class of sets of VC dimension at most `d` and `A₀ ∈ C`. Suppose that the
excess probability `μ A - μ A₀` controls the distance `μ (A ∆ A₀)`: for some `h ∈ (0, 1]` and
`θ ≥ 1`, `(h μ (A ∆ A₀)) ^ θ ≤ μ A - μ A₀` for all `A ∈ C`. Then every set of `C` that contains at
most as many of `n` independent points as `A₀` has an excess probability of the order
`((d + 1) (1 + log⁺ (n h ^ (2 θ) / (d + 1))) / (n h)) ^ (θ / (2 θ - 1))`.

In classification, `C` is the class of the sets of errors `{(x, y) | y ≠ s x}` of the classifiers
`s`. The condition is the Mammen–Tsybakov noise condition, and a set with the least number of points
is given by a minimizer of the empirical risk.

## Main results

* `ProbabilityTheory.lintegral_iSup_enorm_sum_indicator_sub_le`: the increments of the empirical
  process of a VC class near a set `A₀`.
* `ProbabilityTheory.measureReal_pi_exists_vc_excess_lt_le`: the tail of the excess probability.
* `ProbabilityTheory.lintegral_vc_excess_le`: the mean of the excess probability.
* `ProbabilityTheory.lintegral_excessRisk_classifier_le`: the excess risk in classification.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 13.21.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal NNReal symmDiff

namespace ProbabilityTheory

variable {X ι : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {C : Set (Set X)} {A₀ : Set X} {d : ℕ}

/-- The increment between `A` and `A₀` is the difference of the deviations of `A \ A₀` and
`A₀ \ A`. -/
private theorem enorm_sum_indicator_sub_le {D : Set (Set X)} {A : Set X} {z : ι → X}
    (hA : MeasurableSet A) (hA₀ : MeasurableSet A₀) (hAD : A ∈ D) :
    ‖∑ i, (A.indicator (1 : X → ℝ) (z i) - A₀.indicator 1 (z i) - (μ.real A - μ.real A₀))‖ₑ ≤
      ENNReal.ofReal (Fintype.card ι *
        ((⨆ B : (fun A ↦ {x | x ∈ A ∧ x ∉ A₀}) '' D,
            |(∑ i, B.val.indicator 1 (z i)) / Fintype.card ι - μ.real B.val|) +
          ⨆ B : (fun A ↦ {x | x ∈ A₀ ∧ x ∉ A}) '' D,
            |(∑ i, B.val.indicator 1 (z i)) / Fintype.card ι - μ.real B.val|)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hb (E : Set (Set X)) : BddAbove (range fun B : E ↦
      |(∑ i, B.val.indicator (1 : X → ℝ) (z i)) / Fintype.card ι - μ.real B.val|) :=
    ⟨1, forall_mem_range.2 fun B ↦ abs_average_indicator_sub_le_one μ B.val z⟩
  have h₁ := le_ciSup (hb ((fun A ↦ {x | x ∈ A ∧ x ∉ A₀}) '' D)) ⟨_, mem_image_of_mem _ hAD⟩
  have h₂ := le_ciSup (hb ((fun A ↦ {x | x ∈ A₀ ∧ x ∉ A}) '' D)) ⟨_, mem_image_of_mem _ hAD⟩
  have hind (x : X) : A.indicator (1 : X → ℝ) x - A₀.indicator 1 x =
      (A \ A₀).indicator 1 x - (A₀ \ A).indicator 1 x := by
    by_cases h : x ∈ A <;> by_cases h' : x ∈ A₀ <;> simp [h, h']
  have hμ : μ.real A - μ.real A₀ = μ.real (A \ A₀) - μ.real (A₀ \ A) := by
    linarith [measureReal_sdiff_add_inter (μ := μ) (s := A) hA₀,
      measureReal_sdiff_add_inter (μ := μ) (s := A₀) hA, congrArg μ.real (inter_comm A A₀)]
  have heq : ∑ i, (A.indicator (1 : X → ℝ) (z i) - A₀.indicator 1 (z i) - (μ.real A - μ.real A₀)) =
      Fintype.card ι * (((∑ i, (A \ A₀).indicator 1 (z i)) / Fintype.card ι - μ.real (A \ A₀)) -
        ((∑ i, (A₀ \ A).indicator 1 (z i)) / Fintype.card ι - μ.real (A₀ \ A))) := by
    simp only [hind, hμ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  rw [Real.eNorm_eq_ofReal_abs, heq, abs_mul, Nat.abs_cast]
  gcongr
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

/-- The deviations of the sets `g A`, for the sets `A` with `μ (A ∆ A₀) ≤ σ²`, if `g A` is a part of
`A ∆ A₀` and membership in `g A` depends on membership in `A`. -/
private theorem integrable_and_integral_iSup_image_le [Nonempty ι] (hC : C.Countable)
    (hvc : C.vcDimSet ≤ d) (hA₀ : A₀ ∈ C) {σ : ℝ} (hσ : 0 < σ)
    (hσn : 18 * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) ≤ √(Fintype.card ι) * σ) (φ : X → Prop → Prop)
    (hφm : ∀ A ∈ C, MeasurableSet {x | φ x (x ∈ A)})
    (hφ : ∀ A ∈ C, {x | φ x (x ∈ A)} ⊆ A ∆ A₀) :
    Integrable (fun z : ι → X ↦ ⨆ B : (fun A ↦ {x | φ x (x ∈ A)}) ''
        {A ∈ C | μ.real (A ∆ A₀) ≤ σ ^ 2}, |(∑ i, B.val.indicator 1 (z i)) / Fintype.card ι -
          μ.real B.val|) (Measure.pi fun _ ↦ μ) ∧
      ∫ z : ι → X, (⨆ B : (fun A ↦ {x | φ x (x ∈ A)}) '' {A ∈ C | μ.real (A ∆ A₀) ≤ σ ^ 2},
        |(∑ i, B.val.indicator 1 (z i)) / Fintype.card ι - μ.real B.val|)
          ∂Measure.pi (fun _ ↦ μ) ≤
        72 * σ * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) / √(Fintype.card ι) := by
  have hDC : {A ∈ C | μ.real (A ∆ A₀) ≤ σ ^ 2} ⊆ C := fun A hA ↦ hA.1
  have hD : A₀ ∈ {A ∈ C | μ.real (A ∆ A₀) ≤ σ ^ 2} := ⟨hA₀, by simpa using sq_nonneg σ⟩
  have hc := (hC.mono hDC).image fun A ↦ {x | φ x (x ∈ A)}
  have hm' := forall_mem_image (f := fun A ↦ {x | φ x (x ∈ A)}) (p := MeasurableSet) |>.2
    fun A hA ↦ hφm A (hDC hA)
  exact ⟨integrable_iSup_abs_average_indicator_sub μ hc hm' _,
    integral_iSup_abs_average_indicator_sub_le_of_measureReal_le_sq μ hc ⟨_, mem_image_of_mem _ hD⟩
      hm' ((Set.vcDimSet_image_setOf_le id φ _).trans ((Set.vcDimSet_mono hDC).trans hvc)) hσ
      (forall_mem_image.2 fun A hA ↦ (measureReal_mono (hφ A hA.1)).trans hA.2) hσn⟩

/-- **The increments of the empirical process of a VC class**: for the sets of a countable class of
VC dimension at most `d` with `μ (A ∆ A₀) ≤ σ²`, the mean of the supremum of the centered increments
between `A` and `A₀` is at most `144 √n σ √(60 (d + 1) (5 / 2 + log⁺ σ⁻¹))`, if `σ` is not too
small. -/
theorem lintegral_iSup_enorm_sum_indicator_sub_le [Nonempty ι] (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hvc : C.vcDimSet ≤ d) (hA₀ : A₀ ∈ C) {σ : ℝ} (hσ : 0 < σ)
    (hσn : 18 * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)) ≤ √(Fintype.card ι) * σ) :
    ∫⁻ z, ⨆ A : C, ⨆ _ : μ.real (A.val ∆ A₀) ≤ σ ^ 2, ‖∑ i : ι, (A.val.indicator 1 (z i) -
        A₀.indicator 1 (z i) - (μ.real A.val - μ.real A₀))‖ₑ ∂Measure.pi (fun _ : ι ↦ μ) ≤
      ENNReal.ofReal (√(Fintype.card ι) *
        (144 * σ * √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹)))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨hi₁, h₁⟩ := integrable_and_integral_iSup_image_le (μ := μ) hC hvc hA₀ hσ hσn
    (fun x p ↦ p ∧ x ∉ A₀) (fun A hA ↦ (hm A hA).diff (hm A₀ hA₀)) fun A _ ↦ subset_union_left
  obtain ⟨hi₂, h₂⟩ := integrable_and_integral_iSup_image_le (μ := μ) hC hvc hA₀ hσ hσn
    (fun x p ↦ x ∈ A₀ ∧ ¬ p) (fun A hA ↦ (hm A₀ hA₀).diff (hm A hA)) fun A _ ↦ subset_union_right
  refine (lintegral_mono fun z ↦ iSup₂_le fun A hA ↦ enorm_sum_indicator_sub_le
    (D := {A ∈ C | μ.real (A ∆ A₀) ≤ σ ^ 2}) (hm _ A.property) (hm _ hA₀) ⟨A.property, hA⟩).trans ?_
  have hi := (hi₁.add hi₂).const_mul (Fintype.card ι : ℝ)
  simp only [Pi.add_apply] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z ↦ mul_nonneg hn.le (add_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _))), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add hi₁ hi₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hn.le).trans_eq ?_
  nth_rw 1 [← mul_self_sqrt hn.le]
  field_simp
  ring

/-- The facts about the radius `r`, for `y = 9 · 10⁸ D / (n h) ≤ 1`: the number `r² = y ^ α` solves
`√n r² = 30000 √D R`, where `R² = h⁻¹ (r²) ^ (1 / θ)`. -/
private theorem radius_facts {n D h θ y α r R : ℝ} (hn : 0 < n) (hD0 : 0 < D)
    (hh : 0 < h) (hh1 : h ≤ 1) (hθ : 1 ≤ θ) (hy : y = 9 * 10 ^ 8 * D / (n * h)) (hy1 : y ≤ 1)
    (hα : α = θ / (2 * θ - 1)) (hr : r = y ^ (α / 2)) (hR : R = √(h⁻¹) * r ^ (1 / θ)) :
    0 < r ∧ r ^ 2 = y ^ α ∧ r ≤ R ∧ √n * r ^ 2 = 30000 * √D * R ∧ y ≤ r ^ 2 := by
  have hy0 : 0 < y := hy ▸ by positivity
  have hθ0 : 0 < θ := by linarith
  have h2θ : 0 < 2 * θ - 1 := by linarith
  have hne := h2θ.ne'
  have hα0 : 0 < α := hα ▸ by positivity
  have hα1 : α ≤ 1 := hα ▸ (div_le_one h2θ).2 (by linarith)
  have hr0 : 0 < r := hr ▸ rpow_pos_of_pos hy0 _
  have hr1 : r ≤ 1 := hr ▸ rpow_le_one hy0.le hy1 (by positivity)
  have hr2 : r ^ 2 = y ^ α := by
    rw [hr, ← rpow_natCast, ← rpow_mul hy0.le]
    congr 1
    push_cast
    ring
  have hrθ : r ^ (1 / θ) = y ^ (α / (2 * θ)) := by
    rw [hr, ← rpow_mul hy0.le]
    congr 1
    field_simp
  have hs1 : 1 ≤ √(h⁻¹) := Real.one_le_sqrt.2 ((one_le_inv₀ hh).2 hh1)
  refine ⟨hr0, hr2, ?_, ?_, ?_⟩
  · rw [hR]
    refine le_trans ?_ (le_mul_of_one_le_left (rpow_nonneg hr0.le _) hs1)
    exact (rpow_one r).symm.trans_le
      (rpow_le_rpow_of_exponent_ge hr0 hr1 ((div_le_one hθ0).2 hθ))
  · have h1 : √n * √y = 30000 * √D * √(h⁻¹) := by
      have h2 : n * y = 30000 ^ 2 * D * h⁻¹ := by
        rw [hy]
        field_simp
        norm_num
      have h5 : √(30000 ^ 2 * D) = 30000 * √D := by
        rw [sqrt_mul (by positivity), sqrt_sq (by norm_num)]
      rw [← sqrt_mul hn.le, h2, sqrt_mul (by positivity), h5]
    have h3 : y ^ α = √y * y ^ (α / (2 * θ)) := by
      rw [sqrt_eq_rpow, ← rpow_add hy0]
      congr 1
      have h4 : θ / (2 * θ - 1) / (2 * θ) = 1 / (2 * (2 * θ - 1)) := by field_simp
      rw [hα, h4, div_add_div _ _ two_ne_zero (by positivity), div_eq_div_iff hne (by positivity)]
      ring
    rw [hr2, h3, ← mul_assoc, h1, mul_assoc]
    rw [hR, hrθ]
  · rw [hr2]
    exact (rpow_one y).symm.trans_le (rpow_le_rpow_of_exponent_ge hy0 hy1 hα1)

/-- The logarithm of the radius `R` is at most half of the logarithm of `n h ^ (2 θ) / e`. -/
private theorem posLog_radius_le {n e D h θ y r R : ℝ} (hn : 0 < n) (he : 0 < e) (hD : e ≤ D)
    (hh : 0 < h) (hθ : 1 ≤ θ) (hy : y = 9 * 10 ^ 8 * D / (n * h))
    (hr : r = y ^ (θ / (2 * θ - 1) / 2)) (hR : R = √(h⁻¹) * r ^ (1 / θ)) :
    log⁺ R⁻¹ ≤ log⁺ (n * h ^ (2 * θ) / e) / 2 := by
  have hD0 : 0 < D := he.trans_le hD
  have hy0 : 0 < y := hy ▸ by positivity
  have hθ0 : 0 < θ := by linarith
  have h2θ : 0 < 2 * θ - 1 := by linarith
  have hne := h2θ.ne'
  have hrθ : r ^ (1 / θ) = y ^ (1 / (2 * θ - 1) / 2) := by
    rw [hr, ← rpow_mul hy0.le]
    congr 1
    field_simp
  have hβ0 : 0 ≤ 1 / (2 * θ - 1) := by positivity
  have hβ1 : 1 / (2 * θ - 1) ≤ 1 := (div_le_one h2θ).2 (by linarith)
  have hN0 : 0 ≤ n * h ^ (2 * θ) / e := by positivity
  have h1 : R⁻¹ ^ 2 = h * (y⁻¹) ^ (1 / (2 * θ - 1)) := by
    have h5 : (y ^ (1 / (2 * θ - 1) / 2)) ^ 2 = y ^ (1 / (2 * θ - 1)) := by
      rw [← rpow_natCast, ← rpow_mul hy0.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
    rw [hR, hrθ, inv_pow, mul_pow, h5]
    rw [sq_sqrt (by positivity), mul_inv, inv_inv, inv_rpow hy0.le]
  have h2 : h * (y⁻¹) ^ (1 / (2 * θ - 1)) ≤ (n * h ^ (2 * θ) / e) ^ (1 / (2 * θ - 1)) := by
    have h3 : n * h ^ (2 * θ) / e = h ^ (2 * θ - 1) * (n * h / e) := by
      rw [rpow_sub_one hh.ne']
      field_simp
    have h4 : (h ^ (2 * θ - 1)) ^ (1 / (2 * θ - 1)) = h := by
      rw [← rpow_mul hh.le, mul_one_div_cancel h2θ.ne', rpow_one]
    rw [h3, mul_rpow (by positivity) (by positivity), h4]
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) ?_ hβ0) hh.le
    rw [hy, inv_div]
    exact div_le_div_of_nonneg_left (by positivity) he (by linarith)
  have h5 : 2 * log⁺ R⁻¹ ≤ log⁺ (n * h ^ (2 * θ) / e) := by
    have h6 := posLog_pow 2 R⁻¹
    push_cast at h6
    rw [← h6, h1]
    have h7 : 0 ≤ h * (y⁻¹) ^ (1 / (2 * θ - 1)) := by positivity
    refine (posLog_le_posLog (by linarith) h2).trans ?_
    rw [posLog_rpow (by linarith) hβ0]
    exact mul_le_of_le_one_left posLog_nonneg hβ1
  linarith

omit [MeasurableSpace X] in
/-- The square of the increment of two indicators is the indicator of the symmetric difference. -/
private theorem sq_indicator_sub (A : Set X) (x : X) :
    (A.indicator (1 : X → ℝ) x - A₀.indicator 1 x) ^ 2 = (A ∆ A₀).indicator 1 x := by
  by_cases h : x ∈ A <;> by_cases h' : x ∈ A₀ <;> simp [h, h', mem_symmDiff]

/-- The centered increments have mean zero, are bounded by `2`, and have a second moment of at most
`μ (A ∆ A₀)`. -/
private theorem indicator_increment_facts {A : Set X} (hA : MeasurableSet A)
    (hA₀ : MeasurableSet A₀) :
    ∫ x, (A.indicator 1 x - A₀.indicator 1 x - (μ.real A - μ.real A₀)) ∂μ = 0 ∧
      (∀ x, |A.indicator 1 x - A₀.indicator 1 x - (μ.real A - μ.real A₀)| ≤ (2 : ℝ≥0)) ∧
        ∫ x, (A.indicator 1 x - A₀.indicator 1 x - (μ.real A - μ.real A₀)) ^ 2 ∂μ ≤
          μ.real (A ∆ A₀) := by
  have hi {B : Set X} (hB : MeasurableSet B) : Integrable (B.indicator (1 : X → ℝ)) μ :=
    (integrable_const 1).indicator hB
  have hsub : Integrable (fun x ↦ A.indicator (1 : X → ℝ) x - A₀.indicator 1 x) μ :=
    (hi hA).sub (hi hA₀)
  have hmean : ∫ x, (A.indicator (1 : X → ℝ) x - A₀.indicator 1 x) ∂μ = μ.real A - μ.real A₀ := by
    rw [integral_sub (hi hA) (hi hA₀), integral_indicator_one hA, integral_indicator_one hA₀]
  refine ⟨?_, fun x ↦ ?_, ?_⟩
  · rw [integral_sub hsub (integrable_const _), hmean]
    simp
  · have h1 : |A.indicator (1 : X → ℝ) x - A₀.indicator 1 x| ≤ 1 := by
      by_cases h : x ∈ A <;> by_cases h' : x ∈ A₀ <;> simp [h, h']
    have h2 : |μ.real A - μ.real A₀| ≤ 1 := abs_sub_le_of_nonneg_of_le measureReal_nonneg
      measureReal_le_one measureReal_nonneg measureReal_le_one
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    norm_num
  · rw [← hmean, ← variance_eq_integral hsub.aemeasurable]
    refine (variance_le_expectation_sq hsub.aestronglyMeasurable).trans_eq ?_
    simp only [Pi.pow_apply, sq_indicator_sub]
    exact integral_indicator_one (hA.symmDiff hA₀)

/-- The constants in the condition of the deviation bound. -/
private theorem radius_condition {n D x R r q : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hxD : x ≤ D)
    (hD : 0 < D) (hR : 0 < R) (hrR : r ≤ R) (hr : 0 < r) (hF : √n * r ^ 2 = 30000 * √D * R)
    (hxr : 9 * 10 ^ 8 * (x / n) ≤ r ^ 2) (hq : q ≤ 49 / 4 * √D) :
    18 * q ≤ √n * R ∧
      8 * (144 * R * q) + R * √(2 * x) + 4 * 2 * x / (3 * √n) ≤ √n * (1 / 2) * r ^ 2 := by
  have hs : 0 < √n := sqrt_pos.2 hn
  have hsD : 0 < √D := sqrt_pos.2 hD
  constructor
  · have h1 : √n * r ^ 2 ≤ √n * R * R := by
      rw [mul_assoc, ← sq]
      gcongr
    have h2 : 30000 * √D ≤ √n * R := le_of_mul_le_mul_right (hF ▸ h1) hR
    linarith
  · have h1 : √(2 * x) ≤ 3 / 2 * √D := by
      rw [sqrt_mul zero_le_two]
      exact mul_le_mul (sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (sqrt_le_sqrt hxD)
        (sqrt_nonneg _) (by norm_num)
    have h2 : 4 * 2 * x / (3 * √n) = √n * (8 / 3 * (x / n)) := by
      rw [show x / n = x / (√n * √n) by rw [mul_self_sqrt hn.le]]
      field_simp
      ring
    have h3 : √n * (8 / 3 * (x / n)) ≤ √n * (1 / 100 * r ^ 2) := by
      have : 0 ≤ x / n := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hs.le
    have h4 : R * q ≤ R * (49 / 4 * √D) := by gcongr
    have h5 : R * √(2 * x) ≤ R * (3 / 2 * √D) := by gcongr
    have h6 : 0 < R * √D := by positivity
    rw [h2]
    linarith

/-- The entropy factor at the radius. -/
private theorem sqrt_entropy_le {l N x : ℝ} (hl : l ≤ log⁺ N / 2) (hx : 0 ≤ x) :
    √(60 * (d + 1) * (5 / 2 + l)) ≤ 49 / 4 * √((d + 1) * (1 + log⁺ N) + x) := by
  have hN : 0 ≤ log⁺ N := posLog_nonneg
  have h1 : (49 / 4 : ℝ) * √((d + 1) * (1 + log⁺ N) + x) =
      √((49 / 4) ^ 2 * ((d + 1) * (1 + log⁺ N) + x)) := by
    rw [sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [h1]
  refine sqrt_le_sqrt ?_
  have h2 : 60 * ((d : ℝ) + 1) * (5 / 2 + l) ≤ 60 * (d + 1) * (5 / 2 * (1 + log⁺ N)) := by
    gcongr
    linarith
  have h3 : 0 ≤ ((d : ℝ) + 1) * (1 + log⁺ N) := by positivity
  linarith

/-- The slice `μ A - μ A₀ ≤ u²` is in the ball `μ (A ∆ A₀) ≤ h⁻¹ (u²) ^ (1 / θ)`. -/
private theorem measureReal_symmDiff_le_of_noise {h θ m l u : ℝ} (hh : 0 < h) (hθ : 1 ≤ θ)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (hn : (h * m) ^ θ ≤ l) (hl : l ≤ u ^ 2) :
    m ≤ (√(h⁻¹) * u ^ (1 / θ)) ^ 2 := by
  have hθ0 : 0 < θ := by linarith
  have h1 : h * m ≤ (u ^ (1 / θ)) ^ 2 := by
    refine (rpow_le_rpow_iff (by positivity) (by positivity) hθ0).1 ((hn.trans hl).trans_eq ?_)
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hu, ← rpow_mul hu]
    congr 1
    field_simp
  rw [mul_pow, sq_sqrt (by positivity)]
  exact (le_inv_mul_iff₀ hh).2 h1

/-- The deviation inequality for the increments, at a radius `r` that satisfies its condition. -/
private theorem measureReal_pi_exists_half_lt_le [Nonempty ι] (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hvc : C.vcDimSet ≤ d) (hA₀ : A₀ ∈ C) {h θ : ℝ} (hh : 0 < h)
    (hθ : 1 ≤ θ) (hnoise : ∀ A ∈ C, (h * μ.real (A ∆ A₀)) ^ θ ≤ μ.real A - μ.real A₀) {x r R : ℝ}
    (hx : 0 ≤ x) (hr : 0 < r) (hR : R = √(h⁻¹) * r ^ (1 / θ))
    (h18 : 18 * √(60 * (d + 1) * (5 / 2 + log⁺ R⁻¹)) ≤ √(Fintype.card ι) * R)
    (hd : 8 * (144 * R * √(60 * (d + 1) * (5 / 2 + log⁺ R⁻¹))) + R * √(2 * x) +
      4 * 2 * x / (3 * √(Fintype.card ι)) ≤ √(Fintype.card ι) * (1 / 2) * r ^ 2) :
    (Measure.pi fun _ : ι ↦ μ).real {z | ∃ A : C, 1 / 2 * (r ^ 2 + (μ.real A.val - μ.real A₀)) <
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i, (A.val.indicator 1 (z i) - A₀.indicator 1 (z i) -
        (μ.real A.val - μ.real A₀))|} ≤ exp (-x) := by
  have : Countable C := hC.to_subtype
  have hθ0 : 0 < θ := by linarith
  set ρ : ℝ → ℝ := fun u ↦ √(h⁻¹) * u ^ (1 / θ)
  set q : ℝ → ℝ := fun σ ↦ √(60 * (d + 1) * (5 / 2 + log⁺ σ⁻¹))
  have hρr : ρ r = R := hR.symm
  have hρ0 (u : ℝ) (hu : 0 ≤ u) : 0 ≤ ρ u := mul_nonneg (sqrt_nonneg _) (rpow_nonneg hu _)
  have hρpos (u : ℝ) (hu : 0 < u) : 0 < ρ u :=
    mul_pos (sqrt_pos.2 (inv_pos.2 hh)) (rpow_pos_of_pos hu _)
  have hρm (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : ρ u ≤ ρ v :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow hu huv (by positivity)) (sqrt_nonneg _)
  have hρd (u : ℝ) (hu : r ≤ u) : ρ u / u ≤ ρ r / r := by
    simp only [ρ, mul_div_assoc, ← rpow_sub_one (hr.trans_le hu).ne', ← rpow_sub_one hr.ne']
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hr hu ?_) (sqrt_nonneg _)
    linarith [(div_le_one hθ0).2 hθ]
  have hq (u : ℝ) (hu : r ≤ u) : q (ρ u) ≤ q (ρ r) := by
    have h1 : log⁺ (ρ u)⁻¹ ≤ log⁺ (ρ r)⁻¹ := posLog_le_posLog
      (by linarith [inv_pos.2 (hρpos u (hr.trans_le hu))])
      (inv_anti₀ (hρpos r hr) (hρm r u hr.le hu))
    exact sqrt_le_sqrt (by gcongr)
  have hf (A : C) := indicator_increment_facts (μ := μ) (hm A A.property) (hm A₀ hA₀)
  have hL (A : C) : 0 ≤ μ.real A.val - μ.real A₀ :=
    (rpow_nonneg (mul_nonneg hh.le measureReal_nonneg) θ).trans (hnoise A A.property)
  have hlog : log (1 / exp (-x)) = x := by rw [one_div, ← exp_neg, neg_neg, log_exp]
  refine measureReal_pi_exists_lt_abs_average_le (P := μ) (b := 2) (ρ := ρ) (r := r)
    (f := fun (A : C) x ↦ A.val.indicator 1 x - A₀.indicator 1 x - (μ.real A.val - μ.real A₀))
    (L := fun A : C ↦ μ.real A.val - μ.real A₀) (φ := fun u ↦ 144 * ρ u * q (ρ u))
    (fun A ↦ ((measurable_one.indicator (hm A A.property)).sub
      (measurable_one.indicator (hm A₀ hA₀))).sub_const _)
    (fun A ↦ (hf A).1) two_pos (ae_of_all _ fun x A ↦ (hf A).2.1 x) hL hr
    (fun A ↦ (hf A).2.2.trans (measureReal_symmDiff_le_of_noise hh hθ measureReal_nonneg
      (sqrt_nonneg _) (hnoise A A.property) (sq_sqrt (hL A)).ge))
    hρ0 (fun u hu hur ↦ hρm u r hu hur) hρd (by positivity) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    (exp_pos _) (exp_le_one_iff.2 (by linarith)) ?_
  · have h1 := mul_le_mul (hρd u hu) (hq u hu) (sqrt_nonneg _)
      (div_nonneg (hρ0 r hr.le) hr.le)
    calc 144 * ρ u * q (ρ u) / u = 144 * (ρ u / u * q (ρ u)) := by ring
      _ ≤ 144 * (ρ r / r * q (ρ r)) := by gcongr
      _ = 144 * ρ r * q (ρ r) / r := by ring
  · refine (lintegral_mono fun z ↦ iSup₂_le fun A hA ↦ ?_).trans
      (lintegral_iSup_enorm_sum_indicator_sub_le hC hm hvc hA₀ (hρpos u (hr.trans_le hu)) ?_)
    · exact le_iSup₂_of_le (f := fun (A : C) (_ : μ.real (A.val ∆ A₀) ≤ ρ u ^ 2) ↦
        ‖∑ i, (A.val.indicator (1 : X → ℝ) (z i) - A₀.indicator 1 (z i) -
          (μ.real A.val - μ.real A₀))‖ₑ) A (measureReal_symmDiff_le_of_noise hh hθ
            measureReal_nonneg (hr.le.trans hu) (hnoise A A.property) hA) le_rfl
    · refine (mul_le_mul_of_nonneg_left (hq u hu) (by norm_num)).trans ?_
      refine (hρr ▸ h18).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
      exact hρr ▸ hρm r u hr.le hu
  · simpa only [hlog, hρr, NNReal.coe_ofNat] using hd

/-- **The tail of the excess probability over a VC class**: let `C` be a countable class of
measurable sets of VC dimension at most `d`, `A₀ ∈ C`, and `(h μ (A ∆ A₀)) ^ θ ≤ μ A - μ A₀` for all
`A ∈ C`, where `0 < h ≤ 1 ≤ θ`. Let `Λ = 1 + log⁺ (n h ^ (2 θ) / (d + 1))`. With probability at
least `1 - exp (-x)`, every `A ∈ C` that contains at most as many of the `n` points as `A₀`
satisfies `μ A - μ A₀ ≤ (9 · 10⁸ ((d + 1) Λ + x) / (n h)) ^ (θ / (2 θ - 1))`. -/
theorem measureReal_pi_exists_vc_excess_lt_le [Nonempty ι] (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hvc : C.vcDimSet ≤ d) (hA₀ : A₀ ∈ C) {h θ : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hθ : 1 ≤ θ) (hnoise : ∀ A ∈ C, (h * μ.real (A ∆ A₀)) ^ θ ≤ μ.real A - μ.real A₀)
    {x : ℝ} (hx : 0 ≤ x) :
    (Measure.pi fun _ : ι ↦ μ).real {z | ∃ A ∈ C,
        ∑ i, A.indicator (1 : X → ℝ) (z i) ≤ ∑ i, A₀.indicator 1 (z i) ∧
        (9 * 10 ^ 8 * ((d + 1) * (1 + log⁺ (Fintype.card ι * h ^ (2 * θ) / (d + 1))) + x) /
          (Fintype.card ι * h)) ^ (θ / (2 * θ - 1)) < μ.real A - μ.real A₀} ≤ exp (-x) := by
  have : Countable C := hC.to_subtype
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hθ0 : 0 < θ := by linarith
  have h2θ : 0 < 2 * θ - 1 := by linarith
  set N := Fintype.card ι * h ^ (2 * θ) / ((d : ℝ) + 1)
  have hN : 0 ≤ log⁺ N := posLog_nonneg
  obtain ⟨D, hD⟩ : ∃ D, D = (d + 1) * (1 + log⁺ N) + x := ⟨_, rfl⟩
  have hdD : (d : ℝ) + 1 ≤ D := by
    have : 0 ≤ ((d : ℝ) + 1) * log⁺ N := by positivity
    linarith
  have hD0 : 0 < D := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hxD : x ≤ D := by
    have : 0 ≤ ((d : ℝ) + 1) * (1 + log⁺ N) := by positivity
    linarith
  rw [← hD]
  obtain ⟨y, hy⟩ : ∃ y, y = 9 * 10 ^ 8 * D / (Fintype.card ι * h) := ⟨_, rfl⟩
  rw [← hy]
  rcases lt_or_ge 1 y with hy1 | hy1
  · refine le_trans (measureReal_mono (s₂ := ∅) fun z hz ↦ ?_) (by simpa using (exp_pos _).le)
    obtain ⟨A, -, -, hA⟩ := hz
    have h1 := one_le_rpow hy1.le (z := θ / (2 * θ - 1)) (by positivity)
    linarith [measureReal_le_one (μ := μ) (s := A), measureReal_nonneg (μ := μ) (s := A₀)]
  obtain ⟨r, hr⟩ : ∃ r, r = y ^ (θ / (2 * θ - 1) / 2) := ⟨_, rfl⟩
  obtain ⟨hr0, hr2, hrR, hF, hyr⟩ := radius_facts hn hD0 hh hh1 hθ hy hy1 rfl hr rfl
  have hlog := posLog_radius_le hn (by positivity) hdD hh hθ hy hr rfl
  set R := √(h⁻¹) * r ^ (1 / θ)
  have hR0 : 0 < R := hr0.trans_le hrR
  have hq : √(60 * (d + 1) * (5 / 2 + log⁺ R⁻¹)) ≤ 49 / 4 * √D := hD ▸ sqrt_entropy_le hlog hx
  have hxr : 9 * 10 ^ 8 * (x / Fintype.card ι) ≤ r ^ 2 := by
    refine le_trans ?_ hyr
    rw [hy, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div₀ hD0.le hxD (by positivity) (mul_le_of_le_one_right hn.le hh1)
  obtain ⟨h18, hd⟩ := radius_condition hn hx hxD hD0 hR0 hrR hr0 hF hxr hq
  refine le_trans (measureReal_mono fun z hz ↦ ?_)
    (measureReal_pi_exists_half_lt_le (μ := μ) hC hm hvc hA₀ hh hθ hnoise hx hr0 rfl h18 hd)
  obtain ⟨A, hA, hz, hlt⟩ := hz
  refine ⟨⟨A, hA⟩, ?_⟩
  rw [← hr2] at hlt
  have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i, (A.indicator 1 (z i) - A₀.indicator 1 (z i) -
      (μ.real A - μ.real A₀)) ≤ -(μ.real A - μ.real A₀) := by
    rw [Finset.inv_natCast_mul_sum_sub_const Finset.card_univ hn.ne', Finset.sum_sub_distrib]
    have : (Fintype.card ι : ℝ)⁻¹ * (∑ i, A.indicator (1 : X → ℝ) (z i) -
        ∑ i, A₀.indicator 1 (z i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hz)
    linarith
  refine lt_of_lt_of_le ?_ ((le_neg.2 h1).trans (neg_le_abs _))
  linarith

/-- The bound of the tail is at most linear in `x`. -/
private theorem rate_le_mul_one_add {a c m α x : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (hm : 1 ≤ m)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hx : 0 ≤ x) :
    (a * (m + x) / c) ^ α ≤ a * (m / c) ^ α + a * (m / c) ^ α * x := by
  have hm0 : 0 < m := by linarith
  have h1 (b : ℝ) (hb : 1 ≤ b) : b ^ α ≤ b :=
    (rpow_le_rpow_of_exponent_le hb hα1).trans_eq (rpow_one b)
  calc (a * (m + x) / c) ^ α ≤ (a * (1 + x) * (m / c)) ^ α := by
        refine rpow_le_rpow (by positivity) ?_ hα0
        rw [mul_div_assoc', mul_assoc]
        gcongr
        nlinarith
    _ = (a * (1 + x)) ^ α * (m / c) ^ α := mul_rpow (by positivity) (by positivity)
    _ ≤ a * (1 + x) * (m / c) ^ α := by
        gcongr
        exact h1 _ (one_le_mul_of_one_le_of_one_le ha (by linarith))
    _ = _ := by ring

/-- **The fast rate over a VC class** (Boucheron, Lugosi and Massart, Theorem 13.21, in a general
form). In the setting of `ProbabilityTheory.measureReal_pi_exists_vc_excess_lt_le`, let `τ z` be a
set of `C` that contains at most as many of the points `z i` as `A₀`, for almost all samples `z`.
The rule `τ` need not be measurable. Then the mean of `μ (τ z) - μ A₀` is at most
`18 · 10⁸ ((d + 1) (1 + log⁺ (n h ^ (2 θ) / (d + 1))) / (n h)) ^ (θ / (2 θ - 1))`. -/
theorem lintegral_vc_excess_le [Nonempty ι] (hC : C.Countable)
    (hm : ∀ A ∈ C, MeasurableSet A) (hvc : C.vcDimSet ≤ d) (hA₀ : A₀ ∈ C) {h θ : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hθ : 1 ≤ θ) (hnoise : ∀ A ∈ C, (h * μ.real (A ∆ A₀)) ^ θ ≤ μ.real A - μ.real A₀)
    {τ : (ι → X) → Set X} (hτ : ∀ᵐ z ∂Measure.pi fun _ : ι ↦ μ, τ z ∈ C ∧
      ∑ i, (τ z).indicator (1 : X → ℝ) (z i) ≤ ∑ i, A₀.indicator 1 (z i)) :
    ∫⁻ z, ENNReal.ofReal (μ.real (τ z) - μ.real A₀) ∂Measure.pi (fun _ : ι ↦ μ) ≤
      ENNReal.ofReal (18 * 10 ^ 8 * ((d + 1) *
        (1 + log⁺ (Fintype.card ι * h ^ (2 * θ) / (d + 1))) / (Fintype.card ι * h)) ^
          (θ / (2 * θ - 1))) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have h2θ : 0 < 2 * θ - 1 := by linarith
  set m := ((d : ℝ) + 1) * (1 + log⁺ (Fintype.card ι * h ^ (2 * θ) / (d + 1)))
  have hm1 : 1 ≤ m := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg d)) (le_add_of_nonneg_right posLog_nonneg)
  set K := 9 * 10 ^ 8 * (m / (Fintype.card ι * h)) ^ (θ / (2 * θ - 1)) with hKdef
  have hK : 0 < K := by positivity
  refine (lintegral_ofReal_le_of_measure_lt_le_exp hK.le hK zero_le_one fun x hx ↦ ?_).trans_eq
    (congrArg _ (by rw [hKdef]; ring))
  rw [one_mul]
  refine le_trans (measure_mono_ae (hτ.mono fun z hz hlt ↦ ?_)) ((ofReal_measureReal).symm.trans_le
    (ENNReal.ofReal_le_ofReal
      (measureReal_pi_exists_vc_excess_lt_le hC hm hvc hA₀ hh hh1 hθ hnoise hx)))
  exact ⟨τ z, hz.1, hz.2, (rate_le_mul_one_add (by norm_num) (by positivity) hm1 (by positivity)
    ((div_le_one h2θ).2 (by linarith)) hx).trans_lt hlt⟩

/-- **The risk of empirical risk minimization over a VC class of classifiers** (Boucheron, Lugosi
and Massart, Theorem 13.21, with `d + 1` and `log⁺` in place of `V` and `log`). A classifier is
given by the set `s ⊆ X` of the points with the label `true`, and `{p | p.2 = true ↔ p.1 ∉ s}` is
the set of its errors. Let `T` be a countable class of measurable sets of VC dimension at most `d`
and `s₀ ∈ T`. Suppose that the excess risk of every `s ∈ T` is at least `(h P (x ∈ s ∆ s₀)) ^ θ`,
where `0 < h ≤ 1 ≤ θ`. If the classifier `τ z ∈ T` makes at most as many errors on the sample `z`
as `s₀`, then its expected excess risk is at most
`18 · 10⁸ ((d + 1) (1 + log⁺ (n h ^ (2 θ) / (d + 1))) / (n h)) ^ (θ / (2 θ - 1))`. -/
theorem lintegral_excessRisk_classifier_le [Nonempty ι] {P : Measure (X × Bool)}
    [IsProbabilityMeasure P] {T : Set (Set X)} {s₀ : Set X} (hT : T.Countable)
    (hm : ∀ s ∈ T, MeasurableSet s) (hvc : T.vcDimSet ≤ d) (hs₀ : s₀ ∈ T) {h θ : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hθ : 1 ≤ θ)
    (hnoise : ∀ s ∈ T, (h * P.real (Prod.fst ⁻¹' (s ∆ s₀))) ^ θ ≤
      P.real {p | p.2 = true ↔ p.1 ∉ s} - P.real {p | p.2 = true ↔ p.1 ∉ s₀})
    {τ : (ι → X × Bool) → Set X} (hτ : ∀ᵐ z ∂Measure.pi fun _ : ι ↦ P, τ z ∈ T ∧
      ∑ i, {p : X × Bool | p.2 = true ↔ p.1 ∉ τ z}.indicator (1 : X × Bool → ℝ) (z i) ≤
        ∑ i, {p : X × Bool | p.2 = true ↔ p.1 ∉ s₀}.indicator 1 (z i)) :
    ∫⁻ z, ENNReal.ofReal (P.real {p | p.2 = true ↔ p.1 ∉ τ z} -
        P.real {p | p.2 = true ↔ p.1 ∉ s₀}) ∂Measure.pi (fun _ : ι ↦ P) ≤
      ENNReal.ofReal (18 * 10 ^ 8 * ((d + 1) *
        (1 + log⁺ (Fintype.card ι * h ^ (2 * θ) / (d + 1))) / (Fintype.card ι * h)) ^
          (θ / (2 * θ - 1))) := by
  have hsymm (s : Set X) : {p : X × Bool | p.2 = true ↔ p.1 ∉ s} ∆ {p | p.2 = true ↔ p.1 ∉ s₀} =
      Prod.fst ⁻¹' (s ∆ s₀) := by
    ext p
    simp only [mem_symmDiff, mem_ofPred_eq, mem_preimage]
    tauto
  have hms {s : Set X} (hs : MeasurableSet s) :
      MeasurableSet {p : X × Bool | p.2 = true ↔ p.1 ∉ s} :=
    (measurable_snd (measurableSet_singleton true)).iff (measurable_fst hs).compl
  exact lintegral_vc_excess_le (μ := P) (hT.image fun s ↦ {p : X × Bool | p.2 = true ↔ p.1 ∉ s})
    (forall_mem_image.2 fun s hs ↦ hms (hm s hs))
    ((Set.vcDimSet_image_setOf_le Prod.fst (fun p q ↦ p.2 = true ↔ ¬ q) T).trans hvc)
    (mem_image_of_mem _ hs₀) hh hh1 hθ
    (forall_mem_image.2 fun s hs ↦ by simpa only [hsymm] using hnoise s hs)
    (hτ.mono fun z hz ↦ ⟨mem_image_of_mem _ hz.1, hz.2⟩)

end ProbabilityTheory
