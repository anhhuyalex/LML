/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
public import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.StronglyMeasurableRangeSubset
import LeanMachineLearning.ForMathlib.Probability.Concentration.LargestConfiguration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Suprema of sums of nonnegative terms

Let `K` be a cone of vectors, and let `F w` be the supremum of `ℓ t w` over `t`, for additive
functions `ℓ t` that are nonnegative on `K`. Examples are the largest coordinate of a vector with
nonnegative coordinates, the norm of a positive operator, and the sum of its `k` largest
eigenvalues. For independent vectors `X i` of `K` with `F (X i) ≤ a`, the number `F (∑ i, X i) / a`
is a self-bounding function. So `F (∑ i, X i)` has a variance of at most `a` times its mean, and it
satisfies Bennett's inequality for both tails. The index set of the supremum is arbitrary, since `F`
is measurable as a continuous function.

## Main results

* `ProbabilityTheory.isSelfBounding_div_of_isLUB`: the self-bounding property.
* `ProbabilityTheory.variance_le_mul_integral_of_isLUB`: the variance.
* `ProbabilityTheory.integrable_exp_and_mgf_le_of_isLUB`: the moment generating function.
* `ProbabilityTheory.measureReal_le_exp_bennett_of_isLUB`: both tails.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.12 and Exercises 12.11 and 12.12.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

variable {ι T W : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [AddCommMonoid W]
  {K : AddSubmonoid W} {F : W → ℝ} {ℓ : T → W →+ ℝ} {a : ℝ}

/-- **Suprema of sums of nonnegative terms are self-bounding.** Let `F` be the supremum of additive
functions that are nonnegative on a cone `K`, and let `F ≤ a` at vectors `X i y` of `K`. Then
`F (∑ i, X i (x i)) / a` is self-bounding. The index set of the supremum is arbitrary. -/
theorem isSelfBounding_div_of_isLUB (hF : ∀ w ∈ K, IsLUB (range fun t ↦ ℓ t w) (F w))
    (hℓ : ∀ t, ∀ w ∈ K, 0 ≤ ℓ t w) (ha : 0 < a) {X : ∀ i, β i → W} (hX : ∀ i y, X i y ∈ K)
    (hXa : ∀ i y, F (X i y) ≤ a) :
    TauCeti.IsSelfBounding (fun x ↦ F (∑ i, X i (x i)) / a)
      (fun i x ↦ F (∑ j ∈ Finset.univ.erase i, X j (x j)) / a) := by
  have hK (u : Finset ι) (x : ∀ i, β i) : ∑ j ∈ u, X j (x j) ∈ K := sum_mem fun j _ ↦ hX j _
  have hle (t : T) {w : W} (hw : w ∈ K) : ℓ t w ≤ F w := (hF w hw).1 (mem_range_self t)
  have hsplit (t : T) (i : ι) (x : ∀ i, β i) : ℓ t (∑ j, X j (x j)) =
      ℓ t (X i (x i)) + ℓ t (∑ j ∈ Finset.univ.erase i, X j (x j)) := by
    rw [← map_add, Finset.add_sum_erase _ (fun j ↦ X j (x j)) (Finset.mem_univ i)]
  refine TauCeti.isSelfBounding_def.2 ⟨fun i x y ↦ ?_, fun i x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · rw [Finset.univ.sum_erase_apply_update X x y]
  · refine sub_nonneg.2 (div_le_div_of_nonneg_right ((hF _ (hK _ x)).2 ?_) ha.le)
    rintro _ ⟨t, rfl⟩
    have h := hle t (hK Finset.univ x)
    have h0 := hℓ t _ (hX i (x i))
    dsimp only
    linarith only [h, h0, hsplit t i x]
  · rw [← sub_div, div_le_one ha, sub_le_iff_le_add]
    refine (hF _ (hK _ x)).2 ?_
    rintro _ ⟨t, rfl⟩
    exact (hsplit t i x).trans_le (add_le_add ((hle t (hX i _)).trans (hXa i _)) (hle t (hK _ x)))
  · simp only [← sub_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right (le_of_forall_pos_le_add fun ε hε ↦ ?_) ha.le
    have hδ : 0 < ε / (Fintype.card ι + 1) := by positivity
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (lt_isLUB_iff (hF _ (hK Finset.univ x))).1
      (sub_lt_self _ hδ)
    calc ∑ i, (F (∑ j, X j (x j)) - F (∑ j ∈ Finset.univ.erase i, X j (x j)))
      _ ≤ ∑ i, (ℓ t (X i (x i)) + ε / (Fintype.card ι + 1)) := Finset.sum_le_sum fun i _ ↦ by
          linarith only [hle t (hK (Finset.univ.erase i) x), hsplit t i x, ht]
      _ = ℓ t (∑ i, X i (x i)) + Fintype.card ι * (ε / (Fintype.card ι + 1)) := by
          simp only [Finset.sum_add_distrib, map_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ ≤ F (∑ i, X i (x i)) + ε := add_le_add (hle t (hK _ x)) (by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith only [hε])

variable [TopologicalSpace W] [ContinuousAdd W] [∀ i, MeasurableSpace (β i)]
  {P : ∀ i, Measure (β i)}

omit [DecidableEq ι] in
/-- If the vectors `X i` are in the cone and satisfy `F (X i) ≤ a` only almost surely, then
`F (∑ i, X i (x i))` is almost everywhere `a` times a measurable self-bounding function. -/
theorem exists_isSelfBounding_of_isLUB (hF : ∀ w ∈ K, IsLUB (range fun t ↦ ℓ t w) (F w))
    (hℓ : ∀ t, ∀ w ∈ K, 0 ≤ ℓ t w) (hFc : Continuous F) (ha : 0 < a) {X : ∀ i, β i → W}
    (hXm : ∀ i, AEStronglyMeasurable (X i) (P i)) (hX : ∀ i, ∀ᵐ y ∂P i, X i y ∈ K)
    (hXa : ∀ i, ∀ᵐ y ∂P i, F (X i y) ≤ a) [DecidableEq ι] :
    ∃ f g, TauCeti.IsSelfBounding f g ∧ Measurable f ∧ (∀ i, Measurable (g i)) ∧
      (fun x ↦ F (∑ i, X i (x i))) =ᵐ[Measure.pi P] fun x ↦ a * f x := by
  have h0 : F 0 = 0 := by
    have h := hF 0 K.zero_mem
    have : Nonempty T := range_nonempty_iff_nonempty.1 h.nonempty
    simpa using h.unique (by simp [range_const, isLUB_singleton])
  have hY (i : ι) := (hXm i).exists_ae_eq_range_subset (s := {w | w ∈ K ∧ F w ≤ a})
    ((hX i).and (hXa i)) ⟨0, K.zero_mem, h0.trans_le ha.le⟩
  choose Y hYm hYs hXY using hY
  have hm (u : Finset ι) : Measurable fun x : ∀ i, β i ↦ F (∑ j ∈ u, Y j (x j)) / a := by
    have h := Finset.stronglyMeasurable_sum u fun j _ ↦
      (hYm j).comp_measurable (measurable_pi_apply j)
    simpa [Finset.sum_apply] using (hFc.comp_stronglyMeasurable h).measurable.div_const a
  refine ⟨_, _, isSelfBounding_div_of_isLUB hF hℓ ha (fun i y ↦ (hYs i y).1)
    fun i y ↦ (hYs i y).2, hm _, fun i ↦ hm _, ?_⟩
  filter_upwards [Measure.ae_pi_of_ae hXY] with x hx
  rw [mul_div_cancel₀ _ ha.ne', Finset.sum_congr rfl fun i _ ↦ hx i]

variable [∀ i, IsProbabilityMeasure (P i)]

omit [DecidableEq ι] in
/-- **The variance of a supremum of sums of nonnegative terms** is at most `a` times its mean. Let
`F` be the supremum of additive functions that are nonnegative on a cone `K`. The independent
vectors `X i` are in `K`, and `F (X i) ≤ a`. -/
theorem variance_le_mul_integral_of_isLUB (hF : ∀ w ∈ K, IsLUB (range fun t ↦ ℓ t w) (F w))
    (hℓ : ∀ t, ∀ w ∈ K, 0 ≤ ℓ t w) (hFc : Continuous F) (ha : 0 < a) {X : ∀ i, β i → W}
    (hXm : ∀ i, AEStronglyMeasurable (X i) (P i)) (hX : ∀ i, ∀ᵐ y ∂P i, X i y ∈ K)
    (hXa : ∀ i, ∀ᵐ y ∂P i, F (X i y) ≤ a) :
    Var[fun x ↦ F (∑ i, X i (x i)); Measure.pi P] ≤
      a * ∫ x, F (∑ i, X i (x i)) ∂Measure.pi P := by
  classical
  obtain ⟨f, g, h, hf, hg, hfF⟩ := exists_isSelfBounding_of_isLUB hF hℓ hFc ha hXm hX hXa
  rw [variance_congr hfF, integral_congr_ae hfF]
  simp only [variance_const_mul, integral_const_mul, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.variance_le_integral P hf hg) ha.le)
    ha.le

omit [DecidableEq ι] in
/-- **The moment generating function of a supremum of sums of nonnegative terms.** Let `F` be the
supremum of additive functions that are nonnegative on a cone `K`. The independent vectors `X i` are
in `K`, and `F (X i) ≤ a`. If `m` is the mean of `Z = F (∑ i, X i (x i))`, then
`𝔼 exp (s (Z - m)) ≤ exp ((m / a) (exp (a s) - a s - 1))` for every real `s`. -/
theorem integrable_exp_and_mgf_le_of_isLUB (hF : ∀ w ∈ K, IsLUB (range fun t ↦ ℓ t w) (F w))
    (hℓ : ∀ t, ∀ w ∈ K, 0 ≤ ℓ t w) (hFc : Continuous F) (ha : 0 < a) {X : ∀ i, β i → W}
    (hXm : ∀ i, AEStronglyMeasurable (X i) (P i)) (hX : ∀ i, ∀ᵐ y ∂P i, X i y ∈ K)
    (hXa : ∀ i, ∀ᵐ y ∂P i, F (X i y) ≤ a) (s : ℝ) :
    Integrable (fun x ↦ exp (s * (F (∑ i, X i (x i)) -
        ∫ y, F (∑ i, X i (y i)) ∂Measure.pi P))) (Measure.pi P) ∧
      mgf (fun x ↦ F (∑ i, X i (x i)) - ∫ y, F (∑ i, X i (y i)) ∂Measure.pi P) (Measure.pi P) s ≤
        exp ((∫ y, F (∑ i, X i (y i)) ∂Measure.pi P) / a * (exp (a * s) - a * s - 1)) := by
  classical
  obtain ⟨f, g, h, hf, hg, hfF⟩ := exists_isSelfBounding_of_isLUB hF hℓ hFc ha hXm hX hXa
  have he : (fun x ↦ exp (s * (F (∑ i, X i (x i)) - ∫ y, F (∑ i, X i (y i)) ∂Measure.pi P)))
      =ᵐ[Measure.pi P] fun x ↦ exp (a * s * (f x - ∫ y, f y ∂Measure.pi P)) := by
    filter_upwards [hfF] with x hx
    rw [hx, integral_congr_ae hfF, integral_const_mul]
    ring_nf
  have h1 := h.mgf_le (P := P) hf.aemeasurable hg (a * s)
  refine ⟨h1.1.congr he.symm, (integral_congr_ae he).trans_le (h1.2.trans_eq ?_)⟩
  rw [integral_congr_ae hfF, integral_const_mul, mul_div_cancel_left₀ _ ha.ne', mul_comm]

omit [DecidableEq ι] in
/-- **Bennett's inequality for a supremum of sums of nonnegative terms**, for both tails. Let `F` be
the supremum of additive functions that are nonnegative on a cone `K`. The independent vectors `X i`
are in `K`, and `F (X i) ≤ a`. With the mean `m` of `Z = F (∑ i, X i (x i))` and
`h u = (1 + u) log (1 + u) - u`, the probabilities of `Z ≥ m + r` and of `Z ≤ m - r` are at most
`exp (-(m / a) h (r / m))` and `exp (-(m / a) h (-r / m))`. -/
theorem measureReal_le_exp_bennett_of_isLUB
    (hF : ∀ w ∈ K, IsLUB (range fun t ↦ ℓ t w) (F w))
    (hℓ : ∀ t, ∀ w ∈ K, 0 ≤ ℓ t w) (hFc : Continuous F) (ha : 0 < a) {X : ∀ i, β i → W}
    (hXm : ∀ i, AEStronglyMeasurable (X i) (P i)) (hX : ∀ i, ∀ᵐ y ∂P i, X i y ∈ K)
    (hXa : ∀ i, ∀ᵐ y ∂P i, F (X i y) ≤ a) {m : ℝ}
    (hm : ∫ y, F (∑ i, X i (y i)) ∂Measure.pi P = m) {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi P).real {x | m + r ≤ F (∑ i, X i (x i))} ≤
        exp (-(m / a * bennettH (r / m))) ∧
      (Measure.pi P).real {x | F (∑ i, X i (x i)) ≤ m - r} ≤
        exp (-(m / a * bennettH (-(r / m)))) := by
  classical
  obtain ⟨f, g, h, hf, hg, hfF⟩ := exists_isSelfBounding_of_isLUB hF hℓ hFc ha hXm hX hXa
  have hm' : ∫ x, f x ∂Measure.pi P = m / a := by
    rw [← hm, integral_congr_ae hfF, integral_const_mul, mul_div_cancel_left₀ _ ha.ne']
  have hd : r / a / (m / a) = r / m := div_div_div_cancel_right₀ ha.ne' _ _
  have h1 := h.measureReal_ge_le (P := P) hf.aemeasurable hg (div_nonneg hr ha.le)
  have h2 := h.measureReal_le_le (P := P) hf.aemeasurable hg (div_nonneg hr ha.le)
  rw [hm', hd] at h1 h2
  constructor
  · refine (measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)).trans_le h1
    filter_upwards [hfF] with x hx
    rw [hx, ← add_div, div_le_iff₀' ha]
  · refine (measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)).trans_le h2
    filter_upwards [hfF] with x hx
    rw [hx, ← sub_div, le_div_iff₀' ha]

end ProbabilityTheory
