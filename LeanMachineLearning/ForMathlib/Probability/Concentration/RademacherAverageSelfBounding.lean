/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Order.MinCoord
public import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional Rademacher averages are self-bounding

Let `x` be a sample and let `e` be independent centered weights with values in `[-1, 1]`, for
example random signs. The conditional Rademacher average is the mean over `e` of the maximum over
`t` of `∑ i, e i * a i (x i) t`. If all `|a i y t| ≤ 1`, it is a self-bounding function of the
sample. The leave-one-out function omits one summand. This is at most the average by Jensen's
inequality, since the weights are centered. The other two conditions hold for every fixed `e`.

## Main results

* `ProbabilityTheory.isSelfBounding_integral_maxCoord_sum`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.7.
-/

public section

open Function MeasureTheory TauCeti

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} {T : Type*} [Fintype T]
  [Nonempty T]

omit [DecidableEq ι] in
/-- The largest coordinate of a sum with integrable random weights is integrable. -/
private theorem integrable_maxCoord_sum_smul {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, Integrable (fun e : ℝ ↦ e) (ν i)) (s : Finset ι) (b : ι → T → ℝ) :
    Integrable (fun e : ι → ℝ ↦ maxCoord (∑ i ∈ s, e i • b i)) (Measure.pi ν) := by
  simp only [maxCoord_def]
  refine integrable_finset_sup' Finset.univ_nonempty
    (f := fun t (e : ι → ℝ) ↦ (∑ i ∈ s, e i • b i) t) fun t _ ↦ ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact integrable_finsetSum s fun i _ ↦
    (integrable_comp_eval (μ := ν) (i := i) (f := fun y : ℝ ↦ y) (hν i)).mul_const _

/-- **Conditional Rademacher averages are self-bounding** (Boucheron, Lugosi and Massart,
Exercise 3.7). Let `e i` be independent centered weights with `|e i| ≤ 1`, and let the vectors
`a i y` have entries in `[-1, 1]`. Then the mean over the weights of the largest coordinate of
`∑ i, e i • a i (x i)` is a self-bounding function of `x`. -/
theorem isSelfBounding_integral_maxCoord_sum {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ∀ᵐ e ∂ν i, |e| ≤ 1) (hν0 : ∀ i, ∫ e, e ∂ν i = 0)
    {a : ∀ i, α i → T → ℝ} (ha : ∀ i y t, |a i y t| ≤ 1) :
    IsSelfBounding (fun x ↦ ∫ e, maxCoord (∑ i, e i • a i (x i)) ∂Measure.pi ν)
      (fun i x ↦ ∫ e, maxCoord (∑ j ∈ Finset.univ.erase i, e j • a j (x j)) ∂Measure.pi ν) := by
  have hae : ∀ᵐ e ∂Measure.pi ν, ∀ i, |e i| ≤ 1 :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hν i)
  have hb {e : ι → ℝ} (he : ∀ i, |e i| ≤ 1) (x : ∀ i, α i) (i : ι) (t : T) :
      |(e i • a i (x i)) t| ≤ 1 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (he i)).trans (ha _ _ _)
  have hid (i : ι) : Integrable (fun y : ℝ ↦ y) (ν i) :=
    .of_bound measurable_id.aestronglyMeasurable 1 (hν i)
  have hint (s : Finset ι) (x : ∀ i, α i) :=
    integrable_maxCoord_sum_smul hid s fun i ↦ a i (x i)
  refine isSelfBounding_def.2 ⟨fun i x y ↦ ?_, fun i x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · refine integral_congr_ae (ae_of_all _ fun e ↦ congrArg maxCoord
      (Finset.sum_congr rfl fun j hj ↦ ?_))
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  · have hi := integrable_comp_update_prod ν i (hint Finset.univ x)
    refine sub_nonneg.2 (le_trans ?_ (integral_integral_update_pi ν i (hint Finset.univ x)).le)
    refine integral_mono_ae (hint _ x) hi.integral_prod_left ?_
    filter_upwards [hi.prod_right_ae] with e he
    refine maxCoord_le_iff.2 fun t ↦ ?_
    have h1 (y : ℝ) : y * a i (x i) t + (∑ j ∈ Finset.univ.erase i, e j • a j (x j)) t ≤
        maxCoord (∑ j, update e i y j • a j (x j)) := by
      have h3 : ∑ j ∈ Finset.univ.erase i, e j • a j (x j) =
          ∑ j ∈ Finset.univ.erase i, update e i y j • a j (x j) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      refine le_trans (le_of_eq ?_) (le_maxCoord _ t)
      rw [h3, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Pi.add_apply, update_self]
      rfl
    have h2 := integral_mono (((hid i).mul_const (a i (x i) t)).add (integrable_const _)) he h1
    simp only [Pi.add_apply] at h2
    rwa [integral_add ((hid i).mul_const _) (integrable_const _), integral_mul_const, hν0, zero_mul,
      zero_add, integral_const, probReal_univ, one_smul] at h2
  · rw [← integral_sub (hint _ x) (hint _ x)]
    refine (integral_mono_ae ((hint _ x).sub (hint _ x)) (integrable_const (1 : ℝ))
      (hae.mono fun e he ↦ ?_)).trans_eq (by simp)
    rw [Pi.sub_apply, sub_le_iff_le_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact (maxCoord_add_le _ _).trans (add_le_add_left
      (maxCoord_le_iff.2 fun t ↦ (abs_le.1 (hb he x i t)).2) _)
  · have hd (i : ι) : Integrable (fun e : ι → ℝ ↦ maxCoord (∑ j, e j • a j (x j)) -
        maxCoord (∑ j ∈ Finset.univ.erase i, e j • a j (x j))) (Measure.pi ν) :=
      (hint _ x).sub (hint _ x)
    have h1 (i : ι) := integral_sub (hint Finset.univ x) (hint (Finset.univ.erase i) x)
    simp only [← h1]
    rw [← integral_finsetSum _ fun i _ ↦ hd i]
    exact integral_mono (integrable_finsetSum _ fun i _ ↦ hd i) (hint _ x)
      fun e ↦ Finset.univ.sum_maxCoord_sub_maxCoord_sum_erase_le fun j ↦ e j • a j (x j)

end ProbabilityTheory
