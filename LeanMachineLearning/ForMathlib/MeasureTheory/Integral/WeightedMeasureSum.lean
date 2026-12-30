/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Integral.Lebesgue.Support

/-!
# Weighted sums of measures of sets

Let the weights `w n` grow geometrically, in the sense that `∑ n ≤ m, w n ≤ K * w m` for all `m`,
and let `g` be at least `w n` on the set `A n`. Then `∑ n, w n * μ (A n) ≤ K * ∫⁻ x, g x ∂μ`. The
sets need not be nested or disjoint. This turns a sum over scales into an integral, for example the
chaining sum over entropy numbers into Dudley's entropy integral.

For a decreasing sequence of sets `A n` there is also a comparison without a condition on the
weights: if `w n ≤ g ≤ w (n + 1)` on the layer `A n \ A (n + 1)`, then the integral of `g` lies
between the sums `∑ n, w n * μ (A n \ A (n + 1))` and `∑ n, w (n + 1) * μ (A n \ A (n + 1))`.

## Main results

* `MeasureTheory.tsum_mul_measure_le_mul_lintegral`
* `MeasureTheory.tsum_mul_measure_sdiff_le_lintegral` and
  `MeasureTheory.lintegral_le_tsum_mul_measure_sdiff`: the two bounds for layers.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- If the partial sums of the weights `w` are at most `K` times the last weight and `g` is at
least `w n` on `A n`, then `∑ n, w n * μ (A n) ≤ K * ∫⁻ x, g x ∂μ`. -/
theorem tsum_mul_measure_le_mul_lintegral {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {A : ℕ → Set α} {w : ℕ → ℝ≥0∞} {g : α → ℝ≥0∞} {K : ℝ≥0∞} (hA : ∀ n, MeasurableSet (A n))
    (hK : K ≠ ∞) (hw : ∀ m, ∑ n ∈ Finset.range (m + 1), w n ≤ K * w m)
    (hg : ∀ n, ∀ x ∈ A n, w n ≤ g x) :
    ∑' n, w n * μ (A n) ≤ K * ∫⁻ x, g x ∂μ := by
  have hsum : ∑' n, w n * μ (A n) = ∫⁻ x, ∑' n, (A n).indicator (fun _ => w n) x ∂μ := by
    rw [lintegral_tsum fun n => (measurable_const.indicator (hA n)).aemeasurable]
    simp only [lintegral_indicator_const (hA _)]
  have hpt (x : α) : ∑' n, (A n).indicator (fun _ => w n) x ≤ K * g x := by
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F => ?_
    classical
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    rcases (F.filter fun n => x ∈ A n).eq_empty_or_nonempty with hF | hF
    · simp [hF]
    have hmem := (Finset.mem_filter.1 (Finset.max'_mem _ hF)).2
    refine (Finset.sum_le_sum_of_subset fun n hn => ?_).trans
      ((hw _).trans (mul_le_mul_right (hg _ x hmem) K))
    exact Finset.mem_range_succ_iff.2 (Finset.le_max' _ n hn)
  rw [hsum, ← lintegral_const_mul' K g hK]
  exact lintegral_mono hpt

section Layers

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {A : ℕ → Set α} {w : ℕ → ℝ≥0∞}
  {g : α → ℝ≥0∞}

private lemma pairwise_disjoint_layers (hA : Antitone A) :
    Pairwise (Function.onFun Disjoint fun n => A n \ A (n + 1)) := by
  refine (pairwise_disjoint_on _).2 fun m n hmn => ?_
  exact Set.disjoint_left.2 fun x hm hn => hm.2 (hA (Nat.succ_le_of_lt hmn) hn.1)

/-- The lower bound of an integral by a sum over the layers of a decreasing sequence of sets. -/
theorem tsum_mul_measure_sdiff_le_lintegral (hA : Antitone A) (hAm : ∀ n, MeasurableSet (A n))
    (hg : ∀ n, ∀ x ∈ A n, w n ≤ g x) :
    ∑' n, w n * μ (A n \ A (n + 1)) ≤ ∫⁻ x, g x ∂μ := by
  have hD (n : ℕ) : MeasurableSet (A n \ A (n + 1)) := (hAm n).diff (hAm (n + 1))
  calc ∑' n, w n * μ (A n \ A (n + 1)) ≤ ∑' n, ∫⁻ x in A n \ A (n + 1), g x ∂μ := by
        refine tsum_le_tsum fun n => ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hD n) fun x hx => hg n x hx.1
    _ = ∫⁻ x in ⋃ n, A n \ A (n + 1), g x ∂μ :=
        (lintegral_iUnion hD (pairwise_disjoint_layers hA) g).symm
    _ ≤ ∫⁻ x, g x ∂μ := setLIntegral_le_lintegral _ _

/-- The upper bound of an integral by a sum over the layers of a decreasing sequence of sets. The
function `g` vanishes outside the first set, and the intersection of the sets is a null set. -/
theorem lintegral_le_tsum_mul_measure_sdiff (hA : Antitone A) (hAm : ∀ n, MeasurableSet (A n))
    (hg : ∀ n, ∀ x ∉ A (n + 1), g x ≤ w (n + 1)) (h0 : ∀ x ∉ A 0, g x = 0)
    (hμ : μ (⋂ n, A n) = 0) :
    ∫⁻ x, g x ∂μ ≤ ∑' n, w (n + 1) * μ (A n \ A (n + 1)) := by
  have hD (n : ℕ) : MeasurableSet (A n \ A (n + 1)) := (hAm n).diff (hAm (n + 1))
  have hzero : ∀ᵐ x ∂μ, x ∉ ⋃ n, A n \ A (n + 1) → g x = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with x hx hxD
    refine h0 x fun hx0 => hx (Set.mem_iInter.2 fun n => ?_)
    induction n with
    | zero => exact hx0
    | succ n ih => exact not_not.1 fun h => hxD (Set.mem_iUnion.2 ⟨n, ih, h⟩)
  calc ∫⁻ x, g x ∂μ = ∫⁻ x in ⋃ n, A n \ A (n + 1), g x ∂μ :=
        (setLIntegral_eq_lintegral_of_ae_compl_eq_zero hzero).symm
    _ = ∑' n, ∫⁻ x in A n \ A (n + 1), g x ∂μ :=
        lintegral_iUnion hD (pairwise_disjoint_layers hA) g
    _ ≤ ∑' n, w (n + 1) * μ (A n \ A (n + 1)) := by
        refine tsum_le_tsum fun n => ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hD n) fun x hx => hg n x hx.2

end Layers

end MeasureTheory
