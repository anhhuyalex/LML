/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaIntegrateOut
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Moments of order at most two of a sum of independent nonnegative variables

Let `Z` be the sum of independent variables with values in `[0, ∞]` and let `W` be at least each
summand. For all real `p` with `1 ≤ p ≤ 2`, we prove `E Z ^ p ≤ E W ^ p + p * (E Z) ^ p`, and hence
`‖Z‖_p ≤ 2 * E Z + ‖W‖_p`. This is Rosenthal's inequality for small exponents, with the maximum of
the summands instead of the sum of their moments.

The proof writes `Z ^ p` as the sum of the terms `x i * Z ^ (p - 1)`. The mean value theorem
compares `Z ^ (p - 1)` with the power of the sum of the other variables, which is independent of
`x i`.

## Main results

* `ENNReal.rpow_sum_le_rpow_add_mul_sum`: the inequality between the powers for numbers.
* `MeasureTheory.lintegral_pi_sum_eval`: the integral of a sum of functions of one variable each.
* `ProbabilityTheory.lintegral_rpow_sum_le_of_le_two`: the bound for the moment.
* `ProbabilityTheory.eLpNorm_sum_le_of_le_two`: the bound for the norm.
-/

public section

open MeasureTheory Function
open scoped ENNReal

/-- The step of one variable for real numbers. -/
private theorem Real.add_rpow_le_rpow_add_mul {a x p : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hp1 : 1 ≤ p)
    (hp2 : p ≤ 2) : (a + x) ^ p ≤ x ^ p + p * ((a + x) * a ^ (p - 1)) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add]
    exact le_add_of_nonneg_right (by positivity)
  have hz : 0 < a + x := by positivity
  have h1 : (a + x) ^ p - p * (a * (a + x) ^ (p - 1)) ≤ x ^ p := by
    have h := one_add_mul_self_le_rpow_one_add (s := -(a / (a + x))) (p := p)
      (neg_le_neg ((div_le_one hz).2 (by linarith))) hp1
    have e : 1 + -(a / (a + x)) = x / (a + x) := by
      field_simp
      ring
    rw [e, Real.div_rpow hx hz.le, le_div_iff₀ (by positivity)] at h
    refine le_of_eq_of_le ?_ h
    rw [Real.rpow_sub_one hz.ne']
    field_simp
    ring
  have h2 : a * (a + x) ^ (p - 1) ≤ (a + x) * a ^ (p - 1) := by
    have h := Real.rpow_le_rpow ha.le (by linarith : a ≤ a + x) (by linarith : 0 ≤ 2 - p)
    have e (t : ℝ) (ht : 0 < t) : t = t ^ (p - 1) * t ^ (2 - p) := by
      rw [← Real.rpow_add ht]
      norm_num
    calc a * (a + x) ^ (p - 1) = a ^ (p - 1) * a ^ (2 - p) * (a + x) ^ (p - 1) := by rw [← e a ha]
      _ ≤ a ^ (p - 1) * (a + x) ^ (2 - p) * (a + x) ^ (p - 1) := by gcongr
      _ = (a + x) ^ (p - 1) * (a + x) ^ (2 - p) * a ^ (p - 1) := by ring
      _ = _ := by rw [← e _ hz]
  nlinarith

namespace ENNReal

/-- The step of one variable for extended nonnegative numbers. -/
private theorem add_rpow_le_rpow_add_mul (a x : ℝ≥0∞) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (a + x) ^ p ≤ x ^ p + ENNReal.ofReal p * ((a + x) * a ^ (p - 1)) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne x ∞ with rfl | hx
  · simp [hp0]
  rcases eq_or_ne a ∞ with rfl | ha
  · have h0 : (∞ : ℝ≥0∞) ^ (p - 1) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hp1]
    rw [top_add, top_mul h0, mul_top (ofReal_pos.2 hp0).ne', add_top]
    exact le_top
  lift x to NNReal using hx
  lift a to NNReal using ha
  have h := Real.add_rpow_le_rpow_add_mul a.coe_nonneg x.coe_nonneg hp1 hp2
  rw [← coe_add, ← coe_rpow_of_nonneg _ hp0.le, ← coe_rpow_of_nonneg _ hp0.le,
    ← coe_rpow_of_nonneg _ (by linarith : 0 ≤ p - 1), ofReal_eq_coe_nnreal hp0.le]
  exact_mod_cast h

private theorem mul_rpow_sub_one (z : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) : z * z ^ (p - 1) = z ^ p := by
  rw [← add_sub_cancel 1 p, rpow_add_of_nonneg 1 _ zero_le_one (by linarith), rpow_one,
    add_sub_cancel]

/-- **The power of a sum of nonnegative numbers.** If `w` is at least every summand and
`1 ≤ p ≤ 2`, then the power `p` of the sum is at most `w ^ p` plus `p` times the sum of the
products of `x i` and the power `p - 1` of the sum of the other numbers. -/
theorem rpow_sum_le_rpow_add_mul_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ≥0∞)
    {w : ℝ≥0∞} (hw : ∀ i ∈ s, x i ≤ w) {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (∑ i ∈ s, x i) ^ p ≤
      w ^ p + ENNReal.ofReal p * ∑ i ∈ s, x i * (∑ j ∈ s.erase i, x j) ^ (p - 1) := by
  have hp0 : 0 < p := by linarith
  set z := ∑ i ∈ s, x i with hz
  rcases eq_or_ne z 0 with h0 | h0
  · simp [h0, hp0]
  rcases eq_or_ne z ∞ with ht | ht
  · obtain ⟨i, hi, hxi⟩ := ENNReal.sum_eq_top.1 ht
    rw [top_le_iff.1 (hxi.symm.trans_le (hw i hi)), top_rpow_of_pos hp0, top_add]
    exact le_top
  have key (i) (hi : i ∈ s) : x i * z ^ (p - 1) ≤
      x i / z * w ^ p + ENNReal.ofReal p * (x i * (∑ j ∈ s.erase i, x j) ^ (p - 1)) := by
    have h := add_rpow_le_rpow_add_mul (∑ j ∈ s.erase i, x j) (x i) hp1 hp2
    rw [Finset.sum_erase_add s x hi, ← hz] at h
    calc x i * z ^ (p - 1) = x i / z * z ^ p := by
          rw [rpow_sub _ _ h0 ht, rpow_one, div_eq_mul_inv, div_eq_mul_inv]
          ring
      _ ≤ x i / z * (w ^ p + ENNReal.ofReal p * (z * (∑ j ∈ s.erase i, x j) ^ (p - 1))) := by
          refine mul_le_mul_right (h.trans ?_) _
          gcongr
          exact hw i hi
      _ = x i / z * w ^ p +
            ENNReal.ofReal p * (x i / z * z * (∑ j ∈ s.erase i, x j) ^ (p - 1)) := by ring
      _ = _ := by rw [ENNReal.div_mul_cancel h0 ht]
  calc z ^ p = ∑ i ∈ s, x i * z ^ (p - 1) := by
        rw [← Finset.sum_mul, ← hz, mul_rpow_sub_one z hp1]
    _ ≤ _ := Finset.sum_le_sum key
    _ = z / z * w ^ p + ENNReal.ofReal p * ∑ i ∈ s, x i * (∑ j ∈ s.erase i, x j) ^ (p - 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← hz]
    _ = _ := by rw [ENNReal.div_self h0 ht, one_mul]

end ENNReal

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]

/-- The integral of a sum of functions of one variable each, under a product of probability
measures. -/
theorem MeasureTheory.lintegral_pi_sum_eval {g : ∀ i, X i → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∑ i, g i (x i) ∂Measure.pi P = ∑ i, ∫⁻ y, g i y ∂P i := by
  rw [lintegral_finsetSum (f := fun i (x : ∀ i, X i) => g i (x i)) _ fun i _ =>
    (hg i).comp (measurable_pi_apply i)]
  exact Finset.sum_congr rfl fun i _ => (measurePreserving_eval P i).lintegral_comp (hg i)

namespace ProbabilityTheory

variable {g : ∀ i, X i → ℝ≥0∞} {W : (∀ i, X i) → ℝ≥0∞} {p : ℝ}

/-- **Moments of small order of a sum of independent nonnegative variables.** Let `Z` be the sum of
independent variables with values in `[0, ∞]`, each at most `W`. Then
`E Z ^ p ≤ E W ^ p + p * (E Z) ^ p` for `1 ≤ p ≤ 2`. -/
theorem lintegral_rpow_sum_le_of_le_two (hg : ∀ i, Measurable (g i))
    (hWm : AEMeasurable W (Measure.pi P)) (hW : ∀ᵐ x ∂Measure.pi P, ∀ i, g i (x i) ≤ W x)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ∫⁻ x, (∑ i, g i (x i)) ^ p ∂Measure.pi P ≤ ∫⁻ x, W x ^ p ∂Measure.pi P +
      ENNReal.ofReal p * (∫⁻ x, ∑ i, g i (x i) ∂Measure.pi P) ^ p := by
  classical
  have hgm (i : ι) : Measurable fun x : ∀ i, X i => g i (x i) := (hg i).comp (measurable_pi_apply i)
  have hA (i : ι) : Measurable fun x : ∀ i, X i => ∑ j ∈ Finset.univ.erase i, g j (x j) :=
    Finset.measurable_fun_sum _ fun j _ => hgm j
  set e := ∫⁻ x, ∑ i, g i (x i) ∂Measure.pi P with he
  have hterm (i : ι) : ∫⁻ x, g i (x i) * (∑ j ∈ Finset.univ.erase i, g j (x j)) ^ (p - 1)
      ∂Measure.pi P ≤ (∫⁻ y, g i y ∂P i) * e ^ (p - 1) := by
    rw [lintegral_pi_mul_of_update_eq P i (hg i) ((hA i).pow_const _) fun x y => by
      rw [Finset.sum_erase_apply_update]]
    gcongr
    refine (?_ : _ ≤ (∫⁻ x, ∑ j ∈ Finset.univ.erase i, g j (x j) ∂Measure.pi P) ^ (p - 1)).trans
      (ENNReal.rpow_le_rpow (lintegral_mono fun x => Finset.sum_le_sum_of_subset
        (Finset.erase_subset _ _)) (by linarith))
    rcases hp1.eq_or_lt with rfl | hp
    · simp
    have h := rpow_lintegral_le_lintegral_rpow (μ := Measure.pi P) (p := (p - 1)⁻¹)
      ((hA i).pow_const (p - 1)).aemeasurable ((one_le_inv₀ (by linarith)).2 (by linarith))
    simp only [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith : p - 1 ≠ 0), ENNReal.rpow_one] at h
    exact (ENNReal.rpow_inv_le_iff (by linarith)).1 h
  calc ∫⁻ x, (∑ i, g i (x i)) ^ p ∂Measure.pi P
      ≤ ∫⁻ x, (W x ^ p + ENNReal.ofReal p *
          ∑ i, g i (x i) * (∑ j ∈ Finset.univ.erase i, g j (x j)) ^ (p - 1)) ∂Measure.pi P :=
        lintegral_mono_ae (hW.mono fun x hx =>
          ENNReal.rpow_sum_le_rpow_add_mul_sum _ _ (fun i _ => hx i) hp1 hp2)
    _ = ∫⁻ x, W x ^ p ∂Measure.pi P + ENNReal.ofReal p * ∑ i, ∫⁻ x, g i (x i) *
          (∑ j ∈ Finset.univ.erase i, g j (x j)) ^ (p - 1) ∂Measure.pi P := by
        have hm (i : ι) : Measurable fun x : ∀ i, X i =>
            g i (x i) * (∑ j ∈ Finset.univ.erase i, g j (x j)) ^ (p - 1) :=
          (hgm i).mul ((hA i).pow_const (p - 1))
        rw [lintegral_add_left' (hWm.pow_const p), lintegral_const_mul _
          (Finset.measurable_fun_sum _ fun i _ => hm i), lintegral_finsetSum _ fun i _ => hm i]
    _ ≤ ∫⁻ x, W x ^ p ∂Measure.pi P +
          ENNReal.ofReal p * ∑ i, (∫⁻ y, g i y ∂P i) * e ^ (p - 1) := by
        gcongr with i
        exact hterm i
    _ = _ := by
        rw [← Finset.sum_mul, ← lintegral_pi_sum_eval hg, ← he, ENNReal.mul_rpow_sub_one e hp1]

/-- **Norms of small order of a sum of independent nonnegative variables.** Let `Z` be the sum of
independent variables with values in `[0, ∞]`, each at most `W`. Then
`‖Z‖_p ≤ 2 * E Z + ‖W‖_p` for `1 ≤ p ≤ 2`. -/
theorem eLpNorm_sum_le_of_le_two (hg : ∀ i, Measurable (g i))
    (hWm : AEMeasurable W (Measure.pi P)) (hW : ∀ᵐ x ∂Measure.pi P, ∀ i, g i (x i) ≤ W x)
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    eLpNorm (fun x => ∑ i, g i (x i)) (ENNReal.ofReal p) (Measure.pi P) ≤
      2 * ∫⁻ x, ∑ i, g i (x i) ∂Measure.pi P + eLpNorm W (ENNReal.ofReal p) (Measure.pi P) := by
  have hp0 : 0 < p := by linarith
  have hZ : Measurable fun x : ∀ i, X i => ∑ i, g i (x i) :=
    Finset.measurable_fun_sum _ fun j _ => (hg j).comp (measurable_pi_apply j)
  have h2 : ENNReal.ofReal p ≤ 2 ^ p := by
    refine (ENNReal.ofReal_le_ofReal hp2).trans ?_
    simpa using ENNReal.rpow_le_rpow_of_exponent_le one_le_two hp1
  rw [← ENNReal.rpow_le_rpow_iff hp0,
    ← TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow hZ.aemeasurable hp0]
  refine (lintegral_rpow_sum_le_of_le_two hg hWm hW hp1 hp2).trans ?_
  rw [TauCeti.lintegral_rpow_eq_eLpNorm_ofReal_rpow hWm hp0, add_comm]
  refine le_trans ?_ (ENNReal.add_rpow_le_rpow_add _ _ hp1)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  gcongr

end ProbabilityTheory
