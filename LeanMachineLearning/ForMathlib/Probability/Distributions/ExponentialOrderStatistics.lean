/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.LinearAlgebra.Fin.PartialSums
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
import Mathlib.Order.Fin.Tuple
import TauCeti.MeasureTheory.Measure.Lebesgue.PartialSums
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Hypoexponential.Transforms
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Order statistics of an exponential sample

The gaps of a sorted sample of `n` independent exponential variables with rate `r`, the first one
measured from `0`, are independent exponential variables with the rates `n r, (n - 1) r, …, r`
(Rényi). The sorted sample has the density `n! r ^ n exp (-r ∑ i, y i)` on the increasing tuples of
positive numbers, and `∑ i, y i = ∑ i, (n - i) (y i - y (i - 1))`. So the density is a product in
the gaps, and the map from the gaps to the sorted sample has determinant `1`.

## Main results

* `ProbabilityTheory.map_orderStatistics_pi_expMeasure`: the joint law of the order statistics.
* `ProbabilityTheory.map_orderStatistic_pi_expMeasure`,
  `ProbabilityTheory.integral_and_variance_orderStatistic_pi_expMeasure`: the law, the mean and the
  variance of one order statistic.
* `ProbabilityTheory.map_orderStatistic_sub_pi_expMeasure`,
  `ProbabilityTheory.integral_orderStatistic_sub_sq_pi_expMeasure`: the law and the mean square of a
  gap.

## References

* A. Rényi, *On the theory of order statistics*, Acta Math. Acad. Sci. Hungar. 4 (1953).
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.3.
-/

open MeasureTheory Set Real TauCeti TauCeti.Probability
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {n : ℕ} {r : ℝ}

/-- The sum of the partial sums counts the `i`-th entry `n - i` times. -/
private theorem sum_partialSumsLinearEquiv (x : Fin n → ℝ) :
    ∑ i, partialSumsLinearEquiv ℝ n x i = ∑ i : Fin n, ((n : ℝ) - i) * x i := by
  simp only [partialSumsLinearEquiv_apply_eq_sum_Iic]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun i ↦ Finset.Ici i) (by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul, Nat.cast_sub i.is_lt.le]

private theorem prod_natCast_sub_eq_factorial (n : ℕ) :
    ∏ i : Fin n, ((n : ℝ) - i) = n.factorial := by
  rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ ((n - 1 - j + 1 : ℕ) : ℝ))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Nat.cast_sub i.is_lt.le]
  congr 1
  omega

/-- The joint density of independent exponential variables with the rates `s i`. -/
private theorem pi_expMeasure_eq_withDensity (s : Fin n → ℝ) :
    Measure.pi (fun i ↦ expMeasure (s i)) = volume.withDensity
      fun x ↦ ∏ i, (Ioi 0).indicator (fun t ↦ ENNReal.ofReal (s i * exp (-(s i * t)))) (x i) := by
  have h (i : Fin n) : expMeasure (s i) = volume.withDensity
      ((Ioi 0).indicator fun t ↦ ENNReal.ofReal (s i * exp (-(s i * t)))) := by
    rw [withDensity_indicator measurableSet_Ioi, expMeasure_eq_withDensity_restrict_Ioi]
    refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    exact exponentialPDF_of_nonneg (le_of_lt ht)
  have hσ (i : Fin n) : SigmaFinite (volume.withDensity
      ((Ioi (0 : ℝ)).indicator fun t ↦ ENNReal.ofReal (s i * exp (-(s i * t))))) := by
    rw [← h i]
    rcases le_or_gt (s i) 0 with hi | hi
    · rw [expMeasure_of_nonpos hi]
      infer_instance
    · have := isProbabilityMeasure_expMeasure hi
      infer_instance
  simp only [h]
  rw [volume_pi, pi_withDensity (fun _ ↦ volume) fun i ↦
    (Measurable.indicator (by fun_prop) measurableSet_Ioi)]

/-- The density of the sorted sample at `y` is the product of the exponential densities with the
rates `(n - i) r` at the gaps of `y`, where the first gap is `y 0`. -/
private theorem prod_expDensity_sub_eq (hr : 0 < r) (y : Fin n → ℝ) :
    (∏ i : Fin n, (Ioi 0).indicator (fun t ↦ ENNReal.ofReal
      (((n : ℝ) - i) * r * exp (-(((n : ℝ) - i) * r * t))))
        (y i - (Fin.cons 0 y : Fin (n + 1) → ℝ) i.castSucc)) =
      {x : Fin n → ℝ | StrictMono x}.indicator (fun x ↦ (n.factorial : ℝ≥0∞) *
        ∏ i, (Ioi 0).indicator (fun t ↦ ENNReal.ofReal (r * exp (-(r * t)))) (x i)) y := by
  set d : Fin n → ℝ := fun i ↦ y i - (Fin.cons 0 y : Fin (n + 1) → ℝ) i.castSucc with hd
  have hdy : partialSumsLinearEquiv ℝ n d = y := by
    rw [← LinearEquiv.eq_symm_apply]
    ext i
    rw [partialSumsLinearEquiv_symm_apply, Fin.cons_succ]
  have hiff : (∀ i, 0 < d i) ↔ StrictMono y ∧ ∀ i, 0 < y i := by
    have h := strictMono_partialSumsLinearEquiv_and_mem_Ioo_iff (0 : ℝ)
      (1 + |∑ i, d i| + ∑ i, |y i|) d
    simp only [zero_add, hdy, sub_zero] at h
    have h0 : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h1 : ∑ i, d i < 1 + |∑ i, d i| + ∑ i, |y i| := by linarith [le_abs_self (∑ i, d i)]
    have h2 (i : Fin n) : y i < 1 + |∑ i, d i| + ∑ i, |y i| := by
      have := Finset.single_le_sum (f := fun i ↦ |y i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      linarith [le_abs_self (y i), abs_nonneg (∑ i, d i)]
    have h3 : 0 < 1 + |∑ i, d i| + ∑ i, |y i| := by positivity
    simpa only [h1, h3, and_true, mem_Ioo, h2] using h.symm
  have hdi (i : Fin n) : y i - (Fin.cons 0 y : Fin (n + 1) → ℝ) i.castSucc = d i := rfl
  simp only [hdi]
  by_cases h : ∀ i, 0 < d i
  · obtain ⟨hy, hy0⟩ := hiff.1 h
    have hni (i : Fin n) : 0 ≤ ((n : ℝ) - i) * r :=
      mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 i.is_lt.le)) hr.le
    rw [indicator_of_mem (mem_ofPred_eq.mpr hy)]
    simp only [indicator_of_mem (mem_Ioi.2 (h _)), indicator_of_mem (mem_Ioi.2 (hy0 _))]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg (hni i) (exp_nonneg _),
      ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    simp only [Finset.prod_mul_distrib, ← exp_sum, prod_natCast_sub_eq_factorial, mul_assoc]
    congr 3
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hsum := sum_partialSumsLinearEquiv d
    rw [hdy] at hsum
    rw [hsum, Finset.mul_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (mt mem_Ioi.1 hi) _)]
    by_cases hy : StrictMono y
    · obtain ⟨j, hj⟩ := not_forall.1 fun hy0 ↦ h (hiff.2 ⟨hy, hy0⟩)
      rw [indicator_of_mem (mem_ofPred_eq.mpr hy),
        Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem (mt mem_Ioi.1 hj) _), mul_zero]
    · rw [indicator_of_notMem hy]

/-- **Rényi's representation of the order statistics**: the sorted sample of `n` independent
exponential variables with rate `r` has the law of the partial sums of independent exponential
variables with the rates `n r, (n - 1) r, …, r`. -/
theorem map_orderStatistics_pi_expMeasure (hr : 0 < r) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun x i ↦ orderStatistic i x) =
      (Measure.pi fun i : Fin n ↦ expMeasure (((n : ℝ) - i) * r)).map
        (partialSumsLinearEquiv ℝ n) := by
  have := isProbabilityMeasure_expMeasure hr
  have hS : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
    simpa using measurableSet_setOf_strictMono_comp (α := ℝ) (Equiv.refl (Fin n))
  have h := map_add_partialSumsLinearEquiv_volume_withDensity n 0 fun x ↦
    ∏ i : Fin n, (Ioi 0).indicator (fun t ↦ ENNReal.ofReal
      (((n : ℝ) - i) * r * exp (-(((n : ℝ) - i) * r * t)))) (x i)
  have h0 (x : Fin n → ℝ) :
      (fun _ ↦ (0 : ℝ)) + partialSumsLinearEquiv ℝ n x = partialSumsLinearEquiv ℝ n x :=
    zero_add _
  simp only [h0, prod_expDensity_sub_eq hr] at h
  rw [map_orderStatistics_pi, pi_expMeasure_eq_withDensity, pi_expMeasure_eq_withDensity, h]
  rw [withDensity_indicator hS, restrict_withDensity hS, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  rfl

private theorem rate_pos (hr : 0 < r) (i : Fin n) : 0 < ((n : ℝ) - i) * r :=
  mul_pos (sub_pos.2 (Nat.cast_lt.2 i.is_lt)) hr

/-- **The law of an order statistic of an exponential sample**: the `k`-th smallest variable,
counted from `0`, has the law of a sum of independent exponential variables with the rates
`(n - i) r` for `i ≤ k`. -/
theorem map_orderStatistic_pi_expMeasure (hr : 0 < r) (k : Fin n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (orderStatistic k) =
      hypoexponentialMeasure fun i : Finset.Iic k ↦ ((n : ℝ) - (i : Fin n)) * r := by
  have (i : Fin n) := isProbabilityMeasure_expMeasure (rate_pos hr i)
  have h := congrArg (Measure.map (Function.eval k)) (map_orderStatistics_pi_expMeasure hr n)
  have hp : Measurable (partialSumsLinearEquiv ℝ n) :=
    (partialSumsLinearEquiv ℝ n).toContinuousLinearEquiv.continuous.measurable
  rw [Measure.map_map (measurable_pi_apply k) measurable_orderStatistics,
    Measure.map_map (measurable_pi_apply k) hp] at h
  refine h.trans ?_
  have hi : iIndepFun (fun (i : Finset.Iic k) (x : Fin n → ℝ) ↦ x i)
      (Measure.pi fun i : Fin n ↦ expMeasure (((n : ℝ) - i) * r)) :=
    (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).precomp Subtype.val_injective
  have hl := hi.hasLaw_sum_hypoexponentialMeasure fun i ↦
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval _ (i : Fin n)).map_eq⟩
  rw [← hl.map_eq]
  congr 1
  ext x
  rw [Function.comp_apply]
  refine (partialSumsLinearEquiv_apply_eq_sum_Iic x k).trans ?_
  exact (Finset.sum_coe_sort (Finset.Iic k) x).symm

/-- **The law of a gap of an exponential sample**: the difference between the order statistics at
the positions `k + 1` and `k`, counted from `0`, is exponential with the rate `(n - (k + 1)) r`. -/
theorem map_orderStatistic_sub_pi_expMeasure (hr : 0 < r) {k : ℕ} (hk : k + 1 < n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun x ↦ orderStatistic ⟨k + 1, hk⟩ x -
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) = expMeasure (((n : ℝ) - (k + 1)) * r) := by
  have (i : Fin n) := isProbabilityMeasure_expMeasure (rate_pos hr i)
  have hm : Measurable fun y : Fin n → ℝ ↦ y ⟨k + 1, hk⟩ - y ⟨k, k.lt_succ_self.trans hk⟩ := by
    fun_prop
  have h := congrArg (Measure.map fun y : Fin n → ℝ ↦
    y ⟨k + 1, hk⟩ - y ⟨k, k.lt_succ_self.trans hk⟩) (map_orderStatistics_pi_expMeasure hr n)
  have hp : Measurable (partialSumsLinearEquiv ℝ n) :=
    (partialSumsLinearEquiv ℝ n).toContinuousLinearEquiv.continuous.measurable
  rw [Measure.map_map hm measurable_orderStatistics, Measure.map_map hm hp] at h
  refine h.trans ?_
  have he := (measurePreserving_eval (fun i : Fin n ↦ expMeasure (((n : ℝ) - i) * r))
    ⟨k + 1, hk⟩).map_eq
  simp only [Nat.cast_add, Nat.cast_one] at he
  rw [← he]
  congr 1
  ext x
  have hI : Finset.Iic (⟨k + 1, hk⟩ : Fin n) =
      insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, k.lt_succ_self.trans hk⟩) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  rw [Function.comp_apply]
  rw [partialSumsLinearEquiv_apply_eq_sum_Iic, partialSumsLinearEquiv_apply_eq_sum_Iic, hI]
  rw [Finset.sum_insert (by simp [Fin.le_def])]
  exact add_sub_cancel_right _ _

/-- **The mean and the variance of an order statistic of an exponential sample**: they are
`∑ i ≤ k, 1 / (n - i) / r` and `∑ i ≤ k, 1 / (n - i) ^ 2 / r ^ 2`. -/
theorem integral_and_variance_orderStatistic_pi_expMeasure (hr : 0 < r) (k : Fin n) :
    ∫ x, orderStatistic k x ∂Measure.pi (fun _ : Fin n ↦ expMeasure r) =
        (∑ i ∈ Finset.Iic k, ((n : ℝ) - i)⁻¹) / r ∧
      Var[orderStatistic k; Measure.pi fun _ : Fin n ↦ expMeasure r] =
        (∑ i ∈ Finset.Iic k, (((n : ℝ) - i) ^ 2)⁻¹) / r ^ 2 := by
  have h : HasLaw (orderStatistic k) (hypoexponentialMeasure fun i : Finset.Iic k ↦
      ((n : ℝ) - (i : Fin n)) * r) (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    ⟨(measurable_orderStatistic k).aemeasurable, map_orderStatistic_pi_expMeasure hr k⟩
  rw [h.integral_eq, h.variance_eq, integral_id_hypoexponentialMeasure fun i ↦ rate_pos hr _,
    variance_id_hypoexponentialMeasure fun i ↦ rate_pos hr _]
  simp only [mul_pow, mul_inv, ← Finset.sum_mul, div_eq_mul_inv]
  rw [Finset.sum_coe_sort (Finset.Iic k) fun i : Fin n ↦ ((n : ℝ) - i)⁻¹,
    Finset.sum_coe_sort (Finset.Iic k) fun i : Fin n ↦ (((n : ℝ) - i) ^ 2)⁻¹]
  exact ⟨rfl, rfl⟩

/-- **The mean square of a gap of an exponential sample** is `2 / ((n - (k + 1)) r) ^ 2`. For the
two largest variables it is `2 / r ^ 2`. -/
theorem integral_orderStatistic_sub_sq_pi_expMeasure (hr : 0 < r) {k : ℕ} (hk : k + 1 < n) :
    ∫ x, (orderStatistic ⟨k + 1, hk⟩ x - orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) ^ 2
      ∂Measure.pi (fun _ : Fin n ↦ expMeasure r) = 2 / (((n : ℝ) - (k + 1)) * r) ^ 2 := by
  have hp : 0 < ((n : ℝ) - (k + 1)) * r := by simpa using rate_pos hr ⟨k + 1, hk⟩
  have h : HasLaw (fun x ↦ orderStatistic ⟨k + 1, hk⟩ x -
      orderStatistic ⟨k, k.lt_succ_self.trans hk⟩ x) (expMeasure (((n : ℝ) - (k + 1)) * r))
      (Measure.pi fun _ : Fin n ↦ expMeasure r) :=
    ⟨((measurable_orderStatistic _).sub (measurable_orderStatistic _)).aemeasurable,
      map_orderStatistic_sub_pi_expMeasure hr hk⟩
  rw [← integral_sq_expMeasure hp]
  exact h.integral_comp (f := fun t ↦ t ^ 2) (by fun_prop)

end ProbabilityTheory
