/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
public import TauCeti.Probability.Quantile
import LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment
import TauCeti.MeasureTheory.Measure.Bool

/-!
# Self-bounding functions have no universal tail bound

The number of ones among `n` fair bits is a self-bounding function with fluctuations of the order
`√n`. So the deviation from the median has no tail bound with universal constants. The bound must be
stated for the square root of the function, as in
`ProbabilityTheory.measureReal_sqrt_median_add_lt_sqrt_le`.

## Main results

* `ProbabilityTheory.isSelfBounding_sum_bool`: the number of ones is self-bounding.
* `ProbabilityTheory.exists_mul_exp_lt_measureReal_median_add_lt`: the counterexample.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 3.18.
-/

public section

open Function MeasureTheory Set

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The number of ones among bits is a self-bounding function. -/
theorem isSelfBounding_sum_bool [DecidableEq ι] :
    TauCeti.IsSelfBounding (fun x : ι → Bool ↦ ∑ i, if x i then (1 : ℝ) else 0)
      (fun i x ↦ ∑ j ∈ Finset.univ.erase i, if x j then (1 : ℝ) else 0) := by
  have h (i : ι) (x : ι → Bool) : (∑ j, if x j then (1 : ℝ) else 0) -
      ∑ j ∈ Finset.univ.erase i, (if x j then (1 : ℝ) else 0) = if x i then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right]
  refine TauCeti.isSelfBounding_def.2 ⟨fun i x y ↦ Finset.sum_congr rfl fun j hj ↦ ?_,
    fun i x ↦ ?_, fun x ↦ ?_⟩
  · rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, le_refl]

/-- A fair bit is symmetric. -/
private theorem measurePreserving_not {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) : MeasurePreserving Bool.not ν ν := by
  have hf : ν.real {false} = 1 / 2 := by
    linarith [probReal_singleton_true_eq_one_sub (μ := ν)]
  have h : ν {false} = ν {true} := (measureReal_eq_measureReal_iff).1 (hf.trans hν.symm)
  have ht : Bool.not ⁻¹' {true} = {false} := by ext b; cases b <;> simp
  have hf' : Bool.not ⁻¹' {false} = {true} := by ext b; cases b <;> simp
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  cases b
  · rw [hf', h]
  · rw [ht, h]

/-- The number of ones among `n` fair bits has the variance `n / 4`. -/
private theorem variance_sum_bool {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) :
    Var[fun x : ι → Bool ↦ ∑ i, if x i then (1 : ℝ) else 0; Measure.pi fun _ ↦ ν] =
      Fintype.card ι / 4 := by
  have hL : MemLp (fun b : Bool ↦ if b then (1 : ℝ) else 0) 2 ν := .of_discrete
  have h1 : Var[fun b : Bool ↦ if b then (1 : ℝ) else 0; ν] = 1 / 4 := by
    rw [variance_eq_sub hL, integral_fintype .of_finite, integral_fintype .of_finite]
    simp [hν]
    norm_num
  have h2 := variance_sum_pi (μ := fun _ : ι ↦ ν) fun _ ↦ hL
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [← mul_one_div, ← h2]
  congr 1
  ext x
  simp only [Finset.sum_apply]

private theorem sum_bool_not (x : ι → Bool) : (∑ i, if !x i then (1 : ℝ) else 0) =
    Fintype.card ι - ∑ i, if x i then (1 : ℝ) else 0 := by
  have h (b : Bool) : (if !b then (1 : ℝ) else 0) = 1 - if b then 1 else 0 := by
    cases b <;> norm_num
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The number of ones among fair bits has a symmetric law. -/
private theorem measureReal_lt_sub_eq {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) (t : ℝ) :
    (Measure.pi fun _ : ι ↦ ν).real {x |
        (∑ i, if x i then (1 : ℝ) else 0) < Fintype.card ι / 2 - t} =
      (Measure.pi fun _ : ι ↦ ν).real {x |
        Fintype.card ι / 2 + t < ∑ i, if x i then (1 : ℝ) else 0} := by
  have hflip := measurePreserving_pi (fun _ : ι ↦ ν) (fun _ ↦ ν) fun _ ↦ measurePreserving_not hν
  rw [← hflip.measureReal_preimage (toFinite {x : ι → Bool |
    Fintype.card ι / 2 + t < ∑ i, if x i then (1 : ℝ) else 0}).measurableSet.nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, sum_bool_not]
  constructor <;> intro h <;> linarith

/-- The median of the number of ones among `n` fair bits is at most `n / 2`. -/
private theorem quantile_map_sum_bool_le {ν : Measure Bool} [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) :
    ((Measure.pi fun _ : ι ↦ ν).map fun x ↦ ∑ i, if x i then (1 : ℝ) else 0).quantile (1 / 2) ≤
      Fintype.card ι / 2 := by
  set f : (ι → Bool) → ℝ := fun x ↦ ∑ i, if x i then (1 : ℝ) else 0
  have hf : Measurable f := measurable_of_finite f
  have := (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : ι ↦ ν)
    hf.aemeasurable).2 inferInstance
  rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num), cdf_eq_real,
    map_measureReal_apply hf measurableSet_Iic]
  have h1 := measureReal_lt_sub_eq (ι := ι) hν 0
  rw [sub_zero, add_zero] at h1
  have h2 : (Measure.pi fun _ : ι ↦ ν).real {x | f x < Fintype.card ι / 2} ≤
      (Measure.pi fun _ : ι ↦ ν).real (f ⁻¹' Iic (Fintype.card ι / 2)) :=
    measureReal_mono fun x hx ↦ le_of_lt (show f x < Fintype.card ι / 2 from hx)
  have h3 : {x | Fintype.card ι / 2 < f x} = (f ⁻¹' Iic (Fintype.card ι / 2))ᶜ := by
    ext x
    simp
  rw [h1, h3, probReal_compl_eq_one_sub (hf measurableSet_Iic)] at h2
  linarith

/-- **A counterexample to the tail bound of Exercise 3.18 as printed.** No constant `C` is such
that `ℙ (Z > M + t) ≤ C exp (-√t / C)` for every self-bounding function `Z` with the median `M` and
every `t ≥ 0`. The bound fails for the number of ones among `n` fair bits, if `n` is large: it would
bound the variance `n / 4` by a constant. -/
theorem exists_mul_exp_lt_measureReal_median_add_lt (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hν : ν.real {true} = 1 / 2) {C : ℝ} (hC : 0 < C) :
    ∃ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ C * Real.exp (-√t / C) <
      (Measure.pi fun _ : Fin n ↦ ν).real {x |
        ((Measure.pi fun _ : Fin n ↦ ν).map fun x ↦ ∑ i, if x i then (1 : ℝ) else 0).quantile
          (1 / 2) + t < ∑ i, if x i then (1 : ℝ) else 0} := by
  by_contra! hcon
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (2 * C * Real.Gamma (2 / (1 / 2) + 1) *
    (√2 * C) ^ ((2 : ℝ) / (1 / 2))))
  have hM := quantile_map_sum_bool_le (ι := Fin n) hν
  have hsymm := measureReal_lt_sub_eq (ι := Fin n) hν
  have hvar := variance_sum_bool (ι := Fin n) hν
  have hcon := hcon n
  rw [Fintype.card_fin] at hM hvar
  simp only [Fintype.card_fin] at hsymm
  set P := Measure.pi fun _ : Fin n ↦ ν
  set f : (Fin n → Bool) → ℝ := fun x ↦ ∑ i, if x i then (1 : ℝ) else 0
  have hf : AEStronglyMeasurable f P := .of_discrete
  have htail (u : ℝ) (hu : 0 < u) :
      P.real {x | u ≤ ‖f x - n / 2‖} ≤ 2 * C * Real.exp (-(u ^ (1 / 2 : ℝ) / (√2 * C))) := by
    have h1 : {x | u ≤ ‖f x - n / 2‖} ⊆
        {x | f x < n / 2 - u / 2} ∪ {x | n / 2 + u / 2 < f x} := fun x hx ↦ by
      rcases le_abs.1 (show u ≤ |f x - n / 2| from hx) with h | h
      · exact .inr (show n / 2 + u / 2 < f x by linarith)
      · exact .inl (show f x < n / 2 - u / 2 by linarith)
    have h2 : P.real {x | n / 2 + u / 2 < f x} ≤ C * Real.exp (-√(u / 2) / C) :=
      (measureReal_mono fun x hx ↦ show (P.map f).quantile (1 / 2) + u / 2 < f x by
        linarith [show n / 2 + u / 2 < f x from hx]).trans (hcon (u / 2) (by positivity))
    have h3 : √(u / 2) / C = u ^ (1 / 2 : ℝ) / (√2 * C) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_div hu.le, div_div]
    rw [neg_div, h3] at h2
    refine (measureReal_mono h1).trans ((measureReal_union_le _ _).trans ?_)
    rw [hsymm]
    linarith
  have hfc : AEStronglyMeasurable (fun x ↦ f x - n / 2) P := .of_discrete
  have hm := (integral_norm_rpow_le_of_measureReal_norm_ge_le hfc
    (by positivity) two_pos one_half_pos htail).2
  have hv := variance_le_expectation_sq hfc
  rw [variance_sub_const hf, hvar] at hv
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at hm
  simp only [Pi.pow_apply] at hv
  linarith

end ProbabilityTheory
