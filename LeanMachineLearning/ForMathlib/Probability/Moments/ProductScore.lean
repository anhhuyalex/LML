/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Scores of product densities

Let `f k` be positive probability densities and let the functions `g k` have the integral zero, for
example derivatives of `f k` in a parameter. Under the product density the scores `g k / f k` are
independent and have the mean zero. So their sum has the mean zero, and its second moment is the sum
of the numbers `∫ g k ^ 2 / f k`. For first derivatives this is the additivity of the Fisher
information.

## Main results

* `MeasureTheory.integral_deriv_eq_zero_of_integral_eq_const`: the derivative of a family with a
  constant integral has the integral zero.
* `MeasureTheory.integral_sum_div_mul_prod_eq_zero`: the mean of the sum of the scores.
* `MeasureTheory.integral_sq_sum_div_mul_prod_eq`: its second moment.
* `MeasureTheory.integrable_sq_sum_div_mul_prod`: the integrability of its square.
* `MeasureTheory.integrable_and_integral_sq_sum_add_mul_prod_le`: the second moment of a sum of
  arbitrary functions of the coordinates plus a constant.
* `MeasureTheory.integrable_and_integral_sum_add_mul_prod`: its mean.
-/

public section

open ProbabilityTheory

namespace MeasureTheory

/-- If the integrals of the functions `f · s` do not depend on `s` and the derivatives in `s` have
an integrable bound, then the derivative has the integral zero. -/
theorem integral_deriv_eq_zero_of_integral_eq_const {Y E : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → ℝ → E} {c : E} {b : Y → ℝ}
    (hi : ∀ s, Integrable (fun y => f y s) ν) (hc : ∀ s, ∫ y, f y s ∂ν = c)
    (hd : ∀ y, Differentiable ℝ (f y)) (hb : ∀ y s, ‖deriv (f y) s‖ ≤ b y) (hbi : Integrable b ν)
    (s : ℝ) : ∫ y, deriv (f y) s ∂ν = 0 := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s y => f y s)
    (F' := fun s y => deriv (f y) s) (x₀ := s) Filter.univ_mem
    (.of_forall fun s => (hi s).aestronglyMeasurable) (hi s)
    (aestronglyMeasurable_of_hasDerivAt_param (.of_forall fun y => (hd y s).hasDerivAt)
      fun s => (hi s).aestronglyMeasurable)
    (.of_forall fun y s _ => hb y s) hbi (.of_forall fun y s _ => (hd y s).hasDerivAt)).2
  simp only [hc] at h
  exact h.unique (hasDerivAt_const s c)

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ k, MeasurableSpace (Y k)]
  {ν : ∀ k, Measure (Y k)} [∀ k, SigmaFinite (ν k)] {f g w : ∀ k, Y k → ℝ}

/-- An integral with a product density is an integral for the product of the measures. -/
private theorem integral_mul_prod_eq (hf : ∀ k y, 0 < f k y) (hfm : ∀ k, Measurable (f k))
    (F : (∀ k, Y k) → ℝ) : ∫ y, F y * ∏ k, f k (y k) ∂Measure.pi ν =
      ∫ y, F y ∂Measure.pi fun k => (ν k).withDensity fun y => ENNReal.ofReal (f k y) := by
  have h : Measurable fun y : ∀ k, Y k => ∏ k, f k (y k) :=
    Finset.measurable_prod _ fun k _ => (hfm k).comp (measurable_pi_apply k)
  rw [TauCeti.pi_withDensity ν fun k => (hfm k).ennreal_ofReal]
  simp only [← ENNReal.ofReal_prod_of_nonneg fun k _ => (hf k _).le]
  rw [integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => (hf k (y k)).le), mul_comm]

/-- The moments of one score. -/
private theorem score_facts {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f g : Y → ℝ}
    (hf : ∀ y, 0 < f y) (hfm : Measurable f) (h1 : ∫ y, f y ∂ν = 1)
    (hgm : AEMeasurable g ν) (h0 : ∫ y, g y ∂ν = 0) (h2 : Integrable (fun y => g y ^ 2 / f y) ν) :
    IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (f y)) ∧
      MemLp (fun y => g y / f y) 2 (ν.withDensity fun y => ENNReal.ofReal (f y)) ∧
      ∫ y, g y / f y ∂(ν.withDensity fun y => ENNReal.ofReal (f y)) = 0 ∧
      ∫ y, (g y / f y) ^ 2 ∂(ν.withDensity fun y => ENNReal.ofReal (f y)) =
        ∫ y, g y ^ 2 / f y ∂ν := by
  have hint (F : Y → ℝ) : ∫ y, F y ∂(ν.withDensity fun y => ENNReal.ofReal (f y)) =
      ∫ y, f y * F y ∂ν := by
    rw [integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp [ENNReal.toReal_ofReal (hf _).le]
  have e2 (y : Y) : f y * (g y / f y) ^ 2 = g y ^ 2 / f y := by
    have := (hf y).ne'
    field_simp
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · have hi : Integrable f ν := .of_integral_ne_zero (by simp [h1])
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => (hf y).le)]
    rw [h1, ENNReal.ofReal_one]
  · rw [memLp_two_iff_integrable_sq ((hgm.mono_ac (withDensity_absolutelyContinuous _ _)).fun_div
      hfm.aemeasurable).aestronglyMeasurable,
      integrable_withDensity_iff hfm.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine h2.congr (.of_forall fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (hf y).le, ← e2, mul_comm]
  · rw [hint, ← h0]
    exact integral_congr_ae (.of_forall fun y => mul_div_cancel₀ _ (hf y).ne')
  · simp only [hint, e2]

/-- **The sum of the scores of a product density has the mean zero.** The functions `f k` are
positive probability densities, `g k` has the integral zero, and `g k ^ 2 / f k` is integrable. -/
theorem integral_sum_div_mul_prod_eq_zero (hf : ∀ k y, 0 < f k y) (hfm : ∀ k, Measurable (f k))
    (h1 : ∀ k, ∫ y, f k y ∂ν k = 1) (hgm : ∀ k, AEMeasurable (g k) (ν k))
    (h0 : ∀ k, ∫ y, g k y ∂ν k = 0)
    (h2 : ∀ k, Integrable (fun y => g k y ^ 2 / f k y) (ν k)) :
    ∫ y, (∑ k, g k (y k) / f k (y k)) * ∏ k, f k (y k) ∂Measure.pi ν = 0 := by
  have h (k : ι) := score_facts (hf k) (hfm k) (h1 k) (hgm k) (h0 k) (h2 k)
  have _ (k : ι) := (h k).1
  rw [integral_mul_prod_eq hf hfm, integral_finsetSum _ fun k _ =>
    integrable_comp_eval (i := k) ((h k).2.1.integrable one_le_two)]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_comp_eval (i := k) (f := fun y => g k y / f k y) (h k).2.1.aestronglyMeasurable]
  exact (h k).2.2.1

/-- **The second moment of the sum of the scores of a product density** is the sum of the integrals
of `g k ^ 2 / f k`. The functions `f k` are positive probability densities, `g k` has the integral
zero, and `g k ^ 2 / f k` is integrable. -/
theorem integral_sq_sum_div_mul_prod_eq (hf : ∀ k y, 0 < f k y) (hfm : ∀ k, Measurable (f k))
    (h1 : ∀ k, ∫ y, f k y ∂ν k = 1) (hgm : ∀ k, AEMeasurable (g k) (ν k))
    (h0 : ∀ k, ∫ y, g k y ∂ν k = 0)
    (h2 : ∀ k, Integrable (fun y => g k y ^ 2 / f k y) (ν k)) :
    ∫ y, (∑ k, g k (y k) / f k (y k)) ^ 2 * ∏ k, f k (y k) ∂Measure.pi ν =
      ∑ k, ∫ y, g k y ^ 2 / f k y ∂ν k := by
  have h (k : ι) := score_facts (hf k) (hfm k) (h1 k) (hgm k) (h0 k) (h2 k)
  have _ (k : ι) := (h k).1
  have h3 := integral_sum_div_mul_prod_eq_zero hf hfm h1 hgm h0 h2
  rw [integral_mul_prod_eq hf hfm] at h3 ⊢
  have hm : AEMeasurable (fun y : ∀ k, Y k => ∑ k, g k (y k) / f k (y k))
      (Measure.pi fun k => (ν k).withDensity fun y => ENNReal.ofReal (f k y)) :=
    Finset.aemeasurable_fun_sum _ fun k _ => (h k).2.1.aestronglyMeasurable.aemeasurable
      |>.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ k)
  rw [← variance_of_integral_eq_zero hm h3]
  have h4 := variance_sum_pi fun k => (h k).2.1
  rw [Finset.sum_fn] at h4
  refine h4.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [variance_of_integral_eq_zero (h k).2.1.aestronglyMeasurable.aemeasurable (h k).2.2.1,
    (h k).2.2.2]

/-- The sum of the scores of a product density is square integrable. The hypotheses are those of
`integral_sq_sum_div_mul_prod_eq`. -/
theorem integrable_sq_sum_div_mul_prod (hf : ∀ k y, 0 < f k y) (hfm : ∀ k, Measurable (f k))
    (h1 : ∀ k, ∫ y, f k y ∂ν k = 1) (hgm : ∀ k, AEMeasurable (g k) (ν k))
    (h0 : ∀ k, ∫ y, g k y ∂ν k = 0)
    (h2 : ∀ k, Integrable (fun y => g k y ^ 2 / f k y) (ν k)) :
    Integrable (fun y => (∑ k, g k (y k) / f k (y k)) ^ 2 * ∏ k, f k (y k)) (Measure.pi ν) := by
  have h (k : ι) := score_facts (hf k) (hfm k) (h1 k) (hgm k) (h0 k) (h2 k)
  have _ (k : ι) := (h k).1
  have hm : MemLp (fun y : ∀ k, Y k => ∑ k, g k (y k) / f k (y k)) 2
      (Measure.pi fun k => (ν k).withDensity fun y => ENNReal.ofReal (f k y)) :=
    memLp_finsetSum _ fun k _ => (h k).2.1.comp_measurePreserving (measurePreserving_eval _ k)
  have hp : Measurable fun y : ∀ k, Y k => ∏ k, f k (y k) :=
    Finset.measurable_prod _ fun k _ => (hfm k).comp (measurable_pi_apply k)
  have h3 := hm.integrable_sq
  rw [TauCeti.pi_withDensity ν fun k => (hfm k).ennreal_ofReal] at h3
  simp only [← ENNReal.ofReal_prod_of_nonneg fun k _ => (hf k _).le] at h3
  rw [integrable_withDensity_iff hp.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
  simpa only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => (hf k _).le)] using h3

/-- **The second moment of a sum of functions of the coordinates plus a constant**, with a product
of nonnegative functions `f k` as density. It is integrable if all `f k` and `w k ^ 2 * f k` are
integrable. If the functions `f k` are probability densities, then it is at most
`2 * (|ι| * ∑ k, ∫ w k ^ 2 * f k + a ^ 2)`. -/
theorem integrable_and_integral_sq_sum_add_mul_prod_le (hf0 : ∀ k y, 0 ≤ f k y)
    (hf : ∀ k, Integrable (f k) (ν k)) (hw : ∀ k, Measurable (w k))
    (hi : ∀ k, Integrable (fun y => w k y ^ 2 * f k y) (ν k)) (a : ℝ) :
    Integrable (fun y : ∀ k, Y k => (∑ k, w k (y k) + a) ^ 2 * ∏ k, f k (y k)) (Measure.pi ν) ∧
      ((∀ k, ∫ y, f k y ∂ν k = 1) →
        ∫ y, (∑ k, w k (y k) + a) ^ 2 * ∏ k, f k (y k) ∂Measure.pi ν ≤
          2 * (Fintype.card ι * ∑ k, ∫ y, w k y ^ 2 * f k y ∂ν k + a ^ 2)) := by
  classical
  have h1 (k : ι) : Integrable (fun y : ∀ k, Y k => w k (y k) ^ 2 * ∏ j, f j (y j))
      (Measure.pi ν) ∧ ∫ y, w k (y k) ^ 2 * ∏ j, f j (y j) ∂Measure.pi ν =
        (∫ y, w k y ^ 2 * f k y ∂ν k) * ∏ j ∈ Finset.univ.erase k, ∫ y, f j y ∂ν j := by
    simp only [← Finset.mul_prod_erase _ (fun j => f j _) (Finset.mem_univ k), ← mul_assoc]
    exact integrable_and_integral_mul_prod_erase (F := fun y => w k y ^ 2 * f k y) k (hi k)
      fun j _ => hf j
  have hP : Integrable (fun y : ∀ k, Y k => ∏ k, f k (y k)) (Measure.pi ν) := .fintype_prod_dep hf
  have hP0 (y : ∀ k, Y k) : 0 ≤ ∏ k, f k (y k) := Finset.prod_nonneg fun k _ => hf0 k _
  have hb (y : ∀ k, Y k) : (∑ k, w k (y k) + a) ^ 2 * ∏ k, f k (y k) ≤
      2 * (Fintype.card ι * ∑ k, w k (y k) ^ 2 * ∏ j, f j (y j) + a ^ 2 * ∏ k, f k (y k)) := by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => w k (y k))
    rw [Finset.card_univ] at h2
    rw [← Finset.sum_mul, ← mul_assoc, ← add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hP0 y)
    linarith [add_sq_le (a := ∑ k, w k (y k)) (b := a)]
  have hs : Integrable (fun y : ∀ k, Y k => ∑ k, w k (y k) ^ 2 * ∏ j, f j (y j)) (Measure.pi ν) :=
    integrable_finsetSum _ fun k _ => (h1 k).1
  have hB := ((hs.const_mul (Fintype.card ι : ℝ)).fun_add (hP.const_mul (a ^ 2))).const_mul 2
  have hwm : Measurable fun y : ∀ k, Y k => (∑ k, w k (y k) + a) ^ 2 :=
    ((Finset.measurable_fun_sum _ fun k _ => (hw k).comp (measurable_pi_apply k)).add_const
      a).pow_const 2
  have hI := hB.mono' (hwm.aestronglyMeasurable.mul hP.aestronglyMeasurable) (.of_forall fun y =>
    (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hP0 y))).trans_le (hb y))
  refine ⟨hI, fun h => (integral_mono hI hB hb).trans_eq ?_⟩
  rw [integral_const_mul, integral_add (hs.const_mul _) (hP.const_mul _)]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => (h1 k).1]
  simp only [fun k => (h1 k).2, h, Finset.prod_const_one, mul_one, integral_fintype_prod_eq_prod]

/-- **The mean of a sum plus a constant under a product density.** -/
theorem integrable_and_integral_sum_add_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, MeasurableSpace (E i)] {ν : ∀ i, Measure (E i)} [∀ i, SigmaFinite (ν i)]
    {f w : ∀ i, E i → ℝ} (hf : ∀ i, Integrable (f i) (ν i))
    (hw : ∀ i, Integrable (fun y => w i y * f i y) (ν i)) (a : ℝ) :
    Integrable (fun y : ∀ i, E i => (∑ i, w i (y i) + a) * ∏ i, f i (y i)) (Measure.pi ν) ∧
      ∫ y, (∑ i, w i (y i) + a) * ∏ i, f i (y i) ∂Measure.pi ν =
        ∑ i, (∫ y, w i y * f i y ∂ν i) * ∏ j ∈ Finset.univ.erase i, ∫ y, f j y ∂ν j +
          a * ∏ i, ∫ y, f i y ∂ν i := by
  have h2 (i : ι) := integrable_and_integral_mul_prod_erase i (hw i) (f := f) fun j _ => hf j
  have h (y : ∀ i, E i) : (∑ i, w i (y i) + a) * ∏ i, f i (y i) =
      ∑ i, w i (y i) * f i (y i) * ∏ j ∈ Finset.univ.erase i, f j (y j) +
        a * ∏ i, f i (y i) := by
    rw [add_mul, Finset.sum_mul]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    rw [mul_assoc, Finset.mul_prod_erase _ (fun i => f i (y i)) hi]
  have h3 := integrable_finsetSum Finset.univ fun i _ => (h2 i).1
  have h4 := (Integrable.fintype_prod_dep hf).const_mul a
  simp only [h]
  refine ⟨h3.fun_add h4, ?_⟩
  rw [integral_add h3 h4, integral_finsetSum _ fun i _ => (h2 i).1, integral_const_mul,
    integral_fintype_prod_eq_prod]
  simp only [h2]

end MeasureTheory
