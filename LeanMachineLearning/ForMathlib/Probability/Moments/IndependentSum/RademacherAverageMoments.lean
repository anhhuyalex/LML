/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.SupNormSumErase
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.SelfBoundingMoments
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional Rademacher averages are self-bounding

Let `f i t` be functions of the variable `i` with values in a real normed space, for `t` in a
countable set, and let `ε i` be independent centered variables with `|ε i| ≤ 1`, for example random
signs. The mean `Z = E_ε ⨆ t, ‖∑ i, ε i • f i t‖` is a function of the variables `i`. If the
summand `i` is left out, then `Z` does not increase, it decreases by at most the largest norm of the
summands, and the sum of these decreases is at most `Z`. The theorems on functions with this
property give bounds for the variance and for the moments of `Z`.

## Main results

* `ProbabilityTheory.evariance_rademacherAverage_le`: the variance of `Z` is at most `E (M * Z)`,
  where `M` is at least the norm of each summand.
* `ProbabilityTheory.eLpNorm_rademacherAverage_le`: the bound for the norm of `Z` in `L ^ q`.
* `ProbabilityTheory.eLpNorm_posPart_rademacherAverage_sub_integral_le` and
  `ProbabilityTheory.eLpNorm_posPart_integral_sub_rademacherAverage_sq_le`: the bounds for the upper
  and for the lower deviation.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 3.12 and Theorem 15.15.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι T E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : ι → Measure ℝ}

section Average

private theorem erase_update [DecidableEq ι] {X : ι → Type*} {f : ∀ i, T → X i → E} (i : ι)
    (x : ∀ i, X i) (y : X i) :
    ∫ ε, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • f j t (update x i y j)‖ ∂Measure.pi ν =
      ∫ ε, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • f j t (x j)‖ ∂Measure.pi ν := by
  refine integral_congr_ae (.of_forall fun ε => iSup_congr fun t => congrArg _ ?_)
  exact Finset.sum_erase_apply_update _ (fun j y => ε j • f j t y) x y

variable {a : ι → T → E}

private theorem integral_iSup_nonneg (s : Finset ι) :
    0 ≤ ∫ ε, ⨆ t, ‖∑ i ∈ s, ε i • a i t‖ ∂Measure.pi ν :=
  integral_nonneg fun _ => Real.iSup_nonneg fun _ => norm_nonneg _

omit [Fintype ι] in
private theorem bddAbove_smul (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) (ε : ι → ℝ) (i : ι) :
    BddAbove (range fun t => ‖ε i • a i t‖) := by
  obtain ⟨B, hB⟩ := hb i
  refine ⟨|ε i| * B, forall_mem_range.2 fun t => ?_⟩
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB (mem_range_self t)) (abs_nonneg _)

variable [∀ i, IsProbabilityMeasure (ν i)]

private theorem ae_abs_le_one (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1) :
    ∀ᵐ ε ∂Measure.pi ν, ∀ i, |ε i| ≤ 1 :=
  ae_all_iff.2 fun i => (measurePreserving_eval ν i).quasiMeasurePreserving.ae (h1 i)

variable [Countable T]

private theorem integrable_iSup_norm_sum (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1)
    (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) (s : Finset ι) :
    Integrable (fun ε : ι → ℝ => ⨆ t, ‖∑ i ∈ s, ε i • a i t‖) (Measure.pi ν) := by
  choose B hB using hb
  have hm : Measurable fun ε : ι → ℝ => ⨆ t, ‖∑ i ∈ s, ε i • a i t‖ :=
    .iSup fun t => (by fun_prop : Continuous fun ε : ι → ℝ => ‖∑ i ∈ s, ε i • a i t‖).measurable
  refine .of_bound hm.aestronglyMeasurable (∑ i ∈ s, |B i|) ((ae_abs_le_one h1).mono fun ε hε => ?_)
  rw [Real.norm_of_nonneg (Real.iSup_nonneg fun t => norm_nonneg _)]
  refine Real.iSup_le (fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    (Finset.sum_nonneg fun i _ => abs_nonneg _)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hε i)).trans
    ((hB i (mem_range_self t)).trans (le_abs_self _))

/-- A centered multiple of `v` does not decrease the mean norm. -/
private theorem norm_le_integral_norm_add_smul {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∫ y, y ∂ρ = 0) (h1 : ∀ᵐ y ∂ρ, |y| ≤ 1) (u v : E) : ‖u‖ ≤ ∫ y, ‖u + y • v‖ ∂ρ := by
  have hi : Integrable (fun y : ℝ => y) ρ := .of_bound aestronglyMeasurable_id 1 h1
  have hc : ConvexOn ℝ univ fun y : ℝ => ‖u + y • v‖ := by
    have h := convexOn_univ_norm.comp_affineMap (AffineMap.lineMap (k := ℝ) u (u + v))
    simpa [comp_def, AffineMap.lineMap_apply, add_comm] using h
  have h := hc.map_integral_le (by fun_prop) isClosed_univ (.of_forall fun _ => mem_univ _) hi
    (((integrable_const u).add (hi.smul_const v)).norm)
  simpa only [h0, zero_smul, add_zero] using h

variable [DecidableEq ι]

/-- The average does not increase if one summand is left out. -/
private theorem integral_iSup_erase_le (h0 : ∀ i, ∫ y, y ∂ν i = 0) (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1)
    (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) (i : ι) :
    ∫ ε, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • a j t‖ ∂Measure.pi ν ≤
      ∫ ε, ⨆ t, ‖∑ j, ε j • a j t‖ ∂Measure.pi ν := by
  have hint := integrable_iSup_norm_sum h1 hb Finset.univ
  have hprod := TauCeti.integrable_comp_update_prod ν i hint
  rw [integral_pi_eq_integral_update ν i hint]
  refine integral_mono_ae (integrable_iSup_norm_sum h1 hb _) hprod.integral_prod_left ?_
  filter_upwards [hprod.prod_right_ae] with ε hε
  refine Real.iSup_le (fun t => ?_) (integral_nonneg fun y => Real.iSup_nonneg fun t =>
    norm_nonneg _)
  refine (norm_le_integral_norm_add_smul (h0 i) (h1 i) _ (a i t)).trans
    (integral_mono_of_nonneg (.of_forall fun y => norm_nonneg _) hε (.of_forall fun y => ?_))
  refine le_of_eq_of_le ?_
    (le_ciSup (bddAbove_range_norm_sum (bddAbove_smul hb (update ε i y)) Finset.univ) t)
  rw [Finset.sum_apply_update (Finset.mem_univ i) (fun j (y : ℝ) => y • a j t), add_comm]

private theorem integral_iSup_sub_le (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1)
    (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) {i : ι} {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ t, ‖a i t‖ ≤ w) :
    (∫ ε, ⨆ t, ‖∑ j, ε j • a j t‖ ∂Measure.pi ν) -
      ∫ ε, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • a j t‖ ∂Measure.pi ν ≤ w := by
  have h2 := integrable_iSup_norm_sum h1 hb Finset.univ
  have h3 := integrable_iSup_norm_sum h1 hb (Finset.univ.erase i)
  rw [← integral_sub h2 h3]
  refine (integral_mono_ae (h2.sub h3) (integrable_const w)
    ((ae_abs_le_one h1).mono fun ε hε => ?_)).trans_eq (by simp)
  refine iSup_norm_sum_sub_erase_le (bddAbove_smul hb ε) hw0 fun t => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hε i)).trans (hw t)

/-- The condition of the theorems on self-bounding functions. -/
private theorem ofReal_sum_sq_integral_iSup_sub_le (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1) (hb : ∀ i, BddAbove (range fun t => ‖a i t‖)) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : ∀ i t, ‖a i t‖ ≤ w) :
    ENNReal.ofReal (∑ i, ((∫ ε, ⨆ t, ‖∑ j, ε j • a j t‖ ∂Measure.pi ν) -
      ∫ ε, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • a j t‖ ∂Measure.pi ν) ^ 2) ≤
        ENNReal.ofReal w * ENNReal.ofReal (∫ ε, ⨆ t, ‖∑ j, ε j • a j t‖ ∂Measure.pi ν) := by
  rw [← ENNReal.ofReal_mul hw0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := integrable_iSup_norm_sum h1 hb Finset.univ
  have h3 (i : ι) := integrable_iSup_norm_sum h1 hb (Finset.univ.erase i)
  have hsum : ∑ i, ((∫ ε, ⨆ t, ‖∑ j, ε j • a j t‖ ∂Measure.pi ν) -
      ∫ ε, ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • a j t‖ ∂Measure.pi ν) ≤
        ∫ ε, ⨆ t, ‖∑ j, ε j • a j t‖ ∂Measure.pi ν := by
    have h4 (i : ι) : Integrable (fun ε : ι → ℝ => (⨆ t, ‖∑ j, ε j • a j t‖) -
        ⨆ t, ‖∑ j ∈ Finset.univ.erase i, ε j • a j t‖) (Measure.pi ν) := h2.sub (h3 i)
    simp only [← integral_sub h2 (h3 _)]
    rw [← integral_finsetSum _ fun i _ => h4 i]
    exact integral_mono (integrable_finsetSum _ fun i _ => h4 i) h2 fun ε =>
      sum_iSup_norm_sum_sub_erase_le (bddAbove_smul hb ε)
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left hsum hw0))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (integral_iSup_sub_le h1 hb hw0 (hw i))
    (sub_nonneg.2 (integral_iSup_erase_le h0 h1 hb i))

end Average

variable [∀ i, IsProbabilityMeasure (ν i)] [Countable T] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)] {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
  {f : ∀ i, T → X i → E} {M : (∀ i, X i) → ℝ} {q : ℝ}

private theorem measurable_integral_iSup (hf : ∀ i t, StronglyMeasurable (f i t)) (s : Finset ι) :
    Measurable fun x : ∀ i, X i => ∫ ε, ⨆ t, ‖∑ i ∈ s, ε i • f i t (x i)‖ ∂Measure.pi ν := by
  have h : Measurable fun p : (∀ i, X i) × (ι → ℝ) => ⨆ t, ‖∑ i ∈ s, p.2 i • f i t (p.1 i)‖ :=
    .iSup fun t => (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).stronglyMeasurable.smul
        ((hf i t).comp_measurable ((measurable_pi_apply i).comp measurable_fst))).norm.measurable
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- **The variance of a conditional Rademacher average** (Boucheron, Lugosi and Massart,
Example 3.12): the variance of `Z = E_ε ⨆ t, ‖∑ i, ε i • f i t‖` is at most `E (M * Z)`, if the
norms of the `f i t` are at most `M`. For `M = 1` it is at most `E Z`. -/
theorem evariance_rademacherAverage_le (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1) (hf : ∀ i t, StronglyMeasurable (f i t))
    (hb : ∀ i y, BddAbove (range fun t => ‖f i t y‖)) (hM0 : ∀ x, 0 ≤ M x)
    (hM : ∀ i t x, ‖f i t (x i)‖ ≤ M x) :
    evariance (fun x => ∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν) (Measure.pi P) ≤
      ∫⁻ x, ENNReal.ofReal (M x) *
        ENNReal.ofReal (∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν) ∂Measure.pi P := by
  classical
  have hZ := measurable_integral_iSup (ν := ν) hf
  exact evariance_pi_le_lintegral_of_sum_sq_le (hZ _) (fun i => hZ (Finset.univ.erase i))
    erase_update (.of_forall fun x => ofReal_sum_sq_integral_iSup_sub_le h0 h1
      (fun i => hb i (x i)) (hM0 x) fun i t => hM i t x)

/-- **Moments of a conditional Rademacher average.** Let
`Z = E_ε ⨆ t, ‖∑ i, ε i • f i t‖`, and let the norms of the `f i t` be at most `M`. Then
`‖Z‖_q ≤ 2 * E Z + κ_q * q * ‖M‖_q` for all real `q ≥ 2`, where
`2 * κ_q = 1 / (1 - (1 - 1 / q) ^ (q / 2)) ≤ 2 * 1.271`. -/
theorem eLpNorm_rademacherAverage_le (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1) (hf : ∀ i t, StronglyMeasurable (f i t))
    (hb : ∀ i y, BddAbove (range fun t => ‖f i t y‖)) (hMm : AEMeasurable M (Measure.pi P))
    (hM0 : ∀ x, 0 ≤ M x) (hM : ∀ i t x, ‖f i t (x i)‖ ≤ M x) (hq : 2 ≤ q) :
    eLpNorm (fun x => ∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν) (ENNReal.ofReal q)
        (Measure.pi P) ≤
      2 * ∫⁻ x, ENNReal.ofReal (∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν) ∂Measure.pi P +
        ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
          eLpNorm M (ENNReal.ofReal q) (Measure.pi P) := by
  classical
  have hZ := measurable_integral_iSup (ν := ν) hf
  have h := eLpNorm_le_of_sum_sq_le_mul (P := P) (hZ _)
    (fun _ => integral_iSup_nonneg _)
    (fun i => hZ (Finset.univ.erase i)) erase_update
    (fun i x => integral_iSup_erase_le h0 h1 (fun i => hb i (x i)) i) hMm.ennreal_ofReal
    (.of_forall fun x => ofReal_sum_sq_integral_iSup_sub_le h0 h1 (fun i => hb i (x i)) (hM0 x)
      fun i t => hM i t x) hq
  rwa [show eLpNorm (fun x => ENNReal.ofReal (M x)) _ _ = _ from
    eLpNorm_ofReal M (.of_forall hM0)] at h

/-- **Upper deviation of a conditional Rademacher average** (Boucheron, Lugosi and Massart, first
bound of Theorem 15.15). Here `M` is at least the norm of every `f i t`; the supremum of the values
`f i t` without the norm is not sufficient. -/
theorem eLpNorm_posPart_rademacherAverage_sub_integral_le (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1) (hf : ∀ i t, StronglyMeasurable (f i t))
    (hb : ∀ i y, BddAbove (range fun t => ‖f i t y‖)) (hMm : AEMeasurable M (Measure.pi P))
    (hM0 : ∀ x, 0 ≤ M x) (hM : ∀ i t x, ‖f i t (x i)‖ ≤ M x) (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν) -
        ∫ y, ∫ ε, ⨆ t, ‖∑ i, ε i • f i t (y i)‖ ∂Measure.pi ν ∂Measure.pi P) 0)
        (ENNReal.ofReal q) (Measure.pi P) ≤
      (2 * (ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm M (ENNReal.ofReal q) (Measure.pi P)) *
          ∫⁻ x, ENNReal.ofReal (∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν)
            ∂Measure.pi P) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
          eLpNorm M (ENNReal.ofReal q) (Measure.pi P) := by
  classical
  have hZ := measurable_integral_iSup (ν := ν) hf
  have h := eLpNorm_posPart_sub_integral_le_of_sum_sq_le_mul (P := P) (hZ _)
    (fun _ => integral_iSup_nonneg _)
    (fun i => hZ (Finset.univ.erase i)) erase_update
    (fun i x => integral_iSup_erase_le h0 h1 (fun i => hb i (x i)) i) hMm.ennreal_ofReal
    (.of_forall fun x => ofReal_sum_sq_integral_iSup_sub_le h0 h1 (fun i => hb i (x i)) (hM0 x)
      fun i t => hM i t x) hq
  rwa [show eLpNorm (fun x => ENNReal.ofReal (M x)) _ _ = _ from
    eLpNorm_ofReal M (.of_forall hM0)] at h

/-- **Lower deviation of a conditional Rademacher average** (Boucheron, Lugosi and Massart, second
bound of Theorem 15.15). The number `C = 2.42` satisfies the condition `hC`, by
`Real.exp_neg_half_add_exp_div_two_mul_le_one`. -/
theorem eLpNorm_posPart_integral_sub_rademacherAverage_sq_le (h0 : ∀ i, ∫ y, y ∂ν i = 0)
    (h1 : ∀ i, ∀ᵐ y ∂ν i, |y| ≤ 1) (hf : ∀ i t, StronglyMeasurable (f i t))
    (hb : ∀ i y, BddAbove (range fun t => ‖f i t y‖)) (hMm : AEMeasurable M (Measure.pi P))
    (hM0 : ∀ x, 0 ≤ M x) (hM : ∀ i t x, ‖f i t (x i)‖ ≤ M x) {C : ℝ} (hC0 : 0 < C)
    (hC : Real.exp (-1 / 2) + Real.exp (1 / √C) / (2 * C) ≤ 1) (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((∫ y, ∫ ε, ⨆ t, ‖∑ i, ε i • f i t (y i)‖ ∂Measure.pi ν ∂Measure.pi P) -
        ∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν) 0)
        (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (C * q) * max (eLpNorm M (ENNReal.ofReal q) (Measure.pi P) *
          (2 * ∫⁻ x, ENNReal.ofReal (∫ ε, ⨆ t, ‖∑ i, ε i • f i t (x i)‖ ∂Measure.pi ν)
              ∂Measure.pi P +
            ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
              eLpNorm M (ENNReal.ofReal q) (Measure.pi P)))
        (ENNReal.ofReal q * eLpNorm M (ENNReal.ofReal q) (Measure.pi P) ^ 2) := by
  classical
  have hZ := measurable_integral_iSup (ν := ν) hf
  have h := eLpNorm_posPart_integral_sub_sq_le_max_of_sum_sq_le_mul (P := P) (hZ _)
    (fun _ => integral_iSup_nonneg _) (fun i => hZ (Finset.univ.erase i)) erase_update
    (fun i x => integral_iSup_erase_le h0 h1 (fun i => hb i (x i)) i) hMm.ennreal_ofReal
    (.of_forall fun x => ofReal_sum_sq_integral_iSup_sub_le h0 h1 (fun i => hb i (x i)) (hM0 x)
      fun i t => hM i t x) hMm
    (fun i x => integral_iSup_sub_le h1 (fun i => hb i (x i)) (hM0 x) fun t => hM i t x) hC0 hC hq
  rwa [show eLpNorm (fun x => ENNReal.ofReal (M x)) _ _ = _ from
    eLpNorm_ofReal M (.of_forall hM0)] at h

end ProbabilityTheory
