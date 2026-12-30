/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.SupNormSumErase
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RecursiveBound
import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.NonnegativeSumMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.SelfBoundingMoments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Moments of suprema of sums of independent nonnegative variables

Let `T` be a countable set, let `f i s` be nonnegative functions of the variable `i` for `s : T`,
and let `Z = ⨆ s, ∑ i, f i s`. This function is self-bounding: if the variable `i` is left out,
then `Z` decreases by at most the largest summand, and the sum over `i` of these decreases is at
most `Z`. Therefore the norm of `Z` in `L ^ q` is at most `2 * E Z + κ * q * ‖W‖_q` for every upper
bound `W` of the summands. For a set `T` with one element, `Z` is the sum of independent nonnegative
variables.

## Main results

* `ProbabilityTheory.eLpNorm_iSup_sum_le`: the bound for the norm of `Z`.
* `ProbabilityTheory.eLpNorm_posPart_iSup_sum_sub_integral_le`: the bound for the upper deviation.
* `ProbabilityTheory.eLpNorm_posPart_integral_sub_iSup_sum_sq_le`: the bound for the lower
  deviation, which needs only second moments.
* `ProbabilityTheory.eLpNorm_sum_le_two_mul_add_mul`: the norm of a sum of independent variables
  with values in `[0, ∞]`, for all exponents `p ≥ 1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 15.10 and 15.13.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι T : Type*} {a : ι → T → ℝ}

private theorem bddAbove_sum (hb : ∀ i, BddAbove (range (a i))) (s : Finset ι) :
    BddAbove (range fun t => ∑ i ∈ s, a i t) := by
  choose B hB using hb
  exact ⟨∑ i ∈ s, B i, forall_mem_range.2 fun t =>
    Finset.sum_le_sum fun i _ => hB i (mem_range_self t)⟩

private theorem measurable_iSup_sum [Countable T] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {f : ∀ i, T → X i → ℝ} (hf : ∀ i t, Measurable (f i t)) (s : Finset ι) :
    Measurable fun x : ∀ i, X i => ⨆ t, ∑ i ∈ s, f i t (x i) :=
  .iSup fun t => Finset.measurable_fun_sum _ fun i _ => (hf i t).comp (measurable_pi_apply i)

section Real

variable [Fintype ι] [DecidableEq ι]

private theorem iSup_sum_erase_le (h0 : ∀ i t, 0 ≤ a i t) (hb : ∀ i, BddAbove (range (a i)))
    (i : ι) : ⨆ t, ∑ j ∈ Finset.univ.erase i, a j t ≤ ⨆ t, ∑ j, a j t :=
  Real.iSup_le (fun t => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    fun j _ _ => h0 j t).trans (le_ciSup (bddAbove_sum hb _) t))
    (Real.iSup_nonneg fun t => Finset.sum_nonneg fun j _ => h0 j t)

/-- The condition of the theorems on self-bounding functions. -/
private theorem ofReal_sum_sq_iSup_sub_le (h0 : ∀ i t, 0 ≤ a i t)
    (hb : ∀ i, BddAbove (range (a i))) {w : ℝ≥0∞} (hw : ∀ i t, ENNReal.ofReal (a i t) ≤ w) :
    ENNReal.ofReal (∑ i, ((⨆ t, ∑ j, a j t) - ⨆ t, ∑ j ∈ Finset.univ.erase i, a j t) ^ 2) ≤
      w * ENNReal.ofReal (⨆ t, ∑ j, a j t) := by
  have hd (i : ι) := sub_nonneg.2 (iSup_sum_erase_le h0 hb i)
  have hb' (i : ι) : BddAbove (range fun t => ‖a i t‖) := by
    simpa only [Real.norm_of_nonneg (h0 i _)] using hb i
  have hn (s : Finset ι) (t : T) : ‖∑ j ∈ s, a j t‖ = ∑ j ∈ s, a j t :=
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => h0 j t)
  have hsum := sum_iSup_norm_sum_sub_erase_le hb'
  simp only [hn] at hsum
  have hZ : 0 ≤ ⨆ t, ∑ j, a j t := Real.iSup_nonneg fun t => Finset.sum_nonneg fun j _ => h0 j t
  rcases eq_or_ne w ∞ with rfl | hwt
  · rcases hZ.eq_or_lt with hZ0 | hZ0
    · have h (i : ι) := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd i).1
        (le_antisymm (hsum.trans hZ0.ge) (Finset.sum_nonneg fun i _ => hd i)) i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero fun i _ => by rw [h i, sq, mul_zero]]
      simp
    · simp [ENNReal.top_mul (ENNReal.ofReal_pos.2 hZ0).ne']
  lift w to NNReal using hwt
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul w.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left hsum w.coe_nonneg)))
  rw [sq]
  refine mul_le_mul_of_nonneg_right ?_ (hd i)
  have h := iSup_norm_sum_sub_erase_le (i := i) hb' w.coe_nonneg fun t => ?_
  · simpa only [hn] using h
  rw [Real.norm_of_nonneg (h0 i t)]
  exact ENNReal.ofReal_le_ofReal_iff w.coe_nonneg |>.1 (by simpa using hw i t)

end Real

variable [Fintype ι] [Countable T] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {f : ∀ i, T → X i → ℝ}
  {W : (∀ i, X i) → ℝ≥0∞} {q : ℝ}

/-- **Moments of the supremum of sums of nonnegative variables** (Boucheron, Lugosi and Massart,
Theorem 15.13). Let `Z = ⨆ t, ∑ i, f i t` for a countable family of nonnegative functions of
independent variables, and let `W` be at least each `f i t`. Then
`‖Z‖_q ≤ 2 * E Z + κ_q * q * ‖W‖_q` for all real `q ≥ 2`, where
`2 * κ_q = 1 / (1 - (1 - 1 / q) ^ (q / 2)) ≤ 2 * 1.271`. -/
theorem eLpNorm_iSup_sum_le (hf : ∀ i t, Measurable (f i t)) (h0 : ∀ i t y, 0 ≤ f i t y)
    (hb : ∀ i y, BddAbove (range fun t => f i t y)) (hWm : AEMeasurable W (Measure.pi P))
    (hW : ∀ᵐ x ∂Measure.pi P, ∀ i t, ENNReal.ofReal (f i t (x i)) ≤ W x) (hq : 2 ≤ q) :
    eLpNorm (fun x => ⨆ t, ∑ i, f i t (x i)) (ENNReal.ofReal q) (Measure.pi P) ≤
      2 * ∫⁻ x, ENNReal.ofReal (⨆ t, ∑ i, f i t (x i)) ∂Measure.pi P +
        ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
          eLpNorm W (ENNReal.ofReal q) (Measure.pi P) := by
  classical
  exact eLpNorm_le_of_sum_sq_le_mul (measurable_iSup_sum hf _)
    (fun x => Real.iSup_nonneg fun t => Finset.sum_nonneg fun i _ => h0 i t _)
    (fun i => measurable_iSup_sum hf (Finset.univ.erase i))
    (fun i x y => by simp only [Finset.sum_erase_apply_update _ (fun j => f j _)])
    (fun i x => iSup_sum_erase_le (fun i t => h0 i t (x i)) (fun i => hb i (x i)) i) hWm
    (hW.mono fun x hx => ofReal_sum_sq_iSup_sub_le (fun i t => h0 i t (x i))
      (fun i => hb i (x i)) hx) hq

/-- **Upper deviation of the supremum of sums of nonnegative variables**: the second bound for
self-bounding functions (Boucheron, Lugosi and Massart, Corollary 15.8) for
`Z = ⨆ t, ∑ i, f i t`. For a set `T` with one element this is the first bound of
Theorem 15.10. -/
theorem eLpNorm_posPart_iSup_sum_sub_integral_le (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t y, 0 ≤ f i t y) (hb : ∀ i y, BddAbove (range fun t => f i t y))
    (hWm : AEMeasurable W (Measure.pi P))
    (hW : ∀ᵐ x ∂Measure.pi P, ∀ i t, ENNReal.ofReal (f i t (x i)) ≤ W x) (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((⨆ t, ∑ i, f i t (x i)) - ∫ y, ⨆ t, ∑ i, f i t (y i) ∂Measure.pi P) 0)
        (ENNReal.ofReal q) (Measure.pi P) ≤
      (2 * (ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm W (ENNReal.ofReal q) (Measure.pi P)) *
          ∫⁻ x, ENNReal.ofReal (⨆ t, ∑ i, f i t (x i)) ∂Measure.pi P) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
          eLpNorm W (ENNReal.ofReal q) (Measure.pi P) := by
  classical
  exact eLpNorm_posPart_sub_integral_le_of_sum_sq_le_mul (measurable_iSup_sum hf _)
    (fun x => Real.iSup_nonneg fun t => Finset.sum_nonneg fun i _ => h0 i t _)
    (fun i => measurable_iSup_sum hf (Finset.univ.erase i))
    (fun i x y => by simp only [Finset.sum_erase_apply_update _ (fun j => f j _)])
    (fun i x => iSup_sum_erase_le (fun i t => h0 i t (x i)) (fun i => hb i (x i)) i) hWm
    (hW.mono fun x hx => ofReal_sum_sq_iSup_sub_le (fun i t => h0 i t (x i))
      (fun i => hb i (x i)) hx) hq

/-- **Lower deviation of the supremum of sums of nonnegative variables.** Let
`Z = ⨆ t, ∑ i, f i t` for a countable family of nonnegative functions of independent variables, and
let `f i t ≤ g i`. Then `‖(E Z - Z)₊‖_n ^ 2 ≤ K * n * ∑ i, E (g i) ^ 2` for all integers `n ≥ 2`,
where `K = 1 / (e - √e)`. For a set `T` with one element this is the second bound of Theorem 15.10
of Boucheron, Lugosi and Massart. -/
theorem eLpNorm_posPart_integral_sub_iSup_sum_sq_le (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t y, 0 ≤ f i t y) (hb : ∀ i y, BddAbove (range fun t => f i t y))
    {g : ∀ i, X i → ℝ≥0∞} (hg : ∀ i t y, ENNReal.ofReal (f i t y) ≤ g i y) {n : ℕ} (hn : 2 ≤ n) :
    eLpNorm (fun x => max ((∫ y, ⨆ t, ∑ i, f i t (y i) ∂Measure.pi P) - ⨆ t, ∑ i, f i t (x i)) 0)
        (ENNReal.ofReal n) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (n / (Real.exp 1 - Real.exp (1 / 2))) * ∑ i, ∫⁻ y, g i y ^ 2 ∂P i := by
  classical
  have hK : 0 < n / (Real.exp 1 - Real.exp (1 / 2)) :=
    div_pos (by positivity) (sub_pos.2 (Real.exp_lt_exp.2 (by norm_num)))
  rcases eq_or_ne (∑ i, ∫⁻ y, g i y ^ 2 ∂P i) ∞ with ht | ht
  · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 hK).ne']
    exact le_top
  have h := eLpNorm_posPart_sub_integral_sq_le_const (P := P)
    (Z := fun x => -⨆ t, ∑ i, f i t (x i)) (measurable_iSup_sum hf _).neg
    (c := (∑ i, ∫⁻ y, g i y ^ 2 ∂P i).toReal) ENNReal.toReal_nonneg (.of_forall fun x => ?_) hn
  · rw [mul_div_right_comm, ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal ht] at h
    simpa only [integral_neg, sub_neg_eq_add, neg_add_eq_sub] using h
  rw [ENNReal.ofReal_toReal ht]
  refine Finset.sum_le_sum fun i _ => lintegral_mono fun y => ?_
  rcases eq_or_ne (g i y) ∞ with hgt | hgt
  · simp [hgt]
  rw [← ENNReal.ofReal_toReal hgt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _)
    (max_le ?_ ENNReal.toReal_nonneg) 2)
  rw [neg_sub_neg, sub_le_iff_le_add]
  refine Real.iSup_le (fun t => ?_) (add_nonneg ENNReal.toReal_nonneg
    (Real.iSup_nonneg fun t => Finset.sum_nonneg fun i _ => h0 i t _))
  rw [Finset.sum_apply_update (Finset.mem_univ i) (fun j => f j t)]
  exact add_le_add ((ENNReal.ofReal_le_iff_le_toReal hgt).1 (hg i t y))
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => h0 j t _).trans
      (le_ciSup (bddAbove_sum (fun i => hb i (x i)) Finset.univ) t))

/-- **Rosenthal's inequality for nonnegative variables** (Boucheron, Lugosi and Massart, last bound
of Theorem 15.10). Let `Z` be the sum of independent variables with values in `[0, ∞]`, each at most
`W`. Then `‖Z‖_p ≤ 2 * E Z + 1.271 * p * ‖W‖_p` for all real `p ≥ 1`. -/
theorem eLpNorm_sum_le_two_mul_add_mul {g : ∀ i, X i → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hWm : AEMeasurable W (Measure.pi P)) (hW : ∀ᵐ x ∂Measure.pi P, ∀ i, g i (x i) ≤ W x) {p : ℝ}
    (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑ i, g i (x i)) (ENNReal.ofReal p) (Measure.pi P) ≤
      2 * ∫⁻ x, ∑ i, g i (x i) ∂Measure.pi P +
        ENNReal.ofReal (1.271 * p) * eLpNorm W (ENNReal.ofReal p) (Measure.pi P) := by
  rcases le_total p 2 with hp2 | hp2
  · refine (eLpNorm_sum_le_of_le_two hg hWm hW hp hp2).trans ?_
    gcongr
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by linarith))
  have hZm : Measurable fun x : ∀ i, X i => ∑ i, g i (x i) :=
    Finset.measurable_fun_sum _ fun i _ => (hg i).comp (measurable_pi_apply i)
  rcases eq_or_ne (∫⁻ x, ∑ i, g i (x i) ∂Measure.pi P) ∞ with ht | ht
  · simp [ht]
  have hfin : ∀ᵐ x ∂Measure.pi P, ∀ i, g i (x i) ≠ ∞ := by
    filter_upwards [ae_lt_top hZm ht] with x hx i
    exact ((ENNReal.sum_lt_top.1 hx) i (Finset.mem_univ i)).ne
  have hae : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (⨆ _ : Unit, ∑ i, (g i (x i)).toReal) =
      ∑ i, g i (x i) := by
    filter_upwards [hfin] with x hx
    rw [ciSup_const, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hx i)
  have h := eLpNorm_iSup_sum_le (P := P) (T := Unit) (f := fun i _ y => (g i y).toReal)
    (fun i _ => (hg i).ennreal_toReal) (fun _ _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => (finite_range _).bddAbove) hWm
    (hW.mono fun x hx i _ => ENNReal.ofReal_toReal_le.trans (hx i)) hp2
  rw [lintegral_congr_ae hae] at h
  refine (eLpNorm_mono_eNorm_ae hZm.aestronglyMeasurable ?_).trans (h.trans ?_)
  · filter_upwards [hae] with x hx
    rw [eNorm_eq_self, ← hx]
    exact Real.ofReal_le_eNorm _
  · gcongr
    have := Real.one_div_one_sub_one_sub_inv_rpow_le hp
    rw [div_eq_mul_one_div]
    nlinarith

end ProbabilityTheory
