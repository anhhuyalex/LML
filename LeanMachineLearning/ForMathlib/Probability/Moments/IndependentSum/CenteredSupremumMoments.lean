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
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormSquare
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.LintegralPowJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RecursiveBound
import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.CenteredSumMoments
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Const

/-!
# Moments of suprema of sums of independent centered variables

Let `T` be a countable set, let `f i t` be centered functions of the variable `i` for `t : T`, and
let `Z = ⨆ t, ∑ i, f i t` be the supremum of the empirical process. If the variable `i` is replaced
by an independent copy, then `Z` decreases by at most the decrease of the sum at a point `t` that
almost attains the supremum. Hence the sum over `i` of the mean squared decreases is at most the
supremum over `t` of `∑ i, (f i t ^ 2 + E (f i t) ^ 2)`, and the moment inequalities for functions
of independent variables apply.

For the supremum of the absolute values of the sums, use the set `T × {1, -1}`.

## Main results

* `ProbabilityTheory.sum_lintegral_sq_max_iSup_sub_le`: the mean squared decreases of a supremum of
  any functions.
* `ProbabilityTheory.sum_lintegral_sq_max_iSup_sum_sub_le`: the same for a supremum of sums.
* `ProbabilityTheory.eLpNorm_posPart_iSup_sum_sub_integral_sq_le_of_abs_le` and
  `ProbabilityTheory.eLpNorm_posPart_integral_sub_iSup_sum_sq_le_of_abs_le`: Khintchine's inequality
  for suprema.
* `ProbabilityTheory.eLpNorm_posPart_iSup_sum_sub_integral_le_of_centered`: the bound with the weak
  and the wimpy variance.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 15.12 and 15.14.
-/

public section

open MeasureTheory Function Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι]

/-- The norm of a vector decreases by at most the scalar product with the normalized vector. -/
private theorem sqrt_sum_sq_sub_le {u v : ι → ℝ} (i : ι)
    (h : ∀ j ≠ i, v j = u j) :
    √(∑ j, u j ^ 2) - √(∑ j, v j ^ 2) ≤ u i / √(∑ j, u j ^ 2) * (u i - v i) := by
  have hu : 0 ≤ ∑ j, u j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases (Real.sqrt_nonneg (∑ j, u j ^ 2)).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  have hcs : ∑ j, u j * v j ≤ √(∑ j, u j ^ 2) * √(∑ j, v j ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hs : ∑ j, u j ^ 2 - ∑ j, u j * v j = u i * (u i - v i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => by rw [h j hj]; ring)
      (by simp)]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ h0, ← hs, sub_mul, Real.mul_self_sqrt hu]
  linarith

private theorem sq_iSup_sqrt {a : T → ℝ} (h0 : ∀ t, 0 ≤ a t) (hb : BddAbove (range a)) :
    (⨆ t, √(a t)) ^ 2 = ⨆ t, a t := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rw [← Real.sqrt_monotone.map_ciSup_of_continuousAt Real.continuous_sqrt.continuousAt hb,
    Real.sq_sqrt (Real.iSup_nonneg h0)]

private theorem bddAbove_sum_sq {X : ι → Type*} {f : ∀ i, T → X i → ℝ}
    (hb : ∀ i y, BddAbove (range fun t => |f i t y|))
    (x : ∀ i, X i) : BddAbove (range fun t => ∑ i, f i t (x i) ^ 2) := by
  choose B hB using hb
  refine ⟨∑ i, B i (x i) ^ 2, forall_mem_range.2 fun t => Finset.sum_le_sum fun i _ => ?_⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB i (x i) (mem_range_self t)) 2

variable {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **Mean squared decreases of a supremum.** Let `Z = ⨆ t, g t`, and suppose that `g t` decreases
by at most `d t i y` if the variable `i` of the point `x` is replaced by `y`. If for each `t` the
sum over `i` of the means of `d t i ^ 2` is at most `B`, then the sum of the mean squared decreases
of `Z` is at most `B`. The supremum need not be attained. -/
theorem sum_lintegral_sq_max_iSup_sub_le [DecidableEq ι] {g : T → (∀ i, X i) → ℝ}
    (hb : ∀ x, BddAbove (range fun t => g t x)) {x : ∀ i, X i} {d : T → ∀ i, X i → ℝ}
    (hd : ∀ t i y, g t x - g t (update x i y) ≤ d t i y) {B : ℝ≥0∞}
    (hB : ∀ t, ∑ i, ∫⁻ y, ENNReal.ofReal (d t i y ^ 2) ∂P i ≤ B) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, g t x) - ⨆ t, g t (update x i y)) 0 ^ 2) ∂P i ≤ B := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  rcases eq_or_ne B ∞ with rfl | hBt
  · exact le_top
  have key (δ : ℝ) (hδ : 0 < δ) :
      ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, g t x) - ⨆ t, g t (update x i y)) 0 ^ 2) ∂P i ≤
        ENNReal.ofReal ((1 + δ) * (B.toReal + Fintype.card ι * δ)) := by
    obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t, g t x) hδ)
    have h (i : ι) (y : X i) : max ((⨆ t, g t x) - ⨆ t, g t (update x i y)) 0 ^ 2 ≤
        (1 + δ) * (d t i y ^ 2 + δ) := by
      have h1 : max ((⨆ t, g t x) - ⨆ t, g t (update x i y)) 0 ≤ |d t i y| + δ := by
        refine max_le ?_ (by positivity)
        linarith [hd t i y, le_ciSup (hb (update x i y)) t, le_abs_self (d t i y)]
      refine (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans ?_
      rw [← sq_abs (d t i y)]
      nlinarith [mul_nonneg hδ.le (sq_nonneg (|d t i y| - 1))]
    have hδ' : 0 ≤ 1 + δ := by linarith
    calc _ ≤ ∑ i, ∫⁻ y, ENNReal.ofReal (1 + δ) *
          (ENNReal.ofReal (d t i y ^ 2) + ENNReal.ofReal δ) ∂P i := by
          refine Finset.sum_le_sum fun i _ => lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (sq_nonneg _) hδ.le, ← ENNReal.ofReal_mul hδ']
          exact ENNReal.ofReal_le_ofReal (h i y)
      _ = ENNReal.ofReal (1 + δ) * (∑ i, ∫⁻ y, ENNReal.ofReal (d t i y ^ 2) ∂P i +
            Fintype.card ι * ENNReal.ofReal δ) := by
          simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (1 + δ) * (B + Fintype.card ι * ENNReal.ofReal δ) := by
          gcongr
          exact hB t
      _ = _ := by
          rw [ENNReal.ofReal_mul hδ', ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
            ENNReal.ofReal_toReal hBt, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal ((1 + δ) * (B.toReal + Fintype.card ι * δ)))
      (𝓝[>] 0) (𝓝 B) := by
    have h : Continuous fun δ : ℝ =>
        ENNReal.ofReal ((1 + δ) * (B.toReal + Fintype.card ι * δ)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [ENNReal.ofReal_toReal hBt] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

variable {f : ∀ i, T → X i → ℝ}

/-- **Mean squared decreases of the supremum of an empirical process.** For centered `f i t` the sum
of the mean squared decreases of `⨆ t, ∑ i, f i t` is at most every upper bound over `t` of
`∑ i, f i t ^ 2 + ∑ i, E (f i t) ^ 2`. -/
theorem sum_lintegral_sq_max_iSup_sum_sub_le [DecidableEq ι] (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t, ∫ y, f i t y ∂P i = 0)
    (hb : ∀ x : ∀ i, X i, BddAbove (range fun t => ∑ i, f i t (x i))) {x : ∀ i, X i} {B : ℝ≥0∞}
    (hB : ∀ t, ∑ i, ENNReal.ofReal (f i t (x i) ^ 2) +
      ∑ i, ∫⁻ y, ENNReal.ofReal (f i t y ^ 2) ∂P i ≤ B) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, ∑ j, f j t (x j)) -
      ⨆ t, ∑ j, f j t (update x i y j)) 0 ^ 2) ∂P i ≤ B := by
  refine sum_lintegral_sq_max_iSup_sub_le (g := fun t x => ∑ j, f j t (x j)) hb
    (d := fun t i y => f i t (x i) - f i t y) (fun t i y => ?_) fun t => ?_
  · exact (Finset.sum_sub_sum_apply_update (Finset.mem_univ i) (fun j => f j t) x y).le
  · refine le_trans ?_ (hB t)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      lintegral_ofReal_const_sub_sq_le (hf i t).aestronglyMeasurable (h0 i t) _

/-- The mean squared decreases of the supremum of the Euclidean norms. -/
private theorem sum_lintegral_sq_max_iSup_sqrt_sub_le [DecidableEq ι]
    (hf : ∀ i t, Measurable (f i t)) (h0 : ∀ i t, ∫ y, f i t y ∂P i = 0)
    (hb : ∀ i y, BddAbove (range fun t => |f i t y|)) {m w : ℝ≥0∞}
    (hm : ∀ i t, ∫⁻ y, ENNReal.ofReal (f i t y ^ 2) ∂P i ≤ m) {x : ∀ i, X i}
    (hw : ∀ i t, ‖f i t (x i)‖ₑ ≤ w) :
    ∑ i, ∫⁻ y, ENNReal.ofReal (max ((⨆ t, √(∑ j, f j t (x j) ^ 2)) -
      ⨆ t, √(∑ j, f j t (update x i y j) ^ 2)) 0 ^ 2) ∂P i ≤ w ^ 2 + m := by
  refine sum_lintegral_sq_max_iSup_sub_le (g := fun t x => √(∑ j, f j t (x j) ^ 2)) (fun x => ?_)
    (d := fun t i y => f i t (x i) / √(∑ j, f j t (x j) ^ 2) * (f i t (x i) - f i t y))
    (fun t i y => ?_) fun t => ?_
  · obtain ⟨B, hB⟩ := bddAbove_sum_sq hb x
    exact ⟨√B, forall_mem_range.2 fun t => Real.sqrt_le_sqrt (hB (mem_range_self t))⟩
  · have h := sqrt_sum_sq_sub_le (u := fun j => f j t (x j)) (v := fun j => f j t (update x i y j))
      i fun j hj => by rw [update_of_ne hj]
    simpa only [update_self] using h
  set N := √(∑ j, f j t (x j) ^ 2) with hN
  have hterm (i : ι) : ∫⁻ y, ENNReal.ofReal ((f i t (x i) / N * (f i t (x i) - f i t y)) ^ 2)
      ∂P i ≤ ENNReal.ofReal ((f i t (x i) / N) ^ 2) * (w ^ 2 + m) := by
    simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    refine (lintegral_ofReal_const_sub_sq_le (hf i t).aestronglyMeasurable (h0 i t) _).trans
      (add_le_add ?_ (hm i t))
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    exact pow_le_pow_left (hw i t) 2
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)
  simp only [div_pow]
  rw [← Finset.sum_div, hN, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact div_self_le_one _

variable [Countable T]

private theorem measurable_iSup_sum (hf : ∀ i t, Measurable (f i t)) :
    Measurable fun x : ∀ i, X i => ⨆ t, ∑ i, f i t (x i) :=
  .iSup fun t => Finset.measurable_fun_sum _ fun i _ => (hf i t).comp (measurable_pi_apply i)

private theorem sum_sq_add_sum_lintegral_le {a : ι → T → ℝ}
    (ha : ∀ i t, ∀ᵐ y ∂P i, |f i t y| ≤ a i t) {c : ℝ} (hc : ∀ t, ∑ i, a i t ^ 2 ≤ c) :
    ∀ᵐ x ∂Measure.pi P, ∀ t, ∑ i, ENNReal.ofReal (f i t (x i) ^ 2) +
      ∑ i, ∫⁻ y, ENNReal.ofReal (f i t y ^ 2) ∂P i ≤ ENNReal.ofReal (2 * c) := by
  have hs {i : ι} {t : T} {r : ℝ} (hr : |r| ≤ a i t) :
      ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (a i t ^ 2) :=
    ENNReal.ofReal_le_ofReal (by simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2)
  have hae : ∀ᵐ x ∂Measure.pi P, ∀ i t, |f i t (x i)| ≤ a i t :=
    ae_all_iff.2 fun i => (measurePreserving_eval P i).quasiMeasurePreserving.ae
      (ae_all_iff.2 (ha i))
  filter_upwards [hae] with x hx t
  have h0 : 0 ≤ ∑ i, a i t ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hc t) zero_le_two))
  rw [two_mul, ENNReal.ofReal_add h0 h0, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine add_le_add (Finset.sum_le_sum fun i _ => hs (hx i t)) (Finset.sum_le_sum fun i _ => ?_)
  refine (lintegral_mono_ae ((ha i t).mono fun y hy => hs hy)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- **Khintchine's inequality for suprema, upper deviation** (Boucheron, Lugosi and Massart, first
bound of Theorem 15.12, for random signs). Let `Z = ⨆ t, ∑ i, f i t` for centered functions with
`|f i t| ≤ a i t`, and let `∑ i, a i t ^ 2 ≤ c` for all `t`. Then
`‖(Z - E Z)₊‖_n ^ 2 ≤ 2 * K * n * c` for all integers `n ≥ 2`, where `K = 1 / (e - √e)`. -/
theorem eLpNorm_posPart_iSup_sum_sub_integral_sq_le_of_abs_le (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t, ∫ y, f i t y ∂P i = 0)
    (hb : ∀ x : ∀ i, X i, BddAbove (range fun t => ∑ i, f i t (x i))) {a : ι → T → ℝ}
    (ha : ∀ i t, ∀ᵐ y ∂P i, |f i t y| ≤ a i t) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ t, ∑ i, a i t ^ 2 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    eLpNorm (fun x => max ((⨆ t, ∑ i, f i t (x i)) -
        ∫ y, ⨆ t, ∑ i, f i t (y i) ∂Measure.pi P) 0) (ENNReal.ofReal n) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (n * (2 * c) / (Real.exp 1 - Real.exp (1 / 2))) := by
  classical
  exact eLpNorm_posPart_sub_integral_sq_le_const (measurable_iSup_sum hf) (by positivity)
    ((sum_sq_add_sum_lintegral_le ha hc).mono fun x hx =>
      sum_lintegral_sq_max_iSup_sum_sub_le hf h0 hb hx) hn

/-- **Khintchine's inequality for suprema, lower deviation** (Boucheron, Lugosi and Massart, second
bound of Theorem 15.12, for random signs). Let `Z = ⨆ t, ∑ i, f i t` for centered functions with
`|f i t| ≤ a i t ≤ A`, and let `∑ i, a i t ^ 2 ≤ c` for all `t`. Then
`‖(E Z - Z)₊‖_q ^ 2 ≤ C * q * max (2 * c) (q * (2 * A) ^ 2)` for all real `q ≥ 2`. The number
`C = 4.16` satisfies the condition `hC`, by `Real.exp_neg_half_add_exp_div_le_one`. -/
theorem eLpNorm_posPart_integral_sub_iSup_sum_sq_le_of_abs_le (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t, ∫ y, f i t y ∂P i = 0)
    (hb : ∀ x : ∀ i, X i, BddAbove (range fun t => ∑ i, f i t (x i))) {a : ι → T → ℝ}
    (ha : ∀ i t y, |f i t y| ≤ a i t) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i t, a i t ≤ A) {c : ℝ}
    (hc : ∀ t, ∑ i, a i t ^ 2 ≤ c) {C : ℝ} (hC0 : 0 < C)
    (hC : Real.exp (-1 / 2) + Real.exp (1 / √C) / C ≤ 1) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((∫ y, ⨆ t, ∑ i, f i t (y i) ∂Measure.pi P) -
        ⨆ t, ∑ i, f i t (x i)) 0) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (C * q) * max (ENNReal.ofReal (2 * c))
        (ENNReal.ofReal q * ENNReal.ofReal (2 * A) ^ 2) := by
  classical
  have h := eLpNorm_posPart_sub_integral_sq_le_max (P := P) (measurable_iSup_sum hf).neg
    (V := fun _ => ENNReal.ofReal (2 * c)) aemeasurable_const
    ((sum_sq_add_sum_lintegral_le (fun i t => .of_forall (ha i t)) hc).mono fun x hx => by
      simpa only [Pi.neg_apply, neg_sub_neg] using
        sum_lintegral_sq_max_iSup_sum_sub_le hf h0 hb hx)
    (M := fun _ => 2 * A) aemeasurable_const (fun i x y => ?_) hC0 hC hq
  · rw [eLpNorm_const_of_isProbabilityMeasure _ (ENNReal.ofReal_pos.2 (by linarith)).ne',
      eLpNorm_const_of_isProbabilityMeasure _ (ENNReal.ofReal_pos.2 (by linarith)).ne',
      eNorm_eq_self, Real.eNorm_eq_ofReal (by positivity)] at h
    simpa only [Pi.neg_apply, integral_neg, sub_neg_eq_add, neg_add_eq_sub] using h
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, sub_le_iff_le_add']
  rcases isEmpty_or_nonempty T with hT | hT
  · simpa using hA0
  refine ciSup_le fun t => ?_
  have h1 := Finset.sum_sub_sum_apply_update (Finset.mem_univ i) (fun j => f j t) x y
  have h2 := le_ciSup (hb (update x i y)) t
  linarith [(abs_le.1 ((ha i t (x i)).trans (hA i t))).2, (abs_le.1 ((ha i t y).trans (hA i t))).1]

/-! ### The bound with the weak and the wimpy variance -/

section Variance

variable {W : (∀ i, X i) → ℝ≥0∞} {q : ℝ}

/-- The square root is subadditive. -/
private theorem sq_add_rpow_half_le (a b : ℝ≥0∞) :
    (a ^ 2 + b) ^ (1 / 2 : ℝ) ≤ a + b ^ (1 / 2 : ℝ) := by
  refine (ENNReal.rpow_add_le_add_rpow _ b one_half_pos.le one_half_lt_one.le).trans_eq ?_
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul]
  norm_num

/-- The supremum of the Euclidean norms is measurable. -/
private theorem measurable_iSup_sqrt (hf : ∀ i t, Measurable (f i t)) :
    Measurable fun x : ∀ i, X i => ⨆ t, √(∑ i, f i t (x i) ^ 2) :=
  .iSup fun t => (Finset.measurable_fun_sum _ fun i _ =>
    ((hf i t).comp (measurable_pi_apply i)).pow_const 2).sqrt

/-- The norm of the supremum of the Euclidean norms. -/
private theorem eLpNorm_iSup_sqrt_le (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t, ∫ y, f i t y ∂P i = 0) (hb : ∀ i y, BddAbove (range fun t => |f i t y|))
    {m : ℝ≥0∞} (hm : ∀ i t, ∫⁻ y, ENNReal.ofReal (f i t y ^ 2) ∂P i ≤ m)
    (hWm : AEMeasurable W (Measure.pi P))
    (hW : ∀ᵐ x ∂Measure.pi P, ∀ i t, ‖f i t (x i)‖ₑ ≤ W x) (hq : 2 ≤ q) :
    eLpNorm (fun x => ⨆ t, √(∑ i, f i t (x i) ^ 2)) (ENNReal.ofReal q) (Measure.pi P) ≤
      (∫⁻ x, ENNReal.ofReal (⨆ t, ∑ i, f i t (x i) ^ 2) ∂Measure.pi P) ^ (1 / 2 : ℝ) +
        (ENNReal.ofReal (2 * 1.271 * q) *
          (eLpNorm W (ENNReal.ofReal q) (Measure.pi P) ^ 2 + m)) ^ (1 / 2 : ℝ) := by
  classical
  have hsq (x : ∀ i, X i) := sq_iSup_sqrt (a := fun t => ∑ i, f i t (x i) ^ 2)
    (fun t => Finset.sum_nonneg fun i _ => sq_nonneg _) (bddAbove_sum_sq hb x)
  have hU := measurable_iSup_sqrt hf
  have hU0 (x : ∀ i, X i) : 0 ≤ ⨆ t, √(∑ i, f i t (x i) ^ 2) :=
    Real.iSup_nonneg fun t => Real.sqrt_nonneg _
  simp only [← hsq]
  set U := fun x : ∀ i, X i => ⨆ t, √(∑ i, f i t (x i) ^ 2) with hUdef
  rcases eq_or_ne (∫⁻ x, ENNReal.ofReal (U x ^ 2) ∂Measure.pi P) ∞ with ht | ht
  · rw [ht, ENNReal.top_rpow_of_pos one_half_pos, top_add]
    exact le_top
  have hdev := eLpNorm_posPart_sub_integral_sq_le (P := P) hU ((hWm.pow_const 2).add_const m)
    (hW.mono fun x hx => sum_lintegral_sq_max_iSup_sqrt_sub_le hf h0 hb hm hx) hq
  have hdev' : eLpNorm (fun x => max (U x - ∫ y, U y ∂Measure.pi P) 0) (ENNReal.ofReal q)
      (Measure.pi P) ≤ (ENNReal.ofReal (2 * 1.271 * q) *
        (eLpNorm W (ENNReal.ofReal q) (Measure.pi P) ^ 2 + m)) ^ (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_ofNat]
    refine hdev.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.sub_one_div_one_sub_rpow_le (by linarith))) ?_)
    rw [← eLpNorm_sq_ofReal_half hWm (by linarith)]
    simpa only [eNorm_eq_self] using
      eLpNorm_add_const_le (fun x => W x ^ 2) m (ENNReal.one_le_ofReal.2 (by linarith))
  have hmean : ENNReal.ofReal (∫ y, U y ∂Measure.pi P) ≤
      (∫⁻ x, ENNReal.ofReal (U x ^ 2) ∂Measure.pi P) ^ (1 / 2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_sq_ne_top hU ht)
      (.of_forall hU0), one_div, ENNReal.le_rpow_inv_iff two_pos]
    refine (rpow_lintegral_le_lintegral_rpow hU.ennreal_ofReal.aemeasurable one_le_two).trans_eq ?_
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_ofNat, ENNReal.ofReal_pow (hU0 x)]
  have hm0 : 0 ≤ ∫ y, U y ∂Measure.pi P := integral_nonneg hU0
  calc eLpNorm U (ENNReal.ofReal q) (Measure.pi P)
      ≤ eLpNorm (fun x => max (U x - ∫ y, U y ∂Measure.pi P) 0 + ∫ y, U y ∂Measure.pi P)
          (ENNReal.ofReal q) (Measure.pi P) := by
        refine eLpNorm_mono_real hU.aestronglyMeasurable fun x => ?_
        rw [Real.norm_of_nonneg (hU0 x)]
        linarith [le_max_left (U x - ∫ y, U y ∂Measure.pi P) 0]
    _ ≤ eLpNorm (fun x => max (U x - ∫ y, U y ∂Measure.pi P) 0) (ENNReal.ofReal q)
          (Measure.pi P) + ENNReal.ofReal (∫ y, U y ∂Measure.pi P) := by
        refine (eLpNorm_add_const_le _ _ (ENNReal.one_le_ofReal.2 (by linarith))).trans_eq ?_
        rw [Real.eNorm_eq_ofReal hm0]
    _ ≤ _ := by
        rw [add_comm]
        exact add_le_add hmean hdev'

/-- **Upper deviation of the supremum of an empirical process** (Boucheron, Lugosi and Massart,
first bound of Theorem 15.14). Let `Z = ⨆ t, ∑ i, f i t` for centered functions of independent
variables. Let `s` be at least the wimpy variance, that is `∑ i, E (f i t) ^ 2 ≤ s` for all `t`,
let `Σ ^ 2 = E ⨆ t, ∑ i, f i t ^ 2` be the weak variance, let `E (f i t) ^ 2 ≤ m`, and let `W` be at
least each `|f i t|`. Then, for all real `q ≥ 2` and with `κ = 1.271`,
`‖(Z - E Z)₊‖_q ≤ √(2 * κ * q) * (Σ + √s) + 2 * κ * q * (‖W‖_q + √m)`. -/
theorem eLpNorm_posPart_iSup_sum_sub_integral_le_of_centered (hf : ∀ i t, Measurable (f i t))
    (h0 : ∀ i t, ∫ y, f i t y ∂P i = 0) (hb : ∀ i y, BddAbove (range fun t => |f i t y|))
    {s m : ℝ≥0∞} (hs : ∀ t, ∑ i, ∫⁻ y, ENNReal.ofReal (f i t y ^ 2) ∂P i ≤ s)
    (hm : ∀ i t, ∫⁻ y, ENNReal.ofReal (f i t y ^ 2) ∂P i ≤ m)
    (hWm : AEMeasurable W (Measure.pi P))
    (hW : ∀ᵐ x ∂Measure.pi P, ∀ i t, ‖f i t (x i)‖ₑ ≤ W x) (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((⨆ t, ∑ i, f i t (x i)) -
        ∫ y, ⨆ t, ∑ i, f i t (y i) ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ≤
      ENNReal.ofReal (2 * 1.271 * q) ^ (1 / 2 : ℝ) *
          ((∫⁻ x, ENNReal.ofReal (⨆ t, ∑ i, f i t (x i) ^ 2) ∂Measure.pi P) ^ (1 / 2 : ℝ) +
            s ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal (2 * 1.271 * q) *
          (eLpNorm W (ENNReal.ofReal q) (Measure.pi P) + m ^ (1 / 2 : ℝ)) := by
  classical
  have hb' (x : ∀ i, X i) : BddAbove (range fun t => ∑ i, f i t (x i)) := by
    choose B hB using hb
    exact ⟨∑ i, B i (x i), forall_mem_range.2 fun t => Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (hB i (x i) (mem_range_self t))⟩
  have hsq (x : ∀ i, X i) := sq_iSup_sqrt (a := fun t => ∑ i, f i t (x i) ^ 2)
    (fun t => Finset.sum_nonneg fun i _ => sq_nonneg _) (bddAbove_sum_sq hb x)
  have hU := measurable_iSup_sqrt hf
  have hU0 (x : ∀ i, X i) : 0 ≤ ⨆ t, √(∑ i, f i t (x i) ^ 2) :=
    Real.iSup_nonneg fun t => Real.sqrt_nonneg _
  have hnorm := eLpNorm_iSup_sqrt_le hf h0 hb hm hWm hW hq
  have h := eLpNorm_posPart_sub_integral_sq_le (P := P) (measurable_iSup_sum hf)
    (V := fun x => ENNReal.ofReal (⨆ t, √(∑ i, f i t (x i) ^ 2)) ^ 2 + s)
    ((hU.ennreal_ofReal.pow_const 2).add_const s).aemeasurable
    (.of_forall fun x => sum_lintegral_sq_max_iSup_sum_sub_le hf h0 hb' fun t => by
      refine add_le_add ?_ (hs t)
      rw [← ENNReal.ofReal_pow (hU0 x), hsq x,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact ENNReal.ofReal_le_ofReal (le_ciSup (bddAbove_sum_sq hb x) t)) hq
  set K := ENNReal.ofReal (2 * 1.271 * q)
  set u := eLpNorm (fun x => ⨆ t, √(∑ i, f i t (x i) ^ 2)) (ENNReal.ofReal q) (Measure.pi P)
  set w := eLpNorm W (ENNReal.ofReal q) (Measure.pi P)
  have hV : eLpNorm (fun x : ∀ i, X i => ENNReal.ofReal (⨆ t, √(∑ i, f i t (x i) ^ 2)) ^ 2 + s)
      (ENNReal.ofReal (q / 2)) (Measure.pi P) ≤ u ^ 2 + s := by
    refine (eLpNorm_add_const_le _ s (ENNReal.one_le_ofReal.2 (by linarith))).trans_eq ?_
    rw [eNorm_eq_self, eLpNorm_sq_ofReal_half hU.ennreal_ofReal.aemeasurable (by linarith)]
    exact congrArg (fun r => r ^ 2 + s) (eLpNorm_ofReal _ (.of_forall hU0))
  have h2 := h.trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (Real.sub_one_div_one_sub_rpow_le (by linarith))) hV)
  rw [← ENNReal.rpow_ofNat, ← ENNReal.le_rpow_inv_iff two_pos, ← one_div,
    ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le] at h2
  set S := (∫⁻ x, ENNReal.ofReal (⨆ t, ∑ i, f i t (x i) ^ 2) ∂Measure.pi P) ^ (1 / 2 : ℝ)
  have hK : K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) = K := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ one_half_pos.le one_half_pos.le, add_halves,
      ENNReal.rpow_one]
  calc _ ≤ K ^ (1 / 2 : ℝ) * (u + s ^ (1 / 2 : ℝ)) := by
        exact h2.trans (mul_le_mul_right (sq_add_rpow_half_le _ _) _)
    _ ≤ K ^ (1 / 2 : ℝ) * (S + K ^ (1 / 2 : ℝ) * (w + m ^ (1 / 2 : ℝ)) + s ^ (1 / 2 : ℝ)) := by
        gcongr
        refine hnorm.trans (add_le_add le_rfl ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ one_half_pos.le]
        exact mul_le_mul_right (sq_add_rpow_half_le _ _) _
    _ = K ^ (1 / 2 : ℝ) * (S + s ^ (1 / 2 : ℝ)) +
          K ^ (1 / 2 : ℝ) * K ^ (1 / 2 : ℝ) * (w + m ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [hK]

end Variance

end ProbabilityTheory
