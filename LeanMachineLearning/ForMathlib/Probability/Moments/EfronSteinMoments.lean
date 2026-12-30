/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RecursiveBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.RecursiveBoundConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.MomentRecursion
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormPosPart
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# Moment inequalities for functions of independent variables

Let `Z` be a function of independent variables. The Efron–Stein inequality bounds the variance of
`Z` by the mean of a function `V` that measures the changes of `Z` in the single variables. This
file bounds the moment of order `q ≥ 2` of the positive part of `Z - E Z` by the moment of order
`q / 2` of `V`, with a constant of order `q`.

In all statements `V` is any function that bounds the sum of the squared changes from above. The
statements need no integrability of `Z`: if the right side is finite, then `Z` is square integrable
by the Efron–Stein inequality. The bounds for the negative part follow by replacing `Z` by `-Z`.

## Main results

* `ProbabilityTheory.evariance_pi_le_sum_lintegral_sub_sq`: the Efron–Stein inequality with
  functions of the other variables, without an integrability assumption;
  `ProbabilityTheory.evariance_pi_le_lintegral_of_sum_sq_le` is the version with a bound for the sum
  of the squares.
* `ProbabilityTheory.eLpNorm_posPart_sub_integral_sq_le_const` and
  `ProbabilityTheory.eLpNorm_sub_integral_le_const`: a better constant for integers `q`, if `V` is
  constant.
* `ProbabilityTheory.eLpNorm_posPart_sub_integral_sq_le`: `V` is the sum of the mean squared
  decreases of `Z` when one variable is replaced by an independent copy.
* `ProbabilityTheory.eLpNorm_posPart_sub_integral_sq_le_of_le`: `V = ∑ i, (Z - Z' i) ^ 2`, where
  `Z' i ≤ Z` does not depend on the variable `i`.
* `ProbabilityTheory.eLpNorm_posPart_sub_integral_sq_le_max`: `V` is the sum of the mean squared
  *increases* of `Z`, and the increases are at most `M`.
* `ProbabilityTheory.eLpNorm_posPart_sub_integral_sq_le_max_of_sub_le`:
  `V = ∑ i, (Z - Z' i) ^ 2`, where `Z' i ≤ Z + M`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 15.4, 15.5, 15.6, 15.7 and Exercise 15.3.
-/

public section

open MeasureTheory Function Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section Truncation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}

private theorem eLpNorm_posPart_eq {S : Ω → ℝ} (hS : AEMeasurable S P) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => max (S x) 0) (ENNReal.ofReal q) P =
      eLpNorm' (fun x => ENNReal.ofReal (S x)) q P := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    (hS.max aemeasurable_const).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, Real.eNorm_eq_ofReal (le_max_right _ _),
    ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

private theorem eLpNorm_ofReal_eq {V : Ω → ℝ≥0∞} (hV : AEMeasurable V P) {q : ℝ} (hq : 0 < q) :
    eLpNorm V (ENNReal.ofReal q) P = eLpNorm' V q P := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hV.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]

private theorem eLpNorm'_ofReal_le {M : Ω → ℝ} (hM : AEMeasurable M P) {q : ℝ} (hq : 0 < q) :
    eLpNorm' (fun x => ENNReal.ofReal (M x)) q P ≤ eLpNorm M (ENNReal.ofReal q) P := by
  rw [← eLpNorm_posPart_eq hM hq]
  refine eLpNorm_mono (hM.max aemeasurable_const).aestronglyMeasurable fun x => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private theorem mul_ofReal_add_max_rpow_le (v : ℝ≥0∞) (s m : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    v * ENNReal.ofReal (s + max m 0) ^ p ≤ v * (ENNReal.ofReal s + ENNReal.ofReal m) ^ p := by
  gcongr
  refine ENNReal.ofReal_add_le.trans_eq ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]

/-- The second moment of the centered positive part is at most the variance. -/
private theorem lintegral_ofReal_sub_integral_sq_le (Z : Ω → ℝ) (P : Measure Ω) :
    ∫⁻ x, ENNReal.ofReal (Z x - ∫ y, Z y ∂P) ^ (2 : ℝ) ∂P ≤ evariance Z P := by
  refine lintegral_mono fun x => ?_
  rw [ENNReal.rpow_ofNat]
  gcongr
  exact Real.ofReal_le_eNorm _

variable [IsProbabilityMeasure P]

/-- A bound for the norms of the centered positive parts of the truncations of a square integrable
function holds for the function. -/
private theorem eLpNorm_posPart_sq_le_of_truncation (hZ : MemLp Z 2 P) {q : ℝ} (hq : 0 < q)
    {B : ℝ≥0∞} (h : ∀ k : ℕ, eLpNorm' (fun x => ENNReal.ofReal
      (max (-(k : ℝ)) (min k (Z x)) - ∫ y, max (-(k : ℝ)) (min k (Z y)) ∂P)) q P ^ 2 ≤ B) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂P) 0) (ENNReal.ofReal q) P ^ 2 ≤ B := by
  have hZ1 : Integrable Z P := hZ.integrable one_le_two
  have hT (k : ℕ) : AEMeasurable (fun x => max (-(k : ℝ)) (min k (Z x))) P :=
    aemeasurable_const.max (aemeasurable_const.min hZ1.aemeasurable)
  have hint : Tendsto (fun k : ℕ => ∫ y, max (-(k : ℝ)) (min k (Z y)) ∂P) atTop
      (𝓝 (∫ y, Z y ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun x => |Z x|)
      (fun k => (hT k).aestronglyMeasurable) hZ1.abs
      (fun k => .of_forall fun x => TauCeti.abs_max_min_le_abs k.cast_nonneg _)
      (.of_forall fun x => tendsto_max_neg_min_natCast (Z x))
  have hsq (x : ℝ≥0∞) : x ^ 2 ≤ B ↔ x ≤ B ^ (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_ofNat]
  rw [hsq]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun (k : ℕ) x =>
    max (max (-(k : ℝ)) (min k (Z x)) - ∫ y, max (-(k : ℝ)) (min k (Z y)) ∂P) 0)
    (fun k => (((hT k).sub_const _).max aemeasurable_const).aestronglyMeasurable) _
    ((hZ1.aemeasurable.sub_const _).max aemeasurable_const).aestronglyMeasurable
    (.of_forall fun x => ((tendsto_max_neg_min_natCast (Z x)).sub hint).max
      tendsto_const_nhds)).trans (liminf_le_of_frequently_le' (.of_forall fun k => ?_))
  rw [eLpNorm_posPart_eq ((hT k).sub_const _) hq]
  exact (hsq _).1 (h k)

/-- Powers of the positive part of a bounded function are integrable. -/
private theorem integrable_posPart_rpow {S : Ω → ℝ} (hS : Measurable S) {K : ℝ}
    (hK : ∀ x, |S x| ≤ K) {r : ℝ} (hr : 0 ≤ r) : Integrable (fun x => max (S x) 0 ^ r) P := by
  refine .of_bound ((hS.max measurable_const).pow_const r).aestronglyMeasurable (K ^ r)
    (.of_forall fun x => ?_)
  have h0 : 0 ≤ max (S x) 0 := le_max_right _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 r)]
  exact Real.rpow_le_rpow h0 (max_le ((le_abs_self _).trans (hK x))
    ((abs_nonneg _).trans (hK x))) hr

private theorem eLpNorm'_ofReal_ne_top {S : Ω → ℝ} (hS : Measurable S) {K : ℝ}
    (hK : ∀ x, |S x| ≤ K) {q : ℝ} (hq : 0 < q) :
    eLpNorm' (fun x => ENNReal.ofReal (S x)) q P ≠ ∞ := by
  rw [← eLpNorm_posPart_eq hS.aemeasurable hq]
  refine (MemLp.of_bound (hS.max measurable_const).aestronglyMeasurable K
    (.of_forall fun x => ?_)).eLpNorm_ne_top
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (hK x)) ((abs_nonneg _).trans (hK x))

/-- The reduction to bounded functions. The variance bound `h2` gives the square integrability of
`Z` if the right side `B` is finite. -/
private theorem eLpNorm_posPart_sq_le_of_evariance_le (hZ : Measurable Z) {V : Ω → ℝ≥0∞}
    (hV : AEMeasurable V P) (h2 : evariance Z P ≤ ∫⁻ x, V x ∂P) {q : ℝ} (hq : 2 ≤ q) {B : ℝ≥0∞}
    (hB : B ≠ ∞ → eLpNorm V (ENNReal.ofReal (q / 2)) P ≠ ∞)
    (h : ∀ (T : Ω → ℝ) (m K : ℝ) (k : ℕ), (∀ x, T x = max (-(k : ℝ)) (min k (Z x))) →
      m = ∫ y, T y ∂P → Measurable T → (∀ x, |T x - m| ≤ K) →
      eLpNorm' (fun x => ENNReal.ofReal (T x - m)) q P ^ 2 ≤ B) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂P) 0) (ENNReal.ofReal q) P ^ 2 ≤ B := by
  rcases eq_or_ne B ∞ with rfl | hBt
  · exact le_top
  have hV1 : ∫⁻ x, V x ∂P ≤ eLpNorm V (ENNReal.ofReal (q / 2)) P := by
    refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.one_le_ofReal.2 (by linarith : 1 ≤ q / 2)))
    simp [eLpNorm_one_eq_lintegral_eNorm hV.aestronglyMeasurable]
  have hZ2 : MemLp Z 2 P := (evariance_lt_top_iff_memLp hZ.aestronglyMeasurable).1
    ((h2.trans hV1).trans_lt (hB hBt).lt_top)
  exact eLpNorm_posPart_sq_le_of_truncation hZ2 (by linarith) fun k => h _ _ _ k (fun _ => rfl) rfl
    (measurable_const.max (measurable_const.min hZ)) fun x =>
      (abs_sub _ _).trans (add_le_add_left (abs_max_neg_min_left_le k.cast_nonneg _) _)

end Truncation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {Z : (∀ i, X i) → ℝ}
  {V : (∀ i, X i) → ℝ≥0∞} {q : ℝ}

/-- **The Efron–Stein inequality with functions of the other variables.** If `Z' i` does not depend
on the coordinate `i`, then the variance of `Z` is at most the sum of the means of
`(Z - Z' i) ^ 2`. Both sides may be infinite. -/
theorem evariance_pi_le_sum_lintegral_sub_sq (hZ : Measurable Z) {Z' : ι → (∀ i, X i) → ℝ}
    (hZ' : ∀ i, Measurable (Z' i)) (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) :
    evariance Z (Measure.pi P) ≤
      ∑ i, ∫⁻ x, ENNReal.ofReal ((Z x - Z' i x) ^ 2) ∂Measure.pi P := by
  refine evariance_le_of_forall_truncation_le hZ.aemeasurable fun k ↦ ?_
  have hT : Measurable fun x ↦ max (-(k : ℝ)) (min k (Z x)) := by fun_prop
  refine (TauCeti.Probability.efronStein P hT (MemLp.of_bound hT.aestronglyMeasurable k
    (ae_of_all _ fun x ↦ abs_max_neg_min_left_le k.cast_nonneg _))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
  have hK : Measurable fun x ↦ ENNReal.ofReal ((Z x - Z' i x) ^ 2) :=
    ((hZ.sub (hZ' i)).pow_const 2).ennreal_ofReal
  rw [← TauCeti.lintegral_pi_update P hK i]
  refine lintegral_mono fun x ↦ (evariance_le_lintegral_eNorm_sub_sq
    (hT.comp (measurable_update x)).aestronglyMeasurable
    (max (-(k : ℝ)) (min k (Z' i x)))).trans (lintegral_mono fun y ↦ ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, hZi]
  refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
  grind

omit [∀ i, IsProbabilityMeasure (P i)] [DecidableEq ι] in
private theorem sum_lintegral_le_lintegral {f : ι → (∀ i, X i) → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hV : ∀ᵐ x ∂Measure.pi P, ∑ i, f i x ≤ V x) :
    ∑ i, ∫⁻ x, f i x ∂Measure.pi P ≤ ∫⁻ x, V x ∂Measure.pi P := by
  rw [← lintegral_finsetSum _ fun i _ => hf i]
  exact lintegral_mono_ae hV

private theorem evariance_pi_le_lintegral (hZ : Measurable Z) (hV : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2) ∂P i ≤ V x) :
    evariance Z (Measure.pi P) ≤ ∫⁻ x, V x ∂Measure.pi P :=
  (evariance_pi_le_sum_lintegral_sq_max hZ).trans <| sum_lintegral_le_lintegral (fun _ =>
    ((((hZ.comp measurable_fst).sub (hZ.comp measurable_update')).max
      measurable_const).pow_const 2).ennreal_ofReal.lintegral_prod_right') hV

/-- The Efron–Stein inequality for functions of the other variables, with an upper bound `V` of the
sum of the squares. -/
theorem evariance_pi_le_lintegral_of_sum_sq_le (hZ : Measurable Z)
    {Z' : ι → (∀ i, X i) → ℝ} (hZ' : ∀ i, Measurable (Z' i))
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x)
    (hV : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ V x) :
    evariance Z (Measure.pi P) ≤ ∫⁻ x, V x ∂Measure.pi P := by
  refine (evariance_pi_le_sum_lintegral_sub_sq hZ hZ' hZi).trans (sum_lintegral_le_lintegral
    (fun i => ((hZ.sub (hZ' i)).pow_const 2).ennreal_ofReal) ?_)
  simpa only [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _] using hV

/-- **Moment inequality for bounded `V⁺`** (Boucheron, Lugosi and Massart, first part of
Theorem 15.4). If the sum over the variables of the mean squared decreases of `Z` is at most `c`,
then `‖(Z - E Z)₊‖_n ^ 2 ≤ K * n * c` for all integers `n ≥ 2`, where `K = 1 / (e - √e)`. -/
theorem eLpNorm_posPart_sub_integral_sq_le_const (hZ : Measurable Z) {c : ℝ} (hc : 0 ≤ c)
    (hV : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal c) {n : ℕ} (hn : 2 ≤ n) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal n) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (n * c / (Real.exp 1 - Real.exp (1 / 2))) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ n * c / (Real.exp 1 - Real.exp (1 / 2)) :=
    div_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 (by norm_num)))
  have hVm : AEMeasurable (fun _ => ENNReal.ofReal c) (Measure.pi P) := aemeasurable_const
  refine eLpNorm_posPart_sq_le_of_evariance_le hZ hVm (evariance_pi_le_lintegral hZ hV) hn2
    (fun _ => ?_) fun T m K k hT hm hTm hK => ?_
  · rw [eLpNorm_ofReal_eq hVm (by linarith)]
    simp [eLpNorm'_const_of_isProbabilityMeasure _ (by linarith : 0 < (n : ℝ) / 2)]
  have hVT : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (T x - T (update x i y)) 0 ^ 2) ∂P i ≤ ENNReal.ofReal c := by
    refine hV.mono fun x hx => (Finset.sum_le_sum fun i _ => lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)).trans hx
    grind
  have hS := hTm.sub_const m
  have h := lintegral_rpow_le_of_moment_recursion hS.ennreal_ofReal.aemeasurable hc hn
    ((hm ▸ lintegral_ofReal_sub_integral_sq_le T _).trans
      ((evariance_pi_le_lintegral hTm hVT).trans_eq (by simp))) fun j hj _ => ?_
  · rw [eLpNorm'_eq_lintegral_eNorm]
    simp only [eNorm_eq_self]
    refine (pow_le_pow_left (ENNReal.rpow_le_rpow h (by positivity)) 2).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg hb (by positivity), ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have : (n : ℝ) / 2 * (1 / n * (2 : ℕ)) = 1 := by
      have : (n : ℝ) ≠ 0 := by linarith
      push_cast
      field_simp
    rw [this, ENNReal.rpow_one]
  · have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
    refine (lintegral_ofReal_rpow_le_of_sum_lintegral_le hj2 hS
      (integrable_posPart_rpow hS hK (by linarith)) hTm (fun _ => le_rfl)
      (fun i x y h => sub_le_sub_right h m) (fun i x y h => ?_) hVT).trans_eq ?_
    · rw [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (by linarith)]

/-- **Moment inequality for bounded `V⁺` and `V⁻`** (Boucheron, Lugosi and Massart, second part of
Theorem 15.4). If the sums of the mean squared decreases and of the mean squared increases of `Z`
are at most `c`, then `‖Z - E Z‖_n ≤ 2 ^ (1 / n) * √(K * n * c)` for all integers `n ≥ 2`. The book
states a bound for `‖Z‖_n` with the summand `E Z`, which must be `|E Z|`. -/
theorem eLpNorm_sub_integral_le_const (hZ : Measurable Z) {c : ℝ} (hc : 0 ≤ c)
    (hV : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal c)
    (hV' : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z (update x i y) - Z x) 0 ^ 2) ∂P i ≤
      ENNReal.ofReal c) {n : ℕ} (hn : 2 ≤ n) :
    eLpNorm (fun x => Z x - ∫ y, Z y ∂Measure.pi P) (ENNReal.ofReal n) (Measure.pi P) ≤
      ENNReal.ofReal (2 ^ (n : ℝ)⁻¹ * √(n * c / (Real.exp 1 - Real.exp (1 / 2)))) := by
  have hb : 0 ≤ n * c / (Real.exp 1 - Real.exp (1 / 2)) :=
    div_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 (by norm_num)))
  have key {b : ℝ≥0∞} (h : b ^ 2 ≤ ENNReal.ofReal (n * c / (Real.exp 1 - Real.exp (1 / 2)))) :
      b ≤ ENNReal.ofReal √(n * c / (Real.exp 1 - Real.exp (1 / 2))) := by
    rwa [← Real.sq_sqrt hb, ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ENNReal.pow_le_pow_left_iff two_ne_zero] at h
  have h := eLpNorm_posPart_sub_integral_sq_le_const hZ.neg hc
    (by simpa only [Pi.neg_apply, neg_sub_neg] using hV') hn
  simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add, neg_add_eq_sub] at h
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos two_pos,
    ENNReal.ofReal_ofNat]
  exact eLpNorm_le_two_rpow_mul_of_posPart_le (hZ.sub_const _).aemeasurable (by positivity)
    (key (eLpNorm_posPart_sub_integral_sq_le_const hZ hc hV hn)) (key (by simpa only [neg_sub]))

/-- **Moment inequality with an independent copy** (Boucheron, Lugosi and Massart, Theorem 15.5).
Let `V` bound the sum over the variables of the mean squared decreases of `Z` when the variable is
replaced by an independent copy. Then, for all real `q ≥ 2`,
`‖(Z - E Z)₊‖_q ^ 2 ≤ (q - 1) / (1 - (1 - 1 / q) ^ (q / 2)) * ‖V‖_{q / 2}`. In the notation of the
book the constant is `2 * κ_q * (q - 1)`. -/
theorem eLpNorm_posPart_sub_integral_sq_le (hZ : Measurable Z)
    (hVm : AEMeasurable V (Measure.pi P)) (hV : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z x - Z (update x i y)) 0 ^ 2) ∂P i ≤ V x) (hq : 2 ≤ q) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal ((q - 1) / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P) := by
  have hc : 0 < (q - 1) / (1 - (1 - q⁻¹) ^ (q / 2)) :=
    div_pos (by linarith) (sub_pos.2 (Real.rpow_lt_one
      (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))) (sub_lt_self _ (by positivity))
        (by linarith)))
  refine eLpNorm_posPart_sq_le_of_evariance_le hZ hVm (evariance_pi_le_lintegral hZ hV) hq
    (fun hB h => hB (by rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']))
    fun T m K k hT hm hTm hK => ?_
  have hVT : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (T x - T (update x i y)) 0 ^ 2) ∂P i ≤ V x := by
    refine hV.mono fun x hx => (Finset.sum_le_sum fun i _ => lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)).trans hx
    grind
  have hS := hTm.sub_const m
  rw [eLpNorm_ofReal_eq hVm (by linarith)]
  refine eLpNorm'_sq_le_div_mul_of_moment_recursion (a := fun r => r - 1)
    hS.ennreal_ofReal.aemeasurable hVm (fun r hr => by linarith) (fun r hr => ?_) hq
    (eLpNorm'_ofReal_ne_top hS hK (by linarith))
    ((hm ▸ lintegral_ofReal_sub_integral_sq_le T _).trans (evariance_pi_le_lintegral hTm hVT))
    fun r hr => lintegral_ofReal_rpow_le_of_sum_lintegral_le hr.1.le hS
      (integrable_posPart_rpow hS hK (by linarith [hr.1])) hTm (fun _ => le_rfl)
      (fun i x y h => sub_le_sub_right h m) (fun i x y h => ?_) hVT
  · have hr0 : 0 < r := by linarith
    rw [show (1 - r⁻¹) * (r - 1) = r - 2 + r⁻¹ by field_simp; ring]
    linarith [inv_pos.2 hr0]
  · rw [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.2 h)]

/-- **Moment inequality with functions of the other variables** (Boucheron, Lugosi and Massart,
Theorem 15.6). Let `Z' i ≤ Z` not depend on the variable `i`, and let `V` bound the sum of the
squares `(Z - Z' i) ^ 2`. Then, for all real `q ≥ 2`,
`‖(Z - E Z)₊‖_q ^ 2 ≤ q / 2 / (1 - (1 - 1 / q) ^ (q / 2)) * ‖V‖_{q / 2}`. In the notation of the
book the constant is `κ_q * q`. -/
theorem eLpNorm_posPart_sub_integral_sq_le_of_le (hZ : Measurable Z) {Z' : ι → (∀ i, X i) → ℝ}
    (hZ' : ∀ i, Measurable (Z' i)) (hZi : ∀ i x y, Z' i (update x i y) = Z' i x)
    (hle : ∀ i x, Z' i x ≤ Z x) (hVm : AEMeasurable V (Measure.pi P))
    (hV : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ V x) (hq : 2 ≤ q) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P) := by
  have hc : 0 < q / 2 / (1 - (1 - q⁻¹) ^ (q / 2)) :=
    div_pos (by linarith) (sub_pos.2 (Real.rpow_lt_one
      (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))) (sub_lt_self _ (by positivity))
        (by linarith)))
  refine eLpNorm_posPart_sq_le_of_evariance_le hZ hVm (evariance_pi_le_lintegral_of_sum_sq_le hZ hZ'
    hZi hV) hq (fun hB h => hB (by rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']))
    fun T m K k hT hm hTm hK => ?_
  let T' (i : ι) (x : ∀ i, X i) : ℝ := max (-(k : ℝ)) (min k (Z' i x))
  have hTm' (i : ι) : Measurable (T' i) := measurable_const.max (measurable_const.min (hZ' i))
  have hTi (i : ι) (x : ∀ i, X i) (y : X i) : T' i (update x i y) = T' i x := by
    simp only [T', hZi]
  have hVT : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (T x - T' i x) ^ 2) ≤ V x := by
    refine hV.mono fun x hx => (ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_)).trans hx
    grind
  have hS := hTm.sub_const m
  rw [eLpNorm_ofReal_eq hVm (by linarith)]
  refine eLpNorm'_sq_le_div_mul_of_moment_recursion (a := fun r => r / 2)
    hS.ennreal_ofReal.aemeasurable hVm (fun r hr => by linarith) (fun r hr => ?_) hq
    (eLpNorm'_ofReal_ne_top hS hK (by linarith))
    ((hm ▸ lintegral_ofReal_sub_integral_sq_le T _).trans
      (evariance_pi_le_lintegral_of_sum_sq_le hTm hTm' hTi hVT))
    fun r hr => lintegral_ofReal_rpow_le_of_sum_sq_le (S' := fun i x => T' i x - m) hr.1.le hS
      (integrable_posPart_rpow hS hK (by linarith [hr.1])) (fun i => (hTm' i).sub_const m)
      (fun i x y => by simp only [hTi]) (fun _ => le_rfl) (fun i x => ?_)
      (by simpa only [sub_sub_sub_cancel_right] using hVT)
  · have hr0 : r ≠ 0 := by linarith
    refine le_of_eq ?_
    field_simp
  · have := hle i x
    grind

/-- **Moment inequality with bounded increases** (Boucheron, Lugosi and Massart, Theorem 15.7, for
`-Z`). Let `V` bound the sum over the variables of the mean squared *increases* of `Z` when the
variable is replaced by an independent copy, and let `M` bound these increases. Then, for all real
`q ≥ 2`, `‖(Z - E Z)₊‖_q ^ 2 ≤ C * q * max ‖V‖_{q / 2} (q * ‖M‖_q ^ 2)`. The condition on `C` holds
for `C = 4.16`; see `Real.exp_neg_half_add_exp_div_le_one`. -/
theorem eLpNorm_posPart_sub_integral_sq_le_max (hZ : Measurable Z)
    (hVm : AEMeasurable V (Measure.pi P)) (hV : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (Z (update x i y) - Z x) 0 ^ 2) ∂P i ≤ V x)
    {M : (∀ i, X i) → ℝ} (hMm : AEMeasurable M (Measure.pi P))
    (hM : ∀ i x y, Z (update x i y) - Z x ≤ M x) {C : ℝ} (hC0 : 0 < C)
    (hC : Real.exp (-1 / 2) + Real.exp (1 / √C) / C ≤ 1) (hq : 2 ≤ q) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (C * q) * max (eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P))
        (ENNReal.ofReal q * eLpNorm M (ENNReal.ofReal q) (Measure.pi P) ^ 2) := by
  have hq0 : 0 < q := by linarith
  have hvar {W : (∀ i, X i) → ℝ} (hW : Measurable W) (h : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (W (update x i y) - W x) 0 ^ 2) ∂P i ≤ V x) :
      evariance W (Measure.pi P) ≤ ∫⁻ x, V x ∂Measure.pi P := by
    have e : evariance (fun x => -1 * W x) (Measure.pi P) = evariance W (Measure.pi P) := by
      rw [evariance_mul]
      norm_num
    rw [← e]
    refine evariance_pi_le_lintegral (hW.const_mul _) ?_
    simpa only [neg_one_mul, neg_sub_neg] using h
  refine eLpNorm_posPart_sq_le_of_evariance_le hZ hVm (hvar hZ hV) hq
    (fun hB h => hB (by rw [h, max_eq_left le_top, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne'])) fun T m K k hT hm hTm hK => ?_
  have hVT : ∀ᵐ x ∂Measure.pi P,
      ∑ i, ∫⁻ y, ENNReal.ofReal (max (T (update x i y) - T x) 0 ^ 2) ∂P i ≤ V x := by
    refine hV.mono fun x hx => (Finset.sum_le_sum fun i _ => lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)).trans hx
    grind
  have hS := hTm.sub_const m
  refine (eLpNorm'_sq_le_mul_max_of_moment_recursion (c := 1)
    hS.ennreal_ofReal.aemeasurable hVm hMm.ennreal_ofReal (by norm_num) hC0
    (by rwa [one_mul]) hq (eLpNorm'_ofReal_ne_top hS hK hq0)
    ((hm ▸ lintegral_ofReal_sub_integral_sq_le T _).trans (hvar hTm hVT)) fun r hr => ?_).trans ?_
  · refine (lintegral_ofReal_rpow_le_of_sum_lintegral_le (Z := fun x => -T x)
      (w := fun x => T x - m + max (M x) 0) hr.1.le hS
      (integrable_posPart_rpow hS hK (by linarith [hr.1])) hTm.neg
      (fun _ => le_add_of_nonneg_right (le_max_right _ _)) (fun i x y h => ?_) (fun i x y h => ?_)
      (by simpa only [neg_sub_neg] using hVT)).trans (add_le_add le_rfl (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (by linarith)) (lintegral_mono fun x => ?_)))
    · have := hM i x y
      grind
    · rw [sub_sub_sub_cancel_right, neg_sub_neg, abs_sub_comm, abs_of_nonneg (by linarith)]
    · exact mul_ofReal_add_max_rpow_le _ _ _ (by linarith [hr.1])
  · rw [eLpNorm_ofReal_eq hVm (by linarith)]
    gcongr
    exact eLpNorm'_ofReal_le hMm hq0

/-- **Moment inequality with functions of the other variables and bounded differences** (Boucheron,
Lugosi and Massart, Exercise 15.3, for `-Z`). Let `Z' i` not depend on the variable `i`, let
`Z' i ≤ Z + M`, and let `V` bound the sum of the squares `(Z - Z' i) ^ 2`. Then, for all real
`q ≥ 2`, `‖(Z - E Z)₊‖_q ^ 2 ≤ C * q * max ‖V‖_{q / 2} (q * ‖M‖_q ^ 2)`. The condition on `C` holds
for `C = 2.42`; see `Real.exp_neg_half_add_exp_div_two_mul_le_one`. -/
theorem eLpNorm_posPart_sub_integral_sq_le_max_of_sub_le (hZ : Measurable Z)
    {Z' : ι → (∀ i, X i) → ℝ} (hZ' : ∀ i, Measurable (Z' i))
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) (hVm : AEMeasurable V (Measure.pi P))
    (hV : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ V x)
    {M : (∀ i, X i) → ℝ} (hMm : AEMeasurable M (Measure.pi P)) (hM : ∀ i x, Z' i x - Z x ≤ M x)
    {C : ℝ} (hC0 : 0 < C) (hC : Real.exp (-1 / 2) + Real.exp (1 / √C) / (2 * C) ≤ 1)
    (hq : 2 ≤ q) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (C * q) * max (eLpNorm V (ENNReal.ofReal (q / 2)) (Measure.pi P))
        (ENNReal.ofReal q * eLpNorm M (ENNReal.ofReal q) (Measure.pi P) ^ 2) := by
  have hq0 : 0 < q := by linarith
  refine eLpNorm_posPart_sq_le_of_evariance_le hZ hVm (evariance_pi_le_lintegral_of_sum_sq_le hZ hZ'
    hZi hV) hq (fun hB h => hB (by rw [h, max_eq_left le_top, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (by positivity)).ne'])) fun T m K k hT hm hTm hK => ?_
  let T' (i : ι) (x : ∀ i, X i) : ℝ := max (-(k : ℝ)) (min k (Z' i x))
  have hTm' (i : ι) : Measurable (T' i) := measurable_const.max (measurable_const.min (hZ' i))
  have hTi (i : ι) (x : ∀ i, X i) (y : X i) : T' i (update x i y) = T' i x := by
    simp only [T', hZi]
  have hVT : ∀ᵐ x ∂Measure.pi P, ENNReal.ofReal (∑ i, (T x - T' i x) ^ 2) ≤ V x := by
    refine hV.mono fun x hx => (ENNReal.ofReal_le_ofReal
      (Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_)).trans hx
    grind
  have hS := hTm.sub_const m
  refine (eLpNorm'_sq_le_mul_max_of_moment_recursion (c := 1 / 2)
    hS.ennreal_ofReal.aemeasurable hVm hMm.ennreal_ofReal le_rfl hC0
    (by rwa [one_div_mul_eq_div, div_div]) hq (eLpNorm'_ofReal_ne_top hS hK hq0)
    ((hm ▸ lintegral_ofReal_sub_integral_sq_le T _).trans
      (evariance_pi_le_lintegral_of_sum_sq_le hTm hTm' hTi hVT)) fun r hr => ?_).trans ?_
  · refine (lintegral_ofReal_rpow_le_of_sum_sq_le (S' := fun i x => T' i x - m)
      (w := fun x => T x - m + max (M x) 0) hr.1.le hS
      (integrable_posPart_rpow hS hK (by linarith [hr.1])) (fun i => (hTm' i).sub_const m)
      (fun i x y => by simp only [hTi]) (fun _ => le_add_of_nonneg_right (le_max_right _ _))
      (fun i x => ?_) (by simpa only [sub_sub_sub_cancel_right] using hVT)).trans
      (add_le_add le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
        (lintegral_mono fun x => ?_)))
    · have := hM i x
      grind
    · exact mul_ofReal_add_max_rpow_le _ _ _ (by linarith [hr.1])
  · rw [eLpNorm_ofReal_eq hVm (by linarith)]
    gcongr
    exact eLpNorm'_ofReal_le hMm hq0

end ProbabilityTheory
