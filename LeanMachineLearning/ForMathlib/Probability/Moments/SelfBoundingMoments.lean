/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpNormConst
import LeanMachineLearning.ForMathlib.Probability.Moments.EfronSteinMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Moments of self-bounding functions of independent variables

Let `Z ≥ 0` be a function of independent variables and let `Z' i ≤ Z` not depend on the variable
`i`. Suppose that `∑ i, (Z - Z' i) ^ 2 ≤ W * Z`. Then the norm of `Z` in `L ^ q` is at most
`2 * E Z + κ * q * ‖W‖_q`, for all real `q ≥ 2`. For a constant `W` this is the condition for
self-bounding functions.

The proof for bounded `Z` absorbs the norm of `Z` into the left side, which needs that this norm is
finite. The general case follows from the functions `min Z k`, which satisfy the same condition.

## Main results

* `ProbabilityTheory.eLpNorm_le_of_sum_sq_le_mul`: the bound for the norm of `Z`.
* `ProbabilityTheory.eLpNorm_posPart_sub_integral_le_of_sum_sq_le_mul`: the bound for the norm of
  the positive part of `Z - E Z`.
* `ProbabilityTheory.eLpNorm_posPart_integral_sub_sq_le_max_of_sum_sq_le_mul`: the bound for the
  norm of the positive part of `E Z - Z`, if the differences `Z - Z' i` are at most `M`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Corollary 15.8 and Exercise 15.4.
-/

public section

open MeasureTheory Function Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- If `y ^ 2 ≤ b * x` and `x ≤ y + e` with a finite `x`, then `x ≤ 2 * e + b`. -/
private theorem le_two_mul_add_of_sq_le {x y b e : ℝ≥0∞} (hx : x ≠ ∞) (h1 : y ^ 2 ≤ b * x)
    (h2 : x ≤ y + e) : x ≤ 2 * e + b := by
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  rcases eq_or_ne e ∞ with rfl | he
  · simp
  have hy : y ≠ ∞ := by
    rintro rfl
    exact (ENNReal.mul_lt_top hb.lt_top hx.lt_top).not_ge (by simpa using h1)
  lift x to NNReal using hx
  lift y to NNReal using hy
  lift b to NNReal using hb
  lift e to NNReal using he
  norm_cast at *
  have h1' : (y : ℝ) ^ 2 ≤ b * x := by exact_mod_cast h1
  have h2' : (x : ℝ) ≤ y + e := by exact_mod_cast h2
  refine NNReal.coe_le_coe.1 ?_
  push_cast
  by_contra! h
  have := b.coe_nonneg
  have := e.coe_nonneg
  nlinarith [sq_nonneg ((x : ℝ) - b)]

/-- The condition of a self-bounding function holds for the minimum with a constant. -/
private theorem sum_sq_min_le {κ : Type*} [Fintype κ] {z k : ℝ} {u : κ → ℝ} {w : ℝ≥0∞}
    (hz : 0 ≤ z) (hk : 0 ≤ k) (hu : ∀ i, u i ≤ z)
    (h : ENNReal.ofReal (∑ i, (z - u i) ^ 2) ≤ w * ENNReal.ofReal z) :
    ENNReal.ofReal (∑ i, (min z k - max (min (u i) k) 0) ^ 2) ≤ w * ENNReal.ofReal (min z k) := by
  rcases hz.eq_or_lt with rfl | hz0
  · refine le_of_eq_of_le ?_ zero_le
    simp [hk, max_eq_right ((min_le_left _ _).trans (hu _))]
  have key (i : κ) : (min z k - max (min (u i) k) 0) ^ 2 ≤ min z k / z * (z - u i) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz0]
    have hv0 : 0 ≤ max (u i) 0 := le_max_right _ _
    have hv : (z - max (u i) 0) ^ 2 ≤ (z - u i) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.2 (max_le (hu i) hz)) (by linarith [le_max_left (u i) 0]) 2
    rcases le_total z k with hzk | hkz
    · rw [min_eq_left hzk, min_eq_left ((hu i).trans hzk), mul_comm]
      gcongr
    rw [min_eq_right hkz]
    rcases le_total (u i) k with huk | huk
    · rw [min_eq_left huk]
      have hvk : max (u i) 0 ≤ k := max_le huk hk
      have h1 : max (u i) 0 ^ 2 ≤ z * k := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hkz) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hv hk]
    · rw [min_eq_right huk, max_eq_left hk, sub_self]
      simpa using mul_nonneg hk (sq_nonneg (z - u i))
  calc _ ≤ ENNReal.ofReal (min z k / z * ∑ i, (z - u i) ^ 2) := by
        rw [Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => key i)
    _ ≤ ENNReal.ofReal (min z k / z) * (w * ENNReal.ofReal z) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        gcongr
    _ = w * ENNReal.ofReal (min z k) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hz0.ne']

/-- Hölder's inequality for the condition `V ≤ W * Z`. -/
private theorem eLpNorm_mul_ofReal_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {W : Ω → ℝ≥0∞} (hZ : Measurable Z) (hW : AEMeasurable W P) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x => W x * ENNReal.ofReal (Z x)) (ENNReal.ofReal (q / 2)) P ≤
      eLpNorm W (ENNReal.ofReal q) P * eLpNorm Z (ENNReal.ofReal q) P := by
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal q) (ENNReal.ofReal (q / 2)) := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    norm_num
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun w z => w * ENNReal.ofReal z) 1
    (fun _ _ => (hW.mul hZ.ennreal_ofReal.aemeasurable).aestronglyMeasurable)
    hW.aestronglyMeasurable hZ.aestronglyMeasurable (.of_forall fun x => ?_)).trans_eq
      (by rw [one_mul])
  simp only [eNorm_eq_self, one_mul]
  gcongr
  exact Real.ofReal_le_eNorm _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {P : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)] {Z : (∀ i, X i) → ℝ}
  {Z' : ι → (∀ i, X i) → ℝ} {W : (∀ i, X i) → ℝ≥0∞} {q : ℝ}

/-- Theorem 15.6 of Boucheron, Lugosi and Massart and Hölder's inequality. -/
private theorem eLpNorm_posPart_sq_le_mul (hZ : Measurable Z) (hZ' : ∀ i, Measurable (Z' i))
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) (hle : ∀ i x, Z' i x ≤ Z x)
    (hW : AEMeasurable W (Measure.pi P)) (hV : ∀ᵐ x ∂Measure.pi P,
      ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ W x * ENNReal.ofReal (Z x)) (hq : 2 ≤ q) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm W (ENNReal.ofReal q) (Measure.pi P) *
          eLpNorm Z (ENNReal.ofReal q) (Measure.pi P) := by
  refine (eLpNorm_posPart_sub_integral_sq_le_of_le hZ hZ' hZi hle
    (hW.mul hZ.ennreal_ofReal.aemeasurable) hV hq).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (eLpNorm_mul_ofReal_half_le hZ hW hq) _

/-- The first bound for a bounded function. -/
private theorem eLpNorm_le_of_bounded (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) {K : ℝ}
    (hK : ∀ x, Z x ≤ K) (hZ' : ∀ i, Measurable (Z' i))
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) (hle : ∀ i x, Z' i x ≤ Z x)
    (hW : AEMeasurable W (Measure.pi P)) (hV : ∀ᵐ x ∂Measure.pi P,
      ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ W x * ENNReal.ofReal (Z x)) (hq : 2 ≤ q) :
    eLpNorm Z (ENNReal.ofReal q) (Measure.pi P) ≤ 2 * ∫⁻ x, ENNReal.ofReal (Z x) ∂Measure.pi P +
      ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm W (ENNReal.ofReal q) (Measure.pi P) := by
  have hb (x : ∀ i, X i) : ‖Z x‖ ≤ K := by rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 x)]; exact hK x
  have hint : Integrable Z (Measure.pi P) :=
    .of_bound hZ.aestronglyMeasurable K (.of_forall hb)
  refine le_two_mul_add_of_sq_le
    (MemLp.of_bound hZ.aestronglyMeasurable K (.of_forall hb)).eLpNorm_ne_top
    (eLpNorm_posPart_sq_le_mul hZ hZ' hZi hle hW hV hq) ?_
  set m := ∫ y, Z y ∂Measure.pi P with hm
  have hm0 : 0 ≤ m := integral_nonneg hZ0
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hZ0), ← hm]
  calc eLpNorm Z (ENNReal.ofReal q) (Measure.pi P)
      ≤ eLpNorm (fun x => max (Z x - m) 0 + m) (ENNReal.ofReal q) (Measure.pi P) := by
        refine eLpNorm_mono_real hZ.aestronglyMeasurable fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hZ0 x)]
        linarith [le_max_left (Z x - m) 0]
    _ ≤ eLpNorm (fun x => max (Z x - m) 0) (ENNReal.ofReal q) (Measure.pi P) +
          ‖m‖ₑ :=
        eLpNorm_add_const_le _ m (ENNReal.one_le_ofReal.2 (by linarith))
    _ = _ := by rw [Real.eNorm_eq_ofReal hm0]

/-- **Moments of a self-bounding function** (Boucheron, Lugosi and Massart, first part of
Corollary 15.8). Let `Z ≥ 0` be a measurable function of independent variables, let `Z' i ≤ Z` not
depend on the variable `i`, and let `∑ i, (Z - Z' i) ^ 2 ≤ W * Z`. Then
`‖Z‖_q ≤ 2 * E Z + κ_q * q * ‖W‖_q` for all real `q ≥ 2`, where
`2 * κ_q = 1 / (1 - (1 - 1 / q) ^ (q / 2)) ≤ 2 * 1.271`. Nothing is assumed about the integrability
of `Z`. -/
theorem eLpNorm_le_of_sum_sq_le_mul (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZ' : ∀ i, Measurable (Z' i)) (hZi : ∀ i x y, Z' i (update x i y) = Z' i x)
    (hle : ∀ i x, Z' i x ≤ Z x) (hW : AEMeasurable W (Measure.pi P))
    (hV : ∀ᵐ x ∂Measure.pi P,
      ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ W x * ENNReal.ofReal (Z x)) (hq : 2 ≤ q) :
    eLpNorm Z (ENNReal.ofReal q) (Measure.pi P) ≤ 2 * ∫⁻ x, ENNReal.ofReal (Z x) ∂Measure.pi P +
      ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm W (ENNReal.ofReal q) (Measure.pi P) := by
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (f := fun (k : ℕ) x => min (Z x) k)
    (fun k => (hZ.min measurable_const).aestronglyMeasurable) Z hZ.aestronglyMeasurable
    (.of_forall fun x => ?_)).trans (liminf_le_of_frequently_le' (.of_forall fun k => ?_))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈Z x⌉₊] with k hk
    exact (min_eq_left (Nat.ceil_le.1 hk)).symm
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  refine (eLpNorm_le_of_bounded (Z := fun x => min (Z x) k)
    (Z' := fun i x => max (min (Z' i x) k) 0) (W := W) (hZ.min measurable_const)
    (fun x => le_min (hZ0 x) hk0) (fun x => min_le_right _ _)
    (fun i => ((hZ' i).min measurable_const).max measurable_const)
    (fun i x y => by simp only [hZi]) (fun i x => max_le (min_le_min_right _ (hle i x))
      (le_min (hZ0 x) hk0)) hW ?_ hq).trans ?_
  · filter_upwards [hV] with x hx
    exact sum_sq_min_le (hZ0 x) hk0 (fun i => hle i x) hx
  · gcongr
    exact min_le_left _ _

/-- **Moments of the upper deviation of a self-bounding function** (Boucheron, Lugosi and Massart,
second part of Corollary 15.8): under the conditions of `eLpNorm_le_of_sum_sq_le_mul`,
`‖(Z - E Z)₊‖_q ≤ √(2 * κ_q * q * ‖W‖_q * E Z) + κ_q * q * ‖W‖_q`. -/
theorem eLpNorm_posPart_sub_integral_le_of_sum_sq_le_mul (hZ : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZ' : ∀ i, Measurable (Z' i)) (hZi : ∀ i x y, Z' i (update x i y) = Z' i x)
    (hle : ∀ i x, Z' i x ≤ Z x) (hW : AEMeasurable W (Measure.pi P))
    (hV : ∀ᵐ x ∂Measure.pi P,
      ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ W x * ENNReal.ofReal (Z x)) (hq : 2 ≤ q) :
    eLpNorm (fun x => max (Z x - ∫ y, Z y ∂Measure.pi P) 0) (ENNReal.ofReal q) (Measure.pi P) ≤
      (2 * (ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
        eLpNorm W (ENNReal.ofReal q) (Measure.pi P)) *
          ∫⁻ x, ENNReal.ofReal (Z x) ∂Measure.pi P) ^ (1 / 2 : ℝ) +
        ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
          eLpNorm W (ENNReal.ofReal q) (Measure.pi P) := by
  have h1 := eLpNorm_posPart_sq_le_mul hZ hZ' hZi hle hW hV hq
  have h2 := eLpNorm_le_of_sum_sq_le_mul hZ hZ0 hZ' hZi hle hW hV hq
  set b := ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
    eLpNorm W (ENNReal.ofReal q) (Measure.pi P)
  set e := ∫⁻ x, ENNReal.ofReal (Z x) ∂Measure.pi P
  have h3 := h1.trans (mul_le_mul_right h2 b)
  rw [← ENNReal.rpow_ofNat, ← ENNReal.le_rpow_inv_iff two_pos, ← one_div] at h3
  refine h3.trans (le_trans (le_of_eq ?_)
    ((ENNReal.rpow_add_le_add_rpow (p := 1 / 2) (2 * b * e) (b ^ 2) (by norm_num)
      (by norm_num)).trans_eq ?_))
  · congr 1
    ring
  · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num

/-- **Moments of the lower deviation of a self-bounding function** (Boucheron, Lugosi and Massart,
Exercise 15.4, with `‖W‖_q` instead of `‖M‖_q` in the first term of the maximum): suppose the
conditions of `eLpNorm_le_of_sum_sq_le_mul` and `Z - Z' i ≤ M`. Then `‖(E Z - Z)₊‖_q ^ 2` is at most
`C * q * max (‖W‖_q * (2 * E Z + κ_q * q * ‖W‖_q)) (q * ‖M‖_q ^ 2)`. The number `C = 2.42` satisfies
the condition `hC`, by `Real.exp_neg_half_add_exp_div_two_mul_le_one`. -/
theorem eLpNorm_posPart_integral_sub_sq_le_max_of_sum_sq_le_mul (hZ : Measurable Z)
    (hZ0 : ∀ x, 0 ≤ Z x) (hZ' : ∀ i, Measurable (Z' i))
    (hZi : ∀ i x y, Z' i (update x i y) = Z' i x) (hle : ∀ i x, Z' i x ≤ Z x)
    (hW : AEMeasurable W (Measure.pi P)) (hV : ∀ᵐ x ∂Measure.pi P,
      ENNReal.ofReal (∑ i, (Z x - Z' i x) ^ 2) ≤ W x * ENNReal.ofReal (Z x))
    {M : (∀ i, X i) → ℝ} (hMm : AEMeasurable M (Measure.pi P)) (hM : ∀ i x, Z x - Z' i x ≤ M x)
    {C : ℝ} (hC0 : 0 < C) (hC : Real.exp (-1 / 2) + Real.exp (1 / √C) / (2 * C) ≤ 1)
    (hq : 2 ≤ q) :
    eLpNorm (fun x => max ((∫ y, Z y ∂Measure.pi P) - Z x) 0) (ENNReal.ofReal q)
        (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (C * q) * max (eLpNorm W (ENNReal.ofReal q) (Measure.pi P) *
          (2 * ∫⁻ x, ENNReal.ofReal (Z x) ∂Measure.pi P +
            ENNReal.ofReal (q / 2 / (1 - (1 - q⁻¹) ^ (q / 2))) *
              eLpNorm W (ENNReal.ofReal q) (Measure.pi P)))
        (ENNReal.ofReal q * eLpNorm M (ENNReal.ofReal q) (Measure.pi P) ^ 2) := by
  have h := eLpNorm_posPart_sub_integral_sq_le_max_of_sub_le (P := P) hZ.neg
    (Z' := fun i x => -Z' i x) (fun i => (hZ' i).neg) (fun i x y => by rw [hZi])
    (hW.mul hZ.ennreal_ofReal.aemeasurable) (hV.mono fun x hx => ?_) hMm
    (fun i x => by simpa only [Pi.neg_apply, neg_sub_neg] using hM i x) hC0 hC hq
  · simp only [Pi.neg_apply, integral_neg, sub_neg_eq_add, neg_add_eq_sub] at h
    refine h.trans (mul_le_mul_right (max_le_max_right _ ?_) _)
    exact (eLpNorm_mul_ofReal_half_le hZ hW hq).trans
      (mul_le_mul_right (eLpNorm_le_of_sum_sq_le_mul hZ hZ0 hZ' hZi hle hW hV hq) _)
  · refine le_of_eq_of_le ?_ hx
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.neg_apply]
    ring

end ProbabilityTheory
