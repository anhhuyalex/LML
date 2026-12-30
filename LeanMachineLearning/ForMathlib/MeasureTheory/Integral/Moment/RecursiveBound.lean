/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneSubInvRpow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Moment bounds from a recursion

Let `Y` be a nonnegative function on a probability space whose moments satisfy the recursion
`∫⁻ Y ^ r ≤ (∫⁻ Y ^ (r - 1)) ^ (r / (r - 1)) + a r * ∫⁻ V * (Y + d) ^ (r - 2)`. This file bounds the
norm of `Y` in `L ^ q` by the norms of `V` in `L ^ (q / 2)` and of `d` in `L ^ q`, for all real
`q ≥ 2`. Such recursions hold for functions of independent variables; see
`MeasureTheory.lintegral_ofReal_rpow_le_of_sum_lintegral_le`.

The inequalities of Hölder and Minkowski give a recursion for the norms, with
`(‖Y‖_r + ‖d‖_r) ^ (r - 2)`. One comparison of powers solves it, for `d = 0` and for general `d`.

## Main results

* `Real.exp_neg_half_add_exp_div_le_one`, `Real.exp_neg_half_add_exp_div_two_mul_le_one`,
  `Real.one_div_one_sub_one_sub_inv_rpow_le`, `Real.sub_one_div_one_sub_rpow_le`: the numerical
  constants.
* `ENNReal.sq_le_of_moment_recursion`: the recursion for numbers.
* `MeasureTheory.eLpNorm'_sq_le_of_moment_recursion`: the recursion for functions.
* `MeasureTheory.eLpNorm'_sq_le_div_mul_of_moment_recursion`: the bound for `d = 0`.
* `MeasureTheory.eLpNorm'_sq_le_mul_max_of_moment_recursion`: the bound for general `d`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), proofs of Theorems 15.5 and 15.7.
-/

public section

open Set
open scoped ENNReal

private theorem one_sub_inv_rpow_half_le {r : ℝ} (hr : 1 ≤ r) :
    (1 - r⁻¹) ^ (r / 2) ≤ Real.exp (-1 / 2) := by
  have hs : 0 ≤ 1 - r⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hr)
  rw [show r / 2 = r * (1 / 2) by ring, Real.rpow_mul hs,
    show Real.exp (-1 / 2) = Real.exp (-1) ^ (1 / 2 : ℝ) by rw [← Real.exp_mul]; ring_nf]
  exact Real.rpow_le_rpow (Real.rpow_nonneg hs _) (Real.one_sub_inv_rpow_le_exp_neg_one hr)
    (by norm_num)

/-- The number `exp (-1 / 2) = 0.60653…` is less than `0.60654`. -/
private theorem exp_neg_half_lt : Real.exp (-1 / 2) < 0.60654 := by
  have h : 1 / 0.60654 < Real.exp (1 / 2) :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 8)
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using h)

private theorem exp_one_div_sqrt_le {C a b : ℝ} (ha : 0 < a) (haC : a ^ 2 ≤ C) (ha1 : 1 ≤ a)
    (h : ∑ m ∈ Finset.range 6, (1 / a) ^ m / (m.factorial : ℝ) +
      (1 / a) ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℕ) * 6) ≤ b) : Real.exp (1 / √C) ≤ b := by
  refine (Real.exp_le_exp.2 (one_div_le_one_div_of_le ha (Real.le_sqrt_of_sq_le haC))).trans
    (le_trans ?_ h)
  exact_mod_cast Real.exp_bound' (by positivity) ((div_le_one ha).2 ha1) (n := 6) (by norm_num)

/-- The constant `C = 4.16` in Theorem 15.7 of Boucheron, Lugosi and Massart. -/
theorem Real.exp_neg_half_add_exp_div_le_one :
    Real.exp (-1 / 2) + Real.exp (1 / √4.16) / 4.16 ≤ 1 := by
  have h : Real.exp (1 / √4.16) ≤ 1.6331 :=
    exp_one_div_sqrt_le (a := 2.0396) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num)]
  linarith [exp_neg_half_lt]

/-- The constant `C = 2.42` in Exercise 15.3 of Boucheron, Lugosi and Massart. -/
theorem Real.exp_neg_half_add_exp_div_two_mul_le_one :
    Real.exp (-1 / 2) + Real.exp (1 / √2.42) / (2 * 2.42) ≤ 1 := by
  have h : Real.exp (1 / √2.42) ≤ 1.902 :=
    exp_one_div_sqrt_le (a := 1.5556) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num)]
  linarith [exp_neg_half_lt]

/-- The bound `κ_q ≤ κ < 1.271` for the constants in Theorems 15.5 and 15.6 of Boucheron, Lugosi and
Massart, where `2 * κ_q = 1 / (1 - (1 - 1 / q) ^ (q / 2))`. -/
theorem Real.one_div_one_sub_one_sub_inv_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    1 / (1 - (1 - q⁻¹) ^ (q / 2)) ≤ 2 * 1.271 := by
  have h1 := one_sub_inv_rpow_half_le hq
  rw [div_le_iff₀ (by linarith [exp_neg_half_lt])]
  linarith [exp_neg_half_lt]

/-- The bound `2 * κ_q * (q - 1) ≤ 2 * κ * q` for the constant in Theorem 15.5 of Boucheron, Lugosi
and Massart. -/
theorem Real.sub_one_div_one_sub_rpow_le {q : ℝ} (hq : 1 ≤ q) :
    (q - 1) / (1 - (1 - q⁻¹) ^ (q / 2)) ≤ 2 * 1.271 * q := by
  have h := one_div_one_sub_one_sub_inv_rpow_le hq
  rw [div_eq_mul_one_div]
  nlinarith

namespace ENNReal

/-- **One step of a moment recursion.** Let `m ^ r ≤ k ^ r + D * (m + d) ^ (r - 2)` with
`k ^ 2 ≤ s * B` and `d ^ 2 ≤ δ ^ 2 * B`. If the constants satisfy
`s ^ (r / 2) * B + D * (1 + δ) ^ (r - 2) ≤ B`, then `m ^ 2 ≤ B`. -/
theorem sq_le_of_rpow_le_add_mul_rpow {m k d D B s δ : ℝ≥0∞} {r : ℝ} (hr : 2 ≤ r) (hm : m ≠ ∞)
    (hk : k ^ 2 ≤ s * B) (hd : d ^ 2 ≤ δ ^ 2 * B)
    (hB : s ^ (r / 2) * B + D * (1 + δ) ^ (r - 2) ≤ B)
    (h : m ^ r ≤ k ^ r + D * (m + d) ^ (r - 2)) : m ^ 2 ≤ B := by
  by_contra! hlt
  have hm0 : m ≠ 0 := by rintro rfl; simp at hlt
  have hP0 : m ^ (r - 2) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hm0) hm).ne'
  have hPt : m ^ (r - 2) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hm
  have hhalf (x : ℝ≥0∞) : x ^ r = (x ^ 2) ^ (r / 2) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
  have hsplit (x : ℝ≥0∞) : x ^ (r / 2) = x * x ^ (r / 2 - 1) := by
    nth_rw 1 [show r / 2 = 1 + (r / 2 - 1) by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
  have hP : (m ^ 2) ^ (r / 2 - 1) = m ^ (r - 2) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hdm : d ≤ δ * m := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (hd.trans ?_)
    rw [mul_pow]
    gcongr
  have h1 : k ^ r ≤ s ^ (r / 2) * B * m ^ (r - 2) :=
    calc k ^ r ≤ (s * B) ^ (r / 2) := by rw [hhalf]; gcongr
      _ = s ^ (r / 2) * (B * B ^ (r / 2 - 1)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), hsplit B]
      _ ≤ s ^ (r / 2) * (B * (m ^ 2) ^ (r / 2 - 1)) := by gcongr; linarith
      _ = s ^ (r / 2) * B * m ^ (r - 2) := by rw [hP, mul_assoc]
  have h2 : (m + d) ^ (r - 2) ≤ (1 + δ) ^ (r - 2) * m ^ (r - 2) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by linarith), add_mul, one_mul]
    gcongr
  refine hlt.not_ge ((ENNReal.mul_le_mul_iff_left hP0 hPt).1 ?_)
  calc m ^ 2 * m ^ (r - 2) = m ^ r := by rw [← hP, ← hsplit, ← hhalf]
    _ ≤ s ^ (r / 2) * B * m ^ (r - 2) + D * ((1 + δ) ^ (r - 2) * m ^ (r - 2)) :=
      h.trans (add_le_add h1 (by gcongr))
    _ = (s ^ (r / 2) * B + D * (1 + δ) ^ (r - 2)) * m ^ (r - 2) := by ring
    _ ≤ B * m ^ (r - 2) := by gcongr

/-- **Solution of a moment recursion.** Let `m` be nondecreasing on `[1, q]`, like the norms in
`L ^ r` of a function on a probability space, and let
`m r ^ r ≤ m (r - 1) ^ r + D r * (m r + d r) ^ (r - 2)` for `2 < r ≤ q`. Then `m q ^ 2 ≤ B q` for
every `B` that satisfies the four inequalities in the hypotheses. -/
theorem sq_le_of_moment_recursion {m d D B δ : ℝ → ℝ≥0∞} {q : ℝ} (hq : 2 ≤ q)
    (hm : MonotoneOn m (Icc 1 q)) (hmq : m q ≠ ∞)
    (hbase : ∀ r ∈ Icc 2 q, r ≤ 3 → m 2 ^ 2 ≤ ENNReal.ofReal (1 - r⁻¹) * B r)
    (hstep : ∀ r ∈ Icc 2 q, 3 < r → B (r - 1) ≤ ENNReal.ofReal (1 - r⁻¹) * B r)
    (hd : ∀ r ∈ Ioc 2 q, d r ^ 2 ≤ δ r ^ 2 * B r)
    (hB : ∀ r ∈ Ioc 2 q,
      ENNReal.ofReal (1 - r⁻¹) ^ (r / 2) * B r + D r * (1 + δ r) ^ (r - 2) ≤ B r)
    (h : ∀ r ∈ Ioc 2 q, m r ^ r ≤ m (r - 1) ^ r + D r * (m r + d r) ^ (r - 2)) :
    m q ^ 2 ≤ B q := by
  have key (n : ℕ) : ∀ r ∈ Icc 2 q, r ≤ n + 3 → m r ^ 2 ≤ B r := by
    have hone (r : ℝ) (hr : 2 ≤ r) : ENNReal.ofReal (1 - r⁻¹) ≤ 1 :=
      ENNReal.ofReal_le_one.2 (sub_le_self _ (by positivity))
    have hmem {r : ℝ} (hr : r ∈ Icc 2 q) : r ∈ Icc 1 q := ⟨by linarith [hr.1], hr.2⟩
    have hbound (r : ℝ) (hr : r ∈ Ioc 2 q)
        (hk : m (r - 1) ^ 2 ≤ ENNReal.ofReal (1 - r⁻¹) * B r) : m r ^ 2 ≤ B r :=
      sq_le_of_rpow_le_add_mul_rpow hr.1.le
        (ne_top_of_le_ne_top hmq (hm (hmem ⟨hr.1.le, hr.2⟩) ⟨by linarith, le_rfl⟩ hr.2)) hk
        (hd r hr) (hB r hr) (h r hr)
    have hsmall (r : ℝ) (hr : r ∈ Icc 2 q) (hr3 : r ≤ 3) : m r ^ 2 ≤ B r := by
      rcases hr.1.eq_or_lt with rfl | hr2
      · exact (hbase 2 hr hr3).trans (mul_le_of_le_one_left' (hone 2 le_rfl))
      · refine hbound r ⟨hr2, hr.2⟩ (le_trans ?_ (hbase r hr hr3))
        gcongr
        exact hm ⟨by linarith, by linarith [hr.2]⟩ ⟨by norm_num, hq⟩ (by linarith)
    induction n with
    | zero => exact fun r hr hr3 => hsmall r hr (by simpa using hr3)
    | succ n ih =>
      intro r hr hrn
      rcases le_or_gt r 3 with hr3 | hr3
      · exact hsmall r hr hr3
      · push_cast at hrn
        exact hbound r ⟨by linarith, hr.2⟩
          ((ih (r - 1) ⟨by linarith, by linarith [hr.2]⟩ (by linarith)).trans (hstep r hr hr3))
  obtain ⟨n, hn⟩ := exists_nat_ge q
  exact key n q ⟨hq, le_rfl⟩ (by linarith)

end ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y V d : Ω → ℝ≥0∞}

/-- **Hölder's inequality for a factor with the power `r - 2`:**
`∫⁻ V * Y ^ (r - 2) ≤ ‖V‖_{r / 2} * ‖Y‖_r ^ (r - 2)` for `r > 2`. -/
theorem lintegral_mul_rpow_sub_two_le (hV : AEMeasurable V P) (hY : AEMeasurable Y P) {r : ℝ}
    (hr : 2 < r) :
    ∫⁻ x, V x * Y x ^ (r - 2) ∂P ≤ eLpNorm' V (r / 2) P * eLpNorm' Y r P ^ (r - 2) := by
  have hr2 : 0 < r - 2 := by linarith
  have hr0 : 0 < r := by linarith
  have hc : (r / 2).HolderConjugate (r / (r - 2)) := by
    refine Real.holderConjugate_iff.2 ⟨by linarith, ?_⟩
    field_simp
    ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P hc hV (hY.pow_const (r - 2))
  have e (x : Ω) : (Y x ^ (r - 2)) ^ (r / (r - 2)) = Y x ^ r := by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr2.ne']
  simp only [Pi.mul_apply, e] at h
  simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, ← ENNReal.rpow_mul]
  simp only [one_div_div, one_div_mul_eq_div] at h ⊢
  exact h

/-- A moment recursion for the integrals `∫⁻ Y ^ r` gives one for the norms `‖Y‖_r`. -/
theorem eLpNorm'_rpow_le_of_lintegral_rpow_le (hY : AEMeasurable Y P) (hV : AEMeasurable V P)
    (hd : AEMeasurable d P) {r : ℝ} (hr : 2 < r) {a : ℝ≥0∞}
    (h : ∫⁻ x, Y x ^ r ∂P ≤ (∫⁻ x, Y x ^ (r - 1) ∂P) ^ (r / (r - 1)) +
      a * ∫⁻ x, V x * (Y x + d x) ^ (r - 2) ∂P) :
    eLpNorm' Y r P ^ r ≤ eLpNorm' Y (r - 1) P ^ r +
      a * eLpNorm' V (r / 2) P * (eLpNorm' Y r P + eLpNorm' d r P) ^ (r - 2) := by
  have hr0 : r ≠ 0 := by linarith
  have e1 : eLpNorm' Y r P ^ r = ∫⁻ x, Y x ^ r ∂P := by
    simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr0, ENNReal.rpow_one]
  have e2 : eLpNorm' Y (r - 1) P ^ r = (∫⁻ x, Y x ^ (r - 1) ∂P) ^ (r / (r - 1)) := by
    simp only [eLpNorm'_eq_lintegral_eNorm, eNorm_eq_self, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  rw [e1, e2, mul_assoc]
  refine h.trans (add_le_add le_rfl (mul_le_mul_right ?_ a))
  refine (lintegral_mul_rpow_sub_two_le hV (hY.add hd) hr).trans (mul_le_mul_right ?_ _)
  exact ENNReal.rpow_le_rpow (eLpNorm'_add_le hY.aestronglyMeasurable hd.aestronglyMeasurable
    (by linarith)) (by linarith)

variable [IsProbabilityMeasure P]

/-- **Solution of a moment recursion on a probability space.** Let `∫⁻ Y ^ 2 ≤ ∫⁻ V` and
`∫⁻ Y ^ r ≤ (∫⁻ Y ^ (r - 1)) ^ (r / (r - 1)) + a r * ∫⁻ V * (Y + d) ^ (r - 2)` for `2 < r ≤ q`,
where `Y` has a finite moment of order `q`. Then `‖Y‖_q ^ 2 ≤ B q` for every `B` that satisfies the
four inequalities in the hypotheses. -/
theorem eLpNorm'_sq_le_of_moment_recursion (hY : AEMeasurable Y P) (hV : AEMeasurable V P)
    (hd : AEMeasurable d P) {a B δ : ℝ → ℝ≥0∞} {q : ℝ} (hq : 2 ≤ q) (hYq : eLpNorm' Y q P ≠ ∞)
    (h2 : ∫⁻ x, Y x ^ (2 : ℝ) ∂P ≤ ∫⁻ x, V x ∂P)
    (hbase : ∀ r ∈ Icc 2 q, r ≤ 3 →
      eLpNorm' V (r / 2) P ≤ ENNReal.ofReal (1 - r⁻¹) * B r)
    (hstep : ∀ r ∈ Icc 2 q, 3 < r → B (r - 1) ≤ ENNReal.ofReal (1 - r⁻¹) * B r)
    (hdB : ∀ r ∈ Ioc 2 q, eLpNorm' d r P ^ 2 ≤ δ r ^ 2 * B r)
    (hB : ∀ r ∈ Ioc 2 q, ENNReal.ofReal (1 - r⁻¹) ^ (r / 2) * B r +
      a r * eLpNorm' V (r / 2) P * (1 + δ r) ^ (r - 2) ≤ B r)
    (h : ∀ r ∈ Ioc 2 q, ∫⁻ x, Y x ^ r ∂P ≤ (∫⁻ x, Y x ^ (r - 1) ∂P) ^ (r / (r - 1)) +
      a r * ∫⁻ x, V x * (Y x + d x) ^ (r - 2) ∂P) :
    eLpNorm' Y q P ^ 2 ≤ B q := by
  refine ENNReal.sq_le_of_moment_recursion hq (m := fun r => eLpNorm' Y r P)
    (fun r hr s _ hrs => eLpNorm'_le_eLpNorm'_of_exponent_le (one_pos.trans_le hr.1) hrs P
      hY.aestronglyMeasurable) hYq (fun r hr hr3 => (?_ : _ ≤ _).trans (hbase r hr hr3)) hstep hdB
    hB fun r hr => eLpNorm'_rpow_le_of_lintegral_rpow_le hY hV hd hr.1 (h r hr)
  calc eLpNorm' Y 2 P ^ 2 = ∫⁻ x, Y x ^ (2 : ℝ) ∂P := by
        rw [eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ eLpNorm' V 1 P := by simpa [eLpNorm'_eq_lintegral_eNorm] using h2
    _ ≤ eLpNorm' V (r / 2) P :=
        eLpNorm'_le_eLpNorm'_of_exponent_le one_pos (by linarith [hr.1]) P hV.aestronglyMeasurable

/-- **Solution of a moment recursion with a quadratic term.** Let `∫⁻ Y ^ 2 ≤ ∫⁻ V` and
`∫⁻ Y ^ r ≤ (∫⁻ Y ^ (r - 1)) ^ (r / (r - 1)) + a r * ∫⁻ V * Y ^ (r - 2)` for `2 < r ≤ q`, where
`Y` has a finite moment of order `q`. Then
`‖Y‖_q ^ 2 ≤ a q / (1 - (1 - 1 / q) ^ (q / 2)) * ‖V‖_{q / 2}`. -/
theorem eLpNorm'_sq_le_div_mul_of_moment_recursion (hY : AEMeasurable Y P) (hV : AEMeasurable V P)
    {a : ℝ → ℝ} (ha1 : ∀ r, 2 ≤ r → 1 ≤ a r) (ha : ∀ r, 3 < r → a (r - 1) ≤ (1 - r⁻¹) * a r)
    {q : ℝ} (hq : 2 ≤ q) (hYq : eLpNorm' Y q P ≠ ∞)
    (h2 : ∫⁻ x, Y x ^ (2 : ℝ) ∂P ≤ ∫⁻ x, V x ∂P)
    (h : ∀ r ∈ Ioc 2 q, ∫⁻ x, Y x ^ r ∂P ≤ (∫⁻ x, Y x ^ (r - 1) ∂P) ^ (r / (r - 1)) +
      ENNReal.ofReal (a r) * ∫⁻ x, V x * Y x ^ (r - 2) ∂P) :
    eLpNorm' Y q P ^ 2 ≤
      ENNReal.ofReal (a q / (1 - (1 - q⁻¹) ^ (q / 2))) * eLpNorm' V (q / 2) P := by
  have hs (r : ℝ) (hr : 2 ≤ r) : 1 / 2 ≤ 1 - r⁻¹ := by
    have := inv_anti₀ two_pos hr
    linarith
  have hθ (r s : ℝ) (hr : 2 ≤ r) (hrs : r ≤ s) :
      (1 - r⁻¹) ^ (r / 2) ≤ (1 - s⁻¹) ^ (s / 2) := by
    have h0 (t : ℝ) (ht : 2 ≤ t) : (1 - t⁻¹) ^ (t / 2) = ((1 - t⁻¹) ^ t) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by linarith [hs t ht]), mul_one_div]
    rw [h0 r hr, h0 s (hr.trans hrs)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by linarith [hs r hr]) _)
      (Real.monotoneOn_one_sub_inv_rpow (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hrs)
      (by norm_num)
  have hθ2 (r : ℝ) (hr : 2 ≤ r) : 1 / 2 ≤ (1 - r⁻¹) ^ (r / 2) :=
    le_trans (by norm_num) (hθ 2 r le_rfl hr)
  have hθ1 (r : ℝ) (hr : 2 ≤ r) : (1 - r⁻¹) ^ (r / 2) < 1 :=
    Real.rpow_lt_one (by linarith [hs r hr]) (sub_lt_self _ (by positivity)) (by linarith)
  refine eLpNorm'_sq_le_of_moment_recursion hY hV (d := 0) aemeasurable_const (δ := 0)
    (B := fun r => ENNReal.ofReal (a r / (1 - (1 - r⁻¹) ^ (r / 2))) * eLpNorm' V (r / 2) P)
    hq hYq h2 (fun r hr _ => ?_) (fun r hr hr3 => ?_) (fun r hr => ?_) (fun r hr => ?_)
    (by simpa using h)
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hs r hr.1])]
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    rw [← mul_div_assoc, one_le_div (by linarith [hθ1 r hr.1])]
    nlinarith [hs r hr.1, ha1 r hr.1, hθ2 r hr.1]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith [hs r hr.1]), ← mul_div_assoc]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (eLpNorm'_le_eLpNorm'_of_exponent_le
      (by linarith) (by linarith) P hV.aestronglyMeasurable)
    have := ha1 (r - 1) (by linarith)
    exact div_le_div₀ (by linarith [ha r hr3]) (ha r hr3) (by linarith [hθ1 r hr.1])
      (by linarith [hθ (r - 1) r (by linarith) (by linarith)])
  · simp [eLpNorm'_eq_lintegral_eNorm, show 0 < r by linarith [hr.1]]
  · have h1 := hθ1 r hr.1.le
    have h0 := hθ2 r hr.1.le
    have ha0 := ha1 r hr.1.le
    simp only [Pi.zero_apply, add_zero, ENNReal.one_rpow, mul_one, ← mul_assoc, ← add_mul]
    rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [hs r hr.1.le]) (by linarith [hr.1]),
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add _ (by linarith)]
    · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) _
      field_simp [show 1 - (1 - r⁻¹) ^ (r / 2) ≠ 0 by linarith]
      ring
    · exact mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))

/-- The inequality for the constant `C` in `eLpNorm'_sq_le_mul_max_of_moment_recursion`. -/
private theorem exp_mul_add_mul_rpow_le {c C r : ℝ} (hc : 0 ≤ c) (hC0 : 0 < C)
    (hC : Real.exp (-1 / 2) + c * Real.exp (1 / √C) / C ≤ 1) (hr : 2 ≤ r) (v : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (-1 / 2)) * (ENNReal.ofReal (C * r) * v) +
      ENNReal.ofReal (c * r) * v * (1 + ENNReal.ofReal (1 / (√C * r))) ^ (r - 2) ≤
        ENNReal.ofReal (C * r) * v := by
  have hr0 : 0 < r := by linarith
  have hsC : 0 < √C := Real.sqrt_pos.2 hC0
  have h3 : (1 + 1 / (√C * r)) ^ (r - 2) ≤ Real.exp (1 / √C) :=
    calc (1 + 1 / (√C * r)) ^ (r - 2) ≤ Real.exp (1 / (√C * r)) ^ (r - 2) := by
          gcongr
          linarith [Real.add_one_le_exp (1 / (√C * r))]
      _ ≤ Real.exp (1 / √C) := by
          rw [← Real.exp_mul]
          gcongr
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hsC]
          nlinarith
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
  calc _ ≤ ENNReal.ofReal (Real.exp (-1 / 2)) * (ENNReal.ofReal (C * r) * v) +
        ENNReal.ofReal (c * r) * v * ENNReal.ofReal (Real.exp (1 / √C)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-1 / 2) * (C * r) + c * r * Real.exp (1 / √C)) * v := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_mul (by positivity : 0 ≤ c * r)]
        ring
    _ ≤ ENNReal.ofReal (C * r) * v := by
        gcongr
        calc _ = (Real.exp (-1 / 2) + c * Real.exp (1 / √C) / C) * (C * r) := by field_simp
          _ ≤ 1 * (C * r) := by gcongr
          _ = C * r := one_mul _

/-- **Solution of a moment recursion with a bounded jump.** Let `∫⁻ Y ^ 2 ≤ ∫⁻ V` and
`∫⁻ Y ^ r ≤ (∫⁻ Y ^ (r - 1)) ^ (r / (r - 1)) + c * r * ∫⁻ V * (Y + d) ^ (r - 2)` for `2 < r ≤ q`,
where `Y` has a finite moment of order `q` and `c ≥ 1 / 2`. Then
`‖Y‖_q ^ 2 ≤ C * q * max ‖V‖_{q / 2} (q * ‖d‖_q ^ 2)` whenever
`exp (-1 / 2) + c * exp (1 / √C) / C ≤ 1`. -/
theorem eLpNorm'_sq_le_mul_max_of_moment_recursion (hY : AEMeasurable Y P)
    (hV : AEMeasurable V P) (hd : AEMeasurable d P) {c C : ℝ} (hc : 1 / 2 ≤ c) (hC0 : 0 < C)
    (hC : Real.exp (-1 / 2) + c * Real.exp (1 / √C) / C ≤ 1)
    {q : ℝ} (hq : 2 ≤ q) (hYq : eLpNorm' Y q P ≠ ∞)
    (h2 : ∫⁻ x, Y x ^ (2 : ℝ) ∂P ≤ ∫⁻ x, V x ∂P)
    (h : ∀ r ∈ Ioc 2 q, ∫⁻ x, Y x ^ r ∂P ≤ (∫⁻ x, Y x ^ (r - 1) ∂P) ^ (r / (r - 1)) +
      ENNReal.ofReal (c * r) * ∫⁻ x, V x * (Y x + d x) ^ (r - 2) ∂P) :
    eLpNorm' Y q P ^ 2 ≤ ENNReal.ofReal (C * q) *
      max (eLpNorm' V (q / 2) P) (ENNReal.ofReal q * eLpNorm' d q P ^ 2) := by
  have hC1 : 1 ≤ C := by
    have h1 : 1 / 2 ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : c * Real.exp (1 / √C) ≤ 1 / 2 * C := (div_le_iff₀ hC0).1 (by linarith)
    nlinarith [Real.one_le_exp (by positivity : 0 ≤ 1 / √C)]
  have hsq : √C ^ 2 = C := Real.sq_sqrt hC0.le
  have hsC : 0 < √C := Real.sqrt_pos.2 hC0
  have hs (r : ℝ) (hr : 2 ≤ r) : 0 ≤ 1 - r⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  refine eLpNorm'_sq_le_of_moment_recursion hY hV hd (δ := fun r => ENNReal.ofReal (1 / (√C * r)))
    (B := fun r => ENNReal.ofReal (C * r) *
      max (eLpNorm' V (r / 2) P) (ENNReal.ofReal r * eLpNorm' d r P ^ 2))
    hq hYq h2 (fun r hr _ => ?_) (fun r hr hr3 => ?_) (fun r hr => ?_) (fun r hr => ?_) h
  · have hr0 : 0 < r := by linarith [hr.1]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hs r hr.1)]
    refine le_mul_of_one_le_of_le (ENNReal.one_le_ofReal.2 ?_) (le_max_left _ _)
    rw [show (1 - r⁻¹) * (C * r) = C * (r - 1) by field_simp]
    nlinarith [hr.1]
  · have hr0 : 0 < r := by linarith [hr.1]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hs r hr.1),
      show (1 - r⁻¹) * (C * r) = C * (r - 1) by field_simp]
    gcongr
    · exact eLpNorm'_le_eLpNorm'_of_exponent_le (by linarith) (by linarith) P
        hV.aestronglyMeasurable
    · linarith
    · exact eLpNorm'_le_eLpNorm'_of_exponent_le (by linarith) (by linarith) P
        hd.aestronglyMeasurable
  · have hr0 : 0 < r := by linarith [hr.1]
    calc eLpNorm' d r P ^ 2
        = ENNReal.ofReal ((1 / (√C * r)) ^ 2 * (C * r) * r) * eLpNorm' d r P ^ 2 := by
          rw [show (1 / (√C * r)) ^ 2 * (C * r) * r = 1 by
            rw [div_pow, mul_pow, hsq]; field_simp, ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (1 / (√C * r)) ^ 2 *
          (ENNReal.ofReal (C * r) * (ENNReal.ofReal r * eLpNorm' d r P ^ 2)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by positivity)]
          ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · refine (add_le_add (mul_le_mul_left ?_ _) (mul_le_mul' (mul_le_mul_right (le_max_left _
      (ENNReal.ofReal r * eLpNorm' d r P ^ 2)) _) le_rfl)).trans
      (exp_mul_add_mul_rpow_le (by linarith) hC0 hC hr.1.le _)
    exact (ENNReal.ofReal_rpow_of_nonneg (hs r hr.1.le) (by linarith [hr.1])).trans_le
      (ENNReal.ofReal_le_ofReal (one_sub_inv_rpow_half_le (by linarith [hr.1])))

end MeasureTheory
