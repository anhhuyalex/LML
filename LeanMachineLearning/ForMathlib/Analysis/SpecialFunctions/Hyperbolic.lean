/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Product and comparison identities for `Real.sinh` and `Real.cosh`

* `Real.cosh_mul_cosh`: `cosh x * cosh y = (cosh (x + y) + cosh (x - y)) / 2`.
* `Real.cosh_add_add_eq`: exponential expansion of `cosh (x + y + m)`.
* `Real.abs_sinh_le_cosh`: `|sinh x| ≤ cosh x`.
* `Real.abs_sinh_mul_sinh_le_cosh_mul_cosh`: `|sinh x * sinh y| ≤ cosh x * cosh y`.
* `Real.abs_sinh_mul_abs_sinh_le`: `|sinh x| * |sinh y| ≤ (cosh (x + y) + cosh (x - y)) / 2`.
* `Real.cosh_le_exp_abs`: `cosh x ≤ exp |x|`.
* `Real.one_add_sq_div_two_le_cosh`: `1 + x² / 2 ≤ cosh x`.
* `Real.two_cosh_le_exp_abs_mul`: `2 cosh x ≤ 2 exp |x|`.
* `Real.inv_two_cosh_le_exp_abs_mul`: `(2 cosh x)⁻¹ ≤ exp |x|`.
* `Real.cosh_pow_le_cosh_nat_mul`: `cosh x ^ n ≤ cosh (n x)`.
* `Real.pow_le_factorial_mul_cosh`: `x ^ n ≤ n! cosh x` for even `n`.
-/

@[expose] public section

namespace Real

/-- An exponential with an absolute-value argument is dominated by the two signed arguments.
The coefficient may have either sign, and the common additive term is arbitrary. -/
theorem exp_add_mul_abs_le_add (a b x : ℝ) :
    exp (a + b * |x|) ≤ exp (a + b * x) + exp (a - b * x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← sub_eq_add_neg]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- Product formula for hyperbolic cosine: `cosh x * cosh y = (cosh (x + y) + cosh (x - y)) / 2`. -/
theorem cosh_mul_cosh (x y : ℝ) :
    Real.cosh x * Real.cosh y = (Real.cosh (x + y) + Real.cosh (x - y)) / 2 := by
  rw [Real.cosh_add, Real.cosh_sub]
  ring

/-- Exponential expansion of the hyperbolic cosine of a three-term sum. -/
theorem cosh_add_add_eq (x y m : ℝ) :
    Real.cosh (x + y + m) =
      (Real.exp m * (Real.exp x * Real.exp y) +
        Real.exp (-m) * (Real.exp (-x) * Real.exp (-y))) / 2 := by
  rw [Real.cosh_eq]
  have hneg : -(x + y + m) = -m + (-x) + (-y) := by ring
  rw [hneg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- Hyperbolic sine is bounded by hyperbolic cosine in absolute value: `|sinh x| ≤ cosh x`. -/
theorem abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.abs_sinh, ← Real.cosh_abs x]
  exact (Real.sinh_lt_cosh _).le

/-- Product of hyperbolic sines is bounded by the product of hyperbolic cosines:
`|sinh x * sinh y| ≤ cosh x * cosh y`. -/
theorem abs_sinh_mul_sinh_le_cosh_mul_cosh (x y : ℝ) :
    |Real.sinh x * Real.sinh y| ≤ Real.cosh x * Real.cosh y :=
  abs_mul_le_mul_of_abs_le (abs_sinh_le_cosh x) (abs_sinh_le_cosh y)

/-- The product of the absolute values of two hyperbolic sines is at most the mean of the hyperbolic
cosines of the sum and of the difference. -/
theorem abs_sinh_mul_abs_sinh_le (x y : ℝ) :
    |Real.sinh x| * |Real.sinh y| ≤ (Real.cosh (x + y) + Real.cosh (x - y)) / 2 :=
  (abs_mul _ _).symm.trans_le
    ((abs_sinh_mul_sinh_le_cosh_mul_cosh x y).trans_eq (cosh_mul_cosh x y))

/-- Hyperbolic cosine is bounded by the exponential of the absolute value. -/
theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    nlinarith [Real.exp_pos (-x), Real.exp_le_exp.2 (show -x ≤ x by linarith)]
  · rw [abs_of_nonpos h]
    nlinarith [Real.exp_pos x, Real.exp_le_exp.2 (show x ≤ -x by linarith)]

/-- `cosh (u + h)` in terms of exponentials of `±u`, `±h`. -/
theorem cosh_add_eq_exp (u h : ℝ) :
    Real.cosh (u + h) = (Real.exp h * Real.exp u + Real.exp (-h) * Real.exp (-u)) / 2 := by
  rw [Real.cosh_eq, Real.exp_add, show -(u + h) = -h + -u by ring, Real.exp_add]
  ring

/-- `sinh (u + h)` in terms of exponentials of `±u`, `±h`. -/
theorem sinh_add_eq_exp (u h : ℝ) :
    Real.sinh (u + h) = (Real.exp h * Real.exp u - Real.exp (-h) * Real.exp (-u)) / 2 := by
  rw [Real.sinh_eq, Real.exp_add, show -(u + h) = -h + -u by ring, Real.exp_add]
  ring

/-- `exp h ≤ 2 cosh h`. -/
theorem exp_le_two_cosh (h : ℝ) : Real.exp h ≤ 2 * Real.cosh h := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos (-h)]

/-- `exp (-h) ≤ 2 cosh h`. -/
theorem exp_neg_le_two_cosh (h : ℝ) : Real.exp (-h) ≤ 2 * Real.cosh h := by
  rw [Real.cosh_eq]; linarith [Real.exp_pos h]

/-- `|(eʰ D₁ + e⁻ʰ D₂) / 2| ≤ cosh h (|D₁| + |D₂|)`. -/
theorem abs_exp_mul_add_exp_neg_mul_div_two_le (h D₁ D₂ : ℝ) :
    |(Real.exp h * D₁ + Real.exp (-h) * D₂) / 2| ≤ Real.cosh h * (|D₁| + |D₂|) := by
  have h1 : |(Real.exp h * D₁ + Real.exp (-h) * D₂) / 2| ≤
      (Real.exp h * |D₁| + Real.exp (-h) * |D₂|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc |Real.exp h * D₁ + Real.exp (-h) * D₂|
      _ ≤ |Real.exp h * D₁| + |Real.exp (-h) * D₂| := abs_add_le _ _
      _ = Real.exp h * |D₁| + Real.exp (-h) * |D₂| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine h1.trans ?_
  have he1 := exp_le_two_cosh h
  have he2 := exp_neg_le_two_cosh h
  calc (Real.exp h * |D₁| + Real.exp (-h) * |D₂|) / 2
    _ ≤ (2 * Real.cosh h * |D₁| + 2 * Real.cosh h * |D₂|) / 2 := by gcongr
    _ = Real.cosh h * (|D₁| + |D₂|) := by ring

/-- `|(eʰ D₁ - e⁻ʰ D₂) / 2| ≤ cosh h (|D₁| + |D₂|)`. -/
theorem abs_exp_mul_sub_exp_neg_mul_div_two_le (h D₁ D₂ : ℝ) :
    |(Real.exp h * D₁ - Real.exp (-h) * D₂) / 2| ≤ Real.cosh h * (|D₁| + |D₂|) := by
  have := abs_exp_mul_add_exp_neg_mul_div_two_le h D₁ (-D₂)
  rwa [abs_neg, mul_neg, ← sub_eq_add_neg] at this

/-- `exp` is `exp M`-Lipschitz on `[-M, M]`. -/
theorem abs_exp_sub_exp_le_of_abs_le {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have key : ∀ {a b : ℝ}, b ≤ a → a ≤ M → Real.exp a - Real.exp b ≤ Real.exp M * (a - b) := by
    intro a b hba haM
    exact (exp_sub_exp_le_exp_mul_sub a b).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr haM) (sub_nonneg.mpr hba))
  rcases le_total v u with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key h (le_trans (le_abs_self u) hu)
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 h)), abs_of_nonpos (sub_nonpos.2 h)]
    have := key h (le_trans (le_abs_self v) hv)
    linarith

/-- **Exponentials of two sums that differ in few terms.** Let `e` and `e'` agree with `e₀`
outside a set `P` of at most `n` indices, let `|e|, |e'|, |e₀| ≤ s` on `P`, and `|e l - e' l| ≤ δ`
on `P`. Then `|exp (∑ e) - exp (∑ e')| ≤ n δ e^{2 n s} exp (∑ e₀)`. -/
theorem abs_exp_sum_sub_exp_sum_le_of_forall_notMem {κ : Type*} [Fintype κ] {e e' e₀ : κ → ℝ}
    {P : Finset κ} {n : ℕ} (hP : P.card ≤ n) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (h : ∀ l ∉ P, e l = e₀ l)
    (h' : ∀ l ∉ P, e' l = e₀ l) (he : ∀ l ∈ P, |e l| ≤ s) (he' : ∀ l ∈ P, |e' l| ≤ s)
    (he₀ : ∀ l ∈ P, |e₀ l| ≤ s) (hd : ∀ l ∈ P, |e l - e' l| ≤ δ) :
    |Real.exp (∑ l, e l) - Real.exp (∑ l, e' l)| ≤
      n * δ * Real.exp (2 * n * s) * Real.exp (∑ l, e₀ l) := by
  have key {g : κ → ℝ} {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ l ∉ P, g l = 0) (hb : ∀ l ∈ P, |g l| ≤ M) :
      |∑ l, g l| ≤ n * M := by
    rw [← Finset.sum_subset P.subset_univ fun l _ hl => h0 l hl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hb).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
  have hu {f : κ → ℝ} (hf : ∀ l ∉ P, f l = e₀ l) (hfs : ∀ l ∈ P, |f l| ≤ s) :
      |∑ l, f l - ∑ l, e₀ l| ≤ 2 * n * s := by
    rw [← Finset.sum_sub_distrib]
    refine (key (M := 2 * s) (by positivity) (fun l hl => sub_eq_zero.2 (hf l hl)) fun l hl =>
      (abs_sub _ _).trans (by linarith [hfs l hl, he₀ l hl])).trans_eq (by ring)
  have hd' : |∑ l, e l - ∑ l, e' l| ≤ n * δ := by
    rw [← Finset.sum_sub_distrib]
    exact key hδ (fun l hl => sub_eq_zero.2 ((h l hl).trans (h' l hl).symm)) hd
  have hexp := abs_exp_sub_exp_le_of_abs_le (hu h he) (hu h' he')
  rw [sub_sub_sub_cancel_right, Real.exp_sub, Real.exp_sub, ← sub_div, abs_div,
    abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)] at hexp
  refine hexp.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq (by ring))

/-- **Multiplicative Lipschitz bound for `exp`.** If `|u - v| ≤ c`, then
`|exp u - exp v| ≤ (exp c - 1) * exp v`: the relative change of `exp` is at most `exp c - 1`. -/
theorem abs_exp_sub_exp_le_mul_exp_of_abs_sub_le {u v c : ℝ} (h : |u - v| ≤ c) :
    |Real.exp u - Real.exp v| ≤ (Real.exp c - 1) * Real.exp v := by
  have hu : Real.exp u = Real.exp (u - v) * Real.exp v := by
    rw [← Real.exp_add, sub_add_cancel]
  have h1 : |Real.exp (u - v) - 1| ≤ Real.exp c - 1 := by
    rcases le_total 0 (u - v) with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp hy))]
      linarith [Real.exp_le_exp.2 ((le_abs_self (u - v)).trans h)]
    · rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_one_iff.2 hy))]
      have := Real.add_one_le_exp (u - v)
      have := Real.add_one_le_exp c
      have := neg_le_abs (u - v)
      linarith
  calc |Real.exp u - Real.exp v| = |Real.exp (u - v) - 1| * Real.exp v := by
        rw [hu, ← sub_one_mul, abs_mul, abs_of_pos (Real.exp_pos v)]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos v).le


/-- Twice the hyperbolic cosine is bounded by twice the exponential of the absolute value. -/
theorem two_cosh_le_exp_abs_mul (x : ℝ) : 2 * Real.cosh x ≤ 2 * Real.exp |x| :=
  mul_le_mul_of_nonneg_left (cosh_le_exp_abs x) (by norm_num)

/-- The reciprocal of twice the hyperbolic cosine is bounded by `exp |x|`. -/
theorem inv_two_cosh_le_exp_abs_mul (x : ℝ) :
    (2 * Real.cosh x)⁻¹ ≤ 1 * Real.exp |x| := by
  have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h2 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rw [one_mul]
  calc
    (2 * Real.cosh x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    _ ≤ _ := h2

/-- `cosh y ^ n ≤ cosh (n y)`. -/
theorem cosh_pow_le_cosh_nat_mul (n : ℕ) (y : ℝ) :
    Real.cosh y ^ n ≤ Real.cosh (n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ Real.sinh (n * y) * Real.sinh y := by
      rcases le_total 0 y with hy | hy
      · exact mul_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.sinh_nonneg_iff.2 hy)
      · exact mul_nonneg_of_nonpos_of_nonpos (Real.sinh_nonpos_iff.2
          (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg hy)) (Real.sinh_nonpos_iff.2 hy)
    rw [Nat.cast_succ, add_one_mul, Real.cosh_add, pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih (Real.cosh_pos y).le]

/-- An even power is at most a multiple of the hyperbolic cosine. -/
theorem pow_le_factorial_mul_cosh {n : ℕ} (hn : Even n) (q : ℝ) :
    q ^ n ≤ n.factorial * Real.cosh q := by
  obtain ⟨m, rfl⟩ := hn.two_dvd
  have h := (Real.hasSum_cosh q).summable.le_tsum m fun j _ => by
    have := (even_two_mul j).pow_nonneg q
    positivity
  rw [(Real.hasSum_cosh q).tsum_eq, div_le_iff₀ (by positivity)] at h
  linarith

end Real
