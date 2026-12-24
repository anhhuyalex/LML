/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound

/-!
# A moment recursion from the removal of one term

Let `X` be a normalized sum, `T` its last term, and `Y` the sum without this term, so that
`|X - Y| ≤ d` is small. If the sum is symmetric, then `𝔼 X ^ (2 k + 2) ≤ 𝔼 [T X ^ (2 k + 1)]`, and
a cavity argument bounds `𝔼 [T Y ^ (2 k + 1)]` by half of `𝔼 Y ^ (2 k + 2)` and small terms.
`MeasureTheory.integral_even_pow_le_of_removed_term` puts the two together and bounds the moment
of order `2 k + 2` by the moments of order `2 k`. This is the induction step of Talagrand,
*Mean Field Models for Spin Glasses*, Vol. I, Theorem 2.5.2.
`MeasureTheory.integral_mul_sum_sub_sq_le_of_symm` is the exact inequality for the second moment, as
in Equation (2.86) there.
`MeasureTheory.integral_inv_mul_sum_even_pow_le` carries out the induction, for all normalized
partial sums at the same time.
-/

public section

namespace MeasureTheory

/-- **Moment recursion from the removal of one term.** -/
theorem integral_even_pow_le_of_removed_term {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsFiniteMeasure Q] {T X Y : α → ℝ} (hT : AEStronglyMeasurable T Q)
    (hX : AEStronglyMeasurable X Q) (hY : AEStronglyMeasurable Y Q) {b d : ℝ} (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hTb : ∀ᵐ a ∂Q, |T a| ≤ b) (hXb : ∀ᵐ a ∂Q, |X a| ≤ b)
    (hYb : ∀ᵐ a ∂Q, |Y a| ≤ b) (hXY : ∀ᵐ a ∂Q, |X a - Y a| ≤ d) {k : ℕ} {A c W : ℝ} (hc : 0 ≤ c)
    (hsymm : ∫ a, X a ^ (2 * k + 2) ∂Q ≤ ∫ a, T a * X a ^ (2 * k + 1) ∂Q)
    (hcav : |∫ a, T a * Y a ^ (2 * k + 1) ∂Q| ≤
      1 / 2 * ∫ a, Y a ^ (2 * k + 2) ∂Q + A + c * ∫ a, |Y a| ^ (2 * k + 1) ∂Q)
    (hWX : ∫ a, X a ^ (2 * k) ∂Q ≤ W) (hWY : ∫ a, Y a ^ (2 * k) ∂Q ≤ W) :
    ∫ a, X a ^ (2 * k + 2) ∂Q ≤ 2 * A + ((12 * k + 8) * (b * d) + 2 * c * b) * W := by
  have hpow {f : α → ℝ} (hf : AEStronglyMeasurable f Q) (hfb : ∀ᵐ a ∂Q, |f a| ≤ b) (n : ℕ) :
      Integrable (fun a => f a ^ n) Q :=
    .of_bound (hf.pow n) (b ^ n) (hfb.mono fun a ha => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ha n)
  have hTpow {f : α → ℝ} (hf : AEStronglyMeasurable f Q) (hfb : ∀ᵐ a ∂Q, |f a| ≤ b) (n : ℕ) :
      Integrable (fun a => T a * f a ^ n) Q := (hpow hf hfb n).bdd_mul hT hTb
  have heven (x : ℝ) : 0 ≤ x ^ (2 * k) := (even_two_mul k).pow_nonneg x
  have hodd {x : ℝ} (hx : |x| ≤ b) : |x| ^ (2 * k + 1) ≤ b * x ^ (2 * k) := by
    rw [pow_succ', (even_two_mul k).pow_abs]
    exact mul_le_mul_of_nonneg_right hx (heven x)
  have hsum := (hpow hX hXb (2 * k)).add (hpow hY hYb (2 * k))
  have hsumle : ∫ a, ((fun a => X a ^ (2 * k)) + fun a => Y a ^ (2 * k)) a ∂Q ≤ 2 * W := by
    rw [integral_add' (hpow hX hXb _) (hpow hY hYb _)]
    linarith
  -- the two comparisons between `X` and `Y`
  have h1 : ∫ a, T a * X a ^ (2 * k + 1) ∂Q ≤
      ∫ a, T a * Y a ^ (2 * k + 1) ∂Q + b * ((2 * k + 1) * d) * (2 * W) := by
    refine (integral_mono_ae (hTpow hX hXb _) ((hTpow hY hYb (2 * k + 1)).add
      (hsum.const_mul (b * ((2 * k + 1) * d)))) ?_).trans ?_
    · filter_upwards [hTb, hXY] with a ha hxy
      have h := (le_abs_self _).trans (abs_mul_le_mul_of_abs_le ha
        ((abs_pow_odd_sub_pow_odd_le k (X a) (Y a)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (by positivity))
            (add_nonneg (heven _) (heven _)))))
      simp only [Pi.add_apply]
      linarith
    · rw [integral_add' (hTpow hY hYb _) (hsum.const_mul _), integral_const_mul]
      gcongr
  have h2 : ∫ a, Y a ^ (2 * k + 2) ∂Q ≤
      ∫ a, X a ^ (2 * k + 2) ∂Q + (2 * k + 2) * d * b * (2 * W) := by
    refine (integral_mono_ae (hpow hY hYb _) ((hpow hX hXb (2 * k + 2)).add
      (hsum.const_mul ((2 * k + 2) * d * b))) ?_).trans ?_
    · filter_upwards [hXb, hYb, hXY] with a hx hy hxy
      have h := (le_abs_self _).trans ((abs_pow_even_sub_pow_even_le k (Y a) (X a)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub_comm _ _).trans_le hxy)
          (by positivity)) (add_le_add (hodd hy) (hodd hx)) (by positivity) (by positivity)))
      simp only [Pi.add_apply]
      linarith
    · rw [integral_add' (hpow hX hXb _) (hsum.const_mul _), integral_const_mul]
      gcongr
  have h3 : ∫ a, |Y a| ^ (2 * k + 1) ∂Q ≤ b * W := by
    refine (integral_mono_ae (hpow (f := fun a => |Y a|) hY.norm (by simpa using hYb) _)
      ((hpow hY hYb _).const_mul b) (hYb.mono fun a ha => hodd ha)).trans ?_
    rw [integral_const_mul]
    gcongr
  have h4 := (le_abs_self _).trans hcav
  have h5 := mul_le_mul_of_nonneg_left h3 hc
  linarith

/-- **The second moment of a sum of exchangeable terms, with one term removed.** Let `T j` be
bounded by `b`, and let `X = c ∑ T j - r`. If all `T j` have the same average against `X`, then
`∫ X ^ 2 = ∫ (c |ι| T i - r) X`, and the term `i` can be removed from `X` at the cost of
`(c |ι| b + |r|) c b`. -/
theorem integral_mul_sum_sub_sq_le_of_symm {α ι : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] [Fintype ι] {T : ι → α → ℝ}
    (hT : ∀ j, AEStronglyMeasurable (T j) Q) {b c : ℝ} (hc : 0 ≤ c)
    (hTb : ∀ j, ∀ᵐ a ∂Q, |T j a| ≤ b) (r : ℝ) (i : ι)
    (hsymm : ∀ j, ∫ a, T j a * (c * ∑ l, T l a - r) ∂Q =
      ∫ a, T i a * (c * ∑ l, T l a - r) ∂Q) :
    ∫ a, (c * ∑ l, T l a - r) ^ 2 ∂Q ≤
      ∫ a, (c * Fintype.card ι * T i a - r) * (c * ∑ l, T l a - r - c * T i a) ∂Q +
        (c * Fintype.card ι * b + |r|) * (c * b) := by
  have hTi (j : ι) : Integrable (T j) Q := .of_bound (hT j) b (hTb j)
  have hX : Integrable (fun a => c * ∑ l, T l a - r) Q :=
    ((integrable_finsetSum _ fun l _ => hTi l).const_mul c).sub (integrable_const r)
  have hTX (j : ι) : Integrable (fun a => T j a * (c * ∑ l, T l a - r)) Q :=
    hX.bdd_mul (hT j) (hTb j)
  have hA : Integrable (fun a => (c * Fintype.card ι * T i a - r) *
      (c * ∑ l, T l a - r - c * T i a)) Q :=
    (hX.sub ((hTi i).const_mul c)).bdd_mul (((hT i).const_mul _).sub aestronglyMeasurable_const)
      ((hTb i).mono fun a ha => (abs_sub _ _).trans (add_le_add (abs_mul_le_mul_of_abs_le
        (abs_of_nonneg (by positivity : 0 ≤ c * Fintype.card ι)).le ha) le_rfl))
  have h : ∫ a, (c * ∑ l, T l a - r) ^ 2 ∂Q =
      ∫ a, (c * Fintype.card ι * T i a - r) * (c * ∑ l, T l a - r) ∂Q := by
    have h1 := integral_sub ((integrable_finsetSum Finset.univ fun j _ => hTX j).const_mul c)
      (hX.const_mul r)
    have h2 := integral_sub ((hTX i).const_mul (c * Fintype.card ι)) (hX.const_mul r)
    have hsum : ∑ j, ∫ a, T j a * (c * ∑ l, T l a - r) ∂Q =
        Fintype.card ι * ∫ a, T i a * (c * ∑ l, T l a - r) ∂Q := by
      rw [Finset.sum_congr rfl fun j _ => hsymm j, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hone : ∫ a, c * ∑ j, T j a * (c * ∑ l, T l a - r) ∂Q =
        ∫ a, c * Fintype.card ι * (T i a * (c * ∑ l, T l a - r)) ∂Q := by
      simp only [integral_const_mul]
      rw [integral_finsetSum _ fun j _ => hTX j, hsum, mul_assoc]
    rw [hone, ← h2] at h1
    refine Eq.trans (congrArg (integral Q) (funext fun a => ?_))
      (h1.trans (congrArg (integral Q) (funext fun a => ?_)))
    · rw [← Finset.sum_mul]
      ring
    · ring
  have h3 := integral_add hA (integrable_const ((c * Fintype.card ι * b + |r|) * (c * b)))
  rw [integral_const, probReal_univ, one_smul] at h3
  rw [h, ← h3]
  refine integral_mono_ae ?_ (hA.add (integrable_const _)) ((hTb i).mono fun a ha => ?_)
  · exact (((hTX i).const_mul (c * Fintype.card ι)).sub (hX.const_mul r)).congr
      (.of_forall fun a => by simp only [Pi.sub_apply]; ring)
  · have h4 := (le_abs_self _).trans (abs_mul_le_mul_of_abs_le
      ((abs_sub (c * Fintype.card ι * T i a) r).trans (add_le_add (abs_mul_le_mul_of_abs_le
        (abs_of_nonneg (by positivity : 0 ≤ c * Fintype.card ι)).le ha) le_rfl))
      (abs_mul_le_mul_of_abs_le (abs_of_nonneg hc).le ha))
    beta_reduce
    linarith

/-- The moment of order `m + 1` of `n⁻¹ ∑_{l ∈ S} T_l` is `|S| / n` times the average with one term
singled out, if this average is the same for all terms. -/
private theorem integral_inv_mul_sum_pow_succ_eq {α ι : Type*} [MeasurableSpace α] {Q : Measure α}
    {T : ι → α → ℝ} {n : ℝ} (hn : 0 < n) {S : Finset ι} {m : ℕ} {i : ι}
    (hint : ∀ j, Integrable (fun a => T j a * (n⁻¹ * ∑ l ∈ S, T l a) ^ m) Q)
    (hsymm : ∀ j ∈ S, ∫ a, T j a * (n⁻¹ * ∑ l ∈ S, T l a) ^ m ∂Q =
      ∫ a, T i a * (n⁻¹ * ∑ l ∈ S, T l a) ^ m ∂Q) :
    ∫ a, (n⁻¹ * ∑ l ∈ S, T l a) ^ (m + 1) ∂Q =
      S.card / n * ∫ a, T i a * (n⁻¹ * ∑ l ∈ S, T l a) ^ m ∂Q := by
  have hcard : (S.card : ℝ) * ∫ a, T i a * (n⁻¹ * ∑ l ∈ S, T l a) ^ m ∂Q =
      ∫ a, ∑ j ∈ S, T j a * (n⁻¹ * ∑ l ∈ S, T l a) ^ m ∂Q := by
    rw [integral_finsetSum _ fun j _ => hint j, Finset.sum_congr rfl hsymm, Finset.sum_const,
      nsmul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hn.ne', hcard, ← integral_mul_const]
  refine congrArg (integral Q) (funext fun a => ?_)
  have h := mul_inv_cancel_left₀ hn.ne' (∑ l ∈ S, T l a)
  rw [← Finset.sum_mul]
  generalize n⁻¹ * ∑ l ∈ S, T l a = y at h ⊢
  rw [← h]
  ring

/-- **Even moments of normalized partial sums of exchangeable variables.** Let `T i` be bounded by
`b`, and let `X_S = n⁻¹ ∑ i ∈ S, T i`. Suppose that all `i ∈ S` have the same average of `T i`
against the odd powers of `X_S`, and that the average of `T i` against an odd power of `X_S` with
`i ∉ S` is at most half of the next even moment of `X_S`, up to `A k`. If `W` satisfies the
recursion `hW`, then `∫ X_S ^ (2 k) ≤ W k` for all `S` and `k`. -/
theorem integral_inv_mul_sum_even_pow_le {α ι : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsFiniteMeasure Q] [Fintype ι] {T : ι → α → ℝ}
    (hT : ∀ i, AEStronglyMeasurable (T i) Q) {b : ℝ} (hb : 0 ≤ b)
    (hTb : ∀ i, ∀ᵐ a ∂Q, |T i a| ≤ b) {n : ℕ} (hn : Fintype.card ι ≤ n) {A W : ℕ → ℝ}
    (hsymm : ∀ k (S : Finset ι), ∀ i ∈ S, ∀ j ∈ S,
      ∫ a, T i a * ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 1) ∂Q =
        ∫ a, T j a * ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 1) ∂Q)
    (hcav : ∀ k (S : Finset ι), ∀ i ∉ S,
      |∫ a, T i a * ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 1) ∂Q| ≤
        1 / 2 * ∫ a, ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 2) ∂Q + A k)
    (hW0 : Q.real Set.univ ≤ W 0) (hWnn : ∀ k, 0 ≤ W k)
    (hW : ∀ k, 2 * A k + (12 * k + 8) * (b * (b / n)) * W k ≤ W (k + 1)) (k : ℕ) (S : Finset ι) :
    ∫ a, ((n : ℝ)⁻¹ * ∑ i ∈ S, T i a) ^ (2 * k) ∂Q ≤ W k := by
  classical
  have hcard (S : Finset ι) : S.card ≤ n := (Finset.card_le_univ S).trans hn
  have hX (S : Finset ι) : AEStronglyMeasurable (fun a => (n : ℝ)⁻¹ * ∑ i ∈ S, T i a) Q :=
    (Finset.aestronglyMeasurable_fun_sum S fun i _ => hT i).const_mul _
  have hXb (S : Finset ι) : ∀ᵐ a ∂Q, |(n : ℝ)⁻¹ * ∑ i ∈ S, T i a| ≤ b := by
    filter_upwards [ae_all_iff.2 hTb] with a ha
    exact Finset.abs_inv_natCast_mul_sum_le (hcard S) hb fun i _ => ha i
  induction k generalizing S with
  | zero => simpa using hW0
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa using hWnn (k + 1)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 ((Finset.card_pos.2 ⟨i, hi⟩).trans_le (hcard S))
    have hint (j : ι) : Integrable
        (fun a => T j a * ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 1)) Q := by
      refine .of_bound ((hT j).mul ((hX S).pow _)) (b * b ^ (2 * k + 1)) ?_
      filter_upwards [hTb j, hXb S] with a h1 h2
      exact abs_mul_le_mul_of_abs_le h1
        ((abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) h2 _))
    have hsum := integral_inv_mul_sum_pow_succ_eq hn0 hint fun j hj => hsymm k S j hj i hi
    have hle : ∫ a, ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 2) ∂Q ≤
        ∫ a, T i a * ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 1) ∂Q := by
      have h0 : 0 ≤ ∫ a, ((n : ℝ)⁻¹ * ∑ l ∈ S, T l a) ^ (2 * k + 2) ∂Q :=
        integral_nonneg fun _ => (even_two_mul (k + 1)).pow_nonneg _
      have hc : 0 < (S.card : ℝ) / n :=
        div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, hi⟩)) hn0
      exact hsum.trans_le (mul_le_of_le_one_left (nonneg_of_mul_nonneg_right (hsum ▸ h0) hc)
        ((div_le_one hn0).2 (Nat.cast_le.2 (hcard S))))
    have hdiff : ∀ᵐ a ∂Q, |(n : ℝ)⁻¹ * ∑ l ∈ S, T l a - (n : ℝ)⁻¹ * ∑ l ∈ S.erase i, T l a| ≤
        b / n := by
      filter_upwards [hTb i] with a ha
      have hsub : (n : ℝ)⁻¹ * ∑ l ∈ S, T l a - (n : ℝ)⁻¹ * ∑ l ∈ S.erase i, T l a =
          T i a / n := by
        rw [← mul_sub, ← Finset.sum_erase_add _ _ hi, add_sub_cancel_left, inv_mul_eq_div]
      rw [hsub, abs_div, abs_of_pos hn0]
      exact div_le_div_of_nonneg_right ha hn0.le
    refine (integral_even_pow_le_of_removed_term (A := A k) (hT i) (hX S) (hX (S.erase i)) hb
      (div_nonneg hb hn0.le) (hTb i) (hXb S) (hXb _) hdiff le_rfl hle ?_ (ih S)
      (ih (S.erase i))).trans ((le_of_eq (by ring)).trans (hW k))
    rw [zero_mul, add_zero]
    exact hcav k _ i (Finset.notMem_erase i S)

end MeasureTheory
