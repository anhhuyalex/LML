/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ProdAddSumInv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Optimal architectures for the replica learning curves of linear networks

J. A. Zavatone-Veth, W. L. Tong and C. Pehlevan, *Contrasting random and learned features in deep
Bayesian linear regression* (2022), Chapter 11 and Appendix F.6 of Zavatone-Veth's thesis, predict
by the replica method the generalization error of deep linear random feature (RF) and fully
trained (NN) models. The predictions are not proved here; the statements are about the resulting
formulas. With `s = σ̃²` the effective prior variance, `α` the load, `γ l` the widths and
`ψ l = (γ l - α) / γ l`, the excess error of the RF model over linear regression, divided by
`1 - α + η²`, is `s (∏ ψ l - 1) + ∑ ((ψ l)⁻¹ - 1)`, and for a two layer NN model it is `w - s`
with `w` the nonnegative root of `w² = s (ψ w + 1 - ψ)`.

## Main results

* `LinearRegression.le_rfExcess`, `LinearRegression.rfExcess_eq_iff`: for `1 < s` the global
  minimum over all widths is attained exactly at equal widths (F.271)-(F.277); the thesis shows
  that this point is a local minimum.
* `LinearRegression.rfExcess_nonneg`: for `s ≤ 1` no finite widths beat linear regression.
* `LinearRegression.rfOptimum_succ_le`: the optimal error decreases with depth.
* `LinearRegression.rfExcess_depth_min`: the optimal depth at equal widths (11.26).
* `LinearRegression.nnRoot_lt_of_one_lt`, `LinearRegression.nnRoot_lt_of_lt_one`: the effect of
  width in the two layer NN model (F.299).
* `LinearRegression.nnExcess_lt_rfExcess`: training all layers helps (F.6.4).
* `LinearRegression.strictMonoOn_bottleneckError`,
  `LinearRegression.strictAntiOn_bottleneckError`: the bottleneck regime of F.6.1.
-/

public section

open Finset Set Real

namespace LinearRegression

variable {ι : Type*} [Fintype ι] {α s : ℝ} {γ : ι → ℝ}

private lemma sum_div_sub_eq (hγ : ∀ l, α < γ l) :
    s * (∏ l, (γ l - α) / γ l - 1) + ∑ l, α / (γ l - α)
      = s * ∏ l, (γ l - α) / γ l + ∑ l, ((γ l - α) / γ l)⁻¹ - s - Fintype.card ι := by
  have h : ∀ l, α / (γ l - α) = ((γ l - α) / γ l)⁻¹ - 1 := fun l => by
    have h1 : γ l - α ≠ 0 := (sub_pos.2 (hγ l)).ne'
    rw [inv_div, div_sub_one h1, sub_sub_cancel]
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **The best random feature widths** ((F.277) of the thesis, as a global bound): no finite
widths give an excess error below `(L + 1) s^(1/(L+1)) - s - L`. -/
theorem le_rfExcess (hα : 0 < α) (hs : 0 ≤ s) (hγ : ∀ l, α < γ l) :
    (Fintype.card ι + 1) * s ^ ((Fintype.card ι + 1 : ℝ)⁻¹) - s - Fintype.card ι
      ≤ s * (∏ l, (γ l - α) / γ l - 1) + ∑ l, α / (γ l - α) := by
  rw [sum_div_sub_eq hγ]
  have h := card_add_one_mul_rpow_le_mul_prod_add_sum_inv (t := univ)
    (x := fun l => (γ l - α) / γ l) hs
    fun l _ => div_pos (sub_pos.2 (hγ l)) (hα.trans (hγ l))
  rw [card_univ] at h
  linarith

/-- **The optimal widths** ((F.271)-(F.273) of the thesis): for `1 < s` the bound of `le_rfExcess`
is attained exactly when every width is `α t / (t - 1)` with `t = s^(1/(L+1))`. -/
theorem rfExcess_eq_iff (hα : 0 < α) (hs : 1 < s) (hγ : ∀ l, α < γ l) :
    s * (∏ l, (γ l - α) / γ l - 1) + ∑ l, α / (γ l - α)
        = (Fintype.card ι + 1) * s ^ ((Fintype.card ι + 1 : ℝ)⁻¹) - s - Fintype.card ι
      ↔ ∀ l, γ l = α * s ^ ((Fintype.card ι + 1 : ℝ)⁻¹)
          / (s ^ ((Fintype.card ι + 1 : ℝ)⁻¹) - 1) := by
  have ht : 1 < s ^ ((Fintype.card ι + 1 : ℝ)⁻¹) := one_lt_rpow hs (by positivity)
  have h := mul_prod_add_sum_inv_eq_iff (t := univ) (x := fun l => (γ l - α) / γ l)
    (zero_lt_one.trans hs) fun l _ => div_pos (sub_pos.2 (hγ l)) (hα.trans (hγ l))
  rw [card_univ] at h
  rw [sum_div_sub_eq hγ, sub_left_inj, sub_left_inj, h]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun l => ?_
  have hγ0 : γ l ≠ 0 := (hα.trans (hγ l)).ne'
  have ht0 : s ^ ((Fintype.card ι + 1 : ℝ)⁻¹) ≠ 0 := (zero_lt_one.trans ht).ne'
  rw [eq_div_iff (sub_pos.2 ht).ne', div_eq_iff hγ0, ← mul_right_inj' ht0,
    mul_inv_cancel_left₀ ht0]
  constructor <;> intro h <;> linear_combination h

/-- For `s ≤ 1` every finite width random feature model is no better than linear regression. -/
theorem rfExcess_nonneg (hα : 0 < α) (hs : s ≤ 1) (hγ : ∀ l, α < γ l) :
    0 ≤ s * (∏ l, (γ l - α) / γ l - 1) + ∑ l, α / (γ l - α) := by
  rw [sum_div_sub_eq hγ]
  have h := add_card_le_mul_prod_add_sum_inv (t := univ) (x := fun l => (γ l - α) / γ l) hs
    (fun l _ => div_pos (sub_pos.2 (hγ l)) (hα.trans (hγ l)))
    fun l _ => (div_le_one (hα.trans (hγ l))).2 (by linarith)
  rw [card_univ] at h
  linarith

/-- **The optimal error decreases with depth**: one more layer of infinite width reproduces the
optimum at depth `L`, which is therefore at least the optimum at depth `L + 1`. -/
theorem rfOptimum_succ_le (hs : 0 < s) (L : ℕ) :
    (L + 2) * s ^ ((L + 2 : ℝ)⁻¹) - (L + 1) ≤ (L + 1) * s ^ ((L + 1 : ℝ)⁻¹) - L := by
  set t := s ^ ((L + 1 : ℝ)⁻¹) with ht
  have ht0 : 0 < t := rpow_pos_of_pos hs _
  have htn : t ^ (L + 1) = s := by
    rw [ht, ← rpow_natCast, ← rpow_mul hs.le]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), rpow_one]
  have h := card_add_one_mul_rpow_le_mul_prod_add_sum_inv (t := range (L + 1))
    (x := fun i => if i < L then t⁻¹ else 1) hs.le fun i _ => by
      split_ifs <;> positivity
  have hlt : ∀ i ∈ range L, (if i < L then t⁻¹ else 1) = t⁻¹ := fun i hi =>
    ite_eq_left (mem_range.1 hi)
  rw [card_range, prod_range_succ, sum_range_succ, prod_congr rfl hlt,
    sum_congr rfl fun i hi => by rw [hlt i hi, inv_inv], prod_const, sum_const, card_range,
    ite_eq_right (lt_irrefl L), nsmul_eq_mul, mul_one, inv_one] at h
  have hst : s * t⁻¹ ^ L = t := by
    rw [← htn, pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht0.ne'), mul_one]
  rw [hst] at h
  push_cast at h
  rw [show (L : ℝ) + 1 + 1 = L + 2 by ring] at h
  linarith

/-- **The optimal depth** ((11.26) of the thesis): at equal widths the excess error
`s (ψ^ℓ - 1) + ℓ (ψ⁻¹ - 1)` is minimal at any `m` with `s ψ^(m+1) ≤ 1` and either `m = 0` or
`1 ≤ s ψ^m`, that is at `m = ⌊log s / log ψ⁻¹⌋` when this is nonnegative. -/
theorem rfExcess_depth_min {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hs : 0 ≤ s) {m : ℕ}
    (hup : s * ψ ^ (m + 1) ≤ 1) (hdown : m = 0 ∨ 1 ≤ s * ψ ^ m) (n : ℕ) :
    s * (ψ ^ m - 1) + m * (ψ⁻¹ - 1) ≤ s * (ψ ^ n - 1) + n * (ψ⁻¹ - 1) := by
  set g : ℕ → ℝ := fun k => s * (ψ ^ k - 1) + k * (ψ⁻¹ - 1) with hg
  have hinv : 0 ≤ ψ⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ hψ).2 hψ1)
  have hstep : ∀ k, g (k + 1) - g k = (ψ⁻¹ - 1) * (1 - s * ψ ^ (k + 1)) := fun k => by
    have h : ψ⁻¹ * ψ ^ (k + 1) = ψ ^ k := by rw [pow_succ', inv_mul_cancel_left₀ hψ.ne']
    simp only [hg, Nat.cast_add, Nat.cast_one]
    linear_combination s * h
  change g m ≤ g n
  rcases le_total m n with hmn | hnm
  · refine Nat.le_induction le_rfl (fun k hk ih => ih.trans (sub_nonneg.1 ?_)) n hmn
    rw [hstep]
    refine mul_nonneg hinv (sub_nonneg.2 (le_trans ?_ hup))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hψ.le hψ1 (by omega)) hs
  · rcases hdown with rfl | hdown
    · rw [Nat.le_zero.1 hnm]
    refine Nat.decreasingInduction (motive := fun k _ => g m ≤ g k)
      (fun k hk ih => ih.trans (sub_nonpos.1 ?_)) le_rfl hnm
    rw [hstep]
    refine mul_nonpos_of_nonneg_of_nonpos hinv (sub_nonpos.2 (hdown.trans ?_))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hψ.le hψ1 (by omega)) hs

/-- A nonnegative number where `x² - s ψ x - s (1 - ψ)` is negative lies below its positive
root. -/
private lemma lt_nnRoot {ψ x w : ℝ} (hs : 0 ≤ s) (hψ : ψ ≤ 1) (hx : 0 ≤ x) (hw : 0 < w)
    (hroot : w ^ 2 = s * (ψ * w + 1 - ψ)) (hneg : x ^ 2 < s * (ψ * x + 1 - ψ)) : x < w := by
  have hsw : s * ψ ≤ w := le_of_mul_le_mul_right
    (by nlinarith [mul_nonneg hs (sub_nonneg.2 hψ)]) hw
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg hx (sub_nonneg.2 hsw))]

/-- **Wider is worse for `1 < s`** ((F.299) of the thesis): the root of the two layer NN model
increases with `ψ`, hence with the width. -/
theorem nnRoot_lt_of_one_lt {ψ ψ' w w' : ℝ} (hs : 1 < s) (hψ : ψ < ψ') (hψ1 : ψ' ≤ 1)
    (hw : 0 < w) (hw' : 0 < w') (h : w ^ 2 = s * (ψ * w + 1 - ψ))
    (h' : w' ^ 2 = s * (ψ' * w' + 1 - ψ')) : w < w' := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have h1 : 1 < w := lt_nnRoot hs0 (hψ.le.trans hψ1) zero_le_one hw h (by linarith)
  refine lt_nnRoot hs0 hψ1 hw.le hw' h' ?_
  nlinarith [mul_pos (mul_pos (zero_lt_one.trans hs) (sub_pos.2 hψ)) (sub_pos.2 h1)]

/-- **Wider is better for `s < 1`** ((F.299) of the thesis). -/
theorem nnRoot_lt_of_lt_one {ψ ψ' w w' : ℝ} (hs0 : 0 < s) (hs : s < 1) (hψ : ψ < ψ')
    (hψ1 : ψ' ≤ 1) (hw : 0 < w) (hw' : 0 < w') (h : w ^ 2 = s * (ψ * w + 1 - ψ))
    (h' : w' ^ 2 = s * (ψ' * w' + 1 - ψ')) : w' < w := by
  have hsψ : s * ψ' < 1 := (mul_le_of_le_one_right hs0.le hψ1).trans_lt hs
  have h1 : w' < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : 0 ≤ w' + 1 - s * ψ')]
  refine lt_nnRoot hs0.le (hψ.le.trans hψ1) hw'.le hw h ?_
  nlinarith [mul_pos (mul_pos hs0 (sub_pos.2 hψ)) (sub_pos.2 h1)]

/-- **Training all layers helps** (F.6.4 of the thesis): at any finite width the excess error
`w - s` of the NN model is strictly below that of the RF model. (F.300) is printed with
`1 - 1 / ψ` in place of `1 / ψ - 1`. -/
theorem nnExcess_lt_rfExcess {ψ w : ℝ} (hs : 0 ≤ s) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (h : w ^ 2 = s * (ψ * w + 1 - ψ)) : w - s < s * (ψ - 1) + (ψ⁻¹ - 1) := by
  set v := s * ψ + (ψ⁻¹ - 1) with hv
  have hinv : 0 < ψ⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hψ).2 hψ1)
  have hsψ : 0 ≤ s * ψ := mul_nonneg hs hψ.le
  have hv0 : 0 < v := add_pos_of_nonneg_of_pos hsψ hinv
  have hkey : v ^ 2 - s * (ψ * v + 1 - ψ) = (ψ⁻¹ - 1) ^ 2 := by
    have hψψ : ψ * ψ⁻¹ = 1 := mul_inv_cancel₀ hψ.ne'
    rw [hv]
    linear_combination s * hψψ
  have hwv : w < v := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : 0 ≤ w + v - s * ψ), pow_pos hinv 2]
  linarith

/-- The derivative of the bottleneck error has the sign of `α (1 - α + η²)`. -/
private lemma bottleneckError_sub {α ηsq a b : ℝ} (ha : a < α) (hb : b < α) :
    (α * (1 - b) + b * ηsq) / (α - b) - (α * (1 - a) + a * ηsq) / (α - a)
      = α * (1 - α + ηsq) * (b - a) / ((α - a) * (α - b)) := by
  have ha' : α - a ≠ 0 := (sub_pos.2 ha).ne'
  have hb' : α - b ≠ 0 := (sub_pos.2 hb).ne'
  field_simp
  ring

/-- **The bottleneck regime** (F.6.1 of the thesis): for `α - 1 < η²` the error
`(α (1 - g) + g η²) / (α - g)` increases with the smallest width `g < α`. -/
theorem strictMonoOn_bottleneckError {α ηsq : ℝ} (hα : 0 < α) (h : α - 1 < ηsq) :
    StrictMonoOn (fun g => (α * (1 - g) + g * ηsq) / (α - g)) (Iio α) := fun a ha b hb hab => by
  rw [← sub_pos, bottleneckError_sub ha hb]
  exact div_pos (mul_pos (mul_pos hα (by linarith)) (sub_pos.2 hab))
    (mul_pos (sub_pos.2 ha) (sub_pos.2 hb))

/-- For `η² < α - 1` the bottleneck error decreases with the width. The thesis states this for
all `α > 1`, which needs this bound on the noise. -/
theorem strictAntiOn_bottleneckError {α ηsq : ℝ} (hα : 0 < α) (h : ηsq < α - 1) :
    StrictAntiOn (fun g => (α * (1 - g) + g * ηsq) / (α - g)) (Iio α) := fun a ha b hb hab => by
  rw [← sub_neg, bottleneckError_sub ha hb]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith))
    (sub_pos.2 hab)) (mul_pos (sub_pos.2 ha) (sub_pos.2 hb))

end LinearRegression
