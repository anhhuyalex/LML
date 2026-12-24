/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.PowerLawSum

/-!
# Orders of the excess risk of kernel and random features ridge regression

The deterministic equivalent of the excess risk of ridge regression depends on the spectrum only
through the degrees of freedom `d₁ = ∑ s / (s + ν)`, `d₂ = ∑ (s / (s + ν))²` and two sums over the
target, evaluated at the effective regularisation `ν`. This file bounds each of these from both
sides.

The first section concerns any numbers `d₁`, `d₂` with `c d₁ ≤ d₂ ≤ (1 - c) d₁`. The second
computes the orders for the power-law spectrum `s_k = (k + 1) ^ (-α)`, `α > 1`, and target
coefficients `θ_k² = (k + 1) ^ (-(1 + 2 α r))`.

## Main results

* `Real.upsilon_mem_Icc`: the variance functional `Υ` of random features ridge regression is of the
  order `d₁ / n`.
* `Real.randomFeatures_factors_mem_Icc`: away from the interpolation peak, `1 / (1 - Υ)`,
  `Υ / (1 - Υ)` and `χ` are of the orders `1`, `d₁ / n` and `d₁ / (ν p)`.
* `Real.randomFeatures_regularization_mem_Icc`: `ν` is of the order
  `max (λ / n) (min n p) ^ (-α)`.
* `Real.exists_degreesOfFreedom_rpow_mem_Icc`: `d₁` is of the order `ν ^ (-1 / α)`, and `d₂` is a
  proportion of `d₁` bounded away from `0` and `1`.
* `Real.exists_sq_mul_tsum_signal_mem_Icc_of_lt_one`, `..._one`, `..._of_one_lt`: the target sum
  `ν² ∑ θ_k² / (s_k + ν)²` is of the order `ν ^ (2 r)`, `ν² (1 + log ν⁻¹)` or `ν²`.

## References

* H. Cui, B. Loureiro, F. Krzakala and L. Zdeborová, *Generalization error rates in kernel
  regression: the crossover from the noiseless to noisy regime*, 2021 (kernel rates).
* L. Defilippis, B. Loureiro and T. Misiakiewicz, *Dimension-free deterministic equivalents and
  scaling laws for random feature regression*, 2024 (random features rates).
* B. Loureiro, *Statistical physics of two-layer neural networks*, habilitation thesis, 2025,
  Theorems 2.3.1 and 2.3.2.
-/

@[expose] public section

open Set
open scoped Topology

namespace Real

section DegreesOfFreedom

variable {c d₁ d₂ n p : ℝ}

/-- **The variance functional is of the order `d₁ / n`.** The quantity is
`Υ = (p / n) ((d₁ / p)² + (1 - d₁ / p)² d₂ / (p - d₂))`, equation (2.15) of the thesis. -/
theorem upsilon_mem_Icc (hn : 0 < n) (hc : 0 ≤ c) (hc1 : c ≤ 1) (h₁ : 0 ≤ d₁) (hp : d₁ < p)
    (hl : c * d₁ ≤ d₂) (hu : d₂ ≤ (1 - c) * d₁) :
    p / n * ((d₁ / p) ^ 2 + (1 - d₁ / p) ^ 2 * (d₂ / (p - d₂))) ∈
      Icc (3 * c / 4 * (d₁ / n)) (d₁ / n * (1 - c * (1 - d₁ / p))) := by
  have hp0 : 0 < p := h₁.trans_lt hp
  have h₂ : 0 ≤ d₂ := (mul_nonneg hc h₁).trans hl
  have h₂₁ : d₂ ≤ d₁ := hu.trans (mul_le_of_le_one_left h₁ (by linarith))
  obtain ⟨x, rfl⟩ : ∃ x, d₁ = x * p := ⟨d₁ / p, by field_simp⟩
  have hx : x < 1 := by nlinarith
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_left h₁ hp0
  rw [mul_div_cancel_right₀ x hp0.ne']
  have hlow : c * x ≤ d₂ / (p - d₂) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left h₂ (by linarith) (sub_le_self p h₂))
    rw [le_div_iff₀ hp0]
    linarith
  have hupp : (1 - x) * (d₂ / (p - d₂)) ≤ (1 - c) * x := by
    rw [mul_div, div_le_iff₀ (by linarith)]
    calc (1 - x) * d₂ ≤ (1 - c) * (x * p) * (1 - x) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hu (by linarith)
      _ ≤ (1 - c) * x * (p - d₂) := by
          have : p * (1 - x) ≤ p - d₂ := by nlinarith
          have h := mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith : 0 ≤ 1 - c) hx0)
          linarith
  have e : x * p / n = p / n * x := by ring
  rw [e, show 3 * c / 4 * (p / n * x) = p / n * (3 * c / 4 * x) by ring, mul_assoc (p / n)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity),
    mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  · have h := mul_le_mul_of_nonneg_left hlow (sq_nonneg (1 - x))
    have h' : 3 * c / 4 * x ≤ x ^ 2 + (1 - x) ^ 2 * (c * x) := by
      nlinarith [mul_nonneg (mul_nonneg hc hx0) (sq_nonneg (x - 1 / 2)),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) hx0) hx0,
        mul_nonneg (mul_nonneg hc hx0) (mul_nonneg hx0 (sub_nonneg.2 hx.le))]
    exact h'.trans (by linarith)
  · have h := mul_le_mul_of_nonneg_left hupp (by linarith : 0 ≤ 1 - x)
    nlinarith

/-- **The factors of the deterministic equivalent away from the interpolation peak.** If
`2 d₁ ≤ max n p` then `1 / (1 - Υ)` is bounded, `Υ / (1 - Υ)` is of the order `d₁ / n`, and
`χ = ((d₁ - d₂) / ν) / (p - d₂)` is of the order `d₁ / (ν p)`. -/
theorem randomFeatures_factors_mem_Icc {ν Υ : ℝ} (hn : 0 < n) (hc : 0 < c) (hc1 : c ≤ 1)
    (h₁ : 0 ≤ d₁) (hn₁ : d₁ < n) (hp : d₁ < p) (hgap : 2 * d₁ ≤ max n p) (hl : c * d₁ ≤ d₂)
    (hu : d₂ ≤ (1 - c) * d₁) (hν : 0 < ν)
    (hΥ : Υ = p / n * ((d₁ / p) ^ 2 + (1 - d₁ / p) ^ 2 * (d₂ / (p - d₂)))) :
    (1 - Υ)⁻¹ ∈ Icc 1 (2 / c) ∧ Υ / (1 - Υ) ∈ Icc (3 * c / 4 * (d₁ / n)) (2 / c * (d₁ / n)) ∧
      (d₁ - d₂) / ν / (p - d₂) ∈ Icc (c * (d₁ / (ν * p))) (c⁻¹ * (d₁ / (ν * p))) := by
  have hp0 : 0 < p := h₁.trans_lt hp
  have h := upsilon_mem_Icc hn hc.le hc1 h₁ hp hl hu
  rw [← hΥ] at h
  have hΥ0 : 0 ≤ Υ := le_trans (by positivity) h.1
  have hx : d₁ / p ≤ 1 := (div_le_one hp0).2 hp.le
  have hdn : d₁ / n ≤ 1 := (div_le_one hn).2 hn₁.le
  have hΥd : Υ ≤ d₁ / n :=
    h.2.trans (mul_le_of_le_one_right (by positivity) (by nlinarith))
  have hgap' : Υ ≤ 1 - c / 2 := by
    rcases le_max_iff.1 hgap with h2 | h2
    · have : d₁ / n ≤ 1 / 2 := by rw [div_le_iff₀ hn]; linarith
      linarith
    · have : d₁ / p ≤ 1 / 2 := by rw [div_le_iff₀ hp0]; linarith
      have hx0 : 0 ≤ d₁ / p := div_nonneg h₁ hp0.le
      have hy : 0 ≤ 1 - c * (1 - d₁ / p) := by
        nlinarith
      exact h.2.trans ((mul_le_of_le_one_left hy hdn).trans (by nlinarith))
  have h1 : 0 < 1 - Υ := by linarith
  have hinv : (1 - Υ)⁻¹ ∈ Icc 1 (2 / c) := by
    refine ⟨(one_le_inv₀ h1).2 (by linarith), ?_⟩
    rw [show 2 / c = (c / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (by linarith)
  have h₂ : 0 ≤ d₂ := (mul_nonneg hc.le h₁).trans hl
  have hd : 0 < p - d₂ := by nlinarith
  have hcp : c * p ≤ p - d₂ := by nlinarith
  refine ⟨hinv, ⟨h.1.trans (le_div_self hΥ0 h1 (by linarith)), ?_⟩, ?_, ?_⟩
  · rw [div_eq_inv_mul]
    exact mul_le_mul hinv.2 hΥd hΥ0 (by positivity)
  · calc c * (d₁ / (ν * p)) = c * d₁ / ν / p := by field_simp
      _ ≤ (d₁ - d₂) / ν / (p - d₂) := by
          refine div_le_div₀ (div_nonneg (by nlinarith) hν.le) ?_ hd (sub_le_self p h₂)
          exact div_le_div_of_nonneg_right (by linarith) hν.le
  · calc (d₁ - d₂) / ν / (p - d₂) ≤ d₁ / ν / (c * p) :=
          div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hν.le)
            (by positivity) hcp
      _ = c⁻¹ * (d₁ / (ν * p)) := by field_simp

/-- **The order of the effective regularisation of random features ridge regression.** If
`λ = ν (n - d₁) (1 - d₁ / p)` with `d₁ < min n p` and `a ν ^ (-1 / α) ≤ d₁ ≤ b ν ^ (-1 / α)`,
then `ν` is of the order `max (λ / n) (min n p ^ (-α))`. -/
theorem randomFeatures_regularization_mem_Icc {α a b lam ν : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hn : 0 < n) (hν : 0 < ν) (h₁ : 0 ≤ d₁) (hm : d₁ < min n p)
    (hl : a * ν ^ (-α⁻¹) ≤ d₁) (hu : d₁ ≤ b * ν ^ (-α⁻¹))
    (he : lam = ν * (n - d₁) * (1 - d₁ / p)) :
    ν ∈ Icc (max (lam / n) (a ^ α * min n p ^ (-α)))
      (max (4 * lam / n) ((2 * b) ^ α * min n p ^ (-α))) := by
  have hn₁ : d₁ < n := hm.trans_le (min_le_left _ _)
  have hp : d₁ < p := hm.trans_le (min_le_right _ _)
  have hp0 : 0 < p := h₁.trans_lt hp
  have hm0 : 0 < min n p := lt_min hn hp0
  have hx : d₁ / p < 1 := (div_lt_one hp0).2 hp
  have hx0 : 0 ≤ d₁ / p := by positivity
  have hb : 0 < b := pos_of_mul_pos_left ((mul_pos ha (rpow_pos_of_pos hν _)).trans_le
    (hl.trans hu)) (rpow_nonneg hν.le _)
  have hpow : ∀ k : ℝ, 0 < k → (k * ν ^ (-α⁻¹)) ^ α = k ^ α / ν := fun k hk => by
    rw [mul_rpow hk.le (rpow_nonneg hν.le _), ← rpow_mul hν.le, neg_mul,
      inv_mul_cancel₀ hα.ne', rpow_neg_one, div_eq_mul_inv]
  refine ⟨max_le ?_ ?_, ?_⟩
  · rw [div_le_iff₀ hn, he, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right (by linarith) (by linarith)).trans (by linarith)) hν.le
  · have h := rpow_le_rpow (by positivity) (hl.trans hm.le) hα.le
    rw [hpow a ha, div_le_iff₀ hν] at h
    rw [rpow_neg hm0.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hm0 _), mul_comm]
    exact h
  · rcases le_or_gt (2 * d₁) (min n p) with h2 | h2
    · refine le_max_of_le_left ?_
      have h2n : 2 * d₁ ≤ n := h2.trans (min_le_left _ _)
      have h2p : d₁ / p ≤ 1 / 2 := by
        rw [div_le_iff₀ hp0]; linarith [h2.trans (min_le_right n p)]
      have : n / 2 * (1 / 2) ≤ (n - d₁) * (1 - d₁ / p) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      rw [le_div_iff₀ hn, he]
      nlinarith [mul_le_mul_of_nonneg_left this hν.le]
    · refine le_max_of_le_right ?_
      have h : min n p ≤ 2 * b * ν ^ (-α⁻¹) := by linarith
      have h' := rpow_le_rpow hm0.le h hα.le
      rw [hpow _ (by positivity), le_div_iff₀ hν] at h'
      rw [rpow_neg hm0.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hm0 _), mul_comm]
      exact h'

end DegreesOfFreedom

section PowerLaw

variable {α r ν : ℝ}

private theorem summable_one_add_mul_rpow (hα : 0 < α) (hν : 0 < ν) {a b : ℝ}
    (h : 1 < a + α * b) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-a) / (1 + ν * ((k : ℝ) + 1) ^ α) ^ b :=
  (summable_rpow_neg_div_one_add_mul_rpow_iff hα.le hν).2 h

private theorem spectrum_div_add (hν : 0 ≤ ν) (k : ℕ) :
    ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν) = (1 + ν * ((k : ℝ) + 1) ^ α)⁻¹ := by
  have h := rpow_neg_div_rpow_neg_add_rpow (x := (k : ℝ) + 1) (by positivity) hν α α 1
  simpa using h

/-- The sums `d₁`, `d₂` and `d₁ - d₂` of the power-law spectrum as rescaled power-law sums. -/
private theorem degreesOfFreedom_rpow_eq (hα : 1 < α) (hν : 0 < ν) :
    (∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν) =
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(0 : ℝ)) / (1 + ν * ((k : ℝ) + 1) ^ α) ^ (1 : ℝ)) ∧
    (∑' k : ℕ, (((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)) ^ 2 =
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(0 : ℝ)) / (1 + ν * ((k : ℝ) + 1) ^ α) ^ (2 : ℝ)) ∧
    (∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)) -
        ∑' k : ℕ, (((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)) ^ 2 =
      ν * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(-α)) / (1 + ν * ((k : ℝ) + 1) ^ α) ^ (2 : ℝ) := by
  have hα0 : 0 < α := by linarith
  have e1 : ∀ k : ℕ, ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν) =
      ((k : ℝ) + 1) ^ (-(0 : ℝ)) / (1 + ν * ((k : ℝ) + 1) ^ α) ^ (1 : ℝ) := fun k => by
    rw [spectrum_div_add hν.le, neg_zero, rpow_zero, rpow_one, one_div]
  have e2 : ∀ k : ℕ, (((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)) ^ 2 =
      ((k : ℝ) + 1) ^ (-(0 : ℝ)) / (1 + ν * ((k : ℝ) + 1) ^ α) ^ (2 : ℝ) := fun k => by
    rw [spectrum_div_add hν.le, neg_zero, rpow_zero, rpow_two, inv_pow, one_div]
  refine ⟨tsum_congr e1, tsum_congr e2, ?_⟩
  have s1 := summable_one_add_mul_rpow hα0 hν (a := 0) (b := 1) (by linarith)
  have s2 := summable_one_add_mul_rpow hα0 hν (a := 0) (b := 2) (by linarith)
  rw [tsum_congr e1, tsum_congr e2, ← s1.tsum_sub s2, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : 0 < 1 + ν * ((k : ℝ) + 1) ^ α := by positivity
  rw [neg_zero, rpow_zero, rpow_one, rpow_two, neg_neg]
  field_simp
  ring

/-- **The degrees of freedom of a power-law spectrum.** For `s_k = (k + 1) ^ (-α)` with `α > 1` and
`0 < ν ≤ 1`, `d₁ = ∑ s_k / (s_k + ν)` is of the order `ν ^ (-1 / α)`, and
`d₂ = ∑ (s_k / (s_k + ν))²` satisfies `c d₁ ≤ d₂ ≤ (1 - c) d₁`. -/
theorem exists_degreesOfFreedom_rpow_mem_Icc (hα : 1 < α) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1,
      let d₁ := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)
      let d₂ := ∑' k : ℕ, (((k : ℝ) + 1) ^ (-α) / (((k : ℝ) + 1) ^ (-α) + ν)) ^ 2
      d₁ ∈ Icc (c * ν ^ (-α⁻¹)) (C * ν ^ (-α⁻¹)) ∧ d₂ ∈ Icc (c * d₁) ((1 - c) * d₁) := by
  have hα0 : 0 < α := by linarith
  obtain ⟨a, A, ha, hA, h1⟩ :=
    exists_tsum_rpow_div_mem_Icc_of_lt_one (a := 0) (b := 1) hα0 one_pos (by linarith)
  obtain ⟨b, _, hb, _, h2⟩ :=
    exists_tsum_rpow_div_mem_Icc_of_lt_one (a := 0) (b := 2) hα0 one_pos (by linarith)
  obtain ⟨e, _, he, _, h3⟩ :=
    exists_tsum_rpow_div_mem_Icc_of_lt_one (a := -α) (b := 2) hα0 (by linarith) (by linarith)
  obtain ⟨c, hc, hc1, hca, hcb, hce⟩ :
      ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ a ∧ c ≤ b / A ∧ c ≤ e / A :=
    ⟨min (min a 1) (min (b / A) (e / A)),
      lt_min (lt_min ha one_pos) (lt_min (div_pos hb hA) (div_pos he hA)),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨c, A, hc, hc1, hA, fun ν hν => ?_⟩
  intro d₁ d₂
  obtain ⟨q1, q2, q3⟩ := degreesOfFreedom_rpow_eq hα hν.1
  have hx : 0 ≤ ν ^ (-α⁻¹) := rpow_nonneg hν.1.le _
  have hd₁ : d₁ ∈ Icc (a * ν ^ (-α⁻¹)) (A * ν ^ (-α⁻¹)) := by
    have h := h1 ν hν
    rwa [← q1, show (0 - 1) / α = -α⁻¹ by ring] at h
  have hd₂ : b * ν ^ (-α⁻¹) ≤ d₂ := by
    have h := (h2 ν hν).1
    rwa [← q2, show (0 - 1) / α = -α⁻¹ by ring] at h
  have hdiff : e * ν ^ (-α⁻¹) ≤ d₁ - d₂ := by
    have h := mul_le_mul_of_nonneg_left (h3 ν hν).1 hν.1.le
    rw [← q3, mul_left_comm] at h
    refine le_of_eq_of_le ?_ h
    nth_rewrite 2 [← rpow_one ν]
    rw [← rpow_add hν.1]
    congr 2
    field_simp
    ring
  have hfrac : ∀ k : ℝ, 0 ≤ k → ∀ c ≤ k / A, c * d₁ ≤ k * ν ^ (-α⁻¹) := fun k hk c hc => by
    have h0 : 0 ≤ d₁ := le_trans (mul_nonneg ha.le hx) hd₁.1
    refine (mul_le_mul_of_nonneg_right hc h0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hA, mul_assoc, mul_comm (ν ^ (-α⁻¹))]
    exact mul_le_mul_of_nonneg_left hd₁.2 hk
  refine ⟨⟨le_trans ?_ hd₁.1, hd₁.2⟩, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hca hx
  · exact (hfrac b hb.le c hcb).trans hd₂
  · have := (hfrac e he.le c hce).trans hdiff
    linarith

/-- The target sum as a rescaled power-law sum. -/
private theorem tsum_signal_eq (hν : 0 ≤ ν) :
    ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * r)) / (((k : ℝ) + 1) ^ (-α) + ν) ^ 2 =
      ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * (r - 1))) /
        (1 + ν * ((k : ℝ) + 1) ^ α) ^ (2 : ℝ) := by
  refine tsum_congr fun k => ?_
  have h := rpow_neg_div_rpow_neg_add_rpow (x := (k : ℝ) + 1) (by positivity) hν
    (1 + 2 * α * r) α 2
  rw [rpow_two (_ + ν)] at h
  rw [h, show 1 + 2 * α * r - α * 2 = 1 + 2 * α * (r - 1) by ring]

/-- **The target sum for a rough target.** For `0 < r < 1`, `ν² ∑ θ_k² / (s_k + ν)²` is of the order
`ν ^ (2 r)`. -/
theorem exists_sq_mul_tsum_signal_mem_Icc_of_lt_one (hα : 0 < α) (hr : 0 < r) (hr1 : r < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1,
      ν ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * r)) / (((k : ℝ) + 1) ^ (-α) + ν) ^ 2 ∈
        Icc (c * ν ^ (2 * r)) (C * ν ^ (2 * r)) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_tsum_rpow_div_mem_Icc_of_lt_one
    (a := 1 + 2 * α * (r - 1)) (b := 2) hα (by nlinarith) (by nlinarith [mul_pos hα hr])
  refine ⟨c, C, hc, hC, fun ν hν => ?_⟩
  have e : ν ^ (2 * r) = ν ^ 2 * ν ^ ((1 + 2 * α * (r - 1) - 1) / α) := by
    rw [← rpow_natCast ν 2, ← rpow_add hν.1]
    congr 1
    push_cast
    field_simp
    ring
  rw [tsum_signal_eq hν.1.le, e, mul_left_comm c, mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left (h ν hν).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left (h ν hν).2 (sq_nonneg _)⟩

/-- **The target sum at the saturation point.** For `r = 1`, `ν² ∑ θ_k² / (s_k + ν)²` is of the
order `ν² (1 + log ν⁻¹)`: there is a logarithm which the published rate theorem omits. -/
theorem exists_sq_mul_tsum_signal_mem_Icc_one (hα : 0 < α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1,
      ν ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * 1)) / (((k : ℝ) + 1) ^ (-α) + ν) ^ 2 ∈
        Icc (c * (ν ^ 2 * (1 + log ν⁻¹))) (C * (ν ^ 2 * (1 + log ν⁻¹))) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_tsum_inv_div_mem_Icc (α := α) (b := 2) hα two_pos
  refine ⟨c, C, hc, hC, fun ν hν => ?_⟩
  have e : ∀ k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * (1 - 1))) = ((k : ℝ) + 1)⁻¹ := fun k => by
    rw [sub_self, mul_zero, add_zero, rpow_neg_one]
  rw [tsum_signal_eq hν.1.le, tsum_congr fun k => by rw [e k], mul_left_comm c, mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left (h ν hν).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left (h ν hν).2 (sq_nonneg _)⟩

/-- **The target sum for a smooth target.** For `r > 1`, `ν² ∑ θ_k² / (s_k + ν)²` is of the order
`ν²`: the rate saturates. -/
theorem exists_sq_mul_tsum_signal_mem_Icc_of_one_lt (hα : 0 < α) (hr : 1 < r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ν ∈ Ioc (0 : ℝ) 1,
      ν ^ 2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + 2 * α * r)) / (((k : ℝ) + 1) ^ (-α) + ν) ^ 2 ∈
        Icc (c * ν ^ 2) (C * ν ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_tsum_rpow_div_mem_Icc_of_one_lt
    (a := 1 + 2 * α * (r - 1)) (b := 2) hα (by nlinarith) (by nlinarith)
  refine ⟨c, C, hc, hC, fun ν hν => ?_⟩
  rw [tsum_signal_eq hν.1.le, mul_comm c, mul_comm C]
  exact ⟨mul_le_mul_of_nonneg_left (h ν hν).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left (h ν hν).2 (sq_nonneg _)⟩

end PowerLaw

end Real
