/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicProjector

/-!
# The limit of the projector off anisotropic Gaussian features

The finite-size bound `integral_sq_projector_quadForm_sub_le` vanishes in the proportional limit
`r / d → ρ < 1`, which gives `uᵀ (1 - P) u → ∑ᵢ uᵢ² κ / (sᵢ + κ)` in probability for bounded `u`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_projector_quadForm_deviation`: the limit.
* `LinearRegression.DoubleDescent.tendsto_measure_trace_inv_anisotropicGram_deviation`: the
  deterministic equivalent of `tr (Fᵀ F)⁻¹`.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  equations (12.22) and (12.23), derived there by the replica method. The proof here is not in the
  thesis.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "μ[" r "]" => Measure.pi fun _ : Fin r => gaussianReal 0 1

local notation "γ[" d ", " r "]" => Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin r =>
  gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

/-- The projector off the span of the features. -/
local notation "𝐐[" s ", " G "]" => (1 - gramProjector 𝐅[s, G])

/-- The rows of `G` other than `i`. -/
local notation "𝐆[" G ", " i "]" => fun k => G (Fin.succAbove i k)

/-- The Gram matrix of the features without row `i`. -/
local notation "𝐍[" s ", " W ", " i "]" =>
  ((𝐅[fun k => s (Fin.succAbove i k), W])ᵀ * 𝐅[fun k => s (Fin.succAbove i k), W])

/-- The distance of a diagonal entry from its value given by the full Gram matrix. -/
local notation "δ[" s ", " G ", " i "]" =>
  |𝐐[s, G] i i - (1 + s i * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹))⁻¹|

/-- If `d → ∞`, `r ≤ d` and `r / d → ρ < 1`, then the gap `√d - √r` diverges and `d / (√d - √r)²`
converges. -/
private lemma tendsto_sqrt_sub_sqrt {d r : ℕ → ℕ} {ρ : ℝ} (hρ1 : ρ < 1)
    (hr : ∀ᶠ k in atTop, r k < d k)
    (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => √(d k : ℝ) - √(r k : ℝ)) atTop atTop ∧
      Tendsto (fun k => (d k : ℝ) / (√(d k : ℝ) - √(r k : ℝ)) ^ 2) atTop
        (𝓝 (((1 - √ρ) ^ 2)⁻¹)) := by
  have h1 : Tendsto (fun k => 1 - √((r k : ℝ) / (d k : ℝ))) atTop (𝓝 (1 - √ρ)) :=
    tendsto_const_nhds.sub hratio.sqrt
  have h2 : 0 < 1 - √ρ := by
    have := (Real.sqrt_lt_sqrt_iff_of_pos one_pos).2 hρ1
    rw [Real.sqrt_one] at this
    linarith
  have hd0 : ∀ᶠ k in atTop, (0 : ℝ) < d k :=
    hr.mono fun k hk => Nat.cast_pos.2 ((Nat.zero_le _).trans_lt hk)
  have e : ∀ᶠ k in atTop,
      √(d k : ℝ) * (1 - √((r k : ℝ) / (d k : ℝ))) = √(d k : ℝ) - √(r k : ℝ) := by
    filter_upwards [hd0] with k hk
    rw [mul_sub, mul_one, Real.sqrt_div (Nat.cast_nonneg _),
      mul_div_cancel₀ _ (Real.sqrt_pos.2 hk).ne']
  refine ⟨?_, ?_⟩
  · exact ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hd)).atTop_mul_pos h2 h1).congr' e
  · refine ((h1.pow 2).inv₀ (pow_ne_zero 2 h2.ne')).congr' ?_
    filter_upwards [e, hd0] with k hk hk0
    rw [← hk, mul_pow, Real.sq_sqrt hk0.le, div_mul_cancel_left₀ hk0.ne']

/-- The error bound of `integral_sq_projector_quadForm_sub_le` is eventually small. -/
private lemma eventually_projector_error_le {d r : ℕ → ℕ} {ρ s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hs0 : 0 < s0) (hr : ∀ᶠ k in atTop, r k < d k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) {K η : ℝ}
    (hη : 0 < η) {D c p : ℕ → ℝ} (hD : ∀ k, D k = √(d k : ℝ) - √(r k : ℝ))
    (hc : ∀ k, c k = s0 * (D k / 2) ^ 2) (hp : ∀ k, p k = 2 * Real.exp (-D k ^ 2 / 8)) :
    ∀ᶠ k in atTop, 2 * (K * (η + s1 / c k + 2 * s1 ^ 2 * r k / (c k ^ 2 * η ^ 2) + p k)) +
      4 * (s1 / c k + p k) ≤ 2 * K * η + η := by
  obtain ⟨hDtop, hdD⟩ := tendsto_sqrt_sub_sqrt hρ1 hr hd hratio
  simp only [← hD] at hDtop hdD
  have hD2 : Tendsto (fun k => D k ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hDtop
  have hctop : Tendsto c atTop atTop := by
    have h : Tendsto (fun k => s0 / 4 * D k ^ 2) atTop atTop :=
      hD2.const_mul_atTop (by positivity)
    exact h.congr fun k => by rw [hc]; ring
  have hinv : Tendsto (fun k => (c k)⁻¹) atTop (𝓝 0) := hctop.inv_tendsto_atTop
  have hp0 : Tendsto p atTop (𝓝 0) := by
    have h : Tendsto (fun k => D k ^ 2 / 8) atTop atTop := hD2.atTop_div_const (by norm_num)
    have h' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2
    rw [mul_zero] at h'
    exact h'.congr fun k => by rw [hp, neg_div, Function.comp_apply]
  have hrc : Tendsto (fun k => (r k : ℝ) * ((c k)⁻¹) ^ 2) atTop (𝓝 0) := by
    -- `r / c² ≤ d / c² = (d / D²) · 16 / (s0² D²)`
    have h3 := (hdD.mul hD2.inv_tendsto_atTop).const_mul (16 / s0 ^ 2)
    rw [mul_zero, mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h3
    filter_upwards [hr] with k hk
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk.le) (sq_nonneg _)).trans_eq ?_
    rw [hc]
    simp only [Pi.inv_apply]
    ring
  have hT := (((((tendsto_const_nhds (x := η)).add (hinv.const_mul s1)).add
    (hrc.const_mul (2 * s1 ^ 2 / η ^ 2))).add hp0).const_mul K).const_mul 2 |>.add
    (((hinv.const_mul s1).add hp0).const_mul 4)
  have hlim : 2 * (K * (η + s1 * 0 + 2 * s1 ^ 2 / η ^ 2 * 0 + 0)) + 4 * (s1 * 0 + 0) <
      2 * K * η + η := by
    rw [mul_zero, mul_zero, add_zero, add_zero]
    rw [add_zero]
    linarith
  filter_upwards [hT.eventually_le_const hlim] with k hk
  refine le_of_eq_of_le ?_ hk
  ring

/-- `integral_sq_projector_quadForm_sub_le` with the dimension written as `n`. -/
private lemma integral_sq_projector_quadForm_sub_le_of_lt {n r : ℕ} {s : Fin n → ℝ}
    {s0 s1 κ c p : ℝ} (hr : 0 < r) (hrn : r < n - 1) (hs0 : 0 < s0)
    (hs : ∀ k, s k ∈ Set.Icc s0 s1) (hκ0 : 0 < κ) (hκ : ∑ k, s k / (s k + κ) = r)
    (hc : c = s0 * ((√((n - 1 : ℕ) : ℝ) - √(r : ℝ)) / 2) ^ 2)
    (hp : p = 2 * Real.exp (-(√((n - 1 : ℕ) : ℝ) - √(r : ℝ)) ^ 2 / 8)) (u : Fin n → ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∫ G, (u ⬝ᵥ (𝐐[s, G] *ᵥ u) - ∑ i, u i ^ 2 * (κ / (s i + κ))) ^ 2 ∂γ[n, r] ≤
      (u ⬝ᵥ u) ^ 2 * (2 * ((1 + (s1 / s0) ^ 3) *
        (η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) + p)) + 4 * (s1 / c + p)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hrn hc hp
  exact integral_sq_projector_quadForm_sub_le hr hrn hs0 hs hκ0 hκ hc hp u hη

/-- If `r / d → ρ < 1` and `d → ∞`, then `r < d - 1` eventually. -/
theorem eventually_lt_sub_one {d r : ℕ → ℕ} {ρ : ℝ} (hρ1 : ρ < 1)
    (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) :
    ∀ᶠ k in atTop, r k < d k - 1 := by
  have hdr : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  filter_upwards [hratio.eventually_lt_const (show ρ < (1 + ρ) / 2 by linarith),
    hdr.eventually_gt_atTop (2 / (1 - (1 + ρ) / 2)), hd.eventually_ge_atTop 1] with k h1 h2 h3
  have hd0 : (0 : ℝ) < d k := Nat.cast_pos.2 h3
  rw [div_lt_iff₀ hd0] at h1
  rw [div_lt_iff₀ (by linarith)] at h2
  have h : (r k : ℝ) + 1 < d k := by nlinarith
  have : r k + 1 < d k := by exact_mod_cast h
  omega

/-- Removing one from the dimension does not change the limit of the ratio. -/
private lemma tendsto_ratio_sub_one {d r : ℕ → ℕ} {ρ : ℝ} (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => (r k : ℝ) / ((d k - 1 : ℕ) : ℝ)) atTop (𝓝 ρ) := by
  have h1 : Tendsto (fun k => 1 - (d k : ℝ)⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd))
  have h2 := hratio.div h1 (by norm_num : (1 : ℝ) - 0 ≠ 0)
  rw [sub_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [hd.eventually_ge_atTop 1] with k hk
  have hd0 : (d k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Pi.div_apply, Nat.cast_sub hk, Nat.cast_one, div_div]
  rw [mul_sub, mul_one, mul_inv_cancel₀ hd0]

/-- The mean square error of the quadratic form in the projector is eventually small, uniformly
over directions `u` of squared norm at most `h`. -/
theorem eventually_integral_sq_projector_quadForm_lt {d r : ℕ → ℕ} {ρ h s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k in atTop, ∀ u : Fin (d k) → ℝ, u ⬝ᵥ u ≤ h →
      ∫ G, (u ⬝ᵥ (𝐐[s k, G] *ᵥ u) - ∑ i, u i ^ 2 * (κ k / (s k i + κ k))) ^ 2 ∂γ[d k, r k] <
        a := by
  have hsub := eventually_lt_sub_one hρ1 hd hratio
  have hd1 : Tendsto (fun k => d k - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hd
  have hratio1 := tendsto_ratio_sub_one hd hratio
  set K := 1 + (s1 / s0) ^ 3 with hK
  -- an empty index type would force `r k = 0`
  have hs01 : 0 ≤ s1 := by
    obtain ⟨k, hk⟩ := (hd.eventually_ge_atTop 1).exists
    have i : Fin (d k) := ⟨0, hk⟩
    exact hs0.le.trans ((hs k i).1.trans (hs k i).2)
  have hK0 : 0 ≤ K := by positivity
  set η := a / (h ^ 2 * (2 * K + 1) + 1) with hηdef
  have hη : 0 < η := div_pos ha (by positivity)
  filter_upwards [hsub, eventually_projector_error_le (s1 := s1) hρ1 hs0 hsub hd1 hratio1 hη
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)] with k hk1 hk u hu
  refine (integral_sq_projector_quadForm_sub_le_of_lt (hr0 k) hk1 hs0 (hs k) (hκ0 k) (hκ k)
    rfl rfl u hη).trans_lt ?_
  have hU0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hE : 0 ≤ 2 * K * η + η := by positivity
  refine ((mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU0 hu 2) hE)).trans_lt ?_
  have e : h ^ 2 * (2 * K * η + η) = h ^ 2 * (2 * K + 1) * a / (h ^ 2 * (2 * K + 1) + 1) := by
    rw [hηdef]; ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

/-- A quadratic form in the projector off the features is square integrable over the Gaussian
matrix. -/
theorem memLp_projector_quadForm {m r : ℕ} (s u : Fin m → ℝ) :
    MemLp (fun G => u ⬝ᵥ (𝐐[s, G] *ᵥ u)) 2 γ[m, r] := by
  simp only [dotProduct, mulVec]
  exact memLp_finsetSum _ fun i _ => by
    simp only [Finset.mul_sum]
    exact memLp_finsetSum _ fun j _ => MemLp.const_mul (MemLp.mul_const (MemLp.of_bound
      (measurable_projector s i j).aestronglyMeasurable 1 (ae_of_all _ fun G => by
        rw [Real.norm_eq_abs]; exact abs_projector_le_one G _ _)) _) _

/-- **The projector off anisotropic Gaussian features, in any direction, in the limit.** Let the
dimension `d` of the ambient space grow and the number `r` of features satisfy `r / d → ρ < 1`
(including `ρ = 0`), with variances in `[s₀, s₁]`, `s₀ > 0`, and `κ` solving
`∑ᵢ sᵢ / (sᵢ + κ) = r`. Then for all vectors `u` of squared norm at most `h`,
`uᵀ (1 - P) u - ∑ᵢ uᵢ² κ / (sᵢ + κ) → 0` in probability. -/
theorem tendsto_measure_projector_quadForm_deviation {d r : ℕ → ℕ} {ρ h s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) (u : ∀ k, Fin (d k) → ℝ)
    (hu : ∀ k, u k ⬝ᵥ u k ≤ h) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤ |u k ⬝ᵥ (𝐐[s k, G] *ᵥ u k) -
      ∑ i, u k i ^ 2 * (κ k / (s k i + κ k))|}) atTop (𝓝 0) := by
  refine tendsto_measure_le_abs_sub_of_tendsto_integral_sq
    (X := fun k G => u k ⬝ᵥ (𝐐[s k, G] *ᵥ u k) - ∑ i, u k i ^ 2 * (κ k / (s k i + κ k)))
    (b := fun _ => 0) (a := 0) (fun k => (memLp_projector_quadForm _ _).sub (memLp_const _))
    ?_ tendsto_const_nhds hε |>.congr fun k => by
      simp only [sub_zero]
      rfl
  simp only [sub_zero]
  exact tendsto_order.2 ⟨fun a ha => .of_forall fun k =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), fun a ha =>
      (eventually_integral_sq_projector_quadForm_lt hρ1 hr0 hd hratio s hs0 hs κ hκ0 hκ
        ha).mono fun k hk => hk _ (hu k)⟩

/-- The effective regularization is bounded below when `r ≤ ρ n` with `ρ < 1`. -/
theorem le_of_sum_div_add_eq {n r : ℕ} {s : Fin n → ℝ} {s0 κ ρ : ℝ} (hs0 : 0 < s0)
    (hs : ∀ k, s0 ≤ s k) (hr : 0 < r) (hρ : 0 < ρ) (hrn : (r : ℝ) ≤ ρ * n) (hκ0 : 0 < κ)
    (hκ : ∑ k, s k / (s k + κ) = r) : s0 * (1 - ρ) / ρ ≤ κ := by
  have h1 : (n : ℝ) * (s0 / (s0 + κ)) ≤ r := by
    rw [← hκ, ← nsmul_eq_mul]
    refine le_of_eq_of_le (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin])
      (Finset.sum_le_sum (s := Finset.univ) fun k _ => ?_)
    rw [div_le_div_iff₀ (add_pos hs0 hκ0) (add_pos (hs0.trans_le (hs k)) hκ0)]
    nlinarith [mul_le_mul_of_nonneg_right (hs k) hκ0.le]
  rw [← mul_div_assoc, div_le_iff₀ (add_pos hs0 hκ0)] at h1
  have hn : (0 : ℝ) < n := by
    have : (0 : ℝ) < r := Nat.cast_pos.2 hr
    exact pos_of_mul_pos_right (this.trans_le hrn) hρ.le
  have h2 : (n : ℝ) * s0 ≤ n * (ρ * (s0 + κ)) := by
    refine h1.trans ((mul_le_mul_of_nonneg_right hrn (add_pos hs0 hκ0).le).trans_eq ?_)
    ring
  have h3 := le_of_mul_le_mul_left h2 hn
  rw [div_le_iff₀ hρ]
  linarith

/-- Recovering `T` from `(1 + a T)⁻¹`: if it is close to `κ / (a + κ)`, then `T` is close to
`κ⁻¹`. -/
private lemma abs_sub_inv_lt_of_abs_inv_sub_lt {a s0 s1 κ κm T ε : ℝ} (hs0 : 0 < s0)
    (ha0 : s0 ≤ a) (ha1 : a ≤ s1) (hκm : 0 < κm) (hκ : κm ≤ κ) (_ : 0 ≤ T) (hε : 0 < ε)
    (h : |(1 + a * T)⁻¹ - κ / (a + κ)| <
      min (κm / (s1 + κm) / 2) (ε * s0 * (κm / (s1 + κm)) ^ 2 / 2)) : |T - κ⁻¹| < ε := by
  have ha : 0 < a := hs0.trans_le ha0
  have hκ0 : 0 < κ := hκm.trans_le hκ
  set bm := κm / (s1 + κm) with hbm
  have hbm0 : 0 < bm := div_pos hκm (add_pos (ha.trans_le ha1) hκm)
  set x := (1 + a * T)⁻¹ with hx
  set y := κ / (a + κ) with hy
  have hy0 : bm ≤ y := by
    rw [hbm, hy, div_le_div_iff₀ (add_pos (ha.trans_le ha1) hκm) (add_pos ha hκ0)]
    nlinarith [mul_le_mul ha1 hκ hκm.le (ha.trans_le ha1).le]
  have h1 := h.trans_le (min_le_left _ _)
  have h2 := h.trans_le (min_le_right _ _)
  have hx0 : bm / 2 ≤ x := by linarith [(abs_lt.1 h1).1]
  have hxpos : 0 < x := (half_pos hbm0).trans_le hx0
  have hypos : 0 < y := hbm0.trans_le hy0
  have e : T - κ⁻¹ = (y - x) / (a * x * y) := by
    have hxinv : x⁻¹ = 1 + a * T := by rw [hx, inv_inv]
    have hyinv : y⁻¹ = 1 + a * κ⁻¹ := by
      rw [hy, inv_div]
      field_simp
      ring
    have e' : x⁻¹ - y⁻¹ = a * (T - κ⁻¹) := by rw [hxinv, hyinv]; ring
    rw [inv_sub_inv hxpos.ne' hypos.ne'] at e'
    rw [mul_assoc, eq_div_iff (mul_ne_zero ha.ne' (mul_ne_zero hxpos.ne' hypos.ne'))]
    rw [div_eq_iff (mul_ne_zero hxpos.ne' hypos.ne')] at e'
    linear_combination -e'
  have hden : s0 * (bm / 2) * bm ≤ a * x * y :=
    mul_le_mul (mul_le_mul ha0 hx0 (half_pos hbm0).le ha.le) hy0 hbm0.le
      (mul_nonneg ha.le hxpos.le)
  have hden0 : 0 < a * x * y := mul_pos (mul_pos ha hxpos) hypos
  rw [e, abs_div, abs_of_pos hden0, div_lt_iff₀ hden0]
  rw [abs_sub_comm]
  refine h2.trans_le (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hden hε.le))
  ring

/-- The mean distance of `(1 + sᵢ tr (Fᵀ F)⁻¹)⁻¹` to `κ / (sᵢ + κ)`. -/
private lemma integral_abs_inv_trace_sub_le {n r : ℕ} {s : Fin n → ℝ} {s0 s1 κ c p : ℝ}
    (hr : 0 < r) (hrn : r < n - 1) (hs0 : 0 < s0) (hs : ∀ k, s k ∈ Set.Icc s0 s1) (hκ0 : 0 < κ)
    (hκ : ∑ k, s k / (s k + κ) = r)
    (hc : c = s0 * ((√((n - 1 : ℕ) : ℝ) - √(r : ℝ)) / 2) ^ 2)
    (hp : p = 2 * Real.exp (-(√((n - 1 : ℕ) : ℝ) - √(r : ℝ)) ^ 2 / 8)) {η : ℝ} (hη : 0 < η)
    (i : Fin n) :
    Integrable (fun G => (1 + s i * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹))⁻¹ -
      κ / (s i + κ)) γ[n, r] ∧
    ∫ G, |(1 + s i * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹))⁻¹ - κ / (s i + κ)| ∂γ[n, r] ≤
      (2 + (s1 / s0) ^ 3) * (η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) + p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hrn hc hp
  set β := η + s1 / c + 2 * s1 ^ 2 * r / (c ^ 2 * η ^ 2) + p with hβ
  have hs' (k) : 0 ≤ s k := hs0.le.trans (hs k).1
  have hδ (j) : ∫ G, |𝐐[s, G] j j - (1 + s j * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹))⁻¹|
      ∂γ[m + 1, r] ≤ β := integral_diag_error_le hr hrn hs0 hs hc hp hη j
  have hQ := integral_abs_diag_sub_le hrn hs0 hs hκ0 hκ hδ i
  have hδi := (integrable_diag_error s hs' i (r := r)).1
  have hQi : Integrable (fun G => |𝐐[s, G] i i - κ / (s i + κ)|) γ[m + 1, r] :=
    ((Integrable.of_bound (measurable_projector s i i).aestronglyMeasurable 1
      (ae_of_all _ fun G => by rw [Real.norm_eq_abs]; exact abs_projector_le_one G i i)).sub
      (integrable_const _)).abs
  have hF : Measurable fun G : Fin (m + 1) → Fin r → ℝ => 𝐅[s, G] :=
    Measurable.matrix_mul measurable_const (Measurable.of_eval fun a =>
      Measurable.of_eval fun b => (measurable_pi_apply b).comp (measurable_pi_apply a))
  have hint : Integrable (fun G => (1 + s i * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹))⁻¹ -
      κ / (s i + κ)) γ[m + 1, r] := by
    refine (Integrable.of_bound ?_ 1 (ae_of_all _ fun G => ?_)).sub (integrable_const _)
    · have hinv := TauCeti.measurable_matrix_inv.comp (hF.matrix_transpose.matrix_mul hF)
      exact (measurable_const.add
        (measurable_const.mul hinv.matrix_trace)).inv.aestronglyMeasurable
    · have h := posSemidef_conjTranspose_mul_self 𝐅[s, G]
      rw [conjTranspose_eq_transpose_of_trivial] at h
      have h1 : 1 ≤ 1 + s i * Matrix.trace (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹) :=
        le_add_of_nonneg_right (mul_nonneg (hs' i) h.inv.trace_nonneg)
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (one_pos.trans_le h1)]
      exact inv_le_one_of_one_le₀ h1
  refine ⟨hint, (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hδi.add hQi)
    (ae_of_all _ fun G => ?_)).trans ?_⟩
  · refine (abs_sub_le _ (𝐐[s, G] i i) _).trans_eq ?_
    rw [abs_sub_comm]
    rfl
  · rw [integral_add' hδi hQi]
    refine (add_le_add (hδ i) hQ).trans_eq ?_
    ring

/-- `(1 + sᵢ tr (Fᵀ F)⁻¹)⁻¹` is close to `κ / (sᵢ + κ)` in probability, for the first index. -/
private lemma tendsto_measure_inv_trace_sub {d r : ℕ → ℕ} {ρ s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => γ[d k, r k] {G | ∀ h : 0 < d k, η ≤
      |(1 + s k ⟨0, h⟩ * Matrix.trace (((𝐅[s k, G])ᵀ * 𝐅[s k, G])⁻¹))⁻¹ -
        κ k / (s k ⟨0, h⟩ + κ k)|}) atTop (𝓝 0) := by
  have hsub := eventually_lt_sub_one hρ1 hd hratio
  have hd1 : Tendsto (fun k => d k - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hd
  have hratio1 := tendsto_ratio_sub_one hd hratio
  set K := 2 + (s1 / s0) ^ 3 with hK
  have hs1 : 0 ≤ s1 := by
    obtain ⟨k, hk⟩ := (hd.eventually_ge_atTop 1).exists
    exact hs0.le.trans ((hs k ⟨0, hk⟩).1.trans (hs k ⟨0, hk⟩).2)
  have hK0 : 0 < K := by positivity
  refine tendsto_order.2 ⟨fun a ha => absurd ha not_lt_zero, fun a ha => ?_⟩
  obtain ⟨b, hb0, hba⟩ : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal b < a := by
    obtain ⟨q, _, hq0, hqa⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
    exact ⟨q, ENNReal.ofReal_pos.1 hq0, hqa⟩
  set θ := b * η / (2 * K) with hθ
  have hθ0 : 0 < θ := by positivity
  filter_upwards [hsub, eventually_projector_error_le (s1 := s1) (K := 1) hρ1 hs0 hsub hd1 hratio1
    hθ0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)] with k hk1 hk
  have hi : 0 < d k := by omega
  set i : Fin (d k) := ⟨0, hi⟩ with hidef
  obtain ⟨hint, hE⟩ := integral_abs_inv_trace_sub_le (hr0 k) hk1 hs0 (hs k) (hκ0 k) (hκ k) rfl
    rfl hθ0 i
  refine lt_of_le_of_lt ?_ hba
  have hsub' : {G : Fin (d k) → Fin (r k) → ℝ | ∀ h : 0 < d k, η ≤
      |(1 + s k ⟨0, h⟩ * Matrix.trace (((𝐅[s k, G])ᵀ * 𝐅[s k, G])⁻¹))⁻¹ -
        κ k / (s k ⟨0, h⟩ + κ k)|} ⊆ {G | η ≤
      |(1 + s k i * Matrix.trace (((𝐅[s k, G])ᵀ * 𝐅[s k, G])⁻¹))⁻¹ - κ k / (s k i + κ k)|} :=
    fun G hG => hG hi
  refine (measure_mono hsub').trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint.abs η
  refine le_of_mul_le_mul_left (hM.trans (hE.trans ?_)) hη
  have hc0 : 0 ≤ s1 / (s0 * ((√((d k - 1 : ℕ) : ℝ) - √(r k : ℝ)) / 2) ^ 2) := by positivity
  have hp0 := Real.exp_nonneg (-(√((d k - 1 : ℕ) : ℝ) - √(r k : ℝ)) ^ 2 / 8)
  refine (mul_le_mul_of_nonneg_left (show _ ≤ 3 * θ / 2 by linarith) hK0.le).trans ?_
  rw [hθ]
  field_simp
  nlinarith [mul_pos hb0 hη]

/-- **The inverse trace of an anisotropic Wishart matrix.** In the setting of
`tendsto_measure_projector_quadForm_deviation`, `tr (Fᵀ F)⁻¹ − (κ k)⁻¹ → 0` in probability,
for `F = diag(√s) G`. No limit of the spectrum of `s` is assumed. -/
theorem tendsto_measure_trace_inv_anisotropicGram_deviation {d r : ℕ → ℕ} {ρ s0 s1 : ℝ} (hρ1 : ρ <
  1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |Matrix.trace (((𝐅[s k, G])ᵀ * 𝐅[s k, G])⁻¹) - (κ k)⁻¹|}) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ ρ := ge_of_tendsto' hratio fun k => by positivity
  set ρ' := (1 + ρ) / 2 with hρ'
  have hρ'0 : 0 < ρ' := by rw [hρ']; linarith
  set κm := s0 * (1 - ρ') / ρ' with hκm
  have hκm0 : 0 < κm := div_pos (mul_pos hs0 (by rw [hρ']; linarith)) hρ'0
  have hs1 : 0 < s1 := by
    obtain ⟨k, hk⟩ := (hd.eventually_ge_atTop 1).exists
    exact hs0.trans_le ((hs k ⟨0, hk⟩).1.trans (hs k ⟨0, hk⟩).2)
  set bm := κm / (s1 + κm) with hbm
  have hbm0 : 0 < bm := div_pos hκm0 (add_pos hs1 hκm0)
  set η := min (bm / 2) (ε * s0 * bm ^ 2 / 2) with hη
  have hη0 : 0 < η := lt_min (half_pos hbm0) (by positivity)
  have hsub := eventually_lt_sub_one hρ1 hd hratio
  have hle : ∀ᶠ k in atTop, (r k : ℝ) ≤ ρ' * d k := by
    filter_upwards [hratio.eventually_lt_const (show ρ < ρ' by rw [hρ']; linarith), hsub]
      with k hk hk'
    have hd0 : (0 : ℝ) < d k := Nat.cast_pos.2 (by omega)
    exact ((div_lt_iff₀ hd0).1 hk).le
  have h := tendsto_measure_inv_trace_sub hρ1 hr0 hd hratio s hs0 hs κ hκ0 hκ hη0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hsub, hle] with k hk1 hk2
  have hi : 0 < d k := by omega
  refine measure_mono fun G (hG : ε ≤ _) => ?_
  set i : Fin (d k) := ⟨0, hi⟩ with hidef
  change ∀ _ : 0 < d k, η ≤ _
  intro _
  refine le_of_not_gt fun hlt => absurd hG (not_le.2 ?_)
  have hκk : κm ≤ κ k :=
    le_of_sum_div_add_eq hs0 (fun j => (hs k j).1) (hr0 k) hρ'0 hk2 (hκ0 k) (hκ k)
  have hF := posSemidef_conjTranspose_mul_self 𝐅[s k, G]
  rw [conjTranspose_eq_transpose_of_trivial] at hF
  exact abs_sub_inv_lt_of_abs_inv_sub_lt hs0 (hs k i).1 (hs k i).2 hκm0 hκk hF.inv.trace_nonneg
    hε (by rwa [← hbm, ← hη])

end LinearRegression.DoubleDescent

end
