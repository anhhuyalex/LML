/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicProjector

/-!
# The limit of the projector off anisotropic Gaussian features

The finite-size bound `integral_sq_projector_quadForm_sub_le` vanishes in the proportional limit
`r / d → ρ < 1`, which gives `uᵀ (1 - P) u → ∑ᵢ uᵢ² κ / (sᵢ + κ)` in probability for bounded `u`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_projector_quadForm_deviation`: the limit.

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
private lemma eventually_lt_sub_one {d r : ℕ → ℕ} {ρ : ℝ} (hρ1 : ρ < 1)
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

/-- The mean square error of the quadratic form in the projector tends to zero. -/
private lemma tendsto_integral_sq_projector_quadForm {d r : ℕ → ℕ} {ρ h s0 s1 : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i / (s k i + κ k) = r k) (u : ∀ k, Fin (d k) → ℝ)
    (hu : ∀ k, u k ⬝ᵥ u k ≤ h) :
    Tendsto (fun k => ∫ G, (u k ⬝ᵥ (𝐐[s k, G] *ᵥ u k) -
      ∑ i, u k i ^ 2 * (κ k / (s k i + κ k))) ^ 2 ∂γ[d k, r k]) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), fun a ha => ?_⟩
  have hh : 0 ≤ h := (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).trans (hu 0)
  have hsub := eventually_lt_sub_one hρ1 hd hratio
  have hd1 : Tendsto (fun k => d k - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hd
  have hratio1 : Tendsto (fun k => (r k : ℝ) / ((d k - 1 : ℕ) : ℝ)) atTop (𝓝 ρ) := by
    have h1 : Tendsto (fun k => 1 - (d k : ℝ)⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd))
    have h2 := hratio.div h1 (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [hd.eventually_ge_atTop 1] with k hk
    have hd0 : (d k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Pi.div_apply, Nat.cast_sub hk, Nat.cast_one, div_div]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hd0]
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
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)] with k hk1 hk
  refine (integral_sq_projector_quadForm_sub_le_of_lt (hr0 k) hk1 hs0 (hs k) (hκ0 k) (hκ k)
    rfl rfl (u k) hη).trans_lt ?_
  have hU0 : 0 ≤ u k ⬝ᵥ u k := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hE : 0 ≤ 2 * K * η + η := by positivity
  refine ((mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU0 (hu k) 2) hE)).trans_lt ?_
  have e : h ^ 2 * (2 * K * η + η) = h ^ 2 * (2 * K + 1) * a / (h ^ 2 * (2 * K + 1) + 1) := by
    rw [hηdef]; ring
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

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
  set X := fun k (G : Fin (d k) → Fin (r k) → ℝ) =>
    u k ⬝ᵥ (𝐐[s k, G] *ᵥ u k) - ∑ i, u k i ^ 2 * (κ k / (s k i + κ k)) with hX
  have hXm (k) : MemLp (X k) 2 γ[d k, r k] := by
    refine MemLp.sub ?_ (memLp_const _)
    simp only [dotProduct, mulVec]
    exact memLp_finsetSum _ fun i _ => by
      simp only [Finset.mul_sum]
      exact memLp_finsetSum _ fun j _ => MemLp.const_mul (MemLp.mul_const (MemLp.of_bound
        (measurable_projector (s k) i j).aestronglyMeasurable 1 (ae_of_all _ fun G => by
          rw [Real.norm_eq_abs]; exact abs_projector_le_one G _ _)) _) _
  have hlim := tendsto_integral_sq_projector_quadForm hρ1 hr0 hd hratio s hs0 hs κ hκ0 hκ u hu
  have hcheb (k) : γ[d k, r k] {G | ε ≤ |X k G|} ≤
      ENNReal.ofReal ((∫ G, X k G ^ 2 ∂γ[d k, r k]) / ε ^ 2) := by
    have e : {G | ε ≤ |X k G|} = {G | ε ^ 2 ≤ X k G ^ 2} := by
      ext G
      simp only [Set.mem_ofPred_eq, ← sq_abs (X k G)]
      exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero).symm
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun G => sq_nonneg (X k G))
      (hXm k).integrable_sq (ε ^ 2)
    rw [e, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (pow_pos hε 2)).2 hm)
  have h0 := ENNReal.tendsto_ofReal (hlim.div_const (ε ^ 2))
  rw [zero_div, ENNReal.ofReal_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hcheb

end LinearRegression.DoubleDescent

end
