/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GraphicalModel.PottsFerromagnet
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Linear stability of the paramagnetic fixed point of the Potts model

Krzakala–Zdeborová, Section 6.6. The derivative of the belief propagation update at the uniform
messages with respect to one incoming message is
`∂χ^{j→i}_s/∂χ^{k→j}_t = -θ (1[s = t] - 1/q)/(q - θ)` (`Potts.hasDerivAt_bp_update_uniform`,
(6.19)), a matrix with eigenvalue `-θ/(q-θ)` on vectors of sum zero and `0` on constants
(`Potts.sum_stability_entry_mul`). The Kesten–Stigum value `(q-θ)²/θ²` tends to `(q-1)²` as
`β → ∞` and, for `q = 3`, `4 = c_KS < c_ann` (`Potts.four_lt_annealed_three`), where
`c_ann = -2 log q/log(1 - θ/q)` is the zero of the paramagnetic free entropy
(`Potts.paramagnet_freeEntropy_eq_zero_iff`, (6.17)). The book claims `c_KS > c_ann` for `q ≥ 4`;
at `q = 4` it is the other way round (`Potts.nine_lt_annealed_four`), and the claim first holds
for every `q ≥ 5` (`Potts.annealed_lt_sq_sub_one`).

## Main results

* `Potts.hasDerivAt_bp_update_uniform`: Jacobian of the BP update at `1/q` (6.19).
* `Potts.sum_stability_entry_mul`: eigenvalue `-θ / (q - θ)` on mean-zero vectors.
* `Potts.paramagnet_freeEntropy_eq_zero_iff`: annealed threshold `c_ann` (6.17).
* `Potts.tendsto_kestenStigum`: limit `(q - 1)²` of `c_KS`.
* `Potts.four_lt_annealed_three`, `Potts.nine_lt_annealed_four`, `Potts.annealed_lt_sq_sub_one`:
  comparison of `c_KS` and `c_ann` for `q = 3, 4` and all `q ≥ 5`.
-/

@[expose] public section

open Finset Real Filter Topology

namespace Potts

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The derivative of the belief propagation update at the uniform messages** (6.19): perturbing
the incoming message `k₀` of the `n + 1` incoming messages in the color `t₀` by `y`. -/
theorem hasDerivAt_bp_update_uniform {κ : Type*} [DecidableEq κ] (T : Finset κ) {k₀ : κ}
    (hk₀ : k₀ ∈ T) (θ : ℝ) (t₀ s : Λ) (hq : θ < (Fintype.card Λ : ℝ)) :
    HasDerivAt (fun y => (∏ k ∈ T, (1 - θ * (1 / (Fintype.card Λ : ℝ) +
          if k = k₀ ∧ s = t₀ then y else 0))) /
        ∑ t, ∏ k ∈ T, (1 - θ * (1 / (Fintype.card Λ : ℝ) + if k = k₀ ∧ t = t₀ then y else 0)))
      (-θ * ((if s = t₀ then 1 else 0) - 1 / (Fintype.card Λ : ℝ)) /
        ((Fintype.card Λ : ℝ) - θ)) 0 := by
  have hqpos : (0 : ℝ) < Fintype.card Λ := by
    have : 0 < Fintype.card Λ := Fintype.card_pos_iff.2 ⟨s⟩
    exact_mod_cast this
  set q : ℝ := (Fintype.card Λ : ℝ) with hqdef
  set u : ℝ := 1 - θ / q with hu
  have hu0 : u ≠ 0 := by
    have : 0 < u := by rw [hu, sub_pos, div_lt_one hqpos]; exact hq
    exact this.ne'
  have hP : ∀ (t : Λ) (y : ℝ), ∏ k ∈ T, (1 - θ * (1 / q + if k = k₀ ∧ t = t₀ then y else 0)) =
      (u - θ * (if t = t₀ then y else 0)) * u ^ (T.card - 1) := by
    intro t y
    rw [← mul_prod_erase _ _ hk₀]
    have h1 : ∏ k ∈ T.erase k₀, (1 - θ * (1 / q + if k = k₀ ∧ t = t₀ then y else 0)) =
        u ^ (T.card - 1) := by
      rw [prod_congr rfl (g := fun _ => u) fun k hk => by
          simp [hu, ne_of_mem_erase hk, div_eq_mul_inv],
        prod_const, card_erase_of_mem hk₀]
    rw [h1]
    congr 1
    by_cases h : t = t₀
    · simp only [h, and_self, ite_true]
      rw [hu]
      ring
    · simp only [h, and_false, ite_false]
      rw [hu]
      ring
  simp only [hP]
  have hsum : ∀ y : ℝ, ∑ t, (u - θ * (if t = t₀ then y else 0)) * u ^ (T.card - 1) =
      (q * u - θ * y) * u ^ (T.card - 1) := fun y => by
    rw [← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_ite_eq']
    simp [hqdef]
  simp only [hsum]
  have heq : ∀ y : ℝ, (u - θ * (if s = t₀ then y else 0)) * u ^ (T.card - 1) /
      ((q * u - θ * y) * u ^ (T.card - 1)) =
      (u - θ * (if s = t₀ then y else 0)) / (q * u - θ * y) := fun y =>
    mul_div_mul_right _ _ (pow_ne_zero _ hu0)
  simp only [heq]
  have hqu : q * u ≠ 0 := mul_ne_zero hqpos.ne' hu0
  have hqu' : q * u = q - θ := by rw [hu]; field_simp
  by_cases hs : s = t₀
  · subst hs
    simp only [ite_true]
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul θ).const_sub u)).div
      (((hasDerivAt_id (0 : ℝ)).const_mul θ).const_sub (q * u)) (by simpa using hqu)
    refine this.congr_deriv ?_
    simp only [id, mul_zero, sub_zero, mul_one]
    rw [← hqu']
    field_simp
    ring
  · simp only [hs, ite_false, mul_zero, sub_zero]
    have := (hasDerivAt_const (0 : ℝ) u).div
      (((hasDerivAt_id (0 : ℝ)).const_mul θ).const_sub (q * u)) (by simpa using hqu)
    refine this.congr_deriv ?_
    simp only [id, mul_zero, sub_zero, mul_one]
    rw [← hqu']
    field_simp
    ring

/-- The matrix `T` of (6.19) acts on a vector `v` as `-θ/(q-θ) (v - mean v)`: eigenvalue
`-θ/(q-θ)` on the vectors of sum zero and `0` on the constants. -/
theorem sum_stability_entry_mul (θ q : ℝ) (v : Λ → ℝ) (s : Λ) :
    ∑ t, (-θ * ((if s = t then 1 else 0) - 1 / q) / (q - θ)) * v t =
      -θ / (q - θ) * (v s - (1 / q) * ∑ t, v t) := by
  have h : ∀ t, (-θ * ((if s = t then 1 else 0) - 1 / q) / (q - θ)) * v t =
      -θ / (q - θ) * ((if s = t then v t else 0) - 1 / q * v t) := fun t => by
    by_cases h : s = t <;> simp [h] <;> ring
  rw [sum_congr rfl fun t _ => h t, ← mul_sum, sum_sub_distrib, ← mul_sum]
  simp

/-- **The annealed threshold** (6.17): the paramagnetic free entropy `log q + (c/2) log (1 - θ/q)`
vanishes at `c = -2 log q/log (1 - θ/q)` (for `θ ≠ 0`, i.e. `β ≠ 0`). -/
theorem paramagnet_freeEntropy_eq_zero_iff {q θ : ℝ} (hq : 1 < q) (hθ : θ < 1) (hθ0 : θ ≠ 0)
    (c : ℝ) :
    Real.log q + c / 2 * Real.log (1 - θ / q) = 0 ↔
      c = -(2 * Real.log q) / Real.log (1 - θ / q) := by
  have hq0 : 0 < q := by linarith
  have hlog : Real.log (1 - θ / q) ≠ 0 := by
    have hpos : 0 < 1 - θ / q := by
      rw [sub_pos, div_lt_one hq0]; linarith
    intro h
    have := Real.eq_one_of_pos_of_log_eq_zero hpos h
    have : θ / q = 0 := by linarith
    exact hθ0 ((div_eq_zero_iff.1 this).resolve_right hq0.ne')
  rw [eq_div_iff hlog]
  constructor <;> intro h <;> linarith

/-- **`c_KS(q = 3) = 4 < c_ann(q = 3)`** at `β → ∞` (`θ = 1`): `4 < -2 log 3/log (1 - 1/3)`. -/
theorem four_lt_annealed_three : (4 : ℝ) < -(2 * Real.log 3) / Real.log (1 - 1 / 3) := by
  have h1 : Real.log (1 - 1 / 3 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : Real.log (1 - 1 / 3 : ℝ) = Real.log 2 - Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [lt_div_iff_of_neg h1]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h6 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [h2]
  linarith

/-- **`c_KS(q = 4) = 9 < c_ann(q = 4)`** at `β → ∞` (`θ = 1`): `9 < -2 log 4/log (1 - 1/4)`.
This disproves the claim of Section 6.6 that `c_KS > c_ann` for `q ≥ 4`: at `q = 4` the
inequality is reversed, since `9 log (4/3) < 2 log 4` is `7 log 4 < 9 log 3`, i.e.
`4⁷ = 16384 < 3⁹ = 19683`. -/
theorem nine_lt_annealed_four : (9 : ℝ) < -(2 * Real.log 4) / Real.log (1 - 1 / 4) := by
  have h1 : Real.log (1 - 1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : Real.log (1 - 1 / 4 : ℝ) = Real.log 3 - Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h3 : 7 * Real.log 4 < 9 * Real.log 3 := by
    have h := Real.log_lt_log (x := (4 : ℝ) ^ 7) (y := (3 : ℝ) ^ 9) (by norm_num) (by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  rw [lt_div_iff_of_neg h1, h2]
  linarith

/-- **The annealed threshold is below the Kesten–Stigum threshold for `q ≥ 5`** at zero
temperature: `-2 log q / log (1 - 1/q) < (q - 1)²`. -/
theorem annealed_lt_sq_sub_one {q : ℝ} (hq : 5 ≤ q) :
    -(2 * log q) / log (1 - 1 / q) < (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have h2 : log (1 - 1 / q) ≤ -(2 / (2 * q - 1)) := by
    have h := le_log_one_add_of_nonneg (x := 1 / (q - 1)) (by positivity)
    have e1 : 2 * (1 / (q - 1)) / (1 / (q - 1) + 2) = 2 / (2 * q - 1) := by
      have : (1 : ℝ) + (q - 1) * 2 ≠ 0 := by linarith
      have : 2 * q - 1 ≠ 0 := by linarith
      field_simp
      ring
    have e2 : 1 - 1 / q = (1 + 1 / (q - 1))⁻¹ := by
      field_simp
      ring
    rw [e1] at h
    rw [e2, log_inv]
    exact neg_le_neg h
  have h5 : log q ≤ q / 5 + 16 / 25 := by
    have h45 : log 5 ≤ 2 * log 2 + 1 / 4 := by
      have h := log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
      rw [log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
      push_cast at h
      linarith
    have h := log_le_sub_one_of_pos (show 0 < q / 5 by positivity)
    rw [log_div hq0.ne' (by norm_num)] at h
    linarith [log_two_lt_d9]
  have h1 : log (1 - 1 / q) < 0 :=
    h2.trans_lt (neg_neg_of_pos (div_pos two_pos (by linarith)))
  have h3 : (2 * q - 1) * log q < (q - 1) ^ 2 :=
    (mul_le_mul_of_nonneg_left h5 (by linarith)).trans_lt (by
      linarith only [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hq), hq,
        show (q - 1) ^ 2 = q ^ 2 - 2 * q + 1 by ring,
        show (q - 5) * (q - 5) = q ^ 2 - 10 * q + 25 by ring,
        show (2 * q - 1) * (q / 5 + 16 / 25) = 2 / 5 * q ^ 2 + 27 / 25 * q - 16 / 25 by ring])
  rw [div_lt_iff_of_neg h1]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_lt ?_
  rw [mul_neg, neg_lt_neg_iff, mul_div_assoc', lt_div_iff₀ (by linarith)]
  linarith

/-- **The Kesten–Stigum value** `(q-θ)²/θ²` tends to `(q-1)²` as `β → ∞` (6.24). -/
theorem tendsto_kestenStigum (q : ℝ) :
    Tendsto (fun β : ℝ => (q - (1 - Real.exp (-β))) ^ 2 / (1 - Real.exp (-β)) ^ 2) atTop
      (𝓝 ((q - 1) ^ 2)) := by
  have h : Tendsto (fun β : ℝ => Real.exp (-β)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun β : ℝ => q - (1 - Real.exp (-β))) atTop (𝓝 (q - (1 - 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.sub h)
  have h2 : Tendsto (fun β : ℝ => 1 - Real.exp (-β)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h
  have := (h1.pow 2).div (h2.pow 2) (by norm_num)
  simpa [Pi.div_def] using this

end Potts
