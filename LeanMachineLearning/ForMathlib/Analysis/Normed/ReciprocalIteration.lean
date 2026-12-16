/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Iterating `s ↦ -(z + s)⁻¹`

The fixed points of `s ↦ -(z + s)⁻¹` are the roots `p, p⁻¹` of `p² + z p + 1 = 0`. In the
coordinate `u = (s - p) / (s - p⁻¹)` the map is the linear map `u ↦ p² u`, so if `‖p‖ < 1` every
orbit avoiding `p⁻¹` converges to `p`. Over `ℂ`, a root with `0 < Im p` has `‖p‖ < 1` when
`0 < Im z`, and every orbit starting in the closed upper half plane converges to it.
-/

@[expose] public section

open Filter Topology

variable {K : Type*} [NormedField K] {z p : K}

/-- Orbits of `s ↦ -(z + s)⁻¹` converge to the root `p` of `p² + z p + 1 = 0` with `‖p‖ < 1`. -/
theorem tendsto_of_eq_neg_inv_add (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) {s : ℕ → K}
    (hs : ∀ n, s (n + 1) = -(z + s n)⁻¹) (hz : ∀ n, z + s n ≠ 0) (h0 : s 0 ≠ p⁻¹) :
    Tendsto s atTop (𝓝 p) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hsum : p + p⁻¹ = -z := by
    field_simp
    linear_combination hp
  have hne : p ≠ p⁻¹ := fun h => by
    have h1 : ‖p‖ * ‖p‖ = 1 := by
      rw [← norm_mul]
      conv_lhs => arg 1; arg 2; rw [h]
      rw [mul_inv_cancel₀ hp0, norm_one]
    nlinarith [norm_nonneg p]
  have hp' : p⁻¹ ^ 2 + z * p⁻¹ + 1 = 0 := by
    field_simp
    linear_combination hp
  have hstep : ∀ q : K, q ^ 2 + z * q + 1 = 0 → ∀ n,
      s (n + 1) - q = -q * (s n - q) / (z + s n) := fun q hq n => by
    have h1 := hz n
    rw [hs n, eq_div_iff h1, sub_mul, neg_mul, inv_mul_cancel₀ h1]
    linear_combination -hq
  have hb : ∀ n, s n - p⁻¹ ≠ 0 := by
    intro n
    induction n with
    | zero => exact sub_ne_zero.2 h0
    | succ n ih =>
      rw [hstep p⁻¹ hp' n]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hp0)) ih) (hz n)
  set u : ℕ → K := fun n => (s n - p) / (s n - p⁻¹) with hu
  have hrec : ∀ n, u (n + 1) = p ^ 2 * u n := fun n => by
    have h1 := hz n
    have h2 := hb n
    simp only [hu]
    rw [hstep p hp n, hstep p⁻¹ hp' n]
    field_simp
  have hpow : ∀ n, u n = (p ^ 2) ^ n * u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hrec, ih, pow_succ']; ring
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h2 : ‖p ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg p) hp1 two_ne_zero
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).mul_const (u 0)
    rw [zero_mul] at this
    exact this.congr fun n => (hpow n).symm
  have hu1 : ∀ n, 1 - u n ≠ 0 := fun n h => by
    have h2 := hb n
    have h3 : u n = 1 := (sub_eq_zero.1 h).symm
    rw [hu] at h3
    simp only at h3
    rw [div_eq_one_iff_eq h2] at h3
    exact hne (sub_right_inj.1 h3)
  have hsu : ∀ n, s n = (p - u n * p⁻¹) / (1 - u n) := fun n => by
    have h2 := hb n
    rw [eq_div_iff (hu1 n)]
    have : u n * (s n - p⁻¹) = s n - p := div_mul_cancel₀ _ h2
    linear_combination -this
  have hlim : Tendsto (fun n => (p - u n * p⁻¹) / (1 - u n)) atTop (𝓝 ((p - 0 * p⁻¹) / (1 - 0))) :=
    (tendsto_const_nhds.sub (hu0.mul_const _)).div (tendsto_const_nhds.sub hu0) (by simp)
  rw [zero_mul, sub_zero, sub_zero, div_one] at hlim
  exact hlim.congr fun n => (hsu n).symm

namespace Complex

/-- A root `p` of `p² + z p + 1 = 0` with `0 < Im p` has `‖p‖ < 1` when `0 < Im z`. -/
theorem norm_lt_one_of_sq_add_mul_add_one_eq_zero {z p : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) : ‖p‖ < 1 := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hzp : z = -p - p⁻¹ := by
    field_simp
    linear_combination hp
  have hn : 0 < normSq p := normSq_pos.2 hp0
  have him : z.im = p.im * ((normSq p)⁻¹ - 1) := by
    rw [hzp, sub_im, neg_im, inv_im]
    field_simp
    ring
  have h1 : 1 < (normSq p)⁻¹ := by
    have := pos_of_mul_pos_right (him ▸ hz) hpim.le
    linarith
  have h2 : normSq p < 1 := (one_lt_inv₀ hn).1 h1
  rw [normSq_eq_norm_sq] at h2
  exact (sq_lt_one_iff₀ (norm_nonneg p)).1 h2

/-- Off the real axis one of the two roots of `p² + z p + 1 = 0` lies in the upper half plane. -/
theorem exists_sq_add_mul_add_one_eq_zero_im_pos {z : ℂ} (hz : 0 < z.im) :
    ∃ p : ℂ, p ^ 2 + z * p + 1 = 0 ∧ 0 < p.im := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) (n := 2) two_pos
  set p := (-z + w) / 2 with hpdef
  have hp : p ^ 2 + z * p + 1 = 0 := by
    rw [hpdef]
    linear_combination (1 / 4 : ℂ) * hw
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hzp : z = -p - p⁻¹ := by
    field_simp
    linear_combination hp
  have hne : p.im ≠ 0 := fun h => by
    have : z.im = 0 := by
      rw [hzp, sub_im, neg_im, inv_im, h]
      simp
    exact hz.ne' this
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨p⁻¹, ?_, ?_⟩
    · field_simp
      linear_combination hp
    · rw [inv_im]
      exact div_pos (neg_pos.2 h) (normSq_pos.2 hp0)
  · exact ⟨p, hp, h⟩

/-- **The cavity recursion converges:** for `0 < Im z`, every orbit of `s ↦ -(z + s)⁻¹` started
in the closed upper half plane converges to the root of `p² + z p + 1 = 0` with `0 < Im p`. -/
theorem tendsto_of_eq_neg_inv_add_of_im_pos {z p : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) {s : ℕ → ℂ} (hs : ∀ n, s (n + 1) = -(z + s n)⁻¹)
    (h0 : 0 ≤ (s 0).im) : Tendsto s atTop (𝓝 p) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have him : ∀ n, 0 ≤ (s n).im := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hs n, neg_im, inv_im, neg_div, neg_neg]
      exact div_nonneg (by rw [add_im]; linarith) (normSq_nonneg _)
  refine tendsto_of_eq_neg_inv_add hp
    (norm_lt_one_of_sq_add_mul_add_one_eq_zero hp hz hpim) hs (fun n h => ?_) (fun h => ?_)
  · have := congrArg im h
    rw [add_im, zero_im] at this
    linarith [him n]
  · rw [h, inv_im] at h0
    exact absurd h0 (not_le.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hpim) (normSq_pos.2 hp0)))

end Complex
