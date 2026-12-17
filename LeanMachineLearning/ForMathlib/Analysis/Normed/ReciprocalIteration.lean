/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.PseudoOrbit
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

/-- A complex number that is not real has a square root in the upper half plane. -/
theorem exists_sq_eq_and_im_pos {z : ℂ} (hz : z.im ≠ 0) : ∃ w : ℂ, w ^ 2 = z ∧ 0 < w.im := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  have him : w.im ≠ 0 := fun h => hz (by rw [← hw, sq, mul_im, h, mul_zero, zero_mul, add_zero])
  rcases him.lt_or_gt with h | h
  exacts [⟨-w, by rw [neg_sq, hw], by simpa using h⟩, ⟨w, hw, h⟩]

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

/-- The inverse of a point of the upper half plane is in the lower half plane. -/
theorem neg_inv_im_pos {p : ℂ} (hp : 0 < p.im) : 0 < -(p⁻¹).im := by
  rw [inv_im, neg_div, neg_neg]
  exact div_pos hp (normSq_pos.2 fun h => by simp [h] at hp)

/-- **The root in the upper half plane depends on the coefficient in a Lipschitz way:** if
`p² + z p + 1 = 0` and `q² + w q + 1 = 0` with `p`, `q` and `z` in the upper half plane, then
`‖p - q‖ ≤ ‖z - w‖ / (-Im q⁻¹)`. -/
theorem norm_sub_le_of_sq_add_mul_add_one_eq_zero {z w p q : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) (hq : q ^ 2 + w * q + 1 = 0) (hqim : 0 < q.im) :
    ‖p - q‖ ≤ ‖z - w‖ / (-(q⁻¹).im) := by
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hsub : -(q⁻¹).im ≤ ‖p - q⁻¹‖ := by
    refine le_trans ?_ (im_le_norm _)
    rw [sub_im]
    linarith
  have h : (p - q) * (p - q⁻¹) = -((z - w) * p) := by
    field_simp
    linear_combination q * hp - p * hq
  rw [le_div_iff₀ (neg_inv_im_pos hqim)]
  calc ‖p - q‖ * -(q⁻¹).im ≤ ‖p - q‖ * ‖p - q⁻¹‖ := by gcongr
    _ = ‖z - w‖ * ‖p‖ := by rw [← norm_mul, h, norm_neg, norm_mul]
    _ ≤ ‖z - w‖ := mul_le_of_le_one_right (norm_nonneg _)
        (norm_lt_one_of_sq_add_mul_add_one_eq_zero hp hz hpim).le

/-- **The root of `q² + w q + 1 = 0` in the upper half plane is a continuous function of `w`.** -/
theorem tendsto_of_sq_add_mul_add_one_eq_zero {ι : Type*} {l : Filter ι} {ζ p : ι → ℂ} {w q : ℂ}
    (hζ : Tendsto ζ l (𝓝 w)) (hp : ∀ᶠ k in l, p k ^ 2 + ζ k * p k + 1 = 0 ∧ 0 < (p k).im)
    (hw : 0 < w.im) (hq : q ^ 2 + w * q + 1 = 0) (hqim : 0 < q.im) : Tendsto p l (𝓝 q) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (zero_div (-(q⁻¹).im) ▸ (tendsto_iff_norm_sub_tendsto_zero.1 hζ).div_const (-(q⁻¹).im)))
  filter_upwards [hp, (continuous_im.tendsto w).comp hζ |>.eventually (lt_mem_nhds hw)] with k h h'
  exact norm_sub_le_of_sq_add_mul_add_one_eq_zero h.1 h' h.2 hq hqim

/-- **Stability of the fixed-point equation:** in the closed upper half plane, the distance to the
root `p` with `0 < Im p` is controlled by the defect `s + (z + s)⁻¹`. -/
theorem norm_sub_le_mul_norm_add_neg_inv_add {z p s : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) (hs : 0 ≤ s.im) :
    ‖s - p‖ ≤ (1 + ‖p‖ / (-(p⁻¹).im)) * ‖s + (z + s)⁻¹‖ := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hc := neg_inv_im_pos hpim
  have hsub : -(p⁻¹).im ≤ ‖s - p⁻¹‖ := by
    refine le_trans ?_ (im_le_norm _)
    rw [sub_im]
    linarith
  have h1 : z + s ≠ 0 := fun h => by
    have := congrArg im h
    rw [add_im, zero_im] at this
    linarith
  have h2 : s - p⁻¹ ≠ 0 := norm_pos_iff.1 (hc.trans_le hsub)
  have hzp : z = -p - p⁻¹ := by
    field_simp
    linear_combination hp
  have hfac : (s + (z + s)⁻¹) * (z + s) = (s - p) * (s - p⁻¹) := by
    rw [add_mul, inv_mul_cancel₀ h1, hzp]
    field_simp
    ring
  have hzs : ‖z + s‖ ≤ (1 + ‖p‖ / (-(p⁻¹).im)) * ‖s - p⁻¹‖ := by
    have h3 : z + s = (s - p⁻¹) - p := by rw [hzp]; ring
    have h4 : ‖p‖ ≤ ‖p‖ / (-(p⁻¹).im) * ‖s - p⁻¹‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      exact mul_le_mul_of_nonneg_left hsub (norm_nonneg p)
    rw [h3, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add_right h4 _)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 h2)
  calc ‖s - p‖ * ‖s - p⁻¹‖ = ‖s + (z + s)⁻¹‖ * ‖z + s‖ := by
        rw [← norm_mul, ← norm_mul, hfac]
    _ ≤ ‖s + (z + s)⁻¹‖ * ((1 + ‖p‖ / (-(p⁻¹).im)) * ‖s - p⁻¹‖) :=
        mul_le_mul_of_nonneg_left hzs (norm_nonneg _)
    _ = (1 + ‖p‖ / (-(p⁻¹).im)) * ‖s + (z + s)⁻¹‖ * ‖s - p⁻¹‖ := by ring

/-- On a bounded part of the closed upper half plane the iterates of `s ↦ -(z + s)⁻¹` converge
uniformly to the root with `0 < Im p`. -/
theorem tendstoUniformlyOn_iterate_neg_inv_add {z p : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) (B : ℝ) :
    TendstoUniformlyOn (fun n => (fun s => -(z + s)⁻¹)^[n]) (fun _ => p) atTop
      {s : ℂ | 0 ≤ s.im ∧ ‖s‖ ≤ B} := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hp1 := norm_lt_one_of_sq_add_mul_add_one_eq_zero hp hz hpim
  have hpinv : (p⁻¹).im < 0 := by
    rw [inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpim) (normSq_pos.2 hp0)
  set f : ℂ → ℂ := fun s => -(z + s)⁻¹
  have hmaps : ∀ s : ℂ, 0 ≤ s.im → 0 ≤ (f s).im := fun s hs => by
    simp only [f, neg_im, inv_im, neg_div, neg_neg]
    exact div_nonneg (by rw [add_im]; linarith) (normSq_nonneg _)
  have horb : ∀ s : ℂ, 0 ≤ s.im → ∀ n, 0 ≤ (f^[n] s).im := fun s hs n => by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ ih
  have hsub : ∀ s : ℂ, 0 ≤ s.im → -(p⁻¹).im ≤ ‖s - p⁻¹‖ := fun s hs => by
    refine le_trans ?_ (im_le_norm _)
    rw [sub_im]
    linarith
  set c : ℝ := -(p⁻¹).im with hc
  have hc0 : 0 < c := by simpa [hc] using hpinv
  set C : ℝ := (B + ‖p‖) / c
  set u : ℂ → ℂ := fun s => (s - p) / (s - p⁻¹)
  have hne : ∀ s : ℂ, 0 ≤ s.im → s - p⁻¹ ≠ 0 := fun s hs =>
    norm_pos_iff.1 (hc0.trans_le (hsub s hs))
  have hstep : ∀ s : ℂ, 0 ≤ s.im → u (f s) = p ^ 2 * u s := fun s hs => by
    have h1 : z + s ≠ 0 := fun h => by
      have := congrArg im h
      rw [add_im, zero_im] at this
      linarith
    have h2 := hne s hs
    have hstep' : ∀ q : ℂ, q ^ 2 + z * q + 1 = 0 → f s - q = -q * (s - q) / (z + s) :=
      fun q hq => by
        simp only [f]
        rw [eq_div_iff h1, sub_mul, neg_mul, inv_mul_cancel₀ h1]
        linear_combination -hq
    have hp' : p⁻¹ ^ 2 + z * p⁻¹ + 1 = 0 := by
      field_simp
      linear_combination hp
    simp only [u]
    rw [hstep' p hp, hstep' p⁻¹ hp']
    field_simp
  have hiter : ∀ s : ℂ, 0 ≤ s.im → ∀ n, u (f^[n] s) = (p ^ 2) ^ n * u s := fun s hs n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep _ (horb s hs n), ih, pow_succ']
      ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun n => (‖p‖ ^ 2) ^ n * C) atTop (𝓝 0) := by
    have h2 : ‖p‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg p) hp1 two_ne_zero
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖p‖) h2).mul_const C
  have hsmall : ∀ᶠ n in atTop, (‖p‖ ^ 2) ^ n * C < min (1 / 2) (ε / (2 * (‖p - p⁻¹‖ + 1))) :=
    hlim.eventually_lt_const (lt_min (by norm_num) (by positivity))
  filter_upwards [hsmall] with n hn s hs
  obtain ⟨hsim, hsB⟩ := hs
  have hu : ‖u (f^[n] s)‖ ≤ (‖p‖ ^ 2) ^ n * C := by
    rw [hiter s hsim, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [u, norm_div, C]
    exact div_le_div₀ (by linarith [norm_nonneg s, norm_nonneg p]) ((norm_sub_le _ _).trans
      (add_le_add_left hsB _)) hc0 (hsub s hsim)
  have h12 : ‖u (f^[n] s)‖ < 1 / 2 := hu.trans_lt (hn.trans_le (min_le_left _ _))
  have hden : (1 / 2 : ℝ) ≤ ‖1 - u (f^[n] s)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (u (f^[n] s))
    rw [norm_one] at this
    linarith
  have hsolve : f^[n] s - p = u (f^[n] s) * (p - p⁻¹) / (1 - u (f^[n] s)) := by
    have h2 := hne _ (horb s hsim n)
    have h3 : u (f^[n] s) * (f^[n] s - p⁻¹) = f^[n] s - p := div_mul_cancel₀ _ h2
    rw [eq_div_iff (norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hden))]
    linear_combination -h3
  rw [dist_comm, dist_eq_norm, hsolve, norm_div, norm_mul, div_lt_iff₀ (by linarith)]
  have h13 : ‖u (f^[n] s)‖ < ε / (2 * (‖p - p⁻¹‖ + 1)) :=
    hu.trans_lt (hn.trans_le (min_le_right _ _))
  calc ‖u (f^[n] s)‖ * ‖p - p⁻¹‖
      ≤ ε / (2 * (‖p - p⁻¹‖ + 1)) * ‖p - p⁻¹‖ :=
        mul_le_mul_of_nonneg_right h13.le (norm_nonneg _)
    _ < ε / 2 := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg (p - p⁻¹)]
    _ ≤ ε * ‖1 - u (f^[n] s)‖ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hden hε.le

/-- **The cavity recursion is stable under vanishing errors:** if `Im sₙ ≥ 0` and
`sₙ₊₁ + (z + sₙ)⁻¹ → 0`, then `sₙ` converges to the root of `p² + z p + 1 = 0` with `0 < Im p`. -/
theorem tendsto_of_tendsto_add_neg_inv_add {z p : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) {s : ℕ → ℂ} (hsim : ∀ n, 0 ≤ (s n).im)
    (herr : Tendsto (fun n => s (n + 1) + (z + s n)⁻¹) atTop (𝓝 0)) : Tendsto s atTop (𝓝 p) := by
  set f : ℂ → ℂ := fun s => -(z + s)⁻¹
  have hzs : ∀ w : ℂ, 0 ≤ w.im → z.im ≤ ‖z + w‖ := fun w hw => by
    refine le_trans ?_ (im_le_norm _)
    rw [add_im]
    linarith
  have hfle : ∀ w : ℂ, 0 ≤ w.im → ‖f w‖ ≤ (z.im)⁻¹ := fun w hw => by
    simp only [f, norm_neg, norm_inv]
    exact inv_anti₀ hz (hzs w hw)
  obtain ⟨E, hE⟩ := (Metric.isBounded_range_of_tendsto _ herr).exists_norm_le
  set B : ℝ := max (‖s 0‖) (E + (z.im)⁻¹)
  set K : Set ℂ := {w : ℂ | 0 ≤ w.im ∧ ‖w‖ ≤ B}
  have hsK : ∀ n, s n ∈ K := by
    intro n
    refine ⟨hsim n, ?_⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ n =>
      refine le_trans ?_ (le_max_right _ _)
      have h1 := hE _ ⟨n, rfl⟩
      have h2 : s (n + 1) = (s (n + 1) + (z + s n)⁻¹) + f (s n) := by simp [f]
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add h1 (hfle _ (hsim n)))
  have hinvB : (z.im)⁻¹ ≤ B := by
    have h0 : (0 : ℝ) ≤ E := (norm_nonneg _).trans (hE _ ⟨0, rfl⟩)
    exact le_trans (by linarith) (le_max_right _ _)
  have hmaps : Set.MapsTo f K K := fun w hw => by
    refine ⟨?_, (hfle w hw.1).trans hinvB⟩
    simp only [f, neg_im, inv_im, neg_div, neg_neg]
    exact div_nonneg (by rw [add_im]; linarith [hw.1]) (normSq_nonneg _)
  have hKc : IsCompact K := by
    have h : K = {w : ℂ | 0 ≤ w.im} ∩ Metric.closedBall 0 B := by
      ext w
      simp [K]
    rw [h]
    exact (isCompact_closedBall 0 B).inter_left (isClosed_le continuous_const continuous_im)
  have huc : UniformContinuousOn f K := by
    refine hKc.uniformContinuousOn_of_continuous
      ((continuousOn_const.add continuousOn_id).inv₀ fun w hw h => ?_).neg
    exact (lt_of_lt_of_le hz (hzs w hw.1)).ne' (by simp [show z + w = 0 from h])
  refine tendsto_of_tendsto_dist_succ huc hmaps
    (tendstoUniformlyOn_iterate_neg_inv_add hp hz hpim B) hsK ?_
  have h := herr.norm
  rw [norm_zero] at h
  exact h.congr fun n => by simp [f, dist_eq_norm, sub_neg_eq_add]

end Complex
