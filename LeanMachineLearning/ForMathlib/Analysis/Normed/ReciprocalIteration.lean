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

/-- In the coordinate `u = (s - p) / (s - p⁻¹)` the map `s ↦ -(z + s)⁻¹` is `u ↦ p² u`. The point
`p⁻¹`, where the coordinate is infinite, is not reached from another point. -/
private theorem div_sub_inv_neg_inv_add (hp : p ^ 2 + z * p + 1 = 0) {s : K} (hz : z + s ≠ 0)
    (hs : s - p⁻¹ ≠ 0) : -(z + s)⁻¹ - p⁻¹ ≠ 0 ∧
      (-(z + s)⁻¹ - p) / (-(z + s)⁻¹ - p⁻¹) = p ^ 2 * ((s - p) / (s - p⁻¹)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hp' : p⁻¹ ^ 2 + z * p⁻¹ + 1 = 0 := by
    field_simp
    linear_combination hp
  have hstep (q : K) (hq : q ^ 2 + z * q + 1 = 0) :
      -(z + s)⁻¹ - q = -q * (s - q) / (z + s) := by
    rw [eq_div_iff hz, sub_mul, neg_mul, inv_mul_cancel₀ hz]
    linear_combination -hq
  rw [hstep p hp, hstep p⁻¹ hp']
  exact ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hp0)) hs) hz, by field_simp⟩

/-- Along an orbit of `s ↦ -(z + s)⁻¹` the coordinate `(s - p) / (s - p⁻¹)` is a geometric
sequence with ratio `p²`. -/
private theorem div_sub_inv_orbit (hp : p ^ 2 + z * p + 1 = 0) {s : ℕ → K}
    (hs : ∀ n, s (n + 1) = -(z + s n)⁻¹) (hz : ∀ n, z + s n ≠ 0) (h0 : s 0 - p⁻¹ ≠ 0) (n : ℕ) :
    s n - p⁻¹ ≠ 0 ∧ (s n - p) / (s n - p⁻¹) = (p ^ 2) ^ n * ((s 0 - p) / (s 0 - p⁻¹)) := by
  induction n with
  | zero => exact ⟨h0, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := div_sub_inv_neg_inv_add hp (hz n) ih.1
    rw [hs n]
    exact ⟨h1, by rw [h2, ih.2, pow_succ' (p ^ 2), mul_assoc]⟩

/-- If the coordinate `(w - p) / (w - p⁻¹)` tends to zero, then `w` tends to `p`. -/
private theorem tendsto_of_tendsto_div_sub_inv {α : Type*} {l : Filter α} {w : α → K}
    (h : ∀ᶠ a in l, w a - p⁻¹ ≠ 0)
    (hu : Tendsto (fun a => (w a - p) / (w a - p⁻¹)) l (𝓝 0)) : Tendsto w l (𝓝 p) := by
  have hlim : Tendsto (fun a => p + (w a - p) / (w a - p⁻¹) * (p - p⁻¹) /
      (1 - (w a - p) / (w a - p⁻¹))) l (𝓝 (p + 0 * (p - p⁻¹) / (1 - 0))) :=
    tendsto_const_nhds.add ((hu.mul_const _).div (tendsto_const_nhds.sub hu) (by simp))
  rw [zero_mul, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [h, hu.eventually_ne zero_ne_one] with a h1 h2
  have h3 : (w a - p) / (w a - p⁻¹) * (w a - p⁻¹) = w a - p := div_mul_cancel₀ _ h1
  rw [← eq_sub_iff_add_eq', div_eq_iff (sub_ne_zero.2 h2.symm)]
  linear_combination h3

/-- Orbits of `s ↦ -(z + s)⁻¹` converge to the root `p` of `p² + z p + 1 = 0` with `‖p‖ < 1`. -/
theorem tendsto_of_eq_neg_inv_add (hp : p ^ 2 + z * p + 1 = 0) (hp1 : ‖p‖ < 1) {s : ℕ → K}
    (hs : ∀ n, s (n + 1) = -(z + s n)⁻¹) (hz : ∀ n, z + s n ≠ 0) (h0 : s 0 ≠ p⁻¹) :
    Tendsto s atTop (𝓝 p) := by
  have horb := div_sub_inv_orbit hp hs hz (sub_ne_zero.2 h0)
  refine tendsto_of_tendsto_div_sub_inv (.of_forall fun n => (horb n).1) ?_
  have h2 : ‖p ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg p) hp1 two_ne_zero
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2).mul_const ((s 0 - p) / (s 0 - p⁻¹))
  rw [zero_mul] at h
  exact h.congr fun n => (horb n).2.symm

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

/-- The map `s ↦ -(z + s)⁻¹` sends the closed upper half plane to itself if `0 < Im z`. -/
private theorem neg_inv_add_im_nonneg {z s : ℂ} (hz : 0 < z.im) (hs : 0 ≤ s.im) :
    0 ≤ (-(z + s)⁻¹).im := by
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_nonneg (by rw [add_im]; linarith) (normSq_nonneg _)

/-- The sum of a point of the upper and a point of the closed upper half plane is not zero. -/
private theorem add_ne_zero_of_im_nonneg {z s : ℂ} (hz : 0 < z.im) (hs : 0 ≤ s.im) :
    z + s ≠ 0 := fun h => by
  have := congrArg im h
  rw [add_im, zero_im] at this
  linarith

/-- **The cavity recursion converges:** for `0 < Im z`, every orbit of `s ↦ -(z + s)⁻¹` started
in the closed upper half plane converges to the root of `p² + z p + 1 = 0` with `0 < Im p`. -/
theorem tendsto_of_eq_neg_inv_add_of_im_pos {z p : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) {s : ℕ → ℂ} (hs : ∀ n, s (n + 1) = -(z + s n)⁻¹)
    (h0 : 0 ≤ (s 0).im) : Tendsto s atTop (𝓝 p) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have him (n : ℕ) : 0 ≤ (s n).im := by
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ▸ neg_inv_add_im_nonneg hz ih
  refine tendsto_of_eq_neg_inv_add hp
    (norm_lt_one_of_sq_add_mul_add_one_eq_zero hp hz hpim) hs
    (fun n => add_ne_zero_of_im_nonneg hz (him n)) (fun h => ?_)
  rw [h, inv_im] at h0
  exact absurd h0 (not_le.2 (div_neg_of_neg_of_pos (neg_neg_of_pos hpim) (normSq_pos.2 hp0)))

/-- The inverse of a point of the upper half plane is in the lower half plane. -/
theorem neg_inv_im_pos {p : ℂ} (hp : 0 < p.im) : 0 < -(p⁻¹).im := by
  rw [inv_im, neg_div, neg_neg]
  exact div_pos hp (normSq_pos.2 fun h => by simp [h] at hp)

/-- The distance of `p⁻¹` to the closed upper half plane is at least `-Im p⁻¹`. -/
private theorem neg_inv_im_le_norm_sub {p s : ℂ} (hs : 0 ≤ s.im) : -(p⁻¹).im ≤ ‖s - p⁻¹‖ := by
  refine le_trans ?_ (im_le_norm _)
  rw [sub_im]
  linarith

/-- **The root in the upper half plane depends on the coefficient in a Lipschitz way:** if
`p² + z p + 1 = 0` and `q² + w q + 1 = 0` with `p`, `q` and `z` in the upper half plane, then
`‖p - q‖ ≤ ‖z - w‖ / (-Im q⁻¹)`. -/
theorem norm_sub_le_of_sq_add_mul_add_one_eq_zero {z w p q : ℂ} (hp : p ^ 2 + z * p + 1 = 0)
    (hz : 0 < z.im) (hpim : 0 < p.im) (hq : q ^ 2 + w * q + 1 = 0) (hqim : 0 < q.im) :
    ‖p - q‖ ≤ ‖z - w‖ / (-(q⁻¹).im) := by
  have hq0 : q ≠ 0 := fun h => by simp [h] at hq
  have hsub : -(q⁻¹).im ≤ ‖p - q⁻¹‖ := neg_inv_im_le_norm_sub hpim.le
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
  have hsub : -(p⁻¹).im ≤ ‖s - p⁻¹‖ := neg_inv_im_le_norm_sub hs
  have h1 : z + s ≠ 0 := add_ne_zero_of_im_nonneg hz hs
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
  have hc0 := neg_inv_im_pos hpim
  have hsim (s : ℂ) (hs : 0 ≤ s.im) (n : ℕ) : 0 ≤ ((fun s => -(z + s)⁻¹)^[n] s).im := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact neg_inv_add_im_nonneg hz ih
  have horb (s : ℂ) (hs : 0 ≤ s.im) := div_sub_inv_orbit hp
    (s := fun n => (fun s => -(z + s)⁻¹)^[n] s) (fun n => Function.iterate_succ_apply' _ n s)
    (fun n => add_ne_zero_of_im_nonneg hz (hsim s hs n))
    (norm_pos_iff.1 (hc0.trans_le (neg_inv_im_le_norm_sub hs)))
  rw [← tendsto_prod_principal_iff]
  refine tendsto_of_tendsto_div_sub_inv (eventually_prod_principal_iff.2
    (.of_forall fun n s hs => (horb s hs.1 n).1)) ?_
  -- the coordinate is at most `‖p‖ ^ (2 n) (B + ‖p‖) / (-Im p⁻¹)`
  refine squeeze_zero_norm' (a := fun q : ℕ × ℂ => (‖p‖ ^ 2) ^ q.1 * ((B + ‖p‖) / -(p⁻¹).im))
    (eventually_prod_principal_iff.2 (.of_forall fun n s hs => ?_)) ?_
  · refine (congrArg norm (horb s hs.1 n).2).trans_le ?_
    rw [norm_mul, norm_pow, norm_pow, norm_div]
    refine mul_le_mul_of_nonneg_left (div_le_div₀ ?_ ((norm_sub_le _ _).trans
      (add_le_add_left hs.2 _)) hc0 (neg_inv_im_le_norm_sub hs.1)) (by positivity)
    linarith [norm_nonneg s, norm_nonneg p, hs.2]
  · have h2 : ‖p‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg p)
      (norm_lt_one_of_sq_add_mul_add_one_eq_zero hp hz hpim) two_ne_zero
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ‖p‖) h2).mul_const
      ((B + ‖p‖) / -(p⁻¹).im)
    rw [zero_mul] at h
    exact h.comp tendsto_fst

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
