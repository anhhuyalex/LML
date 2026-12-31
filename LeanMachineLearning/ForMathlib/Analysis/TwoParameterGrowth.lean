/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.DensityOneConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import LeanMachineLearning.ForMathlib.Analysis.Cesaro

/-!
# Lower bounds for the growth of a function of two integers along a ray

The free energy of a system with `n` sites and `m` interactions grows linearly along the rays
`m ≈ α n`. A cavity argument gives a lower bound for the sum of the increment for one more site and
`α` times the increment for one more interaction. This file deduces the lower bound for the growth
rate. The two increments are needed only for the same pair `(n, m)`, or for `(n, m + j)` and
`(n, m)` with a fixed `j`, so no comparison of the systems at successive steps is necessary.

The same window argument has a converse part. If the lower bound for the sum of the increments is
also the growth rate, then the lower bound is almost an equality for most `n`, for at least one `m`
at a bounded distance from the ray.

## Main results

* `Filter.Eventually.sub_le_inv_mul_of_le_add_mul`: if `P ≤ ΔₙF + α ΔₘF` eventually, then
  `P - ε ≤ F n m / n` eventually, along the pairs with `n → ∞` and `m / n → α`.
* `Filter.exists_radius_eventually_ncard_le_mul`: if moreover `F n m / n` is asymptotically at most
  `P`, then `ΔₙF + α ΔₘF < P + η` at some `m` near the ray, for all `n` outside a set of small upper
  density.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Filter

/-- The integral of `w` over an interval of length `ℓ` is close to `ℓ` times a value near it. -/
private theorem abs_integral_sub_mul_le {w : ℝ → ℝ} (hw : ∀ a b, IntervalIntegrable w volume a b)
    {B a r s ℓ : ℝ} (hB : 0 ≤ B) (hwB : ∀ x, a ≤ x → ∀ y, a ≤ y → |w x - w y| ≤ B * (|x - y| + 1))
    (hs : a ≤ s) (hr : 0 ≤ r) (hℓ : 0 ≤ ℓ) :
    |(∫ x in s + r..s + r + ℓ, w x) - ℓ * w s| ≤ ℓ * (B * (r + ℓ + 1)) := by
  have h1 : (∫ x in s + r..s + r + ℓ, w x) - ℓ * w s = ∫ x in s + r..s + r + ℓ, (w x - w s) := by
    rw [intervalIntegral.integral_sub (hw _ _) intervalIntegrable_const]
    simp
  rw [h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B * (r + ℓ + 1))
    fun x hx => ?_).trans_eq (by rw [add_sub_cancel_left, abs_of_nonneg hℓ, mul_comm])
  rw [uIoc_of_le (by linarith)] at hx
  refine (hwB x (by linarith [hx.1]) s hs).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [abs_of_nonneg (by linarith [hx.1])]
  linarith [hx.2]

/-- **The two boundary terms cancel.** Over a window of any length `K`, the integral of the
increment `w (x + α) - w x` and `α` times the integral of the increment `w (x + 1) - w x` differ by
a bound that does not depend on `K`, since both are `α (w (a + K) - w a)` up to `O(B)`. The two
windows may be shifted by a number `j` against each other. -/
private theorem mul_integral_sub_sub_integral_sub_le {w : ℝ → ℝ}
    (hw : ∀ a b, IntervalIntegrable w volume a b) {B a α j K : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hj : 0 ≤ j) (hK : 0 ≤ K) (hwB : ∀ x, a ≤ x → ∀ y, a ≤ y → |w x - w y| ≤ B * (|x - y| + 1)) :
    α * (∫ x in a + α..a + α + K, (w (x + 1) - w x)) - ∫ x in a + j..a + j + K, (w (x + α) - w x) ≤
      4 * α * B * (α + j + 2) := by
  have hinc (c d r : ℝ) : ∫ x in c..d, (w (x + r) - w x) =
      (∫ x in d..d + r, w x) - ∫ x in c..c + r, w x := by
    have hwr : IntervalIntegrable (fun x => w (x + r)) volume c d := by
      simpa using (hw (c + r) (d + r)).comp_add_right r
    rw [intervalIntegral.integral_sub hwr (hw _ _),
      intervalIntegral.integral_comp_add_right (fun x => w x),
      intervalIntegral.integral_interval_sub_interval_comm (hw _ _) (hw _ _) (hw _ _)]
    rw [intervalIntegral.integral_symm c, intervalIntegral.integral_symm d]
    ring
  have h1 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a + K) (r := j) (by linarith)
    hj hα)
  have h2 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a) (r := j) le_rfl hj hα)
  have h3 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a + K) (r := α) (by linarith) hα
    zero_le_one)
  have h4 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a) (r := α) le_rfl hα zero_le_one)
  simp only [one_mul] at h3 h4
  rw [hinc, hinc, show a + α + K = a + K + α by ring, show a + j + K = a + K + j by ring]
  have h5 := mul_le_mul_of_nonneg_left h3.2 hα
  have h6 := mul_le_mul_of_nonneg_left h4.1 hα
  have h7 : 0 ≤ α * B * j := mul_nonneg (mul_nonneg hα hB) hj
  have h8 : 0 ≤ α * B := mul_nonneg hα hB
  linarith [h1.1, h2.2]

/-- A sequence with increments of size at most `B`, as a function of the integer part of a real
number, changes by at most `B (|x - y| + 1)`. -/
private theorem abs_comp_floor_sub_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ m, |u (m + 1) - u m| ≤ B)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |u ⌊x⌋₊ - u ⌊y⌋₊| ≤ B * (|x - y| + 1) := by
  have hBm (m m' : ℕ) : |u m - u m'| ≤ B * |(m : ℝ) - m'| := by
    wlog hm : m ≤ m' generalizing m m'
    · rw [abs_sub_comm, abs_sub_comm (m : ℝ)]; exact this m' m (le_of_not_ge hm)
    rw [← Real.dist_eq, abs_sub_comm, ← Nat.cast_sub hm, Nat.abs_cast]
    refine (dist_le_Ico_sum_of_dist_le (f := u) (d := fun _ => B) hm
      fun {j} _ _ => by rw [dist_comm, Real.dist_eq]; exact hB j).trans_eq (by simp [mul_comm])
  refine (hBm _ _).trans (mul_le_mul_of_nonneg_left ?_ ((abs_nonneg _).trans (hB 0)))
  have h1 := Nat.floor_le hx; have h2 := Nat.lt_floor_add_one x
  have h3 := Nat.floor_le hy; have h4 := Nat.lt_floor_add_one y
  rcases abs_cases (x - y) with h5 | h5 <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A function of the integer part of a real number is integrable on every bounded interval. -/
private theorem intervalIntegrable_comp_floor (u : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => u ⌊x⌋₊) volume a b := by
  obtain ⟨C, hC⟩ := ((finite_Iic ⌊max a b⌋₊).image fun m => ‖u m‖).bddAbove
  refine (intervalIntegrable_const (c := C)).mono_fun'
    ((measurable_of_countable u).comp Nat.measurable_floor).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_uIoc).mono fun x hx => hC ⟨⌊x⌋₊, ?_, rfl⟩)
  exact Nat.floor_le_floor hx.2

/-- If a property of the pairs `(n, m)` holds eventually as `n → ∞` and `m / n → α`, then for all
large `n` it holds for all integers `m` at a bounded distance from `x n`, where `x n / n → α`. -/
private theorem eventually_forall_of_eventually_comap {α : ℝ} {p : ℕ × ℕ → Prop}
    (h : ∀ᶠ q in Filter.comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α), p q)
    {x : ℕ → ℝ} (hx : Tendsto (fun n : ℕ => x n / n) atTop (𝓝 α)) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - x n| ≤ R → p (n, m) := by
  rw [eventually_comap] at h
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  filter_upwards [hs, eventually_gt_atTop 0, Metric.tendsto_nhds.1 hx _ (half_pos hδ),
    (tendsto_const_div_atTop_nhds_zero_nat R).eventually (gt_mem_nhds (half_pos hδ))]
    with n hn hn0 hnx hnδ m hm
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine hst (mk_mem_prod hn (hδt ?_)) (n, m) rfl
  rw [Metric.mem_ball, Real.dist_eq] at *
  have h1 : |((m : ℝ) - x n) / n| < δ / 2 := by
    rw [abs_div, abs_of_pos hn0']
    exact (div_le_div_of_nonneg_right hm hn0'.le).trans_lt hnδ
  calc |(m : ℝ) / n - α| = |((m : ℝ) - x n) / n + (x n / n - α)| := by congr 1; ring
    _ < δ := (abs_add_le _ _).trans_lt (by linarith)

/-- **One step of the moving window.** Let `u` and `v` be the values of `F` for `n` and `n + 1`
sites. If the inequality for the two increments holds at every integer part of the points of the
shifted window, then the integral over the window of length `K` grows by at least `K P - O(1)`. The
increment in the number of sites may be taken at `m + j` instead of `m`. -/
private theorem mul_sub_le_integral_floor_sub {u v : ℕ → ℝ} {α P B a K : ℝ} (hα : 0 ≤ α)
    (hB : ∀ m, |u (m + 1) - u m| ≤ B) (ha : 0 ≤ a) (hK : 0 ≤ K) (j : ℕ)
    (h : ∀ x ∈ Icc (a + α) (a + α + K),
      P ≤ v (⌊x⌋₊ + j) - u (⌊x⌋₊ + j) + α * (u (⌊x⌋₊ + 1) - u ⌊x⌋₊)) :
    K * P - 4 * α * B * (α + j + 2) ≤
      (∫ x in a + j + α..a + j + α + K, v ⌊x⌋₊) - ∫ x in a + j..a + j + K, u ⌊x⌋₊ := by
  have hint := intervalIntegrable_comp_floor
  have hi (w : ℕ → ℝ) (r b c : ℝ) : IntervalIntegrable (fun x => w ⌊x + r⌋₊) volume b c := by
    simpa using (hint w (b + r) (c + r)).comp_add_right r
  have h2 : ∫ x in a + α..a + α + K,
      (P + u ⌊x + (j : ℝ)⌋₊ - α * (u ⌊x + 1⌋₊ - u ⌊x⌋₊)) ≤
        ∫ x in a + α..a + α + K, v ⌊x + (j : ℝ)⌋₊ := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_const.add (hi _ _ _ _)).sub (((hi _ _ _ _).sub (hint _ _ _)).const_mul
        _)) (hi _ _ _ _) fun x hx => ?_
    have hx0 : 0 ≤ x := by linarith [hx.1]
    rw [Nat.floor_add_one hx0, Nat.floor_add_natCast hx0]
    linarith [h x hx]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hi _ _ _ _))
    (((hi _ _ _ _).sub (hint _ _ _)).const_mul _), intervalIntegral.integral_add
    intervalIntegrable_const (hi _ _ _ _)] at h2
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    add_sub_cancel_left, smul_eq_mul] at h2
  have h3 := mul_integral_sub_sub_integral_sub_le (hint u) ((abs_nonneg _).trans (hB 0)) hα
    j.cast_nonneg hK fun x hx y hy => abs_comp_floor_sub_le hB (ha.trans hx) (ha.trans hy)
  rw [intervalIntegral.integral_sub (hi u α _ _) (hint _ _ _),
    intervalIntegral.integral_comp_add_right (fun x => u ⌊x⌋₊) α] at h3
  simp only [intervalIntegral.integral_comp_add_right (fun x => u ⌊x⌋₊),
    intervalIntegral.integral_comp_add_right (fun x => v ⌊x⌋₊)] at h2
  rw [show a + α + j = a + j + α by ring, show a + α + K + j = a + j + α + K by ring] at h2
  rw [show a + j + K + α = a + j + α + K by ring] at h3
  linarith

/-- The mean of `u ⌊x⌋` over the window `x ∈ [a, a + K]` is close to `u m` if `m` is close to
`a`. -/
private theorem inv_mul_integral_floor_le {u : ℕ → ℝ} {B a K : ℝ}
    (hB : ∀ m, |u (m + 1) - u m| ≤ B) (ha : 0 ≤ a) (hK : 0 < K) (m : ℕ) :
    K⁻¹ * ∫ x in a..a + K, u ⌊x⌋₊ ≤ u m + B * (|(m : ℝ) - a| + (K + 1)) := by
  rw [inv_mul_le_iff₀ hK]
  refine (intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_comp_floor _ _ _)
    intervalIntegrable_const fun x hx => ?_).trans_eq (by
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul])
  have h1 := abs_comp_floor_sub_le hB (ha.trans hx.1) m.cast_nonneg
  rw [Nat.floor_natCast] at h1
  have h2 := abs_sub_le x a m
  rw [abs_of_nonneg (sub_nonneg.2 hx.1), abs_sub_comm a] at h2
  linarith [le_abs_self (u ⌊x⌋₊ - u m), mul_le_mul_of_nonneg_left
    (by linarith [hx.2] : |x - m| + 1 ≤ |(m : ℝ) - a| + (K + 1)) ((abs_nonneg _).trans (hB 0))]

/-- **Growth along a ray from an inequality for the two increments.** Let `F n m` be real numbers
with increments of size at most `B` in `m`. Let `l` be the filter of the pairs `(n, m)` with
`n → ∞` and `m / n → α`, where `α ≥ 0`. Assume that eventually along `l`
`P ≤ (F (n + 1) (m + j) - F n (m + j)) + α (F n (m + 1) - F n m)`,
for a fixed integer `j ≥ 0`, for example `j = 0`.
Then `F n m / n` is eventually at least `P - ε`, for every `ε > 0`. No bound on the increments in
`n` is needed.

If `α` is an integer and the increments in `m` do not depend on `n` and `m`, this is a telescoping
sum along `m = α n`. In general, replace `F n m` by the mean `Φ n` of `F n ⌊x⌋` over the window
`x ∈ [α n + j, α n + j + K]`, which moves at the real speed `α`. In the increment
`Φ (n + 1) - Φ n` the term `α (F n (m + 1) - F n m)` of the hypothesis cancels the effect of the
motion of the window up to
`O(1 / K)`, so `Φ (n + 1) - Φ n ≥ P - O(1 / K)`. -/
theorem Eventually.sub_le_inv_mul_of_le_add_mul {F : ℕ → ℕ → ℝ} {α P B : ℝ} (hα : 0 ≤ α)
    {l : Filter (ℕ × ℕ)}
    (hl : l = Filter.comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α))
    (hB : ∀ n m, |F n (m + 1) - F n m| ≤ B) (j : ℕ)
    (h : ∀ᶠ p in l, P ≤
      F (p.1 + 1) (p.2 + j) - F p.1 (p.2 + j) + α * (F p.1 (p.2 + 1) - F p.1 p.2))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in l, P - ε ≤ (p.1 : ℝ)⁻¹ * F p.1 p.2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  -- the length of the window
  obtain ⟨K, hK⟩ := NoMaxOrder.exists_gt (4 * α * B * (α + j + 2) / (ε / 4))
  have hK0 : 0 < K := (by positivity : 0 ≤ 4 * α * B * (α + j + 2) / (ε / 4)).trans_lt hK
  let Φ : ℕ → ℝ := fun n => K⁻¹ * ∫ x in α * n + j..α * n + j + K, F n ⌊x⌋₊
  have hstep : ∀ᶠ n in atTop, P - ε / 4 ≤ Φ (n + 1) - Φ n := by
    filter_upwards [eventually_forall_of_eventually_comap (hl ▸ h) (x := fun n => α * n)
      (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn =>
        (mul_div_cancel_right₀ α (Nat.cast_ne_zero.2 hn)).symm)) (α + K + 1)] with n hn
    have ha : 0 ≤ α * n := by positivity
    have h1 := mul_sub_le_integral_floor_sub hα (hB n) ha hK0.le j fun x hx => hn ⌊x⌋₊ <| by
      have h2 := Nat.floor_le ((by positivity : 0 ≤ α * n + α).trans hx.1)
      have h3 := Nat.lt_floor_add_one x
      exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [div_lt_iff₀ (by positivity)] at hK
    refine le_of_mul_le_mul_left ?_ hK0
    simp only [Φ]
    simp only [mul_sub K, mul_inv_cancel_left₀ hK0.ne']
    rw [Nat.cast_succ, mul_add_one, add_right_comm _ α]
    linarith
  -- comparison of `Φ n` with `F n m`
  have hG := Eventually.sub_le_inv_mul_of_le_sub hstep (show 0 < ε / 4 by positivity)
  have hl' : Tendsto (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) l (atTop ×ˢ 𝓝 α) := by
    rw [hl]; exact tendsto_comap
  have hfst : Tendsto Prod.fst l atTop := (tendsto_fst (f := atTop) (g := 𝓝 α)).comp hl'
  have hrat : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1) l (𝓝 α) :=
    (tendsto_snd (f := atTop) (g := 𝓝 α)).comp hl'
  have h0 : Tendsto (fun p : ℕ × ℕ => B * |(p.2 : ℝ) / p.1 - α| + B * (j + K + 1) * (p.1 : ℝ)⁻¹)
      l (𝓝 0) := by
    simpa using ((hrat.sub_const α).abs.const_mul B).add
      ((tendsto_inv_atTop_nhds_zero_nat.comp hfst).const_mul (B * (j + K + 1)))
  filter_upwards [hfst.eventually hG, hfst.eventually (eventually_gt_atTop 0),
    h0.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with p hp hp0 hpe
  have hp0' : (0 : ℝ) < p.1 := by exact_mod_cast hp0
  have h1 : Φ p.1 ≤ F p.1 p.2 + B * (|(p.2 : ℝ) - α * p.1| + (j + K + 1)) := by
    refine (inv_mul_integral_floor_le (hB p.1) (by positivity) hK0 p.2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hB0) _)
    have h5 := abs_sub (((p.2 : ℝ) - α * p.1)) j
    rw [Nat.abs_cast, sub_sub] at h5
    linarith
  have h2 : (p.1 : ℝ)⁻¹ * |(p.2 : ℝ) - α * p.1| = |(p.2 : ℝ) / p.1 - α| := by
    rw [div_sub' hp0'.ne', abs_div, abs_of_pos hp0', mul_comm (p.1 : ℝ), inv_mul_eq_div]
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp0'.le)
  have h4 : (p.1 : ℝ)⁻¹ * (F p.1 p.2 + B * (|(p.2 : ℝ) - α * p.1| + (j + K + 1))) =
      (p.1 : ℝ)⁻¹ * F p.1 p.2 + (B * ((p.1 : ℝ)⁻¹ * |(p.2 : ℝ) - α * p.1|) +
        B * (j + K + 1) * (p.1 : ℝ)⁻¹) := by ring
  rw [h4, h2] at h3
  linarith

/-! ### The lower bound is tight for most `n` -/

/-- One step of a window that moves with the speed `y - x`, when the inequality for the two
increments has another coefficient `α`. -/
private theorem sub_le_inv_mul_integral_floor_sub {u v : ℕ → ℝ} {α P B x y K : ℝ}
    (hB : ∀ m, |u (m + 1) - u m| ≤ B) (hx : 0 ≤ x) (hxy : x ≤ y) (hK : 0 < K)
    (h : ∀ m : ℕ, |(m : ℝ) - x| ≤ y - x + K + 1 → P ≤ v m - u m + α * (u (m + 1) - u m)) :
    P - (K⁻¹ * (4 * (y - x) * B * (y - x + 2)) + B * |y - x - α|) ≤
      K⁻¹ * (∫ z in y..y + K, v ⌊z⌋₊) - K⁻¹ * ∫ z in x..x + K, u ⌊z⌋₊ := by
  have h1 := mul_sub_le_integral_floor_sub (v := v) (P := P - B * |y - x - α|)
    (sub_nonneg.2 hxy) hB hx hK.le 0 fun z hz => ?_
  · simp only [Nat.cast_zero, add_zero, add_sub_cancel] at h1
    refine le_of_mul_le_mul_left ?_ hK
    rw [mul_sub K, mul_sub K, mul_inv_cancel_left₀ hK.ne', mul_inv_cancel_left₀ hK.ne', mul_add K,
      mul_inv_cancel_left₀ hK.ne']
    linarith
  · have h2 := Nat.floor_le (hx.trans (hxy.trans (by linarith [hz.1])) : 0 ≤ z)
    have h3 := Nat.lt_floor_add_one z
    have h4 := h ⌊z⌋₊ (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have h5 := (neg_abs_le ((y - x - α) * (u (⌊z⌋₊ + 1) - u ⌊z⌋₊)))
    rw [abs_mul] at h5
    simp only [add_zero]
    linarith [mul_le_mul_of_nonneg_left (hB ⌊z⌋₊) (abs_nonneg (y - x - α))]

/-- **The lower bound for the increments is tight for most `n`.** Let `F n m` be real numbers with
increments of size at most `B` in `m`, and let `x` be a nondecreasing sequence with
`x (n + 1) - x n → α`, for example `x n = α n`. Let
`D n m = (F (n + 1) m - F n m) + α (F n (m + 1) - F n m)`.
Assume that `D n m` is asymptotically at least `P` as `n → ∞` and `m / n → α`, and that
`F n ⌊x n⌋ / n` is asymptotically at most `P`. Then for all `η, δ > 0` there is a radius `R` such
that the set of all `n` with `D n m ≥ P + η` for every `m` with `|m - x n| ≤ R` has upper density at
most `δ`.

In the notation of `Filter.Eventually.sub_le_inv_mul_of_le_add_mul`, the increments of the window
means `Φ n` are at least the mean of `D n` over the window, up to `O(1 / K)`. Their average is at
most `P`. So the window mean of `D n` is at most `P + O(1 / K)` on average, and Markov's inequality
applies. -/
theorem exists_radius_eventually_ncard_le_mul {F : ℕ → ℕ → ℝ} {α P B : ℝ} {l : Filter (ℕ × ℕ)}
    (hl : l = Filter.comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α))
    (hB : ∀ n m, |F n (m + 1) - F n m| ≤ B)
    (h : ∀ ε > 0, ∀ᶠ p in l,
      P - ε ≤ F (p.1 + 1) p.2 - F p.1 p.2 + α * (F p.1 (p.2 + 1) - F p.1 p.2))
    {x : ℕ → ℝ} (hx : Monotone x) (hx0 : 0 ≤ x 0)
    (hxα : Tendsto (fun n => x (n + 1) - x n) atTop (𝓝 α))
    (hF : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * F n ⌊x n⌋₊ ≤ P + ε)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ᶠ N : ℕ in atTop, (({n | ∀ m : ℕ, |(m : ℝ) - x n| ≤ R →
      P + η ≤ F (n + 1) m - F n m + α * (F n (m + 1) - F n m)} ∩ Iio N).ncard : ℝ) ≤ δ * N := by
  have hxn (n : ℕ) : 0 ≤ x n := hx0.trans (hx n.zero_le)
  have hκ : 0 < δ * η / 10 := by positivity
  set κ := δ * η / 10 with hκ'
  -- the length of the window
  obtain ⟨K, hK⟩ := NoMaxOrder.exists_gt (max 0 (4 * α * B * (α + 2) / κ))
  have hK0 : 0 < K := (le_max_left _ _).trans_lt hK
  have hKκ : K⁻¹ * (4 * α * B * (α + 2)) ≤ κ := by
    rw [inv_mul_le_iff₀ hK0]
    exact ((div_lt_iff₀ hκ).1 ((le_max_right _ _).trans_lt hK)).le
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ n, Φ n = K⁻¹ * ∫ z in x n..x n + K, F n ⌊z⌋₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ n, E n = K⁻¹ * (4 * (x (n + 1) - x n) * B *
    (x (n + 1) - x n + 2)) + B * |x (n + 1) - x n - α| := ⟨_, fun _ => rfl⟩
  have hElim : Tendsto E atTop (𝓝 (K⁻¹ * (4 * α * B * (α + 2)))) := by
    have := (((hxα.const_mul 4).mul_const B).mul (hxα.add_const 2)).const_mul K⁻¹ |>.add
      ((hxα.sub_const α).abs.const_mul B)
    rw [sub_self, abs_zero, mul_zero, add_zero] at this
    exact this.congr fun n => (hE n).symm
  have hstep {P' : ℝ} : ∀ᶠ n in atTop, (∀ m : ℕ, |(m : ℝ) - x n| ≤ α + 1 + K + 1 →
      P' ≤ F (n + 1) m - F n m + α * (F n (m + 1) - F n m)) →
        P' - P ≤ Φ (n + 1) - Φ n - P + E n := by
    filter_upwards [hxα.eventually_le_const (lt_add_one α)] with n hn hm
    have := sub_le_inv_mul_integral_floor_sub (hB n) (hxn n) (hx n.le_succ) hK0
      fun m h1 => hm m (h1.trans (by linarith))
    rw [hΦ, hΦ, hE]
    linarith
  refine ⟨α + 1 + K + 1, eventually_ncard_le_mul_of_cesaro_le
    (u := fun n => Φ (n + 1) - Φ n - P + E n) (c := δ * η / 2) (fun ε hε => ?_) ?_
    ((hstep (P' := P + η)).mono fun n hn hnA => by simpa using hn hnA) hη
    (half_lt_self (mul_pos hδ hη))⟩
  · filter_upwards [hstep (P' := P - ε), eventually_forall_of_eventually_comap (hl ▸ h ε hε)
      (Tendsto.div_natCast_of_tendsto_sub hxα) (α + 1 + K + 1)] with n h1 h2
    simpa using h1 h2
  · have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (B * (K + 2) - Φ 0)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (B * (K + 2) - Φ 0)
    filter_upwards [(hElim.eventually_le_const (hKκ.trans_lt (lt_add_of_pos_right κ
      hκ))).inv_mul_sum_range_le_add hκ, hF κ hκ, h0.eventually_le_const hκ,
      eventually_ne_atTop 0] with N h1 h2 h3 hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have h5 : |(⌊x N⌋₊ : ℝ) - x N| ≤ 1 :=
      abs_le.2 ⟨by linarith [Nat.lt_floor_add_one (x N)], by linarith [Nat.floor_le (hxn N)]⟩
    have h4 : (N : ℝ)⁻¹ * Φ N ≤ (N : ℝ)⁻¹ * (F N ⌊x N⌋₊ + B * (K + 2)) := by
      rw [hΦ]
      refine mul_le_mul_of_nonneg_left ((inv_mul_integral_floor_le (hB N) (hxn N) hK0
        ⌊x N⌋₊).trans ?_) (by positivity)
      linarith [mul_le_mul_of_nonneg_left h5 ((abs_nonneg _).trans (hB 0 0))]
    rw [mul_add] at h4
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_add, mul_sub, inv_mul_cancel_left₀ hN0, mul_sub]
    rw [mul_sub] at h3
    linarith

end Filter
