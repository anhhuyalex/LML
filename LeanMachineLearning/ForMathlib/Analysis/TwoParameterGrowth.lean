/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lower bounds for the growth of a function of two integers along a ray

The free energy of a system with `n` sites and `m` interactions grows linearly along the rays
`m ≈ α n`. A cavity argument gives a lower bound for the sum of the increment for one more site and
`α` times the increment for one more interaction. This file deduces the lower bound for the growth
rate. The two increments are needed only for the same pair `(n, m)`, so no comparison of the systems
at successive steps is necessary.

## Main results

* `Filter.Eventually.sub_le_inv_mul_of_le_add_mul`: if `P ≤ ΔₙF + α ΔₘF` eventually, then
  `P - ε ≤ F n m / n` eventually, along the pairs with `n → ∞` and `m / n → α`.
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
a bound that does not depend on `K`, since both are `α (w (a + K) - w a)` up to `O(B)`. -/
private theorem mul_integral_sub_sub_integral_sub_le {w : ℝ → ℝ}
    (hw : ∀ a b, IntervalIntegrable w volume a b) {B a α K : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hK : 0 ≤ K) (hwB : ∀ x, a ≤ x → ∀ y, a ≤ y → |w x - w y| ≤ B * (|x - y| + 1)) :
    α * (∫ x in a + α..a + α + K, (w (x + 1) - w x)) - ∫ x in a..a + K, (w (x + α) - w x) ≤
      4 * α * B * (α + 2) := by
  have hinc (c d r : ℝ) : ∫ x in c..d, (w (x + r) - w x) =
      (∫ x in d..d + r, w x) - ∫ x in c..c + r, w x := by
    have hwr : IntervalIntegrable (fun x => w (x + r)) volume c d := by
      simpa using (hw (c + r) (d + r)).comp_add_right r
    rw [intervalIntegral.integral_sub hwr (hw _ _),
      intervalIntegral.integral_comp_add_right (fun x => w x),
      intervalIntegral.integral_interval_sub_interval_comm (hw _ _) (hw _ _) (hw _ _)]
    rw [intervalIntegral.integral_symm c, intervalIntegral.integral_symm d]
    ring
  have h1 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a + K) (r := 0) (by linarith)
    le_rfl hα)
  have h2 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a) (r := 0) le_rfl le_rfl hα)
  have h3 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a + K) (r := α) (by linarith) hα
    zero_le_one)
  have h4 := abs_le.1 (abs_integral_sub_mul_le hw hB hwB (s := a) (r := α) le_rfl hα zero_le_one)
  simp only [add_zero, zero_add, one_mul] at h1 h2 h3 h4
  rw [hinc, hinc, show a + α + K = a + K + α by ring]
  have h5 := mul_le_mul_of_nonneg_left h3.2 hα
  have h6 := mul_le_mul_of_nonneg_left h4.1 hα
  have h7 : 0 ≤ α * B := mul_nonneg hα hB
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
large `n` it holds for all integers `m` at a bounded distance from `α n`. -/
private theorem eventually_forall_of_eventually_comap {α : ℝ} {p : ℕ × ℕ → Prop}
    (h : ∀ᶠ q in Filter.comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α), p q)
    (R : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - α * n| ≤ R → p (n, m) := by
  rw [eventually_comap] at h
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.1 h
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhds_iff.1 ht
  filter_upwards [hs, eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat R).eventually (gt_mem_nhds hδ)] with n hn hn0 hnδ m hm
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  refine hst (mk_mem_prod hn (hδt ?_)) (n, m) rfl
  rw [Metric.mem_ball, Real.dist_eq, div_sub' hn0'.ne', abs_div, abs_of_pos hn0', mul_comm (n : ℝ)]
  exact (div_le_div_of_nonneg_right hm hn0'.le).trans_lt hnδ

/-- **One step of the moving window.** Let `u` and `v` be the values of `F` for `n` and `n + 1`
sites. If the inequality for the two increments holds at every integer part of the points of the
shifted window, then the integral over the window of length `K` grows by at least `K P - O(1)`. -/
private theorem mul_sub_le_integral_floor_sub {u v : ℕ → ℝ} {α P B a K : ℝ} (hα : 0 ≤ α)
    (hB : ∀ m, |u (m + 1) - u m| ≤ B) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (h : ∀ x ∈ Icc (a + α) (a + α + K),
      P ≤ v ⌊x⌋₊ - u ⌊x⌋₊ + α * (u (⌊x⌋₊ + 1) - u ⌊x⌋₊)) :
    K * P - 4 * α * B * (α + 2) ≤
      (∫ x in a + α..a + α + K, v ⌊x⌋₊) - ∫ x in a..a + K, u ⌊x⌋₊ := by
  have hint := intervalIntegrable_comp_floor
  have hi1 : IntervalIntegrable (fun x => u ⌊x + 1⌋₊) volume (a + α) (a + α + K) := by
    simpa using (hint u (a + α + 1) (a + α + K + 1)).comp_add_right 1
  have hi2 : IntervalIntegrable (fun x => u ⌊x + α⌋₊) volume a (a + K) := by
    simpa using (hint u (a + α) (a + K + α)).comp_add_right α
  have h2 : ∫ x in a + α..a + α + K, (P + u ⌊x⌋₊ - α * (u ⌊x + 1⌋₊ - u ⌊x⌋₊)) ≤
      ∫ x in a + α..a + α + K, v ⌊x⌋₊ := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_const.add (hint _ _ _)).sub ((hi1.sub (hint _ _ _)).const_mul _))
      (hint _ _ _) fun x hx => ?_
    rw [Nat.floor_add_one (by linarith [hx.1] : 0 ≤ x)]
    linarith [h x hx]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add (hint _ _ _))
    ((hi1.sub (hint _ _ _)).const_mul _), intervalIntegral.integral_add intervalIntegrable_const
    (hint _ _ _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    add_sub_cancel_left, smul_eq_mul] at h2
  have h3 := mul_integral_sub_sub_integral_sub_le (hint u) ((abs_nonneg _).trans (hB 0)) hα hK
    fun x hx y hy => abs_comp_floor_sub_le hB (ha.trans hx) (ha.trans hy)
  rw [intervalIntegral.integral_sub hi2 (hint _ _ _),
    intervalIntegral.integral_comp_add_right (fun x => u ⌊x⌋₊), add_right_comm _ K α] at h3
  linarith

/-- **Growth along a ray from an inequality for the two increments.** Let `F n m` be real numbers
with increments of size at most `B` in `m`. Let `l` be the filter of the pairs `(n, m)` with
`n → ∞` and `m / n → α`, where `α ≥ 0`. Assume that eventually along `l`
`P ≤ (F (n + 1) m - F n m) + α (F n (m + 1) - F n m)`.
Then `F n m / n` is eventually at least `P - ε`, for every `ε > 0`. No bound on the increments in
`n` is needed.

If `α` is an integer and the increments in `m` do not depend on `n` and `m`, this is a telescoping
sum along `m = α n`. In general, replace `F n m` by the mean `Φ n` of `F n ⌊x⌋` over the window
`x ∈ [α n, α n + K]`, which moves at the real speed `α`. In the increment `Φ (n + 1) - Φ n` the term
`α (F n (m + 1) - F n m)` of the hypothesis cancels the effect of the motion of the window up to
`O(1 / K)`, so `Φ (n + 1) - Φ n ≥ P - O(1 / K)`. -/
theorem Eventually.sub_le_inv_mul_of_le_add_mul {F : ℕ → ℕ → ℝ} {α P B : ℝ} (hα : 0 ≤ α)
    {l : Filter (ℕ × ℕ)}
    (hl : l = Filter.comap (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) (atTop ×ˢ 𝓝 α))
    (hB : ∀ n m, |F n (m + 1) - F n m| ≤ B)
    (h : ∀ᶠ p in l, P ≤ F (p.1 + 1) p.2 - F p.1 p.2 + α * (F p.1 (p.2 + 1) - F p.1 p.2))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in l, P - ε ≤ (p.1 : ℝ)⁻¹ * F p.1 p.2 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  -- the length of the window
  obtain ⟨K, hK⟩ := NoMaxOrder.exists_gt (4 * α * B * (α + 2) / (ε / 4))
  have hK0 : 0 < K := (by positivity : 0 ≤ 4 * α * B * (α + 2) / (ε / 4)).trans_lt hK
  let Φ : ℕ → ℝ := fun n => K⁻¹ * ∫ x in α * n..α * n + K, F n ⌊x⌋₊
  have hstep : ∀ᶠ n in atTop, P - ε / 4 ≤ Φ (n + 1) - Φ n := by
    filter_upwards [eventually_forall_of_eventually_comap (hl ▸ h) (α + K + 1)] with n hn
    have ha : 0 ≤ α * n := by positivity
    have h1 := mul_sub_le_integral_floor_sub hα (hB n) ha hK0.le fun x hx => hn ⌊x⌋₊ <| by
      have h2 := Nat.floor_le ((by positivity : 0 ≤ α * n + α).trans hx.1)
      have h3 := Nat.lt_floor_add_one x
      exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [div_lt_iff₀ (by positivity)] at hK
    refine le_of_mul_le_mul_left ?_ hK0
    simp only [Φ]
    rw [mul_sub K, mul_sub K, mul_inv_cancel_left₀ hK0.ne', mul_inv_cancel_left₀ hK0.ne',
      Nat.cast_succ, mul_add_one]
    linarith
  -- comparison of `Φ n` with `F n m`
  have hG := Eventually.sub_le_inv_mul_of_le_sub hstep (show 0 < ε / 4 by positivity)
  have hl' : Tendsto (fun p : ℕ × ℕ => (p.1, (p.2 : ℝ) / p.1)) l (atTop ×ˢ 𝓝 α) := by
    rw [hl]; exact tendsto_comap
  have hfst : Tendsto Prod.fst l atTop := (tendsto_fst (f := atTop) (g := 𝓝 α)).comp hl'
  have hrat : Tendsto (fun p : ℕ × ℕ => (p.2 : ℝ) / p.1) l (𝓝 α) :=
    (tendsto_snd (f := atTop) (g := 𝓝 α)).comp hl'
  have h0 : Tendsto (fun p : ℕ × ℕ => B * |(p.2 : ℝ) / p.1 - α| + B * (K + 1) * (p.1 : ℝ)⁻¹)
      l (𝓝 0) := by
    simpa using ((hrat.sub_const α).abs.const_mul B).add
      ((tendsto_inv_atTop_nhds_zero_nat.comp hfst).const_mul (B * (K + 1)))
  filter_upwards [hfst.eventually hG, hfst.eventually (eventually_gt_atTop 0),
    h0.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with p hp hp0 hpe
  have hp0' : (0 : ℝ) < p.1 := by exact_mod_cast hp0
  have h1 : Φ p.1 ≤ F p.1 p.2 + B * (|(p.2 : ℝ) - α * p.1| + (K + 1)) := by
    simp only [Φ]
    rw [inv_mul_le_iff₀ hK0]
    refine (intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_comp_floor _ _ _)
      intervalIntegrable_const
      fun x hx => ?_).trans_eq (by rw [intervalIntegral.integral_const, add_sub_cancel_left,
        smul_eq_mul])
    have h2 := abs_comp_floor_sub_le (hB p.1) ((by positivity : 0 ≤ α * (p.1 : ℝ)).trans hx.1)
      p.2.cast_nonneg
    rw [Nat.floor_natCast] at h2
    have h3 : |x - p.2| ≤ |(p.2 : ℝ) - α * p.1| + K := by
      have h4 := abs_sub_le x (α * p.1) p.2
      rw [abs_sub_comm (α * (p.1 : ℝ)), abs_of_nonneg (sub_nonneg.2 hx.1)] at h4
      linarith [hx.2]
    linarith [le_abs_self (F p.1 ⌊x⌋₊ - F p.1 p.2),
      mul_le_mul_of_nonneg_left (add_le_add_left h3 1) hB0]
  have h2 : (p.1 : ℝ)⁻¹ * |(p.2 : ℝ) - α * p.1| = |(p.2 : ℝ) / p.1 - α| := by
    rw [div_sub' hp0'.ne', abs_div, abs_of_pos hp0', mul_comm (p.1 : ℝ), inv_mul_eq_div]
  have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp0'.le)
  have h4 : (p.1 : ℝ)⁻¹ * (F p.1 p.2 + B * (|(p.2 : ℝ) - α * p.1| + (K + 1))) =
      (p.1 : ℝ)⁻¹ * F p.1 p.2 + (B * ((p.1 : ℝ)⁻¹ * |(p.2 : ℝ) - α * p.1|) +
        B * (K + 1) * (p.1 : ℝ)⁻¹) := by ring
  rw [h4, h2] at h3
  linarith

end Filter
