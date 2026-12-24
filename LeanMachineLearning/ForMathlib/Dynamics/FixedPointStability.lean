/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Linear stability of fixed points of discrete dynamical systems

## Main results

The map `f` need only be differentiable within a set `s`, for instance a cone on which it is
defined.

* `HasFDerivWithinAt.eventually_tendsto_iterate`: if `s` is invariant, a fixed point whose
  derivative has norm less than one attracts the orbits of all nearby points of `s`.
* `HasFDerivWithinAt.exists_nhds_forall_exists_iterate_notMem`: let `π` be a continuous
  projection commuting with the derivative, which expands the range of `π` by a factor `c > 1` and
  expands the kernel by at most `q < c`. Then every orbit in `s` which starts near the fixed point,
  with its component in the range of `π` dominating the other one, leaves a neighbourhood.
  With `π = 1` this is instability when the derivative expands all vectors.
-/

public section

open Filter Metric
open scoped Topology

namespace HasFDerivWithinAt

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : E → E} {f' : E →L[𝕜] E} {s : Set E} {x : E}

/-- **Linear stability.** -/
theorem eventually_tendsto_iterate (hf : HasFDerivWithinAt f f' s x) (hs : Set.MapsTo f s s)
    (hx : f x = x) (h : ‖f'‖ < 1) :
    ∀ᶠ y in 𝓝[s] x, Tendsto (fun n => f^[n] y) atTop (𝓝 x) := by
  obtain ⟨c, hc, hc1⟩ := exists_between h
  have hc0 : 0 ≤ c := (norm_nonneg f').trans hc.le
  have hstep : ∀ᶠ y in 𝓝[s] x, ‖f y - x‖ ≤ c * ‖y - x‖ := by
    filter_upwards [hf.isLittleO.def (sub_pos.2 hc)] with y hy
    rw [hx] at hy
    calc ‖f y - x‖ = ‖(f y - x - f' (y - x)) + f' (y - x)‖ := by rw [sub_add_cancel]
      _ ≤ (c - ‖f'‖) * ‖y - x‖ + ‖f'‖ * ‖y - x‖ :=
        norm_add_le_of_le hy (f'.le_opNorm _)
      _ = c * ‖y - x‖ := by ring
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hstep
  filter_upwards [inter_mem (nhdsWithin_le_nhds (ball_mem_nhds x hδ)) self_mem_nhdsWithin]
    with y hy
  have hiter (n : ℕ) : f^[n] y ∈ s ∧ ‖f^[n] y - x‖ ≤ c ^ n * ‖y - x‖ := by
    induction n with
    | zero => simpa using hy.2
    | succ n ih =>
      have hmem : f^[n] y ∈ ball x δ := by
        have h0 := mem_ball_iff_norm.1 hy.1
        exact mem_ball_iff_norm.2 ((ih.2.trans (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ hc0 hc1.le))).trans_lt h0)
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ⟨hs ih.1, (hball ⟨hmem, ih.1⟩).trans (mul_le_mul_of_nonneg_left ih.2 hc0)⟩
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const ‖y - x‖
  rw [zero_mul] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hiter n).2) hlim)

/-- Near the fixed point, one step of `f` preserves the region where the component in the range of
`π` dominates, and multiplies that component by at least `d`. -/
private lemma eventually_dominant_step (hf : HasFDerivWithinAt f f' s x) (hx : f x = x)
    {π : E →L[𝕜] E} (hcomm : ∀ v, π (f' v) = f' (π v)) (hidem : ∀ v, π (π v) = π v)
    {c q d : ℝ} (hq0 : 0 ≤ q) (hπc : ∀ v, c * ‖π v‖ ≤ ‖f' (π v)‖) (hq : ∀ v, π v = 0 → ‖f' v‖ ≤ q
      * ‖v‖)
    (hdc : d < c) (hqd : q < d) :
    ∀ᶠ y in 𝓝[s] x, ‖(y - x) - π (y - x)‖ ≤ ‖π (y - x)‖ →
      d * ‖π (y - x)‖ ≤ ‖π (f y - x)‖ ∧ ‖(f y - x) - π (f y - x)‖ ≤ ‖π (f y - x)‖ := by
  set K : ℝ := ‖π‖ + ‖ContinuousLinearMap.id 𝕜 E - π‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := min ((c - d) / (2 * K)) ((d - q) / (2 * K)) with hε
  have hε0 : 0 < ε := lt_min (div_pos (sub_pos.2 hdc) (by positivity))
    (div_pos (sub_pos.2 hqd) (by positivity))
  have h1 : ε * (2 * K) ≤ c - d := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have h2 : ε * (2 * K) ≤ d - q := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [hf.isLittleO.def hε0] with y hy hdom
  rw [hx] at hy
  set v := y - x with hv
  set r := f y - x - f' v with hr
  have hfy : f y - x = f' v + r := by rw [hr]; abel
  have hvn : ‖v‖ ≤ 2 * ‖π v‖ := by
    calc ‖v‖ = ‖π v + (v - π v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖π v‖ + ‖π v‖ := norm_add_le_of_le le_rfl hdom
      _ = 2 * ‖π v‖ := by ring
  have hrn : ‖r‖ ≤ ε * (2 * ‖π v‖) := hy.trans (mul_le_mul_of_nonneg_left hvn hε0.le)
  have hπr : ‖π r‖ ≤ ‖π‖ * (ε * (2 * ‖π v‖)) :=
    (π.le_opNorm r).trans (mul_le_mul_of_nonneg_left hrn (norm_nonneg _))
  have hρr : ‖r - π r‖ ≤ ‖ContinuousLinearMap.id 𝕜 E - π‖ * (ε * (2 * ‖π v‖)) := by
    have := (ContinuousLinearMap.id 𝕜 E - π).le_opNorm r
    simp only [sub_apply, ContinuousLinearMap.id_apply] at this
    exact this.trans (mul_le_mul_of_nonneg_left hrn (norm_nonneg _))
  have hlow : c * ‖π v‖ - ‖π‖ * (ε * (2 * ‖π v‖)) ≤ ‖π (f y - x)‖ := by
    rw [hfy, map_add, hcomm]
    have := norm_sub_norm_le (f' (π v)) (-π r)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hπc v]
  have hup : ‖(f y - x) - π (f y - x)‖
      ≤ q * ‖π v‖ + ‖ContinuousLinearMap.id 𝕜 E - π‖ * (ε * (2 * ‖π v‖)) := by
    have hsplit : (f y - x) - π (f y - x) = f' (v - π v) + (r - π r) := by
      rw [hfy, map_add, hcomm]; simp only [map_sub]; abel
    have hker : π (v - π v) = 0 := by rw [map_sub, hidem, sub_self]
    rw [hsplit]
    refine norm_add_le_of_le ((hq _ hker).trans ?_) hρr
    exact mul_le_mul_of_nonneg_left hdom hq0
  have hπv := norm_nonneg (π v)
  have hKπ : ‖π‖ ≤ K := by rw [hK]; linarith [norm_nonneg (ContinuousLinearMap.id 𝕜 E - π)]
  have hKρ : ‖ContinuousLinearMap.id 𝕜 E - π‖ ≤ K := by rw [hK]; linarith [norm_nonneg π]
  have ha : ‖π‖ * (ε * 2) ≤ c - d :=
    (mul_le_mul_of_nonneg_right hKπ (by positivity)).trans (by linarith)
  have hb : ‖ContinuousLinearMap.id 𝕜 E - π‖ * (ε * 2) ≤ d - q :=
    (mul_le_mul_of_nonneg_right hKρ (by positivity)).trans (by linarith)
  have hd : d * ‖π v‖ ≤ ‖π (f y - x)‖ := by
    nlinarith [mul_le_mul_of_nonneg_right ha hπv]
  refine ⟨hd, hup.trans (le_trans ?_ hd)⟩
  nlinarith [mul_le_mul_of_nonneg_right hb hπv]

/-- **Linear instability.** -/
theorem exists_nhds_forall_exists_iterate_notMem (hf : HasFDerivWithinAt f f' s x)
    (hs : Set.MapsTo f s s) (hx : f x = x) {π : E →L[𝕜] E} (hcomm : ∀ v, π (f' v) = f' (π v))
    (hidem : ∀ v, π (π v) = π v) {c q : ℝ} (hc : 1 < c) (hq0 : 0 ≤ q) (hqc : q < c)
    (hπc : ∀ v, c * ‖π v‖ ≤ ‖f' (π v)‖) (hq : ∀ v, π v = 0 → ‖f' v‖ ≤ q * ‖v‖) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ s ∩ U, y ≠ x → ‖(y - x) - π (y - x)‖ ≤ ‖π (y - x)‖ → ∃ n, f^[n] y ∉ U := by
  obtain ⟨d, hd, hdc⟩ := exists_between (max_lt hc hqc)
  have hd1 : 1 < d := (le_max_left _ _).trans_lt hd
  have hstep := eventually_dominant_step hf hx hcomm hidem hq0 hπc hq hdc
    ((le_max_right _ _).trans_lt hd)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hstep
  refine ⟨ball x δ, ball_mem_nhds x hδ, fun y hy hne hdom => ?_⟩
  by_contra! hstay
  have hiter (n : ℕ) : f^[n] y ∈ s ∧ ‖(f^[n] y - x) - π (f^[n] y - x)‖ ≤ ‖π (f^[n] y - x)‖
      ∧ d ^ n * ‖π (y - x)‖ ≤ ‖π (f^[n] y - x)‖ := by
    induction n with
    | zero => exact ⟨hy.1, hdom, by simp⟩
    | succ n ih =>
      have h := hball ⟨hstay n, ih.1⟩ ih.2.1
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ⟨hs ih.1, h.2, (mul_le_mul_of_nonneg_left ih.2.2 (zero_le_one.trans hd1.le)).trans h.1⟩
  have h0 : 0 < ‖π (y - x)‖ := by
    refine (norm_nonneg _).lt_of_ne fun h => hne (sub_eq_zero.1 (norm_le_zero_iff.1 ?_))
    rw [← h] at hdom
    have hz : π (y - x) = 0 := norm_eq_zero.1 h.symm
    rwa [hz, sub_zero] at hdom
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖π‖ * δ / ‖π (y - x)‖) hd1
  rw [div_lt_iff₀ h0] at hn
  have hle := (π.le_opNorm (f^[n] y - x)).trans
    (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 (hstay n)).le (norm_nonneg π))
  linarith [(hiter n).2.2]

end HasFDerivWithinAt
