/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact

/-!
# Comparison of an Euler scheme with a strict subsolution

Let `φ` be nondecreasing, and let `r` satisfy `r' < φ (r)` on `[0, 1]`. Consider an explicit Euler
scheme for `y' = φ (y)` with the step `1 / N` and an error `ε N → 0` in each step, and replace the
equation by an inequality: `y (k + 1) ≥ y k + (φ (y k) - ε N) / N`. If the scheme starts above
`r 0`, then for large `N` it stays above `r`. The function `φ` need not be continuous or Lipschitz;
for example `φ y = a + c √y` is allowed.

## Main results

* `eventually_forall_le_of_hasDerivAt_lt`: the comparison.
-/

public section

open Filter Topology Set

/-- **An Euler scheme stays above a strict subsolution.** Let `φ` be nondecreasing, let `r` be
continuous on `[0, 1]` with a derivative `r'` on `(0, 1)` that extends continuously to `[0, 1]`, and
let `r' < φ (r)` on `[0, 1]`. Let `y N 0 ≥ r 0` and
`y N (k + 1) ≥ y N k + (φ (y N k) - ε N) / N` for `k < N`, where `ε N → 0`. Then for large `N`,
`r (k / N) ≤ y N k` for all `k ≤ N`. -/
theorem eventually_forall_le_of_hasDerivAt_lt {φ r r' : ℝ → ℝ} (hφ : Monotone φ)
    (hr : ContinuousOn r (Icc 0 1)) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt r (r' t) t)
    (hr' : ContinuousOn r' (Icc 0 1)) (hφr : ContinuousOn (fun t => φ (r t)) (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, r' t < φ (r t)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {y : ℕ → ℕ → ℝ} (h0 : ∀ᶠ N in atTop, r 0 ≤ y N 0)
    (hy : ∀ᶠ N : ℕ in atTop, ∀ k < N, y N k + (N : ℝ)⁻¹ * (φ (y N k) - ε N) ≤ y N (k + 1)) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ N, r (k / N) ≤ y N k := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (hφr.sub hr')
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, r' t + 2 * δ ≤ φ (r t) := by
    refine ⟨(φ (r t₀) - r' t₀) / 2, half_pos (sub_pos.2 (h t₀ ht₀)), fun t ht => ?_⟩
    have := isMinOn_iff.1 hmin t ht
    simp only [Pi.sub_apply] at this
    linarith
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hr') δ hδ
  filter_upwards [h0, hy, hε.eventually_le_const hδ, eventually_gt_atTop 0,
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hη] with N h0 hy hεN hN hNη k
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  induction k with
  | zero => intro _; simpa using h0
  | succ k ih =>
    intro hk
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have ha : 0 ≤ (k : ℝ) / N := by positivity
    have hab : (k : ℝ) / N < (k + 1) / N := by gcongr; linarith
    have hb : ((k : ℝ) + 1) / N ≤ 1 := (div_le_one hN').2 hkN
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope r r' hab
      (hr.mono (Icc_subset_Icc ha hb)) fun t ht => hd t ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    have hlen : ((k : ℝ) + 1) / N - k / N = (N : ℝ)⁻¹ := by field_simp; ring
    have h1 := hunif ξ ⟨ha.trans hξ.1.le, hξ.2.le.trans hb⟩ (k / N) ⟨ha, hab.le.trans hb⟩ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hξ.1)]
      linarith [hξ.2])
    rw [Real.dist_eq] at h1
    have h2 := hδ' (k / N) ⟨ha, hab.le.trans hb⟩
    have h3 := hφ (ih (by omega))
    have h4 : r' ξ ≤ φ (y N k) - ε N := by linarith [(abs_lt.1 h1).2]
    have h5 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hN').le
    rw [e, hlen, mul_div_cancel₀ _ (inv_pos.2 hN').ne'] at h5
    push_cast
    linarith [hy k (by omega), ih (by omega)]
