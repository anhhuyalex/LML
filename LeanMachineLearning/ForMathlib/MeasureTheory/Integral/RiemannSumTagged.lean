/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Riemann sums of a continuous function with arbitrary tags

For a continuous function on `[a, b]`, the Riemann sums over `N` equal parts converge to the
integral whatever point of each part is chosen.

## Main results

* `norm_smul_sub_intervalIntegral_le`: the error of one term.
* `tendsto_sum_smul_tagged_intervalIntegral`: convergence for arbitrary tags.
* `tendsto_sum_smul_midpoint_intervalIntegral`: the midpoint rule.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
  {a b : ℝ}

/-- One term of a Riemann sum differs from the integral over its part by at most the oscillation
times the length. -/
theorem norm_smul_sub_intervalIntegral_le {c d η : ℝ} {y : E} (hcd : c ≤ d)
    (hf : IntervalIntegrable f volume c d) (h : ∀ x ∈ Icc c d, ‖y - f x‖ ≤ η) :
    ‖(d - c) • y - ∫ x in c..d, f x‖ ≤ η * (d - c) := by
  rw [← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub intervalIntegrable_const hf]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun x hx ↦ ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.2 hcd)])
  rw [uIoc_of_le hcd] at hx
  exact h x (Ioc_subset_Icc_self hx)

/-- The `p`-th of the `N` equal parts of `[a, b]` lies in `[a, b]`. -/
private lemma Icc_equal_part_subset (hab : a ≤ b) {N p : ℕ} (hp : p < N) :
    Icc (a + p * ((b - a) / N)) (a + (p + 1) * ((b - a) / N)) ⊆ Icc a b := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hh : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hab) hN.le
  refine Icc_subset_Icc (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)) ?_
  have : ((p : ℝ) + 1) * ((b - a) / N) ≤ N * ((b - a) / N) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hp) hh
  rw [mul_div_cancel₀ _ hN.ne'] at this
  linarith

/-- **Riemann sums with arbitrary tags** of a continuous function converge to its integral. -/
theorem tendsto_sum_smul_tagged_intervalIntegral (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (t : ℕ → ℕ → ℝ)
    (ht : ∀ N : ℕ, ∀ p < N, t N p ∈ Icc (a + p * ((b - a) / N)) (a + (p + 1) * ((b - a) / N))) :
    Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.range N, ((b - a) / N) • f (t N p)) atTop
      (𝓝 (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL : 0 ≤ b - a := sub_nonneg.2 hab
  set η := ε / (b - a + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀ + 1, fun N hN ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set h := (b - a) / N with hh
  have hh0 : 0 ≤ h := div_nonneg hL hN0.le
  have hhδ : h ≤ δ := by
    have h1 : (b - a) / δ < N := hN₀.trans (Nat.cast_lt.2 (by omega))
    rw [div_lt_iff₀ hδ] at h1
    rw [hh, div_le_iff₀ hN0, mul_comm]
    exact h1.le
  have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN0.ne'
  set c : ℕ → ℝ := fun p ↦ a + p * h with hc
  have hcsucc (p : ℕ) : c (p + 1) = c p + h := by
    simp only [hc, Nat.cast_add_one]
    ring
  have hsub (p : ℕ) (hp : p < N) : Icc (c p) (c (p + 1)) ⊆ Icc a b := by
    simpa only [hc, Nat.cast_add_one] using Icc_equal_part_subset hab hp
  have hmono (p : ℕ) : c p ≤ c (p + 1) := by rw [hcsucc]; exact le_add_of_nonneg_right hh0
  have hint (p : ℕ) (hp : p < N) : IntervalIntegrable f volume (c p) (c (p + 1)) :=
    (hf.mono (by rw [uIcc_of_le (hmono p)]; exact hsub p hp)).intervalIntegrable
  have hsum : ∫ x in a..b, f x = ∑ p ∈ Finset.range N, ∫ x in c p..c (p + 1), f x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint]
    congr 1
    · simp [hc]
    · simp only [hc, hNh, add_sub_cancel]
  have hterm (p : ℕ) (hp : p ∈ Finset.range N) :
      ‖h • f (t N p) - ∫ x in c p..c (p + 1), f x‖ ≤ η * h := by
    have hp' := Finset.mem_range.1 hp
    have htp : t N p ∈ Icc (c p) (c (p + 1)) := by
      have := ht N p hp'
      simpa only [hc, Nat.cast_add_one, ← hh] using this
    have hlen : c (p + 1) - c p = h := by rw [hcsucc, add_sub_cancel_left]
    rw [← hlen]
    refine norm_smul_sub_intervalIntegral_le (hmono p) (hint p hp') fun x hx ↦ ?_
    rw [← dist_eq_norm]
    refine hfδ _ (hsub p hp' htp) _ (hsub p hp' hx) (le_trans ?_ hhδ)
    rw [Real.dist_eq, ← hlen]
    exact abs_sub_le_of_le_of_le htp.1 htp.2 hx.1 hx.2
  rw [dist_eq_norm, hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ hterm).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, hNh, hη, div_mul_eq_mul_div,
    div_lt_iff₀ (by linarith)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

/-- **The midpoint rule** converges for a continuous function. -/
theorem tendsto_sum_smul_midpoint_intervalIntegral (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.range N,
      ((b - a) / N) • f (a + (p + 1 / 2) * ((b - a) / N))) atTop (𝓝 (∫ x in a..b, f x)) := by
  refine tendsto_sum_smul_tagged_intervalIntegral hab hf _ fun (N p : ℕ) _ ↦ ?_
  have h : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hab) (Nat.cast_nonneg _)
  exact ⟨by gcongr; linarith, by gcongr; linarith⟩
