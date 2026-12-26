/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Uniform convergence to zero from convergence along all sequences

If functions `f k` with values in `[0, ∞]`, bounded by `1`, tend to zero along every sequence of
points taken from sets `G k`, then their suprema over `G k` tend to zero. This turns a limit theorem
for deterministic sequences of parameters into a bound uniform over a good set, and so into a limit
theorem for random parameters.

## Main results

* `ENNReal.tendsto_biSup_of_forall_tendsto`: the statement above.
-/

public section

open Filter
open scoped ENNReal Topology

/-- **Convergence along all sequences in `G` is uniform over `G`.** -/
theorem ENNReal.tendsto_biSup_of_forall_tendsto {Y : ℕ → Type*} [∀ k, Nonempty (Y k)]
    (G : ∀ k, Set (Y k)) (f : ∀ k, Y k → ℝ≥0∞) (hf : ∀ k y, f k y ≤ 1)
    (h : ∀ y : ∀ k, Y k, (∀ᶠ k in atTop, (G k).Nonempty → y k ∈ G k) →
      Tendsto (fun k => f k (y k)) atTop (𝓝 0)) :
    Tendsto (fun k => ⨆ y ∈ G k, f k y) atTop (𝓝 0) := by
  have hchoose (k : ℕ) : ∃ y : Y k, ((G k).Nonempty → y ∈ G k) ∧
      (⨆ y ∈ G k, f k y) ≤ 2 * f k y := by
    rcases eq_or_ne (⨆ y ∈ G k, f k y) 0 with h0 | h0
    · rcases (G k).eq_empty_or_nonempty with hG | ⟨y, hy⟩
      · exact ⟨Classical.arbitrary _, fun hne => absurd hG hne.ne_empty, by simp [h0]⟩
      · exact ⟨y, fun _ => hy, by simp [h0]⟩
    have htop : (⨆ y ∈ G k, f k y) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun y _ => hf k y)
    obtain ⟨y, hy, hlt⟩ := lt_biSup_iff.1 (ENNReal.half_lt_self h0 htop)
    refine ⟨y, fun _ => hy, ?_⟩
    rw [mul_comm]
    exact (ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 hlt.le
  choose y hyG hy using hchoose
  have h2 := ENNReal.Tendsto.const_mul (a := 2) (h y (.of_forall hyG))
    (Or.inr ENNReal.ofNat_ne_top)
  rw [mul_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) hy
