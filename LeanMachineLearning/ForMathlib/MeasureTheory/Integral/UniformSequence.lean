/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# From every deterministic sequence of environments to a random one

Suppose that for every sequence of *good* environments `x k ∈ G k` the quantities `f k (x k)`
tend to zero, that `f k` is uniformly bounded and that a random environment is good with probability
tending to one. Then the mean of `f k` tends to zero. The spaces may depend on `k`, and neither `f`
nor `G` need be measurable.

This is the usual way to pass from a statement about deterministic parameters to one about random
parameters which are independent of the rest. It is in no source in this form.

## Main results

* `MeasureTheory.tendsto_lintegral_of_forall_seq`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (μ k)] {f : ∀ k, Ω k → ℝ≥0∞} {G : ∀ k, Set (Ω k)} {C : ℝ≥0∞}

/-- Let `f k ≤ C < ∞` and let the environment lie in `G k` with probability tending to one. If
`f k (x k) → 0` for every sequence with `x k ∈ G k` eventually, then `∫⁻ f k ∂(μ k) → 0`. -/
theorem tendsto_lintegral_of_forall_seq (hC : C ≠ ∞) (hf : ∀ k x, f k x ≤ C)
    (hG : Tendsto (fun k => μ k (G k)ᶜ) atTop (𝓝 0))
    (h : ∀ x : ∀ k, Ω k, (∀ᶠ k in atTop, x k ∈ G k) → Tendsto (fun k => f k (x k)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ ω, f k ω ∂μ k) atTop (𝓝 0) := by
  set b : ℕ → ℝ≥0∞ := fun k => ⨆ y ∈ G k, f k y with hb
  have hne : ∀ᶠ k in atTop, (G k).Nonempty := by
    filter_upwards [hG.eventually_lt_const zero_lt_one] with k hk
    refine ne_empty_iff_nonempty.1 fun he => ?_
    simp [he] at hk
  have hchoose (k : ℕ) : ∃ y : Ω k, (G k).Nonempty → y ∈ G k ∧ b k ≤ f k y + (k : ℝ≥0∞)⁻¹ := by
    have : Nonempty (Ω k) := nonempty_of_isProbabilityMeasure (μ k)
    by_cases hk : (G k).Nonempty
    swap
    · exact ⟨Classical.arbitrary _, fun h => absurd h hk⟩
    by_contra! hcon
    have hle : b k ≤ b k - (k : ℝ≥0∞)⁻¹ := iSup₂_le fun y hy =>
      ENNReal.le_sub_of_add_le_right (by
        simpa using (fun h0 : k = 0 => by
          obtain ⟨y, hy⟩ := hk
          simpa [h0] using (hcon y).2 hy)) ((hcon y).2 hy).le
    have htop : b k ≠ ∞ := ne_top_of_le_ne_top hC (iSup₂_le fun y _ => hf k y)
    obtain ⟨y, hy⟩ := hk
    have h0 : b k ≠ 0 := fun h0 => by
      have := (hcon y).2 hy
      simp [h0] at this
    exact hle.not_gt (ENNReal.sub_lt_self htop h0 (by simp))
  choose x hx using hchoose
  have hxG : ∀ᶠ k in atTop, x k ∈ G k := hne.mono fun k hk => (hx k hk).1
  have hbound : Tendsto b atTop (𝓝 0) := by
    have hlim := (h x hxG).add ENNReal.tendsto_inv_nat_nhds_zero
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => zero_le) (hne.mono fun k hk => (hx k hk).2)
  have hsum := (ENNReal.Tendsto.const_mul hG (Or.inr hC)).add hbound
  rw [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun k => ?_
  calc ∫⁻ ω, f k ω ∂μ k
      ≤ ∫⁻ ω, (G k)ᶜ.indicator (fun _ => C) ω + b k ∂μ k := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ G k
        · exact (le_iSup₂ (f := fun y _ => f k y) ω hω).trans le_add_self
        · rw [indicator_of_mem (mem_compl hω)]
          exact (hf k ω).trans le_self_add
    _ = ∫⁻ ω, (G k)ᶜ.indicator (fun _ => C) ω ∂μ k + b k := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ C * μ k (G k)ᶜ + b k := add_le_add_left (lintegral_indicator_const_le _ _) _

end MeasureTheory
