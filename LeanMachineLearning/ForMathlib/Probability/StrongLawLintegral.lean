/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# The strong law of large numbers for functions with values in `[0, ∞]`

The averages of a measurable function `u ≥ 0` along independent samples of a probability measure
converge almost surely to its lower integral, which may be infinite. The function itself may take
the value `∞`.

## Main results

* `ProbabilityTheory.strong_law_ae_lintegral_infinitePi`: the strong law.
-/

open Filter Finset MeasureTheory
open scoped ENNReal Topology

public section

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α]

/-- The strong law for a function with values in `[0, ∞]` and a finite integral. -/
private lemma strong_law_ae_lintegral_of_ne_top (Q : Measure α) [IsProbabilityMeasure Q]
    {u : α → ℝ≥0∞} (hu : AEMeasurable u Q) (hfin : ∫⁻ a, u a ∂Q ≠ ∞) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ i ∈ range n, u (x i)) atTop (𝓝 (∫⁻ a, u a ∂Q)) := by
  have hlt : ∀ᵐ a ∂Q, u a < ∞ := ae_lt_top' hu hfin
  have hall : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Q), ∀ i, u (x i) < ∞ :=
    ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i).quasiMeasurePreserving.ae hlt
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi Q
    (integrable_toReal_of_lintegral_ne_top hu hfin), hall] with x hx hxfin
  rw [integral_toReal hu hlt] at hx
  have h := ENNReal.tendsto_ofReal hx
  rw [ENNReal.ofReal_toReal hfin] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  rw [smul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn)]
  rw [ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  simp only [ENNReal.ofReal_toReal (hxfin _).ne]

/-- **The strong law of large numbers for `[0, ∞]`-valued functions**: the averages along
independent samples converge almost surely to the lower integral, finite or not. -/
theorem strong_law_ae_lintegral_infinitePi (Q : Measure α) [IsProbabilityMeasure Q]
    {u : α → ℝ≥0∞} (hu : AEMeasurable u Q) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ i ∈ range n, u (x i)) atTop (𝓝 (∫⁻ a, u a ∂Q)) := by
  rcases ne_or_eq (∫⁻ a, u a ∂Q) ∞ with hfin | htop
  · exact strong_law_ae_lintegral_of_ne_top Q hu hfin
  have hK (K : ℕ) : AEMeasurable (fun a => min (u a) K) Q := hu.min aemeasurable_const
  have hKfin (K : ℕ) : ∫⁻ a, min (u a) K ∂Q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top K)
      ((lintegral_mono fun a => min_le_right _ _).trans_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have hsup : ⨆ K : ℕ, ∫⁻ a, min (u a) K ∂Q = ∞ := by
    rw [← lintegral_iSup' hK (.of_forall fun a K L hKL =>
      min_le_min_left _ (Nat.cast_le.2 hKL)), ← htop]
    refine lintegral_congr fun a => ?_
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  filter_upwards [ae_all_iff.2 fun K =>
    strong_law_ae_lintegral_of_ne_top Q (hK K) (hKfin K)] with x hx
  rw [htop]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => absurd hb not_top_lt⟩
  obtain ⟨K, hbK⟩ := lt_iSup_iff.1 (hb.trans_eq hsup.symm)
  refine ((hx K).eventually_const_lt hbK).mono fun n hn => hn.trans_le ?_
  gcongr
  exact min_le_left _ _

end ProbabilityTheory

end
