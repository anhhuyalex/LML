/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pratt's lemma: dominated convergence with a moving dominating function

Mathlib's dominated convergence theorem requires one integrable bound for the whole family. Pratt's
lemma lets the bound `G i` depend on the index, provided `G i → g` almost everywhere and
`∫ G i → ∫ g`.

## Main results

* `MeasureTheory.tendsto_integral_of_norm_le_of_tendsto_integral`: Pratt's lemma.

## References

* J. W. Pratt, *On interchanging limits and integrals*, Ann. Math. Statist. **31** (1960), 74--77.
-/

public section

open Filter Topology

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}
  [NormedAddCommGroup E] {f : ι → α → E} {G : ι → α → ℝ} {F : α → E} {g : α → ℝ}

/-- Scheffé's lemma: if `G i → g` a.e., `g ≥ 0`, `G i ≥ 0` and `∫ G i → ∫ g`, then
`G i → g` in `L¹`. -/
private theorem tendsto_integral_abs_sub_of_nonneg [l.IsCountablyGenerated]
    (hG : ∀ᶠ i in l, Integrable (G i) μ) (hg : Integrable g μ)
    (hG0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] G i) (hg0 : 0 ≤ᵐ[μ] g)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => G i a) l (𝓝 (g a)))
    (hint : Tendsto (fun i => ∫ a, G i a ∂μ) l (𝓝 (∫ a, g a ∂μ))) :
    Tendsto (fun i => ∫ a, |G i a - g a| ∂μ) l (𝓝 0) := by
  have hneg : Tendsto (fun i => ∫ a, max (g a - G i a) 0 ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
      (F := fun i a => max (g a - G i a) 0) (f := fun _ => (0 : ℝ)) g
      (hG.mono fun i hi => (hg.sub hi).pos_part.aestronglyMeasurable)
      (hG0.mono fun i hi => by
        filter_upwards [hi, hg0] with a ha hga
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by simpa using ha) hga) hg
      (hlim.mono fun a ha => by
        have := ((tendsto_const_nhds (x := g a)).sub ha).max (tendsto_const_nhds (x := (0 : ℝ)))
        rwa [sub_self, max_self] at this)
    simpa using h
  have h := (hint.sub_const (∫ a, g a ∂μ)).add (hneg.const_mul 2)
  rw [sub_self, mul_zero, add_zero] at h
  refine h.congr' (hG.mono fun i hi => ?_)
  have hp : Integrable (fun a => max (g a - G i a) 0) μ := (hg.sub hi).pos_part
  rw [← integral_sub hi hg, ← integral_const_mul,
    ← integral_add (f := fun a => G i a - g a) (hi.sub hg) (hp.const_mul 2)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  rcases le_total (G i a) (g a) with h' | h'
  · simp only [abs_of_nonpos (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h')]; ring
  · simp only [abs_of_nonneg (sub_nonneg.2 h'), max_eq_right (sub_nonpos.2 h')]; ring

variable [NormedSpace ℝ E]

/-- **Pratt's lemma** (dominated convergence with moving bounds): if `‖f i‖ ≤ G i`, `f i → F` and
`G i → g` almost everywhere, and `∫ G i → ∫ g`, then `∫ f i → ∫ F`. -/
theorem tendsto_integral_of_norm_le_of_tendsto_integral [l.IsCountablyGenerated]
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hG : ∀ᶠ i in l, Integrable (G i) μ) (hg : Integrable g μ)
    (hle : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖f i a‖ ≤ G i a)
    (hflim : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 (F a)))
    (hGlim : ∀ᵐ a ∂μ, Tendsto (fun i => G i a) l (𝓝 (g a)))
    (hint : Tendsto (fun i => ∫ a, G i a ∂μ) l (𝓝 (∫ a, g a ∂μ))) :
    Tendsto (fun i => ∫ a, f i a ∂μ) l (𝓝 (∫ a, F a ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hF : AEStronglyMeasurable F μ := by
    obtain ⟨u, hu⟩ := l.exists_seq_tendsto
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hf)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n => f (u (n + N)))
      (fun n => hN _ (Nat.le_add_left _ _)) (hflim.mono fun a ha => ?_)
    exact ha.comp (hu.comp (tendsto_add_atTop_nat N))
  have hFg : ∀ᵐ a ∂μ, ‖F a‖ ≤ g a := by
    obtain ⟨u, hu⟩ := l.exists_seq_tendsto
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hle)
    have hu' := hu.comp (tendsto_add_atTop_nat N)
    filter_upwards [ae_all_iff.2 fun n => hN (n + N) (Nat.le_add_left _ _), hflim, hGlim]
      with a h1 h2 h3
    exact le_of_tendsto_of_tendsto' (h2.comp hu').norm (h3.comp hu') h1
  have hFi : Integrable F μ := hg.mono' hF hFg
  have hg0 : 0 ≤ᵐ[μ] g := hFg.mono fun a ha => (norm_nonneg _).trans ha
  have hG0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] G i :=
    hle.mono fun i hi => hi.mono fun a ha => (norm_nonneg _).trans ha
  have hfi : ∀ᶠ i in l, Integrable (f i) μ := by
    filter_upwards [hf, hG, hle] with i h1 h2 h3 using h2.mono' h1 h3
  -- the part of `‖f i - F‖` below `2 g` is handled by ordinary dominated convergence
  have hmin : Tendsto (fun i => ∫ a, min ‖f i a - F a‖ (2 * g a) ∂μ) l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
      (F := fun i a => min ‖f i a - F a‖ (2 * g a)) (f := fun _ => (0 : ℝ))
      (fun a => 2 * g a)
      (hf.mono fun i hi => (hi.sub hF).norm.inf (hg.const_mul 2).aestronglyMeasurable)
      (.of_forall fun i => hg0.mono fun a ha => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (mul_nonneg zero_le_two ha))]
        exact min_le_right _ _) (hg.const_mul 2) (by
        filter_upwards [hflim, hg0] with a ha hga
        have := ((ha.sub_const (F a)).norm).min (tendsto_const_nhds (x := 2 * g a))
        rwa [sub_self, norm_zero, min_eq_left (mul_nonneg zero_le_two hga)] at this)
    simpa using h
  have h := hmin.add (tendsto_integral_abs_sub_of_nonneg hG hg hG0 hg0 hGlim hint)
  rw [add_zero] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ h)
  filter_upwards [hf, hG, hle, hfi] with i h1 h2 h3 h4
  have hm : Integrable (fun a => min ‖f i a - F a‖ (2 * g a)) μ :=
    (h4.sub hFi).norm.inf (hg.const_mul 2)
  rw [← integral_sub h4 hFi, ← integral_add (g := fun a => |G i a - g a|) hm (h2.sub hg).abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (h4.sub hFi).norm (hm.add (h2.sub hg).abs) ?_)
  filter_upwards [h3, hFg] with a ha hFa
  have hsum : ‖f i a - F a‖ ≤ 2 * g a + |G i a - g a| := by
    linarith [norm_sub_le (f i a) (F a), le_abs_self (G i a - g a)]
  change _ ≤ min ‖f i a - F a‖ (2 * g a) + |G i a - g a|
  rw [min_add, le_min_iff]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _), hsum⟩

end MeasureTheory
