/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# Pratt's lemma: dominated convergence with a moving dominating function

Mathlib's dominated convergence theorem requires one integrable bound for the whole family. Pratt's
lemma lets the bound `G i` depend on the index, provided `G i → g` almost everywhere and
`∫ G i → ∫ g`. It is deduced from Scheffé's lemma in Tau Ceti
(`MeasureTheory.tendsto_integral_norm_of_norm_le_of_tendsto_integral`), applied to `f i - F`.

If the moving bound is a multiple of a density `Z i`, the lemma says that integrals of bounded
functions pass to the limit together with the densities.

## Main results

* `MeasureTheory.tendsto_integral_of_norm_le_of_tendsto_integral`: Pratt's lemma.
* `MeasureTheory.tendsto_integral_smul_of_tendsto_integral`: if nonnegative `Z i` converge to `Z₀`
  together with their integrals, and `f i → F` with `‖f i‖ ≤ C`, then `∫ Z i • f i → ∫ Z₀ • F`.

## References

* J. W. Pratt, *On interchanging limits and integrals*, Ann. Math. Statist. **31** (1960), 74--77.
-/

public section

open Filter Topology

namespace MeasureTheory

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}
  [NormedAddCommGroup E] {f : ι → α → E} {G : ι → α → ℝ} {F : α → E} {g : α → ℝ}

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
  have hfi : ∀ᶠ i in l, Integrable (f i) μ := by
    filter_upwards [hf, hG, hle] with i h1 h2 h3 using h2.mono' h1 h3
  have h := tendsto_integral_norm_of_norm_le_of_tendsto_integral (f := fun i a => f i a - F a)
    (g := fun i a => G i a + ‖F a‖) (G := fun a => g a + ‖F a‖) (hf.mono fun i hi => hi.sub hF)
    (hG.mono fun i hi => hi.add hFi.norm) (hg.add hFi.norm)
    (hle.mono fun i hi => hi.mono fun a ha => (norm_sub_le _ _).trans (add_le_add_left ha _))
    (hflim.mono fun a ha => by simpa using ha.sub_const (F a))
    (hGlim.mono fun a ha => ha.add_const _) (by
      rw [integral_add hg hFi.norm]
      exact (hint.add_const _).congr' (hG.mono fun i hi => (integral_add hi hFi.norm).symm))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hfi.mono fun i hi => ?_) h)
  rw [← integral_sub hi hFi]
  exact norm_integral_le_integral_norm _

/-- **Bounded functions against converging densities.** Let `Z i ≥ 0` converge to `Z₀` almost
everywhere and `∫ Z i → ∫ Z₀`. If `f i → F` almost everywhere and `‖f i‖ ≤ C`, then
`∫ Z i • f i → ∫ Z₀ • F`. -/
theorem tendsto_integral_smul_of_tendsto_integral [l.IsCountablyGenerated] {Z : ι → α → ℝ}
    {Z₀ : α → ℝ} {C : ℝ} (hZ : ∀ᶠ i in l, Integrable (Z i) μ) (hZ₀ : Integrable Z₀ μ)
    (hZ0 : ∀ᶠ i in l, 0 ≤ᵐ[μ] Z i) (hZlim : ∀ᵐ a ∂μ, Tendsto (fun i => Z i a) l (𝓝 (Z₀ a)))
    (hint : Tendsto (fun i => ∫ a, Z i a ∂μ) l (𝓝 (∫ a, Z₀ a ∂μ)))
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hC : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖f i a‖ ≤ C)
    (hflim : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 (F a))) :
    Tendsto (fun i => ∫ a, Z i a • f i a ∂μ) l (𝓝 (∫ a, Z₀ a • F a ∂μ)) := by
  refine tendsto_integral_of_norm_le_of_tendsto_integral (G := fun i a => Z i a * C)
    (g := fun a => Z₀ a * C) ?_ (hZ.mono fun i hi => hi.mul_const C) (hZ₀.mul_const C) ?_ ?_
    (hZlim.mono fun a ha => ha.mul_const C) (by
      simpa only [integral_mul_const] using hint.mul_const C)
  · filter_upwards [hZ, hf] with i h1 h2 using h1.aestronglyMeasurable.smul h2
  · filter_upwards [hZ0, hC] with i h1 h2
    filter_upwards [h1, h2] with a h3 h4
    rw [norm_smul, Real.norm_of_nonneg h3]
    exact mul_le_mul_of_nonneg_left h4 h3
  · filter_upwards [hZlim, hflim] with a h1 h2 using h1.smul h2

end MeasureTheory
