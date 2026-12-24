/-
Copyright (c) 2026 Paulo Rauber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Rauber
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Image of a measure with density

## Main statements

* `map_withDensity_comp`: the image by `g` of `μ.withDensity (f ∘ g)` is
  `(μ.map g).withDensity f`.
* `map_equiv_withDensity`: the image of a measure with density by a measurable equivalence.
* `lintegral_withDensity_const_mul`: integrating against `ν.withDensity (a Q)`.
* `Integrable.ae_eq_of_withDensity_ofReal_eq`: a nonnegative integrable density is determined by
  its measure.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
  {μ : Measure α}

lemma map_withDensity_comp {g : α → γ} {f : γ → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [Measure.map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hg]
  rfl

lemma map_equiv_withDensity {e : α ≃ᵐ β} {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (f ∘ e.symm) := by
  simp_rw [← map_withDensity_comp e.measurable (hf.comp e.symm.measurable),
    Function.comp_assoc, MeasurableEquiv.symm_comp_self]
  rfl

lemma map_swap_withDensity_comp_snd {μ : Measure (α × β)} {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun ab ↦ f ab.2)).map Prod.swap =
      (μ.map Prod.swap).withDensity (fun ba ↦ f ba.1) := by
  rw [← map_withDensity_comp measurable_swap (by fun_prop)]
  rfl

/-- Integrating against `ν.withDensity (a Q)` is `a` times integrating against `Q ν`, for any
constant `a : ℝ≥0∞` (for instance a normalizing constant `a = c⁻¹`). -/
theorem lintegral_withDensity_const_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {Q G : Ω → ℝ≥0∞} {a : ℝ≥0∞} (hQ : AEMeasurable Q ν) (hG : AEMeasurable G ν) :
    ∫⁻ t, G t ∂ν.withDensity (fun x => a * Q x) = a * ∫⁻ t, G t * Q t ∂ν := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ (hQ.const_mul _) hG,
    show ∫⁻ x, ((fun x => a * Q x) * G) x ∂ν = ∫⁻ x, a * (G x * Q x) ∂ν from
      lintegral_congr fun t => by simp only [Pi.mul_apply]; ring]
  exact lintegral_const_mul'' _ (hG.mul hQ)

/-- Two almost everywhere nonnegative real densities of the same measure, one of them integrable,
agree almost everywhere. -/
theorem Integrable.ae_eq_of_withDensity_ofReal_eq {f g : α → ℝ} (hf : Integrable f μ)
    (hg : AEMeasurable g μ) (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (h : μ.withDensity (fun x => ENNReal.ofReal (f x)) =
      μ.withDensity fun x => ENNReal.ofReal (g x)) : f =ᵐ[μ] g := by
  filter_upwards [(withDensity_eq_iff hf.aemeasurable.ennreal_ofReal hg.ennreal_ofReal
    hf.lintegral_lt_top.ne).1 h, hf0, hg0] with x hx hfx hgx
  exact (ENNReal.ofReal_eq_ofReal_iff hfx hgx).1 hx

end MeasureTheory
