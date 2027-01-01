/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.IndependentUnion
import TauCeti.Probability.Distributions.Gaussian.Maximum
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Lower bounds for the expected maximum of independent variables

Let `X i`, `i ∈ ι`, be independent with the common law `μ`, and let `δ ≥ 0`. The maximum is larger
than `δ` with probability at least `1 - exp (-|ι| μ (δ, ∞))`, and it is always at least `X i` for a
fixed `i`. Hence `E max X ≥ δ (1 - exp (-|ι| μ (δ, ∞))) - ∫ x⁻ dμ`.

For standard Gaussian variables a different argument gives the best possible constant, see
`ProbabilityTheory.iIndepFun.sqrt_log_card_div_le_integral_sup'`.

## Main results

* `ProbabilityTheory.iIndepFun.mul_one_sub_exp_sub_integral_negPart_le_integral_sup'`: the bound for
  a general law.
* `ProbabilityTheory.integral_negPart_gaussianReal`: the last term for a standard Gaussian law.

## References

* R. van Handel, *Probability in High Dimension*, lecture notes, Princeton University, 2016,
  Lemma 6.4.
-/

open MeasureTheory Set
open Real (exp)

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ}

/-- **The expected maximum of independent variables with a common law `μ`** (the proof of van
Handel, Lemma 6.4) is at least `δ (1 - exp (-|ι| μ (δ, ∞))) - ∫ x⁻ dμ`, for every `δ ≥ 0`. -/
theorem iIndepFun.mul_one_sub_exp_sub_integral_negPart_le_integral_sup' {μ : Measure ℝ}
    (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (hμ : Integrable id μ) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    δ * (1 - exp (-(Fintype.card ι * μ.real (Ioi δ)))) - ∫ x, x⁻ ∂μ ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂P := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := hX.mul_one_sub_exp_neg_sum_sub_le_integral_sup' (s := Finset.univ)
    (fun i _ => (hlaw i).integrable hμ) (Finset.mem_univ i₀) hδ
  have hneg : ∫ ω, (X i₀ ω)⁻ ∂P = ∫ x, x⁻ ∂μ :=
    (hlaw i₀).integral_comp (f := fun x : ℝ => x⁻) (by fun_prop)
  rw [hneg] at h
  refine le_trans ?_ h
  have := hX.isProbabilityMeasure
  gcongr
  rw [← nsmul_eq_mul, Fintype.card, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  refine ((hlaw i).measureReal_eq (p := (δ < ·)) measurableSet_Ioi).ge.trans ?_
  exact measureReal_mono fun ω (hω : δ < X i ω) => hω.le

/-- The mean negative part of a standard Gaussian variable is the density at `0`. -/
theorem integral_negPart_gaussianReal : ∫ x, x⁻ ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 0 := by
  have h1 : ∫ x : ℝ, x⁺ ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 0 := by
    rw [← setIntegral_Ici_id_gaussianReal, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, (not_le.1 hx).le]
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) := IsGaussian.integrable_id
  have hp : Integrable (fun x : ℝ => x⁺) (gaussianReal 0 1) := hid.pos_part
  have hn : Integrable (fun x : ℝ => x⁻) (gaussianReal 0 1) := hid.neg_part
  have h2 : ∫ x : ℝ, (x⁺ - x⁻) ∂(gaussianReal 0 1) = 0 := by
    simp [posPart_sub_negPart]
  rw [integral_sub hp hn, h1] at h2
  linarith

end ProbabilityTheory
