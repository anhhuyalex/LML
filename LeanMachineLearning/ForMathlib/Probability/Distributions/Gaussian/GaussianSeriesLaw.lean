/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeries
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Probability.Distributions.Gaussian.Limit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralTsumMul
import Mathlib.Probability.Independence.InfinitePi

/-!
# The law of a Gaussian series

Let `g p`, for `p` in a countable index type, be independent vectors with i.i.d. standard Gaussian
coordinates (`g ∼ infinitePi fun p => pi fun _ => 𝒩(0, 1)`) and `a p` coefficient vectors with
`∑ₚ ‖a p‖ < ∞`.  Then the series `H_a(g) = ∑ₚ a p ⬝ᵥ g p` is exactly Gaussian,
`H_a ∼ 𝒩(0, ∑ₚ ‖a p‖²)`, and finitely many such series form a Gaussian vector.  (The partial sums
are sums of independent Gaussians, and the series is their almost sure limit.)  This makes the
mixed `p`-spin Hamiltonian of `SpinGlasses/Panchenko/Foundations/MixedPSpin.lean` a Gaussian
process.

## Main declarations

* `ProbabilityTheory.map_tsum_dotProduct_eq_gaussianReal`: the law of a single Gaussian series.
* `ProbabilityTheory.hasGaussianLaw_tsum_dotProduct`: a finite family of Gaussian series is a
  Gaussian vector.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Matrix Topology ENNReal NNReal

namespace ProbabilityTheory

variable {τ : Type*} [Countable τ] {ρ : τ → Type*} [∀ p, Fintype (ρ p)]

omit [Countable τ] in
/-- Finitely many scalar products of one block `g p` of the disorder form a Gaussian vector. -/
theorem hasGaussianLaw_coord {S : Type*} [Finite S] (p : τ) (a : S → ρ p → ℝ) :
    HasGaussianLaw (fun (g : ∀ p, ρ p → ℝ) s => a s ⬝ᵥ g p) gaussianField[ρ] := by
  have := Fintype.ofFinite S
  have hp : HasGaussianLaw (fun g : ∀ p, ρ p → ℝ => g p) gaussianField[ρ] :=
    (measurePreserving_eval_infinitePi
      (fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1) p).hasLaw.hasGaussianLaw
  simpa [dotProduct] using hp.map_fun (ContinuousLinearMap.pi fun s =>
    ∑ i, a s i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i)

omit [Countable τ] in
/-- The vectors of the scalar products of the blocks `g p` are independent. -/
theorem iIndepFun_coord {S : Type*} (a : S → ∀ p, ρ p → ℝ) :
    iIndepFun (fun p (g : ∀ p, ρ p → ℝ) s => a s p ⬝ᵥ g p) gaussianField[ρ] :=
  iIndepFun_infinitePi (P := fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1)
    (X := fun p (g : ρ p → ℝ) s => a s p ⬝ᵥ g)
    fun p => measurable_pi_iff.2 fun s => measurable_dotProduct p (a s p)

/-- For `∑ₚ ‖a p‖ < ∞` the series `∑ₚ a p ⬝ᵥ g p` converges almost surely. -/
theorem ae_summable_dotProduct {a : ∀ p, ρ p → ℝ}
    (ha : Summable fun p => Real.sqrt (a p ⬝ᵥ a p)) :
    ∀ᵐ g ∂gaussianField[ρ], Summable fun p => a p ⬝ᵥ g p :=
  ae_summable_of_tsum_eLpNorm_ne_top (f := fun p (g : ∀ p, ρ p → ℝ) => a p ⬝ᵥ g p)
    (ne_top_of_le_ne_top (tsum_eLpNorm_coord_ne_top ha) (tsum_le_tsum fun _ =>
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two))

/-- **A finite family of Gaussian series is a Gaussian vector:** if `∑ₚ ‖a s p‖ < ∞` for each `s`
then `g ↦ (∑ₚ a s p ⬝ᵥ g p)_s` has a Gaussian law. The partial sums are sums of independent Gaussian
vectors, and almost sure limits of Gaussian vectors are Gaussian. -/
theorem hasGaussianLaw_tsum_dotProduct {S : Type*} [Finite S] {a : S → ∀ p, ρ p → ℝ}
    (ha : ∀ s, Summable fun p => Real.sqrt (a s p ⬝ᵥ a s p)) :
    HasGaussianLaw (fun g (s : S) => ∑' p, a s p ⬝ᵥ g p) gaussianField[ρ] := by
  have := Fintype.ofFinite S
  refine hasGaussianLaw_of_ae_tendsto (l := atTop)
    (X := fun (t : Finset τ) g s => ∑ p ∈ t, a s p ⬝ᵥ g p) (fun t => ?_)
    (measurable_pi_iff.2 fun s => measurable_tsum_dotProduct (a s)).aemeasurable ?_
  · have h := iIndepFun.hasGaussianLaw_fun_sum
      (X := fun (p : t) (g : ∀ p, ρ p → ℝ) s => a s p ⬝ᵥ g p)
      (fun p => hasGaussianLaw_coord (p : τ) fun s => a s p)
      ((iIndepFun_coord a).precomp Subtype.val_injective)
    refine h.congr (.of_forall fun g => funext fun s => ?_)
    simp only [Finset.sum_apply]
    exact Finset.sum_coe_sort t fun p => a s p ⬝ᵥ g p
  · filter_upwards [ae_all_iff.2 fun s => ae_summable_dotProduct (ha s)] with g hg
    exact tendsto_pi_nhds.2 fun s => (hg s).hasSum

/-- A Gaussian series is centered. -/
theorem integral_tsum_dotProduct_eq_zero {a : ∀ p, ρ p → ℝ}
    (ha : Summable fun p => Real.sqrt (a p ⬝ᵥ a p)) :
    ∫ g : ∀ p, ρ p → ℝ, ∑' p, a p ⬝ᵥ g p ∂gaussianField[ρ] = 0 := by
  rw [integral_tsum (fun p => (memLp_coord p (a p)).aestronglyMeasurable)
    (ne_top_of_le_ne_top (tsum_eLpNorm_coord_ne_top ha) (tsum_le_tsum fun p => by
      rw [← eLpNorm_one_eq_lintegral_eNorm (memLp_coord p (a p)).aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two))]
  refine (tsum_congr fun p => ?_).trans tsum_zero
  rw [integral_comp_eval_infinitePi (μ := fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1)
      (i := p) (f := fun g => a p ⬝ᵥ g) (measurable_dotProduct p (a p)).aestronglyMeasurable,
    integral_dotProduct_pi_gaussianReal]

/-- **The law of a Gaussian series:** for `∑ₚ ‖a p‖ < ∞`,
`∑ₚ a p ⬝ᵥ g p ∼ 𝒩(0, ∑ₚ ‖a p‖²)`. -/
theorem map_tsum_dotProduct_eq_gaussianReal {a : ∀ p, ρ p → ℝ}
    (ha : Summable fun p => Real.sqrt (a p ⬝ᵥ a p)) :
    Measure.map (fun g : ∀ p, ρ p → ℝ => ∑' p, a p ⬝ᵥ g p) gaussianField[ρ] =
      gaussianReal 0 (∑' p, a p ⬝ᵥ a p).toNNReal := by
  have hG := (hasGaussianLaw_tsum_dotProduct (a := fun _ : Unit => a) fun _ => ha).eval ()
  have h0 := integral_tsum_dotProduct_eq_zero ha
  have h := hG.map_eq_gaussianReal
  rw [h0, variance_of_integral_eq_zero hG.aemeasurable h0] at h
  simpa only [sq, integral_tsum_dotProduct_mul_tsum_dotProduct ha ha] using h

end ProbabilityTheory
