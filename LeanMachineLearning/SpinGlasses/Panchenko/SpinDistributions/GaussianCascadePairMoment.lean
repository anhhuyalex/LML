/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.RandomTreePairMoment
import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadeDensity
public import LeanMachineLearning.ForMathlib.Data.Fin.CommonPrefix
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTiltedMean
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadeLaw

/-!
# Averages of a Gaussian field on a tilted Ruelle cascade

Tilt the weights of a Ruelle cascade by `exp (∑ i, f (g i))`, where the `g i` are independent copies
of a Gaussian field on the leaves. This file computes the average of `D(k ∧ l) A(g i k) A(g i l)`
for two replicas `k`, `l`, one field `i`, and any bounded measurable `A`. The average is an average
over the cascade without the tilt: at the overlap `p`, the product becomes the second moment of the
mean of `A` over the last `r - p` levels of the Parisi recursion of `f`. For one replica, the
average of `A(g i k)` is the mean of `A` over all levels.

## Main results

* `SpinGlasses.integral_cascade_tilt_gaussian_pair_eq`: the formula for two replicas.
* `SpinGlasses.integral_cascade_tilt_gaussian_mean_eq`: the formula for one replica.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.4.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, proof of Proposition 7.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

/-- **The pair average of a function of one field on the tilted cascade.** The cascade is tilted by
the density `exp (∑ i, f (field i))`. The average of `D(k ∧ l) A(field i at k) A(field i at l)` over
the replicas is the average of `D(k ∧ l) m(k ∧ l)` over the cascade without the tilt, where `m p`
is the second moment of the mean of `A` over the last `r - p` levels of the recursion of `f`. The
replicas `k` and `l` can be equal. -/
theorem integral_cascade_tilt_gaussian_pair_eq {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)} [∀ u, IsProbabilityMeasure (G u)]
    (hGm : Measurable G)
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (δ : ℕ → ℝ) {K ι : Type*} [Fintype K] [Fintype ι] (x : ι → ℝ) {A : ℝ → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ y, |A y| ≤ C) (D : Fin (r + 1) → ℝ) (k l : K) (i : ι) :
    ∫ u, ∫ ℓ, (∫ α, Real.exp (∑ i, f (x i + ∑ p : Fin r, δ p * leafLabel ℓ α p i)) ∂G u)⁻¹ ^
          Fintype.card K *
        ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ l)) *
            (A (x i + ∑ p : Fin r, δ p * leafLabel ℓ (σ k) p i) *
              A (x i + ∑ p : Fin r, δ p * leafLabel ℓ (σ l) p i)) *
          ∏ k, Real.exp (∑ i, f (x i + ∑ p : Fin r, δ p * leafLabel ℓ (σ k) p i))
            ∂Measure.pi (fun _ => G u)
      ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
    ∫ u, ∫ σ : K → Fin r → ℕ, D (Fin.prefixOverlap (σ k) (σ l)) *
      parisiRecursionMean (parisiRecursion f (r - Fin.prefixOverlap (σ k) (σ l))
          (fun q => ζ (Fin.prefixOverlap (σ k) (σ l) + q))
          fun q => δ (Fin.prefixOverlap (σ k) (σ l) + q))
        (fun z => parisiRecursionMean f A (r - Fin.prefixOverlap (σ k) (σ l))
          (fun q => ζ (Fin.prefixOverlap (σ k) (σ l) + q))
          (fun q => δ (Fin.prefixOverlap (σ k) (σ l) + q)) z ^ 2)
        (Fin.prefixOverlap (σ k) (σ l)) ζ δ (x i) ∂Measure.pi (fun _ => G u) ∂cascadeLaw(ζ) := by
  obtain ⟨g', hg', hm, h⟩ :=
    exists_measurable_integral_pi_cascade_tilt_gaussian hζ0 hζ1 δ (f := fun _ : Unit => f)
      (hf.continuous.measurable.comp measurable_snd) (fun _ => hf) hmono
  obtain ⟨M, hM⟩ := Finite.exists_le fun p => |D p|
  have key := h (K := K) (fun i => ((), x i)) hG
    (H := fun Q y => D (Q k l) * (A (y k i) * A (y l i))) (fun Q => by fun_prop)
    (C := M * (C * C)) fun Q y => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hM _) (mul_le_mul (hC _) (hC _) (abs_nonneg _)
        ((abs_nonneg _).trans (hC 0)))
        (by positivity) ((abs_nonneg _).trans (hM 0))
  rw [key]
  have h2 := integral_integral_prod_labelLaw_pi_pair_eq (volume : Measure unitInterval)
    (P := cascadeLaw(ζ)) hGm (K := K) (ι := ι) k l D (H := fun j θ => A (g' ((), x j) θ))
    (fun _ => hA.comp (hg'.comp measurable_prodMk_left)) (fun _ _ => hC _) {i}
  simpa only [Finset.prod_singleton, (hm hA hC _).1] using h2

/-- **The mean of a function of one field on the tilted cascade.** The cascade is tilted by the
density `exp (∑ i, f (field i))`. The average of `A(field i)` over the tilted cascade is the mean of
`A` over the `r` levels of the recursion of `f`. -/
theorem integral_cascade_tilt_gaussian_mean_eq {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)} [∀ u, IsProbabilityMeasure (G u)]
    (hGm : Measurable G)
    (hG : ∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ i, leafLabel u α i) / ∑' β : Fin r → ℕ,
      ∏ i, leafLabel u β i)
    {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (δ : ℕ → ℝ) {K ι : Type*} [Fintype K] [Fintype ι] (x : ι → ℝ) {A : ℝ → ℝ} (hA : Measurable A)
    {C : ℝ} (hC : ∀ y, |A y| ≤ C) (k : K) (i : ι) :
    ∫ u, ∫ ℓ, (∫ α, Real.exp (∑ i, f (x i + ∑ p : Fin r, δ p * leafLabel ℓ α p i)) ∂G u)⁻¹ ^
          Fintype.card K *
        ∫ σ : K → Fin r → ℕ, A (x i + ∑ p : Fin r, δ p * leafLabel ℓ (σ k) p i) *
          ∏ k, Real.exp (∑ i, f (x i + ∑ p : Fin r, δ p * leafLabel ℓ (σ k) p i))
            ∂Measure.pi (fun _ => G u)
      ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) ∂cascadeLaw(ζ) =
    parisiRecursionMean f A r ζ δ (x i) := by
  obtain ⟨g', hg', hm, h⟩ :=
    exists_measurable_integral_pi_cascade_tilt_gaussian hζ0 hζ1 δ (f := fun _ : Unit => f)
      (hf.continuous.measurable.comp measurable_snd) (fun _ => hf) hmono
  have h2 := integral_integral_prod_labelLaw_pi_visit_eq (volume : Measure unitInterval)
    (P := cascadeLaw(ζ)) hGm (K := K) (ι := ι) k (H := fun j θ => A (g' ((), x j) θ))
    (fun _ => hA.comp (hg'.comp measurable_prodMk_left)) (fun _ _ => hC _) {i}
  simp only [Finset.prod_singleton] at h2
  rw [h (K := K) (fun i => ((), x i)) hG (H := fun _ y => A (y k i)) (fun _ => by fun_prop)
    fun _ _ => hC _, h2,
    (hm hA hC _).2]

end SpinGlasses
