/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.DiagonalMatrixPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogBoundedMixture
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPrice
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianPriceEntropy
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.LogBoundedDeriv
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The derivative of the mean entropy of a mixture along a Gaussian path

Let `Z p = ∫ h (ℓ ξ p) dP(ξ)`, where `h > 0` has two derivatives bounded by `C * h` and `ℓ ξ` is a
random continuous linear map. If the parameter `p` is a pair of `τ s` and a Gaussian vector
`A s *ᵥ g`, then the mean of `Z log Z` is differentiable in `s`, and no growth condition is needed.

In a model of statistical inference `ξ` is the hidden variable, `h` is the likelihood of the
observations as a function of the linear statistics of `ξ`, and `Z` is the partition function. The
Gaussian vector contains the design and the noise, and `τ` the strengths of the observations.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_mul_log_mixture`
* `ProbabilityTheory.hasDerivAt_integral_mul_log_mixture_mul`: the case of independent coordinates
  whose standard deviations change.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, arXiv:1708.03395, Appendix A.5, for
  the partition function of a generalized linear model.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped Topology

namespace ProbabilityTheory

variable {ι κ T F X : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace X] {P : Measure X} [NeZero P]

local notation "γⁿ" => Measure.pi fun _ : ι => gaussianReal 0 1

/-- **The derivative of the mean of `Z log Z` for a mixture `Z`, along a Gaussian path.** The first
two derivatives of `h > 0` are at most `C * h` (`hh`), the norm of the random linear map `ℓ ξ` has
all exponential moments, and its restriction to the coordinates of the Gaussian vector is almost
surely bounded by `a`. -/
theorem hasDerivAt_integral_mul_log_mixture [DecidableEq κ] {h : F → ℝ} {C a : ℝ}
    {ℓ : X → T × (κ → ℝ) →L[ℝ] F} {Z : T × (κ → ℝ) → ℝ} (hZ : ∀ p, Z p = ∫ ξ, h (ℓ ξ p) ∂P)
    (hh : HasLogBoundedDerivs h C) (hℓ : AEStronglyMeasurable ℓ P)
    (he : ∀ c : ℝ, Integrable (fun ξ => exp (c * ‖ℓ ξ‖)) P) (ha0 : 0 ≤ a)
    (ha : ∀ᵐ ξ ∂P, ∀ y, ‖ℓ ξ (0, y)‖ ≤ a * ‖y‖) {τ τ' : ℝ → T} {t : ℝ}
    (hτ : ∀ᶠ s in 𝓝 t, HasDerivAt τ (τ' s) s) (hτ' : ContinuousAt τ' t) {A A' : ℝ → Matrix κ ι ℝ}
    (hA : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s)
    (hA' : ∀ l i, ContinuousAt (fun s => A' s l i) t) :
    HasDerivAt (fun s => ∫ g, Z (τ s, A s *ᵥ g) * log (Z (τ s, A s *ᵥ g)) ∂γⁿ)
      ((∑ l, ∑ k, (∑ i, A' t l i * A t k i) *
        ∫ g, (fderiv ℝ (fun y => Z (τ t, y)) (A t *ᵥ g) (Pi.single l 1) *
          fderiv ℝ (fun y => Z (τ t, y)) (A t *ᵥ g) (Pi.single k 1) / Z (τ t, A t *ᵥ g) +
          (log (Z (τ t, A t *ᵥ g)) + 1) *
            fderiv ℝ (fun y => fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single l 1))
              (A t *ᵥ g) (Pi.single k 1)) ∂γⁿ) +
        ∫ g, (log (Z (τ t, A t *ᵥ g)) + 1) * fderiv ℝ Z (τ t, A t *ᵥ g) (τ' t, 0) ∂γⁿ) t := by
  obtain rfl : Z = fun p => ∫ ξ, h (ℓ ξ p) ∂P := funext hZ
  obtain ⟨hZC, -, -⟩ := contDiff_two_integral_comp_clm hh hℓ he
  have hZp (p : T × (κ → ℝ)) : 0 < ∫ ξ, h (ℓ ξ p) ∂P :=
    integral_pos_comp_clm hh.differentiable hh.pos hh.norm_fderiv_le hℓ he p
  obtain ⟨K, hK⟩ := exists_forall_mixture_le_exp_norm hh hℓ he ha (τ t) (‖τ' t‖ + 1)
  have hexp (y : κ → ℝ) : exp (C * a * ‖y‖) ≤ exp (C * a * ∑ l, |y l|) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun l =>
        Finset.single_le_sum (f := fun l => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
      (mul_nonneg hh.nonneg ha0))
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((hZp (τ t, 0)).le.trans (hK.self_of_nhds 0).1) (exp_pos _)
  have hle {b : ℝ} {y : κ → ℝ} (hb : b ≤ K * exp (C * a * ‖y‖)) :
      b ≤ K * exp (C * a * ∑ l, |y l|) := hb.trans (mul_le_mul_of_nonneg_left (hexp y) hK0)
  have hsec (y w : κ → ℝ) := fderiv_section_apply (hZC.differentiable two_ne_zero) (τ t) y w
  refine hasDerivAt_integral_mul_log_comp_prodMk_mulVec_pi_gaussianReal (hZC.of_le one_le_two) hZp
    (C := K) (c := C * a) ?_ (hZC.comp (contDiff_prodMk_right _)) (fun k l y => ?_) hA hA'
  · filter_upwards [hτ, hτ.self_of_nhds.continuousAt.eventually hK,
      hτ'.norm.eventually_lt_const (lt_add_one ‖τ' t‖)] with s h1 h2 h3
    exact ⟨h1, fun y => hle (h2 y).1, fun y => hle (h2 y).2.1,
      fun l y => hle (by simpa [Pi.norm_single] using (h2 y).2.2.1 (Pi.single l 1)),
      fun y => hle ((h2 y).2.2.2.1 _ h3.le)⟩
  · have h1 := (hK.self_of_nhds y).2.2.2.2 (Pi.single l 1) (Pi.single k 1)
    have hd2 : Differentiable ℝ fun p => fderiv ℝ (fun p => ∫ ξ, h (ℓ ξ p) ∂P) p
        ((0 : T), (Pi.single l 1 : κ → ℝ)) :=
      ((hZC.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero).clm_apply
        (differentiable_const _)
    simp only [hsec]
    rw [fderiv_section_apply hd2]
    exact hle (by simpa [Pi.norm_single] using h1)

/-- **The derivative of the mean of `Z log Z` for a mixture `Z` in the standard deviations.** The
parameter of the mixture is the pair of `τ s` and the Gaussian vector with the independent
coordinates `a l s * g l`. The derivatives of `Z` are written as averages over the mixture, with the
images `ℓ ξ (0, Pi.single l 1)` of the unit vectors as directions. -/
theorem hasDerivAt_integral_mul_log_mixture_mul [DecidableEq ι] {h : F → ℝ} {C b : ℝ}
    {ℓ : X → T × (ι → ℝ) →L[ℝ] F} {Z : T × (ι → ℝ) → ℝ} (hZ : ∀ p, Z p = ∫ ξ, h (ℓ ξ p) ∂P)
    (hh : HasLogBoundedDerivs h C) (hℓ : AEStronglyMeasurable ℓ P)
    (he : ∀ c : ℝ, Integrable (fun ξ => exp (c * ‖ℓ ξ‖)) P) (hb0 : 0 ≤ b)
    (hb : ∀ᵐ ξ ∂P, ∀ y, ‖ℓ ξ (0, y)‖ ≤ b * ‖y‖) {τ τ' : ℝ → T} {t : ℝ}
    (hτ : ∀ᶠ s in 𝓝 t, HasDerivAt τ (τ' s) s) (hτ' : ContinuousAt τ' t) {a a' : ι → ℝ → ℝ}
    (ha : ∀ i, ∀ᶠ s in 𝓝 t, HasDerivAt (a i) (a' i s) s) (ha' : ∀ i, ContinuousAt (a' i) t) :
    HasDerivAt (fun s => ∫ g, Z (τ s, fun i => a i s * g i) * log (Z (τ s, fun i => a i s * g i))
        ∂γⁿ)
      ((∑ l, a' l t * a l t *
        ∫ g, ((∫ ξ, fderiv ℝ h (ℓ ξ (τ t, fun i => a i t * g i)) (ℓ ξ (0, Pi.single l 1)) ∂P) ^ 2 /
            Z (τ t, fun i => a i t * g i) + (log (Z (τ t, fun i => a i t * g i)) + 1) *
          ∫ ξ, fderiv ℝ (fderiv ℝ h) (ℓ ξ (τ t, fun i => a i t * g i)) (ℓ ξ (0, Pi.single l 1))
            (ℓ ξ (0, Pi.single l 1)) ∂P) ∂γⁿ) +
        ∫ g, (log (Z (τ t, fun i => a i t * g i)) + 1) *
          ∫ ξ, fderiv ℝ h (ℓ ξ (τ t, fun i => a i t * g i)) (ℓ ξ (τ' t, 0)) ∂P ∂γⁿ) t := by
  obtain ⟨hZC, hZ1, hZ2⟩ := contDiff_two_integral_comp_clm hh hℓ he
  rw [← funext hZ] at hZC
  simp only [← hZ] at hZ1 hZ2
  have hd (s : ℝ) (g : ι → ℝ) : (fun i => a i s * g i) = diagonal (fun i => a i s) *ᵥ g :=
    funext fun i => (mulVec_diagonal (fun i => a i s) g i).symm
  have hZd := hZC.differentiable two_ne_zero
  have h2 (l : ι) (y : ι → ℝ) :
      fderiv ℝ (fun y => fderiv ℝ (fun y => Z (τ t, y)) y (Pi.single l 1)) y (Pi.single l 1) =
        ∫ ξ, fderiv ℝ (fderiv ℝ h) (ℓ ξ (τ t, y)) (ℓ ξ (0, Pi.single l 1))
          (ℓ ξ (0, Pi.single l 1)) ∂P := by
    simp only [fderiv_section_apply hZd]
    rw [fderiv_section_apply (((hZC.fderiv_right (m := 1) le_rfl).differentiable
      one_ne_zero).clm_apply (differentiable_const _)), hZ2]
  simp only [hd]
  refine (hasDerivAt_integral_mul_log_mixture hZ hh hℓ he hb0 hb hτ hτ'
    (eventually_hasDerivAt_diagonal_apply ha) (continuousAt_diagonal_apply ha')).congr_deriv ?_
  rw [sum_sum_diagonal_mul_diagonal_mul]
  simp only [h2]
  simp only [fderiv_section_apply hZd, hZ1, sq]

end ProbabilityTheory
