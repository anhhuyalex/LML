/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingHamiltonian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingExternalFieldStein

/-!
# Integration by parts in the external field, with a power of the free energy

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of
Eqs. (2.107)--(2.108).

`integral_interpolating_external_field_ibp_pow` integrates by parts in the Gaussians of the external
field `√(1 - s) z' √r` of the `s`-interpolating Hamiltonian. It treats the Gibbs average of the
field times the power `(A(s, ω) - a)^m` of the centered free energy. The power gives one more term,
with the overlap `R₁₂` and the power `m - 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

open scoped InterpolatingNotation

/-- **Integration by parts in the external field:** the term of the external field in the derivative
of the `(m + 1)`-st centered power is an average of `1 - R₁₂` and, from the derivative of the power,
of `R₁₂`. -/
theorem integral_interpolating_external_field_ibp_pow
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    ((N : ℝ) + 1)⁻¹ * ∫ ω, (∫ x, (1 / (2 * √(1 - s))) * ∑ i, ((x.1 i : ℤ) : ℝ) * ω.2 i * √r
          ∂μ[N, M, u, q, r](s, ω)) * (A[N, M, u, q, r](s, ω) - a) ^ m ∂interpDisorderLaw N M =
      (r / 2) * ∫ ω,
        ((1 - ∫ σ : Fin 2 → InterpState N M,
            (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
            ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, q, r](s, ω))) *
            (A[N, M, u, q, r](s, ω) - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ *
            (∫ σ : Fin 2 → InterpState N M,
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
              ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, q, r](s, ω))) *
            (A[N, M, u, q, r](s, ω) - a) ^ (m - 1)) ∂interpDisorderLaw N M := by
  have hd := hasDerivAt_inv_mul_sub_pow ((N : ℝ) + 1) a m
  have hint {X : InterpDisorder N M → ℝ} (hX : MemLp X 2 (interpDisorderLaw N M)) (p : ℕ) :=
    integrable_mul_interp_log_partition_pow hu hB q r a hs0 hX p
  have h := (integrable_and_integral_interp_external_field_mul_comp_log_ibp (N := N) (M := M)
    (V := fun S => ∑ k, u (S k))
    (Finset.measurable_sum _ fun k _ => hu.comp (measurable_pi_apply k))
    (fun S => le_of_abs_le (abs_sum_comp_apply_le hB S)) q hr0 hs1
    (g := fun t => (((N : ℝ) + 1)⁻¹ * t - a) ^ m) (fun t => (hd t).differentiableAt)
    (fun i => hint ((memLp_coord_pi_gaussianReal i 2).comp_snd _) m)
    (by simpa only [one_mul] using hint (memLp_const 1) m)
    (by simpa only [(hd _).deriv] using hint (memLp_const ((m : ℝ) * ((N : ℝ) + 1)⁻¹)) (m - 1))).2
  simp only [(hd _).deriv, div_eq_inv_mul, mul_one] at h ⊢
  have e (G Q c D : ℝ) : G + Q * (c * D - G) = (1 - Q) * G + c * Q * D := by ring
  exact h.trans (congrArg _ (integral_congr_ae (ae_of_all _ fun ω => e _ _ _ _)))

end SpinGlasses
