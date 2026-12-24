/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments

/-!
# Integration by parts in the constraint fields, with a power of the free energy

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5, proof of
Eqs. (2.107)--(2.108).

## Main statements

* `integral_interpolating_field_deriv_ibp_pow`: the integration by parts for the constraint `k` of
  the `s`-interpolating Hamiltonian, multiplied by the power `(A(s, ω) - a)^m` of the centered free
  energy; a case of `integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

/-! ### The integration by parts for one constraint -/

/-- The free energy per spin `A(s, ω) = (N + 1)⁻¹ log ∫ exp E_s` of the interpolating system. -/
local notation "A[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" => ((N : ℝ) + 1)⁻¹ *
  Real.log (∫ x, Real.exp (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω x) ∂interpBase N M)

/-- The Gibbs measure of the interpolating system with the potential `u`. -/
local notation "μ[" N ", " M ", " u ", " q ", " r "](" s ", " ω ")" =>
  Measure.tilted (interpBase N M) (interpEnergy N M (fun S => ∑ k, u (S k)) q r s ω)

/-- **Integration by parts in the Gaussians of one constraint `k`:** the term of the constraint in
the derivative of the centered power is an average of `(R₁₂ - q) u'(S_k¹) u'(S_k²)`. -/
theorem integral_interpolating_field_deriv_ibp_pow
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) (k : Fin M) :
    ∫ ω, (∫ x, interpFieldDeriv N M q s ω x k * deriv u (interpField N M q s ω x k)
          ∂μ[N, M, u, q, r](s, ω)) * (A[N, M, u, q, r](s, ω) - a) ^ m ∂interpDisorderLaw N M =
      (1 / 2) * ∫ ω, (∫ σ : Fin 2 → InterpState N M,
          (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ) - q) *
            deriv u (interpField N M q s ω (σ 0) k) * deriv u (interpField N M q s ω (σ 1) k)
          ∂(Measure.pi fun _ : Fin 2 => μ[N, M, u, q, r](s, ω))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A[N, M, u, q, r](s, ω) - a) ^ (m - 1) -
          (A[N, M, u, q, r](s, ω) - a) ^ m) ∂interpDisorderLaw N M := by
  have hd := hasDerivAt_inv_mul_sub_pow ((N : ℝ) + 1) a m
  have hint {X : InterpDisorder N M → ℝ} (hX : MemLp X 2 (interpDisorderLaw N M)) (p : ℕ) :=
    integrable_mul_interp_log_partition_pow hu.measurable hu.abs_le q r a hs.1.le hX p
  have h := (integrable_and_integral_interp_fieldDeriv_mul_comp_log_ibp (N := N)
    (hu.toField (M := M)) hq r hs k (g := fun t => (((N : ℝ) + 1)⁻¹ * t - a) ^ m)
    (fun t => (hd t).differentiableAt)
    (fun j => hint (memLp_interpQuenchedCoord N M k j 2) m)
    (by simpa only [one_mul] using hint (memLp_const 1) m)
    (by simpa only [(hd _).deriv] using
      hint (memLp_const ((m : ℝ) * ((N : ℝ) + 1)⁻¹)) (m - 1))).2
  simp only [(hd _).deriv, div_eq_inv_mul, mul_one] at h ⊢
  exact h

end SpinGlasses
