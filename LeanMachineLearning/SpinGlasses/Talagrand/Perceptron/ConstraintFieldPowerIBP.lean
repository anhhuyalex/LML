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

/-- **Integration by parts in the Gaussians of one constraint `k`:** the term of the constraint in
the derivative of the centered power is an average of `(R₁₂ - q) u'(S_k¹) u'(S_k²)`. -/
theorem integral_interpolating_field_deriv_ibp_pow
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (r a : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) (k : Fin M) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let S_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      Real.sqrt s * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let S'_fn (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) (k' : Fin M) : ℝ :=
      (1 / (2 * Real.sqrt s)) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k' i * ((x.1 i : ℤ) : ℝ)) -
        (1 / (2 * Real.sqrt (1 - s))) * (Real.sqrt q * ω.1.2 k' + Real.sqrt (1 - q) * x.2 k')
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k' : Fin M, u (S_fn ω x k')) +
        ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
        S'_fn ω x k * deriv u (S_fn ω x k) ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      (1 / 2) * ∫ ω,
        (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
            deriv u (S_fn ω (σ 0) k) * deriv u (S_fn ω (σ 1) k)
          ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
        ((m : ℝ) * ((N : ℝ) + 1)⁻¹ * (A ω - a) ^ (m - 1) - (A ω - a) ^ m) ∂P := by
  intro P_g P_z P_z' P μ_s S_fn S'_fn E_s A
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
  simp only [(hd _).deriv, interpFieldDeriv_def, S'_fn, S_fn, div_eq_inv_mul, mul_one] at h ⊢
  exact h

end SpinGlasses
