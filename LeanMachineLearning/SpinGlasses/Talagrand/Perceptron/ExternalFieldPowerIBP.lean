/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.LogPartitionPowerMoments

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

/-- **Integration by parts in the external field:** the term of the external field in the derivative
of the `(m + 1)`-st centered power is an average of `1 - R₁₂` and, from the derivative of the power,
of `R₁₂`. -/
theorem integral_interpolating_external_field_ibp_pow
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (a : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (m : ℕ) :
    let P_g := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P_z := Measure.pi fun _ : Fin M => gaussianReal 0 1
    let P_z' := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let P := (P_g.prod P_z).prod P_z'
    let μ_s := (Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    let E_s (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ))
        (x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) : ℝ :=
      (∑ k : Fin M, u (Real.sqrt s *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k))) +
      ∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i * Real.sqrt r
    let A (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ)) : ℝ :=
      ((N : ℝ) + 1)⁻¹ * Real.log (∫ x, Real.exp (E_s ω x) ∂μ_s)
    ((N : ℝ) + 1)⁻¹ *
        ∫ ω, (∫ x : (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
          (1 / (2 * Real.sqrt (1 - s))) *
            (∑ i : Fin (N + 1), ((x.1 i : ℤ) : ℝ) * ω.2 i * Real.sqrt r)
          ∂(μ_s.tilted (E_s ω))) * (A ω - a) ^ m ∂P =
      (r / 2) * ∫ ω,
        ((1 - ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
            (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
            ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) * (A ω - a) ^ m +
          (m : ℝ) * ((N : ℝ) + 1)⁻¹ *
            (∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ),
              (((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ))
              ∂(Measure.pi fun _ : Fin 2 => μ_s.tilted (E_s ω))) *
            (A ω - a) ^ (m - 1)) ∂P := by
  intro P_g P_z P_z' P μ_s E_s A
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
