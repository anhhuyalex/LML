/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSiteSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingSystem
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative

/-!
# Section 5.5, free energy: site symmetry (5.84) for the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of (5.83) extended to the interpolating
Hamiltonian (5.86)--(5.87), `ν_s`. The site invariance of the interpolating Gibbs law
(`interpEnergy_comp_perm`, `integral_integral_pi_interp_tilted_comp_perm`) is model-neutral and
lives in `FieldInterpolation/InterpolatingSiteSymmetry`; here it is combined with the
overlap-variance combinatorics of `OverlapVarianceSymmetry`.

* `SpinGlasses.integral_interp_overlap_mul_site_eq`: for a site-symmetric `F`,
  `ν_s((ε_i ε'_i - q) F)` does not depend on the site `i` (the first half of (5.84));
* `SpinGlasses.overlap_sq_le_two_div_add_interp`: (5.84) for the interpolating system,
  `ν_s((R₁₂ - q)²) ≤ 2/(N+1) + ν_s((ε₁ε₂ - q)(R⁻₁₂ - q))`, for `V` measurable and bounded above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- **(5.84), first half.** If `F` is invariant under relabelling the sites of the two replicas,
then `ν_s((ε_i ε'_i - q) F)` does not depend on the site `i`; here `ε_i = σ¹_i`, `ε'_i = σ²_i`
and `ν_s` is the macro `𝔼ᵢ⟨⟩`. -/
theorem integral_interp_overlap_mul_site_eq {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (q r s : ℝ) {F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ}
    (hF : ∀ (pm : Equiv.Perm (Fin (N + 1))) (σ : Fin 2 → Fin (N + 1) → ℤˣ),
      F (fun l i => σ l (pm i)) = F σ) (i j : Fin (N + 1)) :
    𝔼ᵢ⟨(((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ) - q) *
        F (fun l => (τ l).1)⟩[N, M, ω, τ; V, q, r, s] =
      𝔼ᵢ⟨(((((τ 0).1 j : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 j : ℤˣ) : ℤ) : ℝ) - q) *
        F (fun l => (τ l).1)⟩[N, M, ω, τ; V, q, r, s] := by
  have h := integral_integral_pi_interp_tilted_comp_perm (R := Fin 2) hV q r s
    (Equiv.swap i j) (fun σ => ((((σ 0 j : ℤˣ) : ℤ) : ℝ) * (((σ 1 j : ℤˣ) : ℤ) : ℝ) - q) * F σ)
  simp only [hF, Equiv.swap_apply_right] at h
  exact h

/-- **Site symmetry (5.84) for the interpolating system.** For `V` measurable and bounded above
and `|q| ≤ 1`, uniformly in `s`,
`ν_s((R₁₂ - q)²) ≤ 2/(N+1) + ν_s((ε₁ε₂ - q)(R⁻₁₂ - q))`, where `ε_l` is the last spin of replica
`l` and `R⁻₁₂` is the overlap of the first `N` spins divided by `N + 1`. This is the input
`h_site` of `exists_overlap_inequality_of_inputs` for the interpolating system (before the
transport to the smart-path form at `t = 1`). The Gibbs laws are probability measures because `V`
is bounded above, which gives the combinatorial lemma
`integral_integral_overlap_sq_le_two_div_add` its hypotheses. -/
theorem overlap_sq_le_two_div_add_interp {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (hq : |q| ≤ 1) :
    𝔼ᵢ⟨((∑ i, ((((τ 0).1 i : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 i : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) -
        q) ^ 2⟩[N, M, ω, τ; V, q, r, s] ≤ 2 / ((N : ℝ) + 1) +
      𝔼ᵢ⟨(((((τ 0).1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) * ((((τ 1).1 (Fin.last N) : ℤˣ) : ℤ) : ℝ) - q) *
        ((∑ i : Fin N, ((((τ 0).1 i.castSucc : ℤˣ) : ℤ) : ℝ) *
          ((((τ 1).1 i.castSucc : ℤˣ) : ℤ) : ℝ)) / ((N : ℝ) + 1) - q)⟩[N, M, ω, τ;
        V, q, r, s] := by
  have hle (ω : InterpDisorder N M) (x : InterpState N M) :
      interpEnergy N M V q r s ω x ≤ B + ∑ i, |√(1 - s) * ω.2 i * √r| := by
    rw [interpEnergy_def]
    refine add_le_add (hB _) (Finset.sum_le_sum fun j _ => (le_abs_self _).trans (le_of_eq ?_))
    simp only [abs_mul, abs_unit_intCast, one_mul]
  have hprob (ω : InterpDisorder N M) : IsProbabilityMeasure
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
    have : IsProbabilityMeasure ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
      isProbabilityMeasure_tilted_of_ae_le
        (measurable_interpEnergy N M hV q r s ω).aemeasurable (ae_of_all _ (hle ω))
    infer_instance
  have hT : Measurable fun (τ : Fin 2 → InterpState N M) (l : Fin 2) => (τ l).1 :=
    measurable_pi_iff.2 fun l => measurable_fst.comp (measurable_pi_apply l)
  obtain ⟨κ, hκ⟩ : ∃ κ : InterpDisorder N M → Measure (Fin 2 → Fin (N + 1) → ℤˣ), ∀ ω,
      κ ω = (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted
        (interpEnergy N M V q r s ω)).map (fun τ l => (τ l).1) := ⟨_, fun _ => rfl⟩
  have hκp (ω : InterpDisorder N M) : IsProbabilityMeasure (κ ω) := by
    rw [hκ]
    have := hprob ω
    infer_instance
  have key (ω : InterpDisorder N M) (Φ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
      ∫ σ, Φ σ ∂κ ω = ∫ τ, Φ (fun l => (τ l).1)
        ∂(Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
    rw [hκ]
    exact integral_map hT.aemeasurable (measurable_of_finite Φ).aestronglyMeasurable
  have hsym (pm : Equiv.Perm (Fin (N + 1))) (Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
      ∫ ω, ∫ σ, Θ (fun r i => σ r (pm i)) ∂κ ω ∂interpDisorderLaw N M =
        ∫ ω, ∫ σ, Θ σ ∂κ ω ∂interpDisorderLaw N M := by
    simp only [key]
    exact integral_integral_pi_interp_tilted_comp_perm hV q r s pm Θ
  have hint (Θ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) :
      Integrable (fun ω => ∫ σ, Θ σ ∂κ ω) (interpDisorderLaw N M) := by
    simp only [key]
    obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |Θ x|
    exact integrable_integral_pi_tilted_of_norm_le (μ := interpBase N M)
      (E := fun ω x => interpEnergy N M V q r s ω x)
      (measurable_interpEnergy_uncurry N M hV q r s)
      (G := fun _ τ => Θ (fun l => (τ l).1)) (M := C)
      (measurable_of_finite Θ |>.comp (hT.comp measurable_snd)).stronglyMeasurable
      fun _ τ => hC _
  have h := integral_integral_overlap_sq_le_two_div_add κ hsym hint hq
  simp only [key] at h
  exact h

end SpinGlasses
