/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase

/-!
# Section 5.5, free energy: the external field absorbed into the spin law

Talagrand, *Spin Glasses* Vol. I, (5.87). The external field `∑_i σ_i √(1-s) z'_i √r` of the
interpolating Hamiltonian is, at fixed disorder, a spin field `b_i = √(1-s) z'_i √r`. By
`Measure.tilted_withDensity_exp` it can be moved from the energy into the base law: the Gibbs law
of `interpEnergy` on `interpBase` is the Gibbs law of `V(S_{·,s})` on
`(count.withDensity (σ ↦ exp ∑_i σ_i b_i)) ⊗ γ^M`.

* `tilted_interpBase_interpEnergy_eq`: the Gibbs law of `interpEnergy` on `interpBase` is the Gibbs
  law of `V(S_{·,s})` on the product of the spin law with density `exp ∑ σ_i b_i` and `γ^M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- **The external field of (5.87) is absorbed into the spin law.** At fixed disorder, the Gibbs
law of `interpEnergy` on `interpBase` is the Gibbs law of `V(S_{·,s})` on the product of the
spin law `count.withDensity (σ ↦ exp ∑_i σ_i b_i)`, `b_i = √(1-s) z'_i √r`, with the Gaussian law
of `ξ`. -/
theorem tilted_interpBase_interpEnergy_eq {N M : ℕ} (V : (Fin M → ℝ) → ℝ)
    (hV : Measurable V) (q r s : ℝ) (ω : InterpDisorder N M) :
    (interpBase N M).tilted (interpEnergy N M V q r s ω) =
      (((Measure.count : Measure (Fin (N + 1) → ℤˣ)).withDensity fun σ => ENNReal.ofReal
          (Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r)))).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (fun x => V (interpField N M q s ω x)) := by
  have hh : Measurable fun x : InterpState N M =>
      ∑ i, ((x.1 i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) :=
    (measurable_of_countable (fun σ : Fin (N + 1) → ℤˣ =>
      ∑ i, ((σ i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r))).comp measurable_fst
  have hE : Measurable fun x : InterpState N M => V (interpField N M q s ω x) := by
    refine hV.comp (measurable_pi_iff.2 fun k => ?_)
    have h1 : Measurable fun x : InterpState N M =>
        ∑ i, ω.1.1 k i * ((x.1 i : ℤ) : ℝ) :=
      (measurable_of_countable (fun σ : Fin (N + 1) → ℤˣ =>
        ∑ i, ω.1.1 k i * ((σ i : ℤ) : ℝ))).comp measurable_fst
    exact (h1.const_mul _ |>.const_mul _).add
      ((((measurable_pi_apply k).comp measurable_snd).const_mul _).const_add _ |>.const_mul _)
  rw [prod_withDensity_left (measurable_of_countable _)]
  have := Measure.tilted_withDensity_exp
    (interpBase N M) hh hE
  refine Eq.trans ?_ this.symm
  congr 1
  funext x
  simp only [interpEnergy, mul_assoc, add_comm]

end SpinGlasses
