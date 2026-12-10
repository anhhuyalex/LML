/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpPressureDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceSymmetry

/-!
# Section 5.5, free energy: site symmetry (5.84) for the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of (5.83) extended to the interpolating
Hamiltonian (5.86)--(5.87), `ν_s`. The sites `1, ..., N+1` are exchangeable for `ν_s` only once the
external-field Gaussians `z'_i` are averaged as well: the disorder `ω = ((g, z), z')` has i.i.d.
standard Gaussian coordinates, and relabelling the sites permutes the columns of `g` and the
entries of `z'`. The energy `interpEnergy` is a function of the field vector (which is invariant
under this simultaneous relabelling) and of the external field, so no separability of the energy
and no marginalization of `ξ` is needed (the Chapter 2 prototype
`interpolating_replica_site_perm` needs both).

* `SpinGlasses.interpEnergy_comp_perm`: the energy is invariant under the simultaneous relabelling
  of the sites of the state and of the columns of the disorder;
* `SpinGlasses.integral_integral_pi_interp_tilted_comp_perm`: the disorder average of every
  `R`-replica spin observable under `ν_s` is invariant under relabelling the sites (any
  measurable `V`, any `q, r, s`);
* `SpinGlasses.integral_interp_overlap_mul_site_eq`: for a site-symmetric `F`,
  `ν_s((ε_i ε'_i - q) F)` does not depend on the site `i` (the first half of (5.84));
* `SpinGlasses.overlap_sq_le_two_div_add_interp`: (5.84) for the interpolating system,
  `ν_s((R₁₂ - q)²) ≤ 2/(N+1) + ν_s((ε₁ε₂ - q)(R⁻₁₂ - q))`, for `V` measurable and bounded above.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped SpinGlasses.FreeEnergyNotation

namespace SpinGlasses

/-- **The interpolating energy is invariant under relabelling the sites.** Permuting by `pm` the
spins of the state, the columns of the Gaussian matrix `g` and the external-field Gaussians `z'`
simultaneously does not change `interpEnergy`: the fields `S_k` and the external field are sums
over the sites, and `z` is untouched. -/
theorem interpEnergy_comp_perm (N M : ℕ) (V : (Fin M → ℝ) → ℝ) (q r s : ℝ)
    (pm : Equiv.Perm (Fin (N + 1))) (ω : InterpDisorder N M) (x : InterpState N M) :
    interpEnergy N M V q r s
        (((fun k i => ω.1.1 k (pm i), ω.1.2), fun i => ω.2 (pm i)) : InterpDisorder N M)
        ((fun i => x.1 (pm i), x.2) : InterpState N M) =
      interpEnergy N M V q r s ω x := by
  simp only [interpEnergy_def]
  congr 1
  · refine congrArg V (funext fun k => ?_)
    simp only [interpField_def]
    rw [Equiv.sum_comp pm fun i => ω.1.1 k i * ((x.1 i : ℤ) : ℝ)]
  · exact Equiv.sum_comp pm fun i => ((x.1 i : ℤ) : ℝ) * √(1 - s) * ω.2 i * √r


/-- **Site symmetry of the interpolating Gibbs law.** For every measurable `V` and all
`q, r, s`, relabelling the sites of all `R` replicas by `pm` does not change the disorder average
(over `ω = ((g, z), z')`) of the `R`-replica Gibbs average, for the Gibbs law of `interpEnergy` on
`interpBase`, of any spin observable `Θ`. Proof: `interpEnergy_comp_perm` and the transport lemma
`integral_integral_pi_tilted_comp_of_map_eq` for the measure-preserving maps `σ ↦ σ ∘ pm` of the
base law (counting measure times `γ^M`) and the permutation of the columns of `g` and of `z'`. -/
theorem integral_integral_pi_interp_tilted_comp_perm {R : Type*} [Fintype R] {N M : ℕ}
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (q r s : ℝ) (pm : Equiv.Perm (Fin (N + 1)))
    (Θ : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω, ∫ τ : R → InterpState N M, Θ (fun l i => (τ l).1 (pm i))
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M =
      ∫ ω, ∫ τ : R → InterpState N M, Θ (fun l => (τ l).1)
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  have hΘ : Measurable Θ := measurable_of_finite Θ
  have hspin : Measurable fun (σ : Fin (N + 1) → ℤˣ) (i : Fin (N + 1)) => σ (pm i) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hTξ : Measurable fun x : InterpState N M => ((fun i => x.1 (pm i), x.2) : InterpState N M) :=
    (hspin.comp measurable_fst).prodMk measurable_snd
  have hmat : MeasurePreserving (fun (g : Fin M → Fin (N + 1) → ℝ) k i => g k (pm i))
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    measurePreserving_pi_pi_comp_perm (fun _ : Fin M => gaussianReal 0 1) pm
  have hcol : MeasurePreserving (fun (z : Fin (N + 1) → ℝ) i => z (pm i))
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) :=
    measurePreserving_arrowCongr' (fun _ : Fin (N + 1) => gaussianReal 0 1)
      (fun _ : Fin (N + 1) => gaussianReal 0 1) pm.symm (MeasurableEquiv.refl ℝ)
      fun _ => MeasurePreserving.id _
  have hdis : MeasurePreserving (fun ω : InterpDisorder N M =>
      (((fun k i => ω.1.1 k (pm i), ω.1.2), fun i => ω.2 (pm i)) : InterpDisorder N M))
      (interpDisorderLaw N M) (interpDisorderLaw N M) :=
    (hmat.prod (MeasurePreserving.id _)).prod hcol
  have hspinmp : MeasurePreserving (fun (σ : Fin (N + 1) → ℤˣ) i => σ (pm i))
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)) Measure.count :=
    measurePreserving_count_equiv (Equiv.arrowCongr pm.symm (Equiv.refl ℤˣ))
  have hbase : MeasurePreserving (fun x : InterpState N M => ((fun i => x.1 (pm i), x.2) :
      InterpState N M)) (interpBase N M) (interpBase N M) :=
    hspinmp.prod (MeasurePreserving.id _)
  have h := integral_integral_pi_tilted_comp_of_map_eq (R := R) (ρ := interpDisorderLaw N M)
    (ν := interpBase N M) (ρ₀ := interpDisorderLaw N M) (ν₀ := interpBase N M)
    hdis.measurable hTξ hdis.map_eq hbase.map_eq
    (h := fun _ τ => Θ fun l => (τ l).1) (γ := fun ω x => interpEnergy N M V q r s ω x)
    (hΘ.comp (measurable_pi_iff.2 fun l => measurable_fst.comp
      ((measurable_pi_apply l).comp measurable_snd)))
    (measurable_interpEnergy_uncurry N M hV q r s)
  simp only [interpEnergy_comp_perm] at h
  exact h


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
    simp only [abs_mul, abs_units_cast_eq_one, one_mul]
  have hprob (ω : InterpDisorder N M) : IsProbabilityMeasure
      (Measure.pi fun _ : Fin 2 => (interpBase N M).tilted (interpEnergy N M V q r s ω)) := by
    have : IsProbabilityMeasure ((interpBase N M).tilted (interpEnergy N M V q r s ω)) :=
      isProbabilityMeasure_tilted_of_ae_le
        (measurable_interpEnergy_slice N M hV q r s ω).aemeasurable (ae_of_all _ (hle ω))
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
    obtain ⟨C, hC⟩ := exists_abs_le_of_finite Θ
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
