/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.SpinArrayLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy

/-!
# Exchangeability of the spins in the perceptron

The law of the energy of the perturbed perceptron does not change when the spins are permuted,
because the patterns and the tensors of the perturbation have independent standard Gaussian
coordinates. So in an average with a function of the overlaps, the product `σ¹ i * σ² i` of the
spins of two replicas at one site can be replaced by the overlap `R₁₂`. This gives the second
moments of the new spin in the lower bound of the free energy.

## Main results

* `SpinGlasses.integral_mul_spin_mul_spin_eq_integral_mul_overlap`: the replacement, for every law
  of the replicas that is invariant under permutations of the sites.
* `SpinGlasses.identDistrib_perturbedPerceptronEnergy_comp_perm`: the symmetry of the law of the
  energy.
* `SpinGlasses.integral_mul_spin_mul_spin_perturbedPerceptron`: the replacement for the perturbed
  perceptron, with the right side as an integral over the law of the overlap array.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, Eq. (7.17).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- **The product of two spins at one site can be replaced by the overlap** (OpenAI, Eq. (7.17)).
Let the law of the replicas `σ k` be invariant under permutations of the sites. Then
`𝔼 D(R) σ k i σ l i = 𝔼 D(R) R k l` for every bounded measurable function `D` of the overlap
array `R`. -/
theorem integral_mul_spin_mul_spin_eq_integral_mul_overlap {K : Type*} {N : ℕ}
    {Q : Measure (K → Fin N → ℤˣ)} [IsFiniteMeasure Q]
    (hQ : ∀ π : Equiv.Perm (Fin N), Q.map (fun σ l i => σ l (π i)) = Q)
    {D : (K → K → ℝ) → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ R, |D R| ≤ C) (k l : K)
    (i : Fin N) :
    ∫ σ, D (fun a b => overlap[N, σ a, σ b]) * (((σ k i : ℤ) : ℝ) * ((σ l i : ℤ) : ℝ)) ∂Q =
      ∫ σ, D (fun a b => overlap[N, σ a, σ b]) * overlap[N, σ k, σ l] ∂Q := by
  have hDm : Measurable fun σ : K → Fin N → ℤˣ => D fun a b => overlap[N, σ a, σ b] :=
    hD.comp (by fun_prop)
  rw [integral_eq_integral_average_of_measurePreserving (j := i)
    (F := fun i (σ : K → Fin N → ℤˣ) => D (fun a b => overlap[N, σ a, σ b]) *
      (((σ k i : ℤ) : ℝ) * ((σ l i : ℤ) : ℝ)))
    (.of_bound (hDm.mul (by fun_prop)).aestronglyMeasurable C (ae_of_all _ fun σ => ?_))
    (fun i' => ⟨_, ⟨by fun_prop, hQ (Equiv.swap i i')⟩, fun σ => ?_⟩)]
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [← Finset.mul_sum, smul_eq_mul, Fintype.card_fin, dotProduct]
    ring
  · rcases Int.units_eq_one_or (σ k i) with h | h <;>
      rcases Int.units_eq_one_or (σ l i) with h' | h' <;> simpa [h, h'] using hC _
  · simp only [Equiv.swap_apply_left]
    congr 2
    funext a b
    congr 1
    exact Equiv.sum_comp (Equiv.swap i i') fun i => ((σ a i : ℤ) : ℝ) * ((σ b i : ℤ) : ℝ)

/-- **The law of the energy of the perturbed perceptron is invariant under permutations of the
sites**: the energies `H(σ ∘ π)` and `H(σ)` have the same joint law, as random functions of
`σ`. Every pattern `a` has its own activation `f a`. -/
theorem identDistrib_perturbedPerceptronEnergy_comp_perm {N M : ℕ} {f : Fin M → ℝ → ℝ}
    (hf : ∀ a, Measurable (f a)) (s : ℝ) (y : ℕ → ℝ) (π : Equiv.Perm (Fin N)) :
    IdentDistrib (fun (z : (Fin M → Fin N → ℝ) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ))
        (σ : Fin N → ℤˣ) =>
          ∑ a, f a patternField[N, σ ∘ π, z.1 a] + perturbation[N, s, y, σ ∘ π, z.2])
      (fun z σ => ∑ a, f a patternField[N, σ, z.1 a] + perturbation[N, s, y, σ, z.2])
      (patternLaw[M, N].prod tensorField[N]) (patternLaw[M, N].prod tensorField[N]) := by
  -- the permutation of the coordinates of the patterns and of the tensors
  obtain ⟨c, hc, hcp⟩ := exists_measurePreserving_comp_perm_pi (gaussianReal 0 1) π.symm
  choose d hd hdp using fun q : ℕ => exists_measurePreserving_comp_perm_pi (gaussianReal 0 1)
    ((Equiv.refl (Fin (q + 1))).arrowCongr π.symm)
  let Ψ : (Fin M → Fin N → ℝ) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ) →
      (Fin M → Fin N → ℝ) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ) :=
    Prod.map (fun x a => c (x a)) fun w q => d q (w q)
  have hΨ : MeasurePreserving Ψ (patternLaw[M, N].prod tensorField[N])
      (patternLaw[M, N].prod tensorField[N]) := by
    refine (measurePreserving_pi _ _ fun _ => hcp).prod ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi _ fun q => (d q).measurable]
    simp only [(hdp _).map_eq]
  have hH : Measurable fun (z : (Fin M → Fin N → ℝ) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ))
      (σ : Fin N → ℤˣ) => ∑ a, f a patternField[N, σ, z.1 a] + perturbation[N, s, y, σ, z.2] := by
    refine measurable_pi_iff.2 fun σ => ?_
    fun_prop
  have e : (fun (z : (Fin M → Fin N → ℝ) × ((q : ℕ) → (Fin (q + 1) → Fin N) → ℝ))
        (σ : Fin N → ℤˣ) => ∑ a, f a patternField[N, σ ∘ π, z.1 a] +
          perturbation[N, s, y, σ ∘ π, z.2]) =
      (fun z σ => ∑ a, f a patternField[N, σ, z.1 a] + perturbation[N, s, y, σ, z.2]) ∘ Ψ := by
    funext z σ
    simp only [Function.comp, Ψ, Prod.map]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => congrArg (f a) ?_
      simp only [dotProduct]
      rw [← Equiv.sum_comp π fun i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ) * c (z.1 a) i]
      simp [hc]
    · refine tsum_congr fun q => ?_
      simp only [dotProduct, Pi.smul_apply]
      rw [← Equiv.sum_comp ((Equiv.refl (Fin (q + 1))).arrowCongr π) fun i =>
        ((s * (1 / 2) ^ (q + 1) * y q) • ∏ k, (√(N : ℝ))⁻¹ * ((σ (i k) : ℤ) : ℝ)) * d q (z.2 q) i]
      simp [hd, Equiv.arrowCongr, Function.comp_def]
  rw [e]
  exact ⟨(hH.comp hΨ.measurable).aemeasurable, hH.aemeasurable, by
    rw [← Measure.map_map hH hΨ.measurable, hΨ.map_eq]⟩

/-- **The product of two spins at one site can be replaced by the overlap** in the perturbed
perceptron (OpenAI, Eq. (7.17)): `𝔼⟨D(R) σ k i σ l i⟩ = 𝔼⟨D(R) R k l⟩` for every bounded measurable
function `D` of the overlap array `R`. -/
theorem integral_mul_spin_mul_spin_perturbedPerceptron {N M : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    (s : ℝ) (y : ℕ → ℝ) {Q : Measure (ℕ → Fin N → ℤˣ)}
    (hQ : Q = (patternLaw[M, N].prod tensorField[N]).bind fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, f patternField[N, σ, z.1 a] + perturbation[N, s, y, σ, z.2])
    {D : (ℕ → ℕ → ℝ) → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ R, |D R| ≤ C) (k l : ℕ)
    (i : Fin N) :
    ∫ σ, D (fun a b => overlap[N, σ a, σ b]) * (((σ k i : ℤ) : ℝ) * ((σ l i : ℤ) : ℝ)) ∂Q =
      ∫ R, D R * R k l ∂perturbedPerceptronOverlapLaw[N, M, f, s, y] := by
  have hsym := identDistrib_perturbedPerceptronEnergy_comp_perm (M := M) (N := N) (fun _ => hf) s y
  have : IsProbabilityMeasure Q := by
    rw [hQ]
    exact Measure.isProbabilityMeasure_bind_infinitePi_count_tilted (hsym 1).aemeasurable_snd
  rw [integral_mul_spin_mul_spin_eq_integral_mul_overlap
    (map_annealed_replicas_eq_of_identDistrib hsym hQ).2 hD hC k l i, ← hQ,
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]

end SpinGlasses
