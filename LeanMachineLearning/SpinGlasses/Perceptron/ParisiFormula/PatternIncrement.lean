/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
public import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern

/-!
# The increment of the free energy in the number of patterns

Add one pattern to a perturbed perceptron with `N` spins and `M` patterns, where `N` tends to
infinity. If the overlap arrays converge in law to an array with the Ghirlanda–Guerra identities,
then the mean increment of the free energy converges to `V(p)`. Here `V` is the recursion for the
activation function, and `p` is the quantile path of the limiting overlap.

## Main results

* `SpinGlasses.tendsto_integral_log_integral_exp_patternField_comp`: the mean free energy of a
  fresh pattern converges to the value of the recursion, for spins with extra coordinates.
* `SpinGlasses.tendsto_integral_log_integral_exp_patternField`: the same for the perturbed
  perceptron.
* `SpinGlasses.tendsto_meanLogZ_succ_pattern_sub`: the same statement for the increment of the free
  energy.
* `SpinGlasses.abs_meanLogZ_succ_pattern_sub_le`: one more pattern changes the free energy by at
  most `sup |f|`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 4.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`. -/
local notation "energy[" N ", " f ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

/-- The mean of `log ∑ σ, exp` for the energy of the perturbed perceptron with `N` spins and `M`
patterns. -/
scoped notation "meanLogZ[" N ", " M ", " f ", " s ", " y "]" =>
  ∫ z, Real.log (∑ σ : Fin N → ℤˣ, Real.exp
    (∑ a, f patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]))
      ∂(Measure.prod patternLaw[M, N] tensorField[N])

variable {f F : ℝ → ℝ} {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {s : ι → ℝ} {y : ι → ℕ → ℝ}
  {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}

/-- `tendsto_integral_log_integral_exp_patternField_comp` for a disorder space in the lowest
universe. -/
private theorem tendsto_integral_log_integral_exp_patternField_comp_of_type (hN : ∀ i, N i ≠ 0)
    (hF : Measurable F) (hFO : F =O[⊤] fun x => 1 + |x|) {S A : ι → Type} [∀ i, Finite (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ∀ i, A i → Measure (S i)} [∀ i a, IsProbabilityMeasure (G i a)]
    (hG : ∀ i, Measurable (G i)) (spin : ∀ i, S i → Fin (N i) → ℤˣ)
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ x, Real.log (∫ s, Real.exp (F patternField[N i, spin i s, x])
        ∂G i a) ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) ∂μ i) l
      (𝓝 (monotonePathRecursion F 1 p)) :=
  tendsto_integral_log_integral_exp_monotonePathRecursion hF hFO
    (q := fun i σ τ => overlap[N i, spin i σ, spin i τ])
    (g := fun i σ x => patternField[N i, spin i σ, x]) (fun _ => measurable_of_finite _)
    (fun i σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 (hN i)) (spin i σ))
    hG (fun i => measurable_from_prod_countable_right fun σ => by
      simp only [Function.uncurry]; fun_prop)
    (fun i => ⟨fun I => hasGaussianLaw_dotProduct_family
      fun (σ : I) (j : Fin (N i)) => (√(N i : ℝ))⁻¹ * ((spin i σ.val j : ℤ) : ℝ)⟩)
    (fun i σ => integral_dotProduct_pi_gaussianReal _)
    (fun i σ τ => by
      rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)])
    hΛ hlim hΓ hp

/-- **The mean free energy of a fresh pattern for spins with extra coordinates** (OpenAI,
Lemma 4.8). Let `G i a` be random probability measures on a finite type `S i` whose points carry
the Ising spins `spin i s : Fin (N i) → ℤˣ` (for example spins with a label, with
`spin i = Prod.fst`). If the laws `Λ i` of the spin-overlap arrays of i.i.d. samples converge to a
Ghirlanda–Guerra law `Γ` with quantile path `p`, then the mean of
`log ⟨exp F(N^{-1/2} spin(s) · x)⟩` for an independent standard Gaussian pattern `x` converges to
the value of the recursion with the terminal function `F` at `p`. -/
theorem tendsto_integral_log_integral_exp_patternField_comp (hN : ∀ i, N i ≠ 0)
    (hF : Measurable F) (hFO : F =O[⊤] fun x => 1 + |x|) {S : ι → Type} {A : ι → Type*}
      [∀ i, Finite (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)]
    {G : ∀ i, A i → Measure (S i)} [∀ i a, IsProbabilityMeasure (G i a)]
    (hG : ∀ i, Measurable (G i)) (spin : ∀ i, S i → Fin (N i) → ℤˣ)
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ x, Real.log (∫ s, Real.exp (F patternField[N i, spin i s, x])
        ∂G i a) ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) ∂μ i) l
      (𝓝 (monotonePathRecursion F 1 p)) := by
  let G' (i : ι) (a : A i) : ProbabilityMeasure (S i) := ⟨G i a, inferInstance⟩
  have hG' (i : ι) : Measurable (G' i) := (hG i).subtype_mk
  have hinf (i : ι) : Measurable fun m : ProbabilityMeasure (S i) =>
      Measure.infinitePi fun _ : ℕ => (m : Measure (S i)) :=
    Measure.measurable_infinitePi_const measurable_subtypeVal
  have (i : ι) : IsProbabilityMeasure ((μ i).map (G' i)) :=
    (Measure.isProbabilityMeasure_map_iff (hG' i).aemeasurable).2 inferInstance
  refine (tendsto_integral_log_integral_exp_patternField_comp_of_type hN hF hFO
    (A := fun i => ProbabilityMeasure (S i)) (μ := fun i => (μ i).map (G' i))
    (G := fun _ m => m.toMeasure) (fun _ => measurable_subtypeVal) spin (fun i => ?_)
    hlim hΓ hp).congr fun i => ?_
  · rw [hΛ i, Measure.bind_map (hG' i).aemeasurable (hinf i).aemeasurable]
    rfl
  · exact integral_map (hG' i).aemeasurable (measurable_integral_log_integral_exp
      (S := S i) (Ω := ProbabilityMeasure (S i)) (Y := Fin (N i) → ℝ) (G := fun m => m.toMeasure)
      (u := fun s x => F patternField[N i, spin i s, x])
      measurable_subtypeVal (measurable_from_prod_countable_right fun s => by
        simp only [Function.uncurry]; fun_prop) _).aestronglyMeasurable

/-- **The mean free energy of a fresh pattern in the perturbed perceptron.** Let the laws of the
overlap arrays of perceptrons with `N i` spins and `M i` patterns converge weakly to a law with the
Ghirlanda–Guerra identities, and let `p` be the quantile path of the limiting overlap. Then
`𝔼 log ⟨exp F(N^{-1/2} σ · x)⟩` for an independent pattern `x` converges to the value of the
recursion with the terminal function `F` at `p`. -/
theorem tendsto_integral_log_integral_exp_patternField (hN : ∀ i, N i ≠ 0) (hf : Measurable f)
    (hF : Measurable F) (hFO : F =O[⊤] fun x => 1 + |x|)
    (hΛ : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ z, ∫ x, Real.log (∫ σ, Real.exp (F patternField[N i, σ, x])
        ∂Measure.count.tilted fun σ : Fin (N i) → ℤˣ => energy[N i, f, s i, y i, σ, z])
          ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i])) l
      (𝓝 (monotonePathRecursion F 1 p)) :=
  tendsto_integral_log_integral_exp_patternField_comp hN hF hFO
    (fun i => measurable_count_tilted _
      (measurable_perturbedPerceptron_energy (fun _ => hf) (s i) (y i))) (fun _ => id) hΛ hlim hΓ hp

/-- **The increment of the free energy in the number of patterns.** In the situation of
`tendsto_integral_log_integral_exp_patternField`, the increment of the mean of `log ∑ exp` for one
more pattern converges to the value of the pattern recursion at the quantile path of the limiting
overlap. -/
theorem tendsto_meanLogZ_succ_pattern_sub (hN : ∀ i, N i ≠ 0) (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|) (hs : ∀ i, 0 ≤ s i) (hy : ∀ i q, |y i q| ≤ 2)
    (hΛ : ∀ i, (Λ i).toMeasure = perturbedPerceptronOverlapLaw[N i, M i, f, s i, y i])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => meanLogZ[N i, M i + 1, f, s i, y i] - meanLogZ[N i, M i, f, s i, y i]) l
      (𝓝 (monotonePathRecursion f 1 p)) := by
  have hfi : Integrable f (gaussianReal 0 1) := by
    simpa using integrable_comp_gaussianReal_of_isBigO hf hfO 0 1
  exact (tendsto_integral_log_integral_exp_patternField hN hf hf hfO hΛ hlim hΓ hp).congr fun i =>
    (integral_log_sum_exp_succ_sub (M i) (Measure.pi fun _ : Fin (N i) => gaussianReal 0 1)
      tensorField[N i] (S := Fin (N i) → ℤˣ) (u := fun σ x => f patternField[N i, σ, x])
      (integrable_comp_patternField (hN i) hfi) (H := fun t σ => perturbation[N i, s i, y i, σ, t])
        (integrable_perturbation (hN i) (hs i) (hy i))).symm

/-- One more pattern changes the mean of `log ∑ exp` by at most `sup |f|`. -/
theorem abs_meanLogZ_succ_pattern_sub_le {N M : ℕ} (hN : N ≠ 0) (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ} (hy : ∀ q, |y q| ≤ 2) :
    |meanLogZ[N, M + 1, f, s, y] - meanLogZ[N, M, f, s, y]| ≤ B := by
  exact abs_integral_log_sum_exp_succ_sub_le M (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    tensorField[N] (S := Fin N → ℤˣ) (u := fun σ x => f patternField[N, σ, x])
    (fun σ => hf.comp (by fun_prop))
    (fun σ x => hB _) (H := fun t σ => perturbation[N, s, y, σ, t])
    (integrable_perturbation hN hs hy)

end SpinGlasses
