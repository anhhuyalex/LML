/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern

/-!
# The increment of the free energy in the number of patterns

Add one pattern to a perturbed perceptron with `N` spins and `M` patterns, where `N` tends to
infinity. If the overlap arrays converge in law to an array with the Ghirlanda–Guerra identities,
then the mean increment of the free energy converges to `V(p)`. Here `V` is the recursion for the
activation function, and `p` is the quantile path of the limiting overlap.

## Main results

* `SpinGlasses.tendsto_integral_log_integral_exp_patternField`: the mean free energy of a fresh
  pattern converges to the value of the recursion.
* `SpinGlasses.tendsto_integral_log_sum_exp_add_pattern_sub`: the same statement for the increment
  of the free energy.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 4.8.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The standard Gaussian law of `M` patterns in `ℝ^N`. -/
local notation "patternLaw[" M ", " N "]" =>
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1

/-- The field `N^{-1/2} σ · x` of a pattern `x` at the configuration `σ`. -/
local notation "patternField[" N ", " σ ", " x "]" =>
  (fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ x

/-- The energy of `σ` in the perceptron with the patterns `z.1` and the perturbation `z.2`. -/
local notation "energy[" N ", " f ", " s ", " y ", " σ ", " z "]" =>
  ∑ a, f patternField[N, σ, Prod.fst z a] + perturbation[N, s, y, σ, Prod.snd z]

variable {f F : ℝ → ℝ} {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {s : ι → ℝ} {y : ι → ℕ → ℝ}
  {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}

/-- **The mean free energy of a fresh pattern in the perturbed perceptron.** Let the laws of the
overlap arrays of perceptrons with `N i` spins and `M i` patterns converge weakly to a law with the
Ghirlanda–Guerra identities, and let `p` be the quantile path of the limiting overlap. Then
`𝔼 log ⟨exp F(N^{-1/2} σ · x)⟩` for an independent pattern `x` converges to the value of the
recursion with the terminal function `F` at `p`. -/
theorem tendsto_integral_log_integral_exp_patternField (hN : ∀ i, N i ≠ 0) (hf : Measurable f)
    (hF : Measurable F) (hFO : F =O[⊤] fun x => 1 + |x|)
    (hΛ : ∀ i, (Λ i).toMeasure = ((patternLaw[M i, N i].prod tensorField[N i]).bind fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        energy[N i, f, s i, y i, σ, z]).map fun σ k k' => overlap[N i, σ k, σ k'])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ z, ∫ x, Real.log (∫ σ, Real.exp (F patternField[N i, σ, x])
        ∂Measure.count.tilted fun σ : Fin (N i) → ℤˣ => energy[N i, f, s i, y i, σ, z])
          ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i])) l
      (𝓝 (monotonePathRecursion F 1 p)) := by
  have hprob : ∀ i (z : (Fin (M i) → Fin (N i) → ℝ) × (∀ q : ℕ, (Fin (q + 1) → Fin (N i)) → ℝ)),
    IsProbabilityMeasure (Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
      energy[N i, f, s i, y i, σ, z]) := fun i z => isProbabilityMeasure_tilted .of_finite
  have hHm : ∀ i (σ : Fin (N i) → ℤˣ), Measurable fun z : (Fin (M i) → Fin (N i) → ℝ) ×
      (∀ q : ℕ, (Fin (q + 1) → Fin (N i)) → ℝ) => energy[N i, f, s i, y i, σ, z] := fun i σ =>
    (Finset.measurable_fun_sum _ fun a _ => hf.comp (by fun_prop)).add
      ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hcov : ∀ i (σ τ : Fin (N i) → ℤˣ), ∫ x, patternField[N i, σ, x] * patternField[N i, τ, x]
      ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) = overlap[N i, σ, τ] := fun i σ τ => by
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact tendsto_integral_log_integral_exp_monotonePathRecursion hF hFO
    (S := fun i => Fin (N i) → ℤˣ) (q := fun i σ τ => overlap[N i, σ, τ])
    (g := fun i σ x => patternField[N i, σ, x]) (fun i => measurable_of_finite _)
    (fun i σ => inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 (hN i)) σ)
    (fun i => measurable_count_tilted _ (hHm i))
    (fun i => measurable_from_prod_countable_right fun σ => by
      simp only [Function.uncurry]; fun_prop)
    (fun i => ⟨fun I => hasGaussianLaw_dotProduct_family
      fun (σ : I) (j : Fin (N i)) => (√(N i : ℝ))⁻¹ * ((σ.1 j : ℤ) : ℝ)⟩)
    (fun i σ => integral_dotProduct_pi_gaussianReal _) hcov hΛ hlim hΓ hp

/-- **The increment of the free energy in the number of patterns.** In the situation of
`tendsto_integral_log_integral_exp_patternField`, the mean increment of
`log ∑ σ, exp (∑ a, f (N^{-1/2} σ · x a) + perturbation)` for one more pattern converges to the
value of the pattern recursion at the quantile path of the limiting overlap. -/
theorem tendsto_integral_log_sum_exp_add_pattern_sub (hN : ∀ i, N i ≠ 0) (hf : Measurable f)
    (hfO : f =O[⊤] fun x => 1 + |x|)
    (hΛ : ∀ i, (Λ i).toMeasure = ((patternLaw[M i, N i].prod tensorField[N i]).bind fun z =>
      Measure.infinitePi fun _ : ℕ => Measure.count.tilted fun σ : Fin (N i) → ℤˣ =>
        energy[N i, f, s i, y i, σ, z]).map fun σ k k' => overlap[N i, σ k, σ k'])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ z, ∫ x,
        (Real.log (∑ σ : Fin (N i) → ℤˣ, Real.exp (energy[N i, f, s i, y i, σ, z] +
          f patternField[N i, σ, x])) -
        Real.log (∑ σ : Fin (N i) → ℤˣ, Real.exp energy[N i, f, s i, y i, σ, z]))
          ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1)
            ∂(patternLaw[M i, N i].prod tensorField[N i])) l
      (𝓝 (monotonePathRecursion f 1 p)) := by
  refine (tendsto_integral_log_integral_exp_patternField hN hf hf hfO hΛ hlim hΓ hp).congr
    fun i => integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun x => ?_))
  have hpos : ∀ h : (Fin (N i) → ℤˣ) → ℝ, 0 < ∑ σ, Real.exp (h σ) := fun h =>
    Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  simp only
  rw [← Real.log_div (hpos _).ne' (hpos _).ne', integral_exp_tilted]
  simp only [integral_fintype .of_finite, measureReal_def, Measure.count_singleton, smul_eq_mul,
    ENNReal.toReal_one, one_mul, Pi.add_apply]

end SpinGlasses
