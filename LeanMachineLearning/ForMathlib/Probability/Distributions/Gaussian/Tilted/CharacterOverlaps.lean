/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CharacterEnergy
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelOverlap
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.OverlapMatrixInequality
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMeanHessian
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy
import TauCeti.Algebra.Ring.Int.Units

/-!
# Overlaps of a spin system in a hierarchy of Gaussian fields

The energy of the system is `∑ a, ψ a σ * x a` for characters `ψ a` with the values `±1`, and the
fields `x` are the positions of a tilted chain with Gaussian steps, whose coordinates are
independent with the variances `c i a ^ 2`. This file applies the general theorems about tilted
chains to such a system.

## Main results

* `ProbabilityTheory.levelOverlap_characterEnergy_comp`: the mean overlaps are invariant under the
  symmetries of the system.
* `ProbabilityTheory.exists_posSemidef_sum_levelOverlap_le`: the matrix inequality for the sum over
  the levels of the connected overlaps.
* `ProbabilityTheory.integral_fderiv_fderiv_characterEnergy_eq`: the response of the free energy to
  one variance is given by the mean overlap of the character.

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, arXiv:2612.39737], Proposition 3.1 for the matrix
  inequality.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] {ρ : Measure 𝒢} [IsProbabilityMeasure ρ]

variable {I : Type*} [Fintype I] {n : ℕ} {ψ : I → 𝒢 →* ℤˣ} {c : Fin n → I → ℝ} {ζ : ℕ → ℝ}
  {V : ℕ → (I → ℝ) → ℝ} (hψ : ∀ a, Measurable fun σ => ((ψ a σ : ℤ) : ℝ))
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z : EuclideanSpace ℝ I =>
    V (i + 1) (x + diagonalScaling (c i) z)) (stdGaussian (EuclideanSpace ℝ I)) (ζ i))
  (hVn : ∀ x, V n x = Real.log (∫ σ, Real.exp (characterEnergy ψ σ x) ∂ρ))

local notation "γ" => stdGaussian (EuclideanSpace ℝ I)

/-- The mean overlap of an observable at a level of the chain. -/
local notation "𝐪[" j "]" => levelOverlap (fun i : Fin n => diagonalScaling (c i))
  (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ I)) ζ V ρ (fun σ x => characterEnergy ψ σ x) j

include hψ hV hVn

/-- The regularity assumptions of the general theorems about chains hold. -/
private theorem character_chain_facts : (∀ j ≤ n, Measurable (V j)) ∧
    (∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + diagonalScaling (c i) z)))
      γ) ∧ (Measurable (Function.uncurry fun σ x => characterEnergy ψ σ x)) ∧
      ∀ x, Integrable (fun σ => Real.exp (characterEnergy ψ σ x)) ρ := by
  have hr : ∃ D₂ K, HasLipschitzHessian (Fintype.card I) D₂ K (V n) := by
    rw [funext hVn]
    exact exists_hasLipschitzHessian_log_integral_exp_characterEnergy hψ
  have hA (i : Fin n) : Measurable (diagonalScaling (c i)) :=
    (diagonalScaling (c i)).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (diagonalScaling (c i))
  refine ⟨measurable_recursion hA hexp hV hr, integrable_exp_mul_recursion hA hexp hV hr, ?_,
    integrable_exp_clm_apply (stronglyMeasurable_characterEnergy hψ).aestronglyMeasurable
      (norm_characterEnergy_le ψ)⟩
  simp only [Function.uncurry_def, characterEnergy_apply]
  exact Finset.measurable_fun_sum _ fun a _ => ((hψ a).comp measurable_fst).mul (by fun_prop)

/-- The mean overlap of an observable with `|f| ≤ 1` lies in `[0, 1]`. -/
theorem levelOverlap_characterEnergy_mem_Icc {f : 𝒢 → ℝ} (hf : Measurable f) (hf1 : ∀ σ, |f σ| ≤ 1)
    {j : ℕ} (hj : j ≤ n) : 𝐪[j] f ∈ Set.Icc 0 1 := by
  obtain ⟨hVm, hi, hvm, hvi⟩ := character_chain_facts hψ hV hVn
  simpa using levelOverlap_mem_Icc hV (fun i => (diagonalScaling (c i)).continuous.measurable) hVm
    hi hvm hvi hf hf1 hj

/-- The mean overlap of the constant `1` is `1`. -/
theorem levelOverlap_characterEnergy_one {j : ℕ} (hj : j ≤ n) : 𝐪[j] (fun _ => 1) = 1 := by
  obtain ⟨hVm, hi, hvm, hvi⟩ := character_chain_facts hψ hV hVn
  exact levelOverlap_one hV (fun i => (diagonalScaling (c i)).continuous.measurable) hVm hi hvi hj

/-- The connected overlaps of observables with `|f u| ≤ 1` form a positive semidefinite matrix. -/
theorem posSemidef_levelOverlap_characterEnergy {κ : Type*} [Finite κ] {f : κ → 𝒢 → ℝ}
    (hf : ∀ u, Measurable (f u)) (hf1 : ∀ u σ, |f u σ| ≤ 1) {j : ℕ} (hj : j ≤ n) :
    (Matrix.of fun u v => 𝐪[j] (fun σ => f u σ * f v σ) - 𝐪[j] (f u) * 𝐪[j] (f v)).PosSemidef := by
  obtain ⟨hVm, hi, hvm, hvi⟩ := character_chain_facts hψ hV hVn
  exact posSemidef_levelOverlap_mul_sub hV
    (fun i => (diagonalScaling (c i)).continuous.measurable) hVm hi hvm hvi hf hf1 hj

omit hψ [IsProbabilityMeasure ρ] in
/-- **Symmetries of the system preserve the overlaps.** Let `g` be a map of the configurations that
preserves `ρ` and permutes the characters by `π`. If the variances `c i` of the fields are invariant
under `π`, then the observables `f ∘ g` and `f` have the same mean overlap at every level. -/
theorem levelOverlap_characterEnergy_comp {g : 𝒢 → 𝒢} (hg : MeasurePreserving g ρ ρ)
    (hgi : MeasurableEmbedding g) {π : Equiv.Perm I} (hπ : ∀ a σ, ψ (π a) σ = ψ a (g σ))
    (hcπ : ∀ i a, c i (π a) = c i a) {j : ℕ} (hj : j ≤ n) (f : 𝒢 → ℝ) :
    𝐪[j] (fun σ => f (g σ)) = 𝐪[j] f := by
  have hv (σ : 𝒢) (x : I → ℝ) : characterEnergy ψ (g σ) x =
      characterEnergy ψ σ fun a => x (π.symm a) := by
    simp only [characterEnergy_apply, ← hπ]
    exact Fintype.sum_equiv π _ _ fun a => by simp
  refine levelOverlap_comp_symmetry hV hg hgi (R := fun x a => x (π.symm a))
    (Θ := fun _ => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).toMeasurableEquiv)
    (fun _ => ?_) (fun i x z => ?_) rfl (fun x => ?_) hv hj f
  · exact ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π).continuous.measurable, stdGaussian_map _⟩
  · ext a
    simp [← hcπ i (π.symm a)]
  · rw [hVn, hVn]
    simp only [← hv]
    rw [hg.integral_comp hgi fun σ => Real.exp (characterEnergy ψ σ x)]

/-- **The matrix inequality for the overlaps.** Let `s u`, for `u` in `κ`, be some of the
characters, and let each of the `n = K * q` steps contain independent fields of the variance `b ^ 2`
for these characters. Let the weights be `ζ j = j / n`. Then the sum over the levels of the matrices
of the connected overlaps of the characters `s u` is at most `5 K² / b² + S`, where `S` is positive
semidefinite with diagonal entries of at most `13 q + 10 K²`. -/
theorem exists_posSemidef_sum_levelOverlap_le {κ : Type*} [Finite κ] [DecidableEq κ]
    [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] {k : κ → I} (hk : Function.Injective k) {K q : ℕ}
    (hn : n = K * q) (hq : 0 < q) (hK : 0 < K) (hζ : ∀ j ≤ n, ζ j = j / n) {b : ℝ} (hb : b ≠ 0)
    (hc : ∀ i u, c i (k u) = b) :
    ∃ S : Matrix κ κ ℝ, S.PosSemidef ∧ (∀ u, S u u ≤ 13 * q + 10 * K ^ 2) ∧
      ((5 * K ^ 2 * (b ^ 2)⁻¹) • (1 : Matrix κ κ ℝ) + S - ∑ i : Fin n, Matrix.of fun u v =>
        𝐪[(i + 1 : ℕ)] (fun σ => ((ψ (k u) σ : ℤ) : ℝ) * ((ψ (k v) σ : ℤ) : ℝ)) -
          𝐪[(i + 1 : ℕ)] (fun σ => ((ψ (k u) σ : ℤ) : ℝ)) *
            𝐪[(i + 1 : ℕ)] (fun σ => ((ψ (k v) σ : ℤ) : ℝ))).PosSemidef := by
  classical
  have h := exists_posSemidef_sum_overlap_covariance_le_of_symmetry (V := V) (ζ := ζ)
    (L := fun i => diagonalScaling (c i)) (v := characterEnergy ψ)
    (R := fun τ => ContinuousLinearMap.pi fun a => ((ψ a τ : ℤ) : ℝ) • ContinuousLinearMap.proj a)
    (Θ := fun τ _ => signIsometry fun a => ψ a τ) (χ := fun u => ψ (k u))
    (e := fun u => Pi.single (k u) 1) (f := fun _ u => EuclideanSpace.single (k u) 1)
    hV hVn (stronglyMeasurable_characterEnergy hψ) (norm_characterEnergy_le ψ) (fun τ i z => ?_)
    (fun τ σ x => ?_) (fun τ u => ?_) (fun u => by simp) (fun u => hψ _) hn hq hK hζ (fun _ => ?_)
    hb fun i u => ?_
  · simpa only [levelOverlap_def, mul_apply, Units.val_mul, Int.cast_mul] using h
  · ext a
    simp
    ring
  · rw [characterEnergy_mul]
    congr 1
    ext a
    rcases Int.units_eq_one_or (ψ a τ) with h | h <;> simp [h]
  · ext a
    by_cases h : a = k u <;> simp [h]
  · exact EuclideanSpace.orthonormal_single.comp k hk
  · ext a
    by_cases h : a = k u <;> simp [h, hc]

/-- **The response of the free energy to one variance.** Let the weights be `ζ j = j / n`. The mean
second derivative of `V 1` in the coefficient `a`, at the position after the first step, is `1`
minus the mean over the levels of the overlap of the character `ψ a`. -/
theorem integral_fderiv_fderiv_characterEnergy_eq [DecidableEq I] (hn : 0 < n)
    (hζ : ∀ j ≤ n, ζ j = j / n) (a : I) :
    ∫ z, fderiv ℝ (fderiv ℝ (V 1)) (fun b => c ⟨0, hn⟩ b * z b) (Pi.single a 1) (Pi.single a 1)
        ∂(Measure.pi fun _ : I => gaussianReal 0 1) =
      1 - (n : ℝ)⁻¹ * ∑ i : Fin n, 𝐪[(i + 1 : ℕ)] fun σ => ((ψ a σ : ℤ) : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hA (i : Fin n) : Measurable (diagonalScaling (c i)) :=
    (diagonalScaling (c i)).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (diagonalScaling (c i))
  obtain ⟨D₂, K, h1⟩ := exists_hasLipschitzHessian_of_recursion (j := 1) hA hexp hV
    (D := Fintype.card I)
    (by rw [funext hVn]; exact exists_hasLipschitzHessian_log_integral_exp_characterEnergy hψ) hn
  have h := integral_fderiv_fderiv_first_step_eq hA hexp hV (stronglyMeasurable_characterEnergy hψ)
    (norm_characterEnergy_le ψ) hVn hn (by simp [hζ]) (by simp [hζ, hn0]) (u := Pi.single a 1)
    fun σ => by rw [characterEnergy_single, Int.cast_units_sq]
  rw [integral_diagonalScaling_stdGaussian _
    (h1.continuous_fderiv_fderiv_apply _ _).measurable] at h
  rw [h, Finset.mul_sum]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [levelOverlap_def, characterEnergy_single]
  rw [hζ _ i.isLt, hζ _ i.isLt.le, ← sub_div]
  simp

end ProbabilityTheory
