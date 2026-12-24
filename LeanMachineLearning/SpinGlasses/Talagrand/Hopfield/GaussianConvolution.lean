/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SmulIdAddSmulStarProjection
public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionFiniteAtoms
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanLeTail
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapCountTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussian
public import
    LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.ScaledStdGaussianTail
public import LeanMachineLearning.SpinGlasses.Talagrand.DecoupledSystems.SKDecoupled
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Basic

/-!
# The Hubbard--Stratonovitch transform: the density of the smoothed Gibbs measure

Talagrand, Section 4.2, (4.31)--(4.34) and Lemma 4.2.1. Let `ι` be a finite set of sites,
`N = card ι`, `η : ι → E` rows in a finite-dimensional real inner product space, `h : ι → ℝ` a
field, `β > 0`, and `m σ = N⁻¹ ∑ i, σ i • η i` the magnetization vector. The Gibbs measure of the
Hopfield energy pushed to `E` by `m` is the atomic measure `∑ σ, w σ • δ_{m σ}` with
`w σ = exp (β N ‖m σ‖² / 2 + ∑ i, h i σ i)`. Convolving it with the Gaussian of variance
`1 / (β N)` gives a measure with Lebesgue density proportional to `exp ψ`, where
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2`.

* `SpinGlasses.neg_hamiltonian_sub_eq_exponent`: the algebra behind the completion of squares.
* `SpinGlasses.neg_hopfieldHamiltonian_eq_magnetization`: the Hopfield energy in terms of the
  magnetization vector in `EuclideanSpace ℝ κ` (4.31).
* `SpinGlasses.hopfield_gibbs_conv_gaussian_eq_withDensity`: the density (4.33)--(4.34).
* `SpinGlasses.integrable_exp_and_sum_exp_eq_integral`: the partition function as a Gaussian
  integral.
* `SpinGlasses.integral_measureReal_hopfieldSmoothedGibbs_le_measureReal_lt_add`: the mean over
  random sign patterns of the smoothed mass of a set is at most a tail probability plus the
  threshold; this is the step from "with overwhelming probability" to `E Ḡ A` (Definition 4.3.1).

Notations, activated by `open scoped SpinGlasses` and inside the namespace `SpinGlasses`:

* `patternRows[ζ, ω]`: the rows of the pattern matrix of the disorder `ω`, as vectors of
  `EuclideanSpace ℝ κ`;
* `mappedPatternRows[A; ζ, ω]`: the images of these rows under a linear map `A`;
* `hopfieldRowGibbs[ι, β, h, x]`: the Gibbs measure of the spins with the energy
  `β N ‖N⁻¹ ∑ σ i • x i‖² / 2 + ∑ h i σ i` for vectors `x i`;
* `patternScaling[k₀, s]`: the linear map that fixes `e_{k₀}` and multiplies the other coordinates
  by `s`;
* `scaledPatternRows[k₀, s; ζ, ω]`: the same rows after multiplying every coordinate except `k₀`
  by `s`. With these rows the coupling of the pattern `k₀` is `β` and the coupling of every other
  pattern is `β s²`.
-/

@[expose] public section

open MeasureTheory Module ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace SpinGlasses

/-- The rows of the pattern matrix of the disorder `ω`. -/
scoped notation "patternRows[" ζ ", " ω "]" => fun i =>
  (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ _)

/-- The images of the rows of the pattern matrix of the disorder `ω` under the linear map `A`. -/
scoped notation "mappedPatternRows[" A "; " ζ ", " ω "]" => fun i =>
  A (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ _)

/-- The linear map that fixes `e_{k₀}` and multiplies the other coordinates by `s`. This is
`orthogonalScaling[ℝ ∙ e_{k₀}, s]`, with the space `ℝ^κ` read off from `k₀ : κ`. If Lean has to
find the space by unification, long statements take several times longer. -/
scoped macro "patternScaling[" k₀:term ", " s:term "]" : term =>
  `(($s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (type_of% $k₀)) +
    (1 - $s) • Submodule.starProjection (ℝ ∙ EuclideanSpace.single $k₀ (1 : ℝ)) :
      EuclideanSpace ℝ (type_of% $k₀) →L[ℝ] EuclideanSpace ℝ (type_of% $k₀)))

/-- The rows of the pattern matrix of the disorder `ω`, with every coordinate except `k₀`
multiplied by `s`. -/
scoped notation "scaledPatternRows[" k₀ ", " s "; " ζ ", " ω "]" => fun i =>
  patternScaling[k₀, s] (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ _)

/-- **The Gibbs measure of the spins for vectors `x i` in place of the rows of the pattern matrix**:
the density is proportional to `exp (β N ‖N⁻¹ ∑ σ i • x i‖² / 2 + ∑ h i σ i)`. -/
scoped notation "hopfieldRowGibbs[" ι ", " β ", " h ", " x "]" =>
  Measure.tilted Measure.count fun σ : ι → ℤˣ => β * Fintype.card ι / 2 *
    ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • x i‖ ^ 2 + ∑ i, h i * ((σ i : ℤ) : ℝ)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Completing the square (4.34).** With `a = β N` and `m = N⁻¹ ∑ σ i • η i`,
`a ‖m‖² / 2 + ∑ h i σ i - a ‖z - m‖² / 2 = -a ‖z‖² / 2 + ∑ σ i (β ⟪η i, z⟫ + h i)`. -/
theorem neg_hamiltonian_sub_eq_exponent (η : ι → E) (β : ℝ) (h : ι → ℝ) (σ : ι → ℤˣ) (z : E) :
    β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
      ∑ i, h i * ((σ i : ℤ) : ℝ) -
      β * Fintype.card ι * ‖z - (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 / 2 =
    -(β * Fintype.card ι * ‖z‖ ^ 2 / 2) +
      ∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i) := by
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast h0
  set m : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i with hm
  have hzm : ⟪z, m⟫ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z⟫ := by
    rw [hm, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm]
  have hsum : ∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i) =
      β * ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z⟫ + ∑ i, h i * ((σ i : ℤ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hlin : (β * (Fintype.card ι : ℝ)) * ⟪z, m⟫ = β * ∑ i, ((σ i : ℤ) : ℝ) * ⟪η i, z⟫ := by
    rw [hzm]
    field_simp
  rw [norm_sub_sq_real z m, hsum]
  linear_combination hlin

/-- **The Hopfield energy through the magnetization vector (4.31).** For sign patterns
`η i k`, the rows `η i = (η i k)_k` of `EuclideanSpace ℝ κ` and `N > 0` sites,
`-H(σ) = β N ‖m σ‖² / 2 + ∑ h i σ i` with `m σ = N⁻¹ ∑ σ i • η i`. -/
theorem neg_hopfieldHamiltonian_eq_magnetization {κ : Type*} [Fintype κ] (β : ℝ) (h : ι → ℝ)
    (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) (hN : 0 < Fintype.card ι) :
    -hopfieldHamiltonian β h η σ = β * Fintype.card ι / 2 *
      ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2 +
      ∑ i, h i * ((σ i : ℤ) : ℝ) := by
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hopfieldHamiltonian, Real.norm_eq_abs, sq_abs, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hk : ∀ k : κ,
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * (((η i k : ℤˣ) : ℤ) : ℝ)) ^ 2 =
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (∑ i, (((η i k : ℤˣ) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)) ^ 2 :=
    fun k => by
      rw [mul_pow]
      congr 2
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [hk]
  rw [← Finset.mul_sum]
  field_simp
  ring

/-- The Gibbs measure of the Hopfield Hamiltonian is the Gibbs measure for the rows of the pattern
matrix. -/
theorem tilted_neg_hopfieldHamiltonian_eq_rowGibbs {κ : Type*} [Fintype κ] (β : ℝ) (h : ι → ℝ)
    (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι) :
    Measure.count.tilted (fun σ => -hopfieldHamiltonian β h η σ) =
      hopfieldRowGibbs[ι, β, h, fun i =>
      (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)] := by
  rw [funext (neg_hopfieldHamiltonian_eq_magnetization β h η · hN)]

variable [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The smoothed Gibbs measure has an explicit density (Talagrand (4.33)--(4.34), Lemma 4.2.1).**
For `β > 0`, rows `η i` and fields `h i`, the convolution of the pushforward of the Gibbs weights
by the magnetization `m σ = N⁻¹ ∑ σ i • η i` with the Gaussian of variance `1 / (β N)` has Lebesgue
density `(β N / (2 π)) ^ (d / 2) 2 ^ N exp (ψ z)`, where
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2` and `d = dim E`. -/
theorem hopfield_gibbs_conv_gaussian_eq_withDensity (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) :
    (∑ σ : ι → ℤˣ, ENNReal.ofReal (Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ))) •
        Measure.dirac ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i)) ∗
      (stdGaussian E).map (fun g => (Real.sqrt (β * Fintype.card ι))⁻¹ • g) =
    (volume : Measure E).withDensity fun z => ENNReal.ofReal
      ((β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * 2 ^ Fintype.card ι *
        Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2)) := by
  have ha : 0 < β * Fintype.card ι := by positivity
  rw [map_inv_sqrt_smul_stdGaussian_eq_withDensity ha,
    Measure.sum_smul_dirac_conv_withDensity (μ := volume) _ _ (by fun_prop)]
  congr 1
  funext z
  set C : ℝ := (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) with hC
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ => by positivity)]
  congr 1
  have hterm : ∀ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)) *
      (C * Real.exp (-(β * Fintype.card ι *
        ‖z - (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 / 2))) =
      C * Real.exp (-(β * Fintype.card ι * ‖z‖ ^ 2 / 2)) *
        Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i)) := fun σ => by
    have := neg_hamiltonian_sub_eq_exponent η β h σ z
    rw [mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
    congr 2
  simp_rw [hterm]
  rw [← Finset.mul_sum, decoupled_partition_function_eq]
  have hcosh : ∏ i, Real.cosh (β * ⟪η i, z⟫ + h i) =
      Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos _)).symm
  rw [hcosh, sub_eq_add_neg, Real.exp_add, ← neg_div]
  ring

/-- **The partition function as a Gaussian integral (Talagrand (4.33)--(4.34)).** For `β > 0`
the Hopfield partition sum equals `(β N / (2 π)) ^ (d / 2) 2 ^ N ∫ exp ψ`, where
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2`, and `exp ψ` is integrable. The total mass
of the two sides of `hopfield_gibbs_conv_gaussian_eq_withDensity` gives this identity. -/
theorem integrable_exp_and_sum_exp_eq_integral (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) :
    Integrable (fun z : E => Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
      β * Fintype.card ι * ‖z‖ ^ 2 / 2)) ∧
    ∑ σ : ι → ℤˣ, Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)) =
      (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) * 2 ^ Fintype.card ι *
        ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  set ψ : E → ℝ := fun z => ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
    β * Fintype.card ι * ‖z‖ ^ 2 / 2 with hψ
  set K : ℝ := (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
    2 ^ Fintype.card ι with hK
  have hK0 : 0 < K := by positivity
  set w : (ι → ℤˣ) → ℝ := fun σ => Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)) with hw
  have hmain := congrArg (fun μ : Measure E => μ Set.univ)
    (hopfield_gibbs_conv_gaussian_eq_withDensity η hβ hN h)
  have hprob : IsProbabilityMeasure ((stdGaussian E).map
      (fun g => (Real.sqrt (β * Fintype.card ι))⁻¹ • g)) := inferInstance
  rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmain
  simp only [measure_univ, mul_one] at hmain
  have hU : ((∑ σ : ι → ℤˣ, ENNReal.ofReal (w σ) •
      Measure.dirac ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i)) : Measure E)
      Set.univ = ∑ σ, ENNReal.ofReal (w σ) := by simp
  rw [hU] at hmain
  have hfm : Measurable fun z : E => K * Real.exp (ψ z) := by fun_prop
  have hfint : ∫⁻ z, ENNReal.ofReal (K * Real.exp (ψ z)) = ∑ σ, ENNReal.ofReal (w σ) :=
    hmain.symm
  have hI : Integrable (fun z : E => K * Real.exp (ψ z)) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => by positivity), hfint]
    exact ENNReal.sum_lt_top.2 fun σ _ => ENNReal.ofReal_lt_top
  refine ⟨by simpa [hK0.ne'] using hI.div_const K, ?_⟩
  have h2 := ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun z => by positivity)
  rw [hfint, ← ENNReal.ofReal_sum_of_nonneg (fun σ _ => (Real.exp_pos _).le),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z => by positivity)
      (Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le)] at h2
  rw [← h2, integral_const_mul]

omit [DecidableEq ι] in
/-- **The Gibbs measure of the magnetization, `G'` (Talagrand (4.57)).** For rows `η i` in a finite
dimensional inner product space `E`, the Gibbs measure `count.tilted (-H)` on `ι → ℤˣ` with
`-H σ = β N ‖m σ‖² / 2 + ∑ h i σ i` (`neg_hopfieldHamiltonian_eq_magnetization` for sign
patterns), pushed forward by the magnetization `m σ = N⁻¹ ∑ σ i • η i`. -/
noncomputable def hopfieldMagnetizationGibbs (β : ℝ) (h : ι → ℝ) (η : ι → E) : Measure E :=
  (Measure.count.tilted fun σ : ι → ℤˣ => β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)).map fun σ =>
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i

omit [DecidableEq ι] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The defining formula of `hopfieldMagnetizationGibbs`, for rewriting. -/
theorem hopfieldMagnetizationGibbs_def (β : ℝ) (h : ι → ℝ) (η : ι → E) :
    hopfieldMagnetizationGibbs β h η =
      (Measure.count.tilted fun σ : ι → ℤˣ => β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)).map fun σ =>
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i := rfl

instance (β : ℝ) (h : ι → ℝ) (η : ι → E) : IsFiniteMeasure (hopfieldMagnetizationGibbs β h η) := by
  rw [hopfieldMagnetizationGibbs_def]; infer_instance

instance (β : ℝ) (h : ι → ℝ) (η : ι → E) :
    IsProbabilityMeasure (hopfieldMagnetizationGibbs β h η) := by
  rw [hopfieldMagnetizationGibbs_def]; infer_instance

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
/-- **`G'` is the Hopfield Gibbs measure pushed forward by the magnetization.** For sign patterns
`η i k`, `N > 0` sites and a measurable set `A` of magnetization vectors, the mass of `A` under
`hopfieldMagnetizationGibbs` is the Gibbs mass `count.tilted (-H)` of the spin configurations whose
magnetization `m σ = N⁻¹ ∑ σ i • η i` lies in `A`. -/
theorem measureReal_hopfieldMagnetizationGibbs_eq_spin {κ : Type*} [Fintype κ] (β : ℝ)
    (h : ι → ℝ) (η : ι → κ → ℤˣ) (hN : 0 < Fintype.card ι) {A : Set (EuclideanSpace ℝ κ)}
    (hA : MeasurableSet A) :
    (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ))).real A =
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).real
      {σ | (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) ∈ A} := by
  simp only [hopfieldMagnetizationGibbs_def, funext (neg_hopfieldHamiltonian_eq_magnetization β h η
    · hN)]
  exact map_measureReal_apply (measurable_of_finite _) hA


omit [DecidableEq ι] in
/-- **The smoothed Hopfield Gibbs measure `Ḡ = G' ∗ γ` (Talagrand (4.57)).** The magnetization
Gibbs measure `G'` (`hopfieldMagnetizationGibbs`) convolved with the Gaussian of variance
`1 / (β N)`. -/
noncomputable def hopfieldSmoothedGibbs (β : ℝ) (h : ι → ℝ) (η : ι → E) : Measure E :=
  hopfieldMagnetizationGibbs β h η ∗
    (stdGaussian E).map (fun g => (Real.sqrt (β * Fintype.card ι))⁻¹ • g)

omit [DecidableEq ι] [BorelSpace E] in
/-- The defining formula of `hopfieldSmoothedGibbs`, for rewriting. -/
theorem hopfieldSmoothedGibbs_def (β : ℝ) (h : ι → ℝ) (η : ι → E) :
    hopfieldSmoothedGibbs β h η = hopfieldMagnetizationGibbs β h η ∗
      (stdGaussian E).map (fun g => (Real.sqrt (β * Fintype.card ι))⁻¹ • g) := rfl

instance (β : ℝ) (h : ι → ℝ) (η : ι → E) : IsFiniteMeasure (hopfieldSmoothedGibbs β h η) := by
  rw [hopfieldSmoothedGibbs_def]; infer_instance

instance (β : ℝ) (h : ι → ℝ) (η : ι → E) :
    IsProbabilityMeasure (hopfieldSmoothedGibbs β h η) := by
  rw [hopfieldSmoothedGibbs_def]; infer_instance

omit [DecidableEq ι] in
/-- **The smoothed Gibbs measure has density `exp ψ / ∫ exp ψ` (Talagrand (4.58)).** For
`β > 0`, `hopfieldSmoothedGibbs β h η` has Lebesgue density `exp ψ / ∫ exp ψ`, where
`ψ z = ∑ i, log cosh (β ⟪η i, z⟫ + h i) - β N ‖z‖² / 2`. -/
theorem hopfield_gibbs_map_conv_gaussian_eq_withDensity (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) :
    hopfieldSmoothedGibbs β h η =
    (volume : Measure E).withDensity fun z => ENNReal.ofReal
      (Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2) /
        ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2)) := by
  classical
  rw [hopfieldSmoothedGibbs_def, hopfieldMagnetizationGibbs_def]
  rw [Measure.map_count_tilted_eq_inv_smul_sum_smul_dirac (measurable_of_finite _)]
  obtain ⟨-, hZ⟩ := integrable_exp_and_sum_exp_eq_integral η hβ hN h
  set I : ℝ := ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
    β * Fintype.card ι * ‖z‖ ^ 2 / 2) with hI
  set K : ℝ := (β * Fintype.card ι / (2 * Real.pi)) ^ ((finrank ℝ E : ℝ) / 2) *
    2 ^ Fintype.card ι with hK
  have hI0 : 0 < I := by
    refine (integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le)
      (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1).2 ?_
    rw [Function.support_eq_univ fun z => (Real.exp_pos _).ne']
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  rw [hZ, Measure.conv_smul_left, hopfield_gibbs_conv_gaussian_eq_withDensity η hβ hN h,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (by positivity)).ne')]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hK]
  field_simp

omit [DecidableEq ι] in
/-- **The mass of a measurable set under the smoothed Hopfield Gibbs measure.** In the setting of
`hopfield_gibbs_map_conv_gaussian_eq_withDensity`, the mass of a measurable set `A` is
`∫_A exp ψ / ∫ exp ψ`. -/
theorem measureReal_hopfield_gibbs_map_conv_gaussian (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {A : Set E} (hA : MeasurableSet A) :
    (hopfieldSmoothedGibbs β h η).real A =
      (∫ z in A, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
        β * Fintype.card ι * ‖z‖ ^ 2 / 2)) /
        ∫ z, Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι * ‖z‖ ^ 2 / 2) := by
  classical
  have hint := (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1
  have hI0 := integral_exp_pos hint
  rw [measureReal_def, hopfield_gibbs_map_conv_gaussian_eq_withDensity η hβ hN h,
    withDensity_apply _ hA, ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z => div_nonneg (Real.exp_pos _).le hI0.le)
      ((hint.div_const _).aestronglyMeasurable.restrict), integral_div]

omit [DecidableEq ι] in
/-- The smoothed Hopfield Gibbs mass of a measurable set is at most one. -/
theorem measureReal_hopfieldSmoothedGibbs_le_one (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {A : Set E} (hA : MeasurableSet A) :
    (hopfieldSmoothedGibbs β h η).real A ≤ 1 := by
  classical
  have hint := (integrable_exp_and_sum_exp_eq_integral η hβ hN h).1
  rw [measureReal_hopfield_gibbs_map_conv_gaussian η hβ hN h hA, div_le_one (integral_exp_pos hint)]
  exact setIntegral_le_integral hint (ae_of_all _ fun z => (Real.exp_pos _).le)

omit [DecidableEq ι] in
/-- **From a tail to a mean, for the smoothed Gibbs mass.** Let `ζ : ι × κ → Ω → ℤˣ` be sign
patterns on a probability space forming an a.e.-measurable array, let the rows be any function `x`
of the array, and let `β > 0` and `A` be measurable.
The mass `ω ↦ Ḡ_ω A` lies in `[0, 1]` and depends on `ω` only through finitely many signs, so for
every `δ ≥ 0`, `E Ḡ A ≤ P {δ < Ḡ A} + δ`. -/
theorem integral_measureReal_hopfieldSmoothedGibbs_le_measureReal_lt_add {Ω κ : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Finite κ]
    {ζ : ι × κ → Ω → ℤˣ} (hζ : AEMeasurable (fun ω p => ζ p ω) P) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) (x : (ι × κ → ℤˣ) → ι → E) {A : Set E}
    (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ω, (hopfieldSmoothedGibbs β h (x fun p => ζ p ω)).real A ∂P ≤
      P.real {ω | δ < (hopfieldSmoothedGibbs β h (x fun p => ζ p ω)).real A} + δ :=
  integral_comp_le_measureReal_lt_add (P := P)
    (ζ := fun ω (p : ι × κ) => ζ p ω) hζ
    (G := fun a : ι × κ → ℤˣ => (hopfieldSmoothedGibbs β h (x a)).real A)
    (fun _ => ⟨measureReal_nonneg, measureReal_hopfieldSmoothedGibbs_le_one _ hβ hN _ hA⟩) hδ

omit [DecidableEq ι] in
/-- **Transfer from the smoothed measure to the magnetization measure (Talagrand (4.57)).** If
`β N > 0`, `r ≥ 2 √(d / (β N))` with `d = dim E`, and `A + closedBall 0 r ⊆ C`, then
`G' A ≤ (5 / 2) Ḡ C`. The book assumes `d ≥ 1`, which is not needed. -/
theorem measureReal_hopfieldMagnetizationGibbs_le_five_halves_mul (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {A C : Set E} {r : ℝ}
    (hr : 2 * Real.sqrt (finrank ℝ E / (β * Fintype.card ι)) ≤ r)
    (hAC : ∀ x ∈ A, ∀ y ∈ Metric.closedBall (0 : E) r, x + y ∈ C) :
    (hopfieldMagnetizationGibbs β h η).real A ≤ 5 / 2 * (hopfieldSmoothedGibbs β h η).real C := by
  exact ProbabilityTheory.measureReal_le_five_halves_mul_measureReal_conv_scaled_stdGaussian
    (mul_pos hβ (by exact_mod_cast hN)) _ fun x hx y hy =>
      hAC x hx y (Metric.closedBall_subset_closedBall hr hy)

end SpinGlasses
