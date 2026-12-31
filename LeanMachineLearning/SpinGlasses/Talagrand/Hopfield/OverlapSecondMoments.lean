/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulExpNegBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedOverlapRate
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedSpins
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SpinOverlap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedDisorderVariance
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MagnetizationOverlap
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NormMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.TwoReplicaOverlap
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Second moments of the overlaps of the Hopfield model with the rate `K / N`

Let `N` be the number of sites and `M ≤ m⁴ N / (L β)` the number of patterns. The bounds of
`SpinOverlap.lean` give `K / √N` for the second moments of the centred overlaps. Here they are
improved to the correct order `K / N`, for the spin Gibbs measure and for the distance to the mean
under the disorder and the Gibbs measure.

## Main results

* `SpinGlasses.exists_const_hopfieldGibbs_overlap_fluctuation_le`: the mean square fluctuations of
  `m_{k₀}`, of `∑_{k ≠ k₀} m_k²`, of `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` and of `R_{1,2}` are at most
  `K / N`.
* `SpinGlasses.exists_const_scaledHopfieldGibbs_overlap_fluctuation_le`: the same when the patterns
  other than `k₀` are multiplied by `s ∈ [0, 1]`, with a constant that does not depend on `s`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 10.7.1. In the book the
  overlaps are compared with the solution of the replica-symmetric equations, in a larger region;
  here they are compared with their means.
-/

public section

open MeasureTheory ProbabilityTheory Metric
open Submodule (orthogonalScaling)
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

section Transfer

variable {Ω ι κ : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ζ : ι × κ → Ω → ℤˣ}

/-- `D exp (-x / D) √(b⁴) ≤ D² b² / x`. -/
theorem mul_exp_mul_sqrt_le {D x b Q : ℝ} (hD : 0 < D) (hx : 0 < x) (hQ : Q ≤ b ^ 4) :
    D * Real.exp (-(x / D)) * √Q ≤ D ^ 2 * b ^ 2 / x := by
  simpa using Real.mul_exp_mul_sqrt_le_div_pow 1 hD hx (sq_nonneg b) (hQ.trans_eq (by ring))

/-- **Second moments of a function of the magnetizations of two replicas.** If the mean square
distance of `g (m(σ¹), m(σ²))` to `c` for two replicas of the smoothed Gibbs measure is at most `S`
up to an exponentially small multiple of the fourth moment, then the mean square fluctuations of
`g (m(σ¹), m(σ²))` are at most `S + O(1 / N)`. -/
private theorem integral_integral_sq_sub_mean_magnetizationGibbs_prod_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hζ : IsPivotSignArray k₀ ζ P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      (((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y)))
    (hmean : ∀ x, ∫ y, g (x + y) ∂((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) =
        g x + C) {S D c : ℝ} (hD : 0 < D)
    (htrans : (∀ ω, MemLp (fun z => (g z - c) ^ 2) 2
        ((hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
          (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]))) →
      ∫ ω, ∫ z, (g z - c) ^ 2 ∂(hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
          (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]) ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, ((g z - c) ^ 2) ^ 2
            ∂(hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
            (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]) ∂P)) :
    ∫ ω, ∫ z, (g z - ∫ ω, ∫ z, g z ∂(hopfieldMagnetizationGibbs β h mappedPatternRows[A; ζ, ω]).prod
          (hopfieldMagnetizationGibbs β h mappedPatternRows[A; ζ, ω]) ∂P) ^ 2
        ∂(hopfieldMagnetizationGibbs β h mappedPatternRows[A; ζ, ω]).prod
          (hopfieldMagnetizationGibbs β h mappedPatternRows[A; ζ, ω]) ∂P ≤
      S + D ^ 2 * (1536 * (c₀ + |c|)) ^ 2 / Fintype.card ι := by
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hint := fun ω =>
    integrable_sub_pow_prod_hopfieldSmoothedGibbs mappedPatternRows[A; ζ, ω] hβ0 hN h hgm hg
  have hω := integrable_comp_pivot_array (F := ℝ) k₀ hζ.apply_pivot hζ.aemeasurable
  have hsq : ∀ z, ((g z - c) ^ 2) ^ 2 = (g z - c) ^ (4 * 1) := fun z => by ring
  refine (integral_integral_magnetizationGibbs_prod_sub_pow_le k₀ hN hζ.apply_pivot hζ.hasLaw
    A hβ0 h hgm hg hgi hmean 1).trans ?_
  have hmem : ∀ ω, MemLp g 2 ((hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
      (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω])) := fun ω =>
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 (by simpa using hint ω 0 2)
  refine (integral_integral_sub_mean_sq_le_sub_const_sq (.of_forall hmem)
    (hω fun a => ∫ z, g z ∂(hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))).prod (hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)))) c
    (hω fun a => ∫ z, (g z - c) ^ 2 ∂(hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))).prod (hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))))).trans ?_
  refine (htrans fun ω => (memLp_two_iff_integrable_sq
    ((hgm.sub_const c).pow_const 2).aestronglyMeasurable).2 ?_).trans ?_
  · simpa only [hsq] using hint ω c (4 * 1)
  · simp only [hsq]
    exact add_le_add_right (mul_exp_mul_sqrt_le hD (Nat.cast_pos.2 hN)
      (integral_integral_sub_pow_prod_hopfieldSmoothedGibbs_le k₀ hN hζ hM hA hβ h
        hgm hg c (j := 1) hN).2) _

/-- **Second moments of a function of the magnetization, one replica.** Let `g` have quadratic
growth, and let the Gaussian noise change its mean by a constant. If the mean square distance of `g`
to `c` for the smoothed Gibbs measure is at most `S` up to an exponentially small multiple of the
fourth moment, then the mean square fluctuations of `g (m(σ))` are at most `S + O(1 / N)`. -/
private theorem integral_integral_sq_sub_mean_magnetizationGibbs_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hζ : IsPivotSignArray k₀ ζ P)
    (hM : Fintype.card κ ≤ Fintype.card ι) {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ}
    (hA : ‖A‖ ≤ 1) {β : ℝ} (hβ : 1 ≤ β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y))
    (hmean : ∀ x, ∫ y, g (x + y) ∂(stdGaussian (EuclideanSpace ℝ κ)).map
      (fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) = g x + C) {S D c : ℝ} (hD : 0 < D)
    (htrans : (∀ ω, MemLp (fun z => (g z - c) ^ 2) 2
        (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω])) →
      ∫ ω, ∫ z, (g z - c) ^ 2 ∂hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω] ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ z, ((g z - c) ^ 2) ^ 2
            ∂hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω] ∂P)) :
    ∫ ω, ∫ z, (g z - ∫ ω, ∫ z, g z
          ∂hopfieldMagnetizationGibbs β h mappedPatternRows[A; ζ, ω] ∂P) ^ 2
        ∂hopfieldMagnetizationGibbs β h mappedPatternRows[A; ζ, ω] ∂P ≤
      S + D ^ 2 * (1536 * (c₀ + |c|)) ^ 2 / Fintype.card ι := by
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hc₀ : 0 ≤ c₀ := by simpa using (abs_nonneg _).trans (hg 0)
  have e (μ : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure μ]
      (φ : EuclideanSpace ℝ κ → ℝ) :
      ∫ z, φ z.1 ∂μ.prod μ = ∫ z, φ z ∂μ := by simp [integral_fun_fst]
  have e₁ (μ : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure μ] (a : ℝ) :=
    e μ fun z => (g z - a) ^ 2
  have e₂ (μ : Measure (EuclideanSpace ℝ κ)) [IsProbabilityMeasure μ] :=
    e μ fun z => ((g z - c) ^ 2) ^ 2
  have hγ : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ κ)).map
      fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  simpa only [e, e₁] using integral_integral_sq_sub_mean_magnetizationGibbs_prod_le k₀ hN hζ hM hA
    hβ h (g := fun z => g z.1) (hgm.comp measurable_fst)
    (fun z => (hg z.1).trans (by gcongr; exact norm_fst_le z)) (fun x => (hgi x.1).comp_fst _)
    (fun x => (e _ fun y => g (x.1 + y)).trans (hmean x.1)) hD (c := c) (S := S) fun hm => by
      simpa only [e₁, e₂] using htrans fun ω => ((memLp_map_measure_iff
        ((hgm.sub_const c).pow_const 2).aestronglyMeasurable measurable_fst.aemeasurable).2
          (hm ω)).mono_measure measurePreserving_fst.map_eq.ge

/-- The integral of a function bounded by `C` for a probability measure is bounded by `C`. -/
private theorem norm_integral_le_of_norm_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C :=
  (norm_integral_le_of_norm_le_const (.of_forall hf)).trans_eq (by simp)

/-- The overlap of the mean spins is at most the number of sites. -/
private theorem abs_sum_tanh_mul_tanh_le (y z : ι → ℝ) :
    |∑ i, Real.tanh (y i) * Real.tanh (z i)| ≤ Fintype.card ι := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans
    (by simp))
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le).trans
    (Real.abs_tanh_lt_one _).le

/-- **Second moments of the spin overlap.** If the mean square distance of the overlap of the mean
spins to `c` for the smoothed Gibbs measure is at most `S` up to an exponentially small multiple of
the fourth moment, then the mean square fluctuations of `∑ i, σ¹ i σ² i` are at most `S + O(N)`. -/
private theorem integral_integral_sq_sub_mean_spinOverlap_le (k₀ : κ)
    (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) {β : ℝ} (hβ : 0 < β) (h : ι → ℝ)
    {S D c : ℝ} (hD : 0 < D) (hc : |c| ≤ Fintype.card ι)
    (htrans : (∀ ω, MemLp (fun p => (∑ i,
          Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.1⟫ + h i) *
          Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.2⟫ + h i) - c) ^ 2) 2
        ((hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
          (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]))) →
      ∫ ω, ∫ p, (∑ i, Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.1⟫ + h i) *
            Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.2⟫ + h i) - c) ^ 2
          ∂(hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
          (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]) ∂P ≤
        S + D * Real.exp (-(Fintype.card ι / D)) *
          √(∫ ω, ∫ p, ((∑ i, Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.1⟫ + h i) *
              Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.2⟫ + h i) - c) ^ 2) ^ 2
            ∂(hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
            (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]) ∂P)) :
    ∫ ω, ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
        ∫ ω, ∫ x, ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
          ∂(hopfieldRowGibbs[ι, β, h, mappedPatternRows[A; ζ, ω]].prod
            hopfieldRowGibbs[ι, β, h, mappedPatternRows[A; ζ, ω]]) ∂P) ^ 2
        ∂(hopfieldRowGibbs[ι, β, h, mappedPatternRows[A; ζ, ω]].prod
          hopfieldRowGibbs[ι, β, h, mappedPatternRows[A; ζ, ω]]) ∂P ≤
      S + (4 * D ^ 2 + 1) * Fintype.card ι := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  let x : (ι × κ → ℤˣ) → ι → EuclideanSpace ℝ κ := fun a i =>
    A (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))
  let G : (ι × κ → ℤˣ) → Measure (ι → ℤˣ) := fun a => hopfieldRowGibbs[ι, β, h, x a]
  have hprob : ∀ x : ι → EuclideanSpace ℝ κ, IsProbabilityMeasure hopfieldRowGibbs[ι, β, h, x] :=
    fun x => isProbabilityMeasure_tilted .of_finite
  have hω := integrable_comp_pivot_array (F := ℝ) k₀ hpiv fun q => (hlaw q).aemeasurable
  have hb : ∀ ω (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ),
      |∑ i, Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.1⟫ + h i) *
        Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.2⟫ + h i) - c| ≤ 2 * Fintype.card ι :=
    fun ω p =>
    (abs_sub _ _).trans ((add_le_add (abs_sum_tanh_mul_tanh_le _ _) hc).trans_eq (by ring))
  refine (integral_integral_sub_mean_sq_le_sub_const_sq (.of_forall fun ω => .of_discrete)
    (hω fun a => ∫ x, ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
      ∂((G a).prod (G a))) c (hω fun a => ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
      ∂((G a).prod (G a)))).trans ?_
  have hcont : ∀ ω, Continuous fun p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      ∑ i, Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.1⟫ + h i) *
        Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.2⟫ + h i) - c := fun ω =>
    (continuous_finsetSum _ fun i _ => (Real.continuous_tanh.comp (by fun_prop)).mul
      (Real.continuous_tanh.comp (by fun_prop))).sub continuous_const
  have hrows := integrable_comp_pivot_array (F := ℝ) k₀ hpiv (fun q => (hlaw q).aemeasurable)
    fun a => ∫ p, (∑ i, Real.tanh (β * ⟪x a i, p.1⟫ + h i) *
          Real.tanh (β * ⟪x a i, p.2⟫ + h i) - c) ^ 2
        ∂(hopfieldSmoothedGibbs β h (x a)).prod (hopfieldSmoothedGibbs β h (x a))
  have h4 : ∫ ω, ∫ p, ((∑ i, Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.1⟫ + h i) *
        Real.tanh (β * ⟪mappedPatternRows[A; ζ, ω] i, p.2⟫ + h i) - c) ^ 2) ^ 2
      ∂(hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]).prod
        (hopfieldSmoothedGibbs β h mappedPatternRows[A; ζ, ω]) ∂P ≤
      (2 * Fintype.card ι : ℝ) ^ 4 := by
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le fun ω =>
      norm_integral_le_of_norm_le fun p => ?_)
    rw [← pow_mul, norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω p) _
  refine (integral_mono (hω fun a => ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
      ∂((G a).prod (G a)))
    (hrows.add (integrable_const (Fintype.card ι : ℝ))) fun ω =>
      integral_sq_overlap_sub_le_integral_smoothedGibbs mappedPatternRows[A; ζ, ω] hβ hN h
        c).trans ?_
  rw [integral_add' hrows (integrable_const _), integral_const, probReal_univ, one_smul]
  have h5 := htrans fun ω => MemLp.of_bound ((hcont ω).pow 2).aestronglyMeasurable
    ((2 * Fintype.card ι : ℝ) ^ 2) (.of_forall fun p => ?_)
  · have h6 := mul_exp_mul_sqrt_le hD hNr h4
    have h7 : D ^ 2 * (2 * Fintype.card ι : ℝ) ^ 2 / Fintype.card ι =
        4 * D ^ 2 * Fintype.card ι := by
      field_simp
      ring
    linarith
  · rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω p) _

/-- **The mean magnetization along a pattern other than `k₀` vanishes**, by the symmetry
`ζ (·, j) ↦ -ζ (·, j)`. -/
theorem hopfieldMeanMagnetization_eq_zero (k₀ : κ) (hN : 0 < Fintype.card ι)
    (hζ : IsPivotSignArray k₀ ζ P)
    (β : ℝ) (h : ι → ℝ) {j : κ} (hj : j ≠ k₀) : hopfieldMeanMagnetization[P, β, h, ζ; j] = 0 := by
  classical
  have h1 := integral_integral_coord_magnetizationGibbs_eq_zero k₀ hζ 1 β h hj
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h1
  rw [← h1]
  exact integral_congr_ae (.of_forall fun ω => (integral_hopfieldMagnetizationGibbs_eq_spin β _
    (fun i k => ζ (i, k) ω) hN (g := fun z => z j)
    (Continuous.stronglyMeasurable (by fun_prop))).symm)

end Transfer

section Constants

/-- The mean over random rows of an average over two localized replicas is at most the supremum on
the square of the set. -/
theorem norm_integral_integral_localizedGibbs_prod_le {Ω ι E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {B : Set E} (hB : IsCompact B)
    (hB0 : volume B ≠ 0) {β a h : ℝ} {s : Finset ι} {x : Ω → ι → E} {f : Ω → E × E → ℝ} {C : ℝ}
    (hf : ∀ ω, ∀ y ∈ B, ∀ z ∈ B, ‖f ω (y, z)‖ ≤ C) :
    ‖∫ ω, ∫ p, f ω p ∂(localizedGibbs B β a h s (x ω)).prod (localizedGibbs B β a h s (x ω)) ∂P‖ ≤
      C := by
  have hprob (ω : Ω) := isProbabilityMeasure_localizedGibbs (β := β) (a := a) (h := h) (s := s)
    (x := x ω) hB hB0
  have hmem (ω : Ω) := ae_mem_localizedGibbs (β := β) (a := a) (h := h) (s := s) (x := x ω) hB
  refine norm_integral_integral_le_of_ae_norm_le P _ f (.of_forall fun ω => ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hmem ω),
    Measure.quasiMeasurePreserving_snd.ae (hmem ω)] with p h1 h2 using hf ω _ h1 _ h2

/-- **Transfer from the localized to the smoothed Gibbs measure, one replica.** This is Talagrand
(4.146), with the localized average written for independent uniform rows.
The coordinates of the rows except `k₀` are multiplied by `s ∈ [0, 1]`; `D` does not depend
on `s`. -/
theorem exists_const_smoothedGibbs_le_localizedGibbs :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ D : ℝ, 1 ≤ D ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ → ℝ,
      (∀ x z, 0 ≤ f x z) →
      (∀ ω, MemLp (f patternRows[ζ, ω]) 2
        (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω])) →
      ∫ ω, ∫ z, f patternRows[ζ, ω] z
        ∂hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P ≤
        ∫ e, ∫ z, f (fun i => pivotRow k₀ (e i)) z
          ∂hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, S; e]
          ∂signMatrixLaw[ι, κ] +
        D * Real.exp (-(Fintype.card ι / D)) * √(∫ ω, ∫ z, f patternRows[ζ, ω] z ^ 2
          ∂hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P) := by
  obtain ⟨L₀, hL₀, H⟩ := exists_const_integral_smoothedGibbs_le_integral_restricted_add.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D, hD, H⟩ := H hL hβ hh hm hroot
  refine ⟨D, hD, fun {Ω ι κ _ P _ _ _ _} k₀ {ζ} hζ hN hM s hs0 hs1 S hSeq f hf0 hf => ?_⟩
  have h1 := H k₀ hζ hN hM hs0 hs1 hSeq f hf0 hf
  have h2 := integral_comp_pivot_rows_eq k₀ hζ fun x =>
    ∫ z, f x z
    ∂localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ
      (fun i => S (x i))
  simp only [localizedGibbs_def] at h2 ⊢
  rwa [← h2]

/-- **Transfer from the localized to the smoothed Gibbs measure, two replicas.** This is Talagrand
(4.146) for `Ḡ ⊗ Ḡ`, with the localized average written for independent uniform rows.
The coordinates of the rows except `k₀` are multiplied by `s ∈ [0, 1]`; `D` does not depend
on `s`. -/
theorem exists_const_smoothedGibbs_prod_le_localizedGibbs_prod :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {β h m : ℝ}, 1 ≤ β → 0 < h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ D : ℝ, 1 ≤ D ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ Fintype.card ι * m ^ 4 / (L₀ * L ^ 2 * β) →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
      ∀ f : (ι → EuclideanSpace ℝ κ) → EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ,
      (∀ x z, 0 ≤ f x z) →
      (∀ ω, MemLp (f patternRows[ζ, ω]) 2
        ((hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
        (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]))) →
      ∫ ω, ∫ z, f patternRows[ζ, ω] z
        ∂((hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
          (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω])) ∂P ≤
        ∫ e, ∫ z, f (fun i => pivotRow k₀ (e i)) z
          ∂(hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, S; e].prod
            hopfieldLocalizedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀], k₀, S; e])
          ∂signMatrixLaw[ι, κ] +
        D * Real.exp (-(Fintype.card ι / D)) * √(∫ ω, ∫ z, f patternRows[ζ, ω] z ^ 2
          ∂((hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω])) ∂P) := by
  obtain ⟨L₀, hL₀, H⟩ :=
      exists_const_integral_smoothedGibbs_prod_le_integral_restricted_prod_add.{u, v, w}
  refine ⟨L₀, hL₀, fun {L} hL {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D, hD, H⟩ := H hL hβ hh hm hroot
  refine ⟨D, hD, fun {Ω ι κ _ P _ _ _ _} k₀ {ζ} hζ hN hM s hs0 hs1 S hSeq f hf0 hf => ?_⟩
  have h1 := H k₀ hζ hN hM hs0 hs1 hSeq f hf0 hf
  have h2 := integral_comp_pivot_rows_eq k₀ hζ fun x =>
    ∫ z, f x z
    ∂(localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ
      (fun i => S (x i))).prod
      (localizedGibbs hopfieldBall[L, β, m; k₀] β (β * Fintype.card ι) h Finset.univ
      (fun i => S (x i)))
  simp only [localizedGibbs_def] at h2 ⊢
  rwa [← h2]

/-- **From the localized to the smoothed Gibbs measure.** The mean square distance to a constant `c`
of a Lipschitz function, of the overlap of a Lipschitz map and of the overlap of the mean spins is
at most `K / N` (respectively `K N`), up to an exponentially small multiple of the fourth moment.
-/
private theorem exists_const_smoothedGibbs_sq_sub_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧ ∃ D : ℝ, 0 < D ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
      Fintype.card κ ≤ Fintype.card ι ∧
      (∀ (F : EuclideanSpace ℝ κ → ℝ) (A b : ℝ), Continuous F → 0 ≤ A →
        (∀ y z, ‖y‖ ≤ 2 → ‖z‖ ≤ 2 → |F y - F z| ≤ A * ‖y - z‖) → (∀ z, ‖z‖ ≤ 2 → |F z| ≤ b) →
        ∃ c : ℝ, |c| ≤ b ∧
        ((∀ ω, MemLp (fun z => (F z - c) ^ 2) 2
          (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω])) →
        ∫ ω, ∫ z, (F z - c) ^ 2
          ∂hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P ≤
          K * (A ^ 2 + b ^ 2) / Fintype.card ι + D * Real.exp (-(Fintype.card ι / D)) *
            √(∫ ω, ∫ z, ((F z - c) ^ 2) ^ 2
              ∂hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P))) ∧
      (∀ (T : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (A b : ℝ), Continuous T → 0 ≤ A →
        (∀ y z, ‖y‖ ≤ 2 → ‖z‖ ≤ 2 → ‖T y - T z‖ ≤ A * ‖y - z‖) →
        (∀ z, ‖z‖ ≤ 2 → ‖T z‖ ≤ b) → ∃ c : ℝ, |c| ≤ b ^ 2 ∧
        ((∀ ω, MemLp (fun p => (⟪T p.1, T p.2⟫ - c) ^ 2) 2
          ((hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]))) →
        ∫ ω, ∫ p, (⟪T p.1, T p.2⟫ - c) ^ 2
            ∂(hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
              (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]) ∂P ≤
          K * (A ^ 2 + b ^ 2) ^ 2 / Fintype.card ι + D * Real.exp (-(Fintype.card ι / D)) *
            √(∫ ω, ∫ p, ((⟪T p.1, T p.2⟫ - c) ^ 2) ^ 2
              ∂(hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
                (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]) ∂P))) ∧
      ∃ c : ℝ, |c| ≤ Fintype.card ι ∧
        ((∀ ω, MemLp (fun p => (∑ i, Real.tanh (β * ⟪mappedPatternRows[S; ζ, ω] i, p.1⟫ + h) *
            Real.tanh (β * ⟪mappedPatternRows[S; ζ, ω] i, p.2⟫ + h) -
                  c) ^ 2) 2
          ((hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
            (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]))) →
        ∫ ω, ∫ p, (∑ i, Real.tanh (β * ⟪mappedPatternRows[S; ζ, ω] i, p.1⟫ + h) *
              Real.tanh (β * ⟪mappedPatternRows[S; ζ, ω] i, p.2⟫ + h) -
                    c) ^ 2
            ∂(hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
              (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]) ∂P ≤
          K * Fintype.card ι + D * Real.exp (-(Fintype.card ι / D)) *
            √(∫ ω, ∫ p, ((∑ i, Real.tanh (β * ⟪mappedPatternRows[S; ζ, ω] i, p.1⟫ + h) *
                Real.tanh (β * ⟪mappedPatternRows[S; ζ, ω] i, p.2⟫ + h) -
                      c) ^ 2) ^ 2
              ∂(hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
                (hopfieldSmoothedGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]) ∂P)) := by
  obtain ⟨L₀, hL₀, ht1⟩ := exists_const_smoothedGibbs_le_localizedGibbs.{u, v, w}
  obtain ⟨L₀', hL₀', ht2⟩ := exists_const_smoothedGibbs_prod_le_localizedGibbs_prod.{u, v, w}
  obtain ⟨L₁, hL₁, hH⟩ := exists_const_localizedGibbs_overlap_fluctuation_le.{u, v, v}
  refine ⟨max L₀ L₀' * L₁ ^ 2, one_le_mul_of_one_le_of_one_le (hL₀.trans (le_max_left _ _))
    (one_le_pow₀ hL₁), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨D₁, hD₁, ht1⟩ := ht1 hL₁ hβ.le hh hm hroot
  obtain ⟨D₂, hD₂, ht2⟩ := ht2 hL₁ hβ.le hh hm hroot
  obtain ⟨K, hK, hH⟩ := hH L₁ le_rfl β hβ h m hh.le hm hroot
  refine ⟨K, hK, max D₁ D₂, lt_max_of_lt_left (one_pos.trans_le hD₁), ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq
  classical
  have hm1 : m < 1 := hroot ▸ Real.tanh_lt_one _
  have hβ0 : 0 < β := one_pos.trans hβ
  obtain ⟨hl1, hl2⟩ := hopfield_load_of_sq hL₀ (le_max_left _ L₀') hL₁ le_rfl hβ0 (by positivity) hM
  obtain ⟨-, hl3⟩ := hopfield_load_of_sq hL₀' (le_max_right L₀ _) hL₁ le_rfl hβ0 (by positivity) hM
  have hl4 := le_of_hopfield_load hL₁ hβ.le hm.le hm1.le (by positivity) hl1
  obtain ⟨hF, hT, hR⟩ := hH ι κ k₀ hN hl1
    (hSeq ▸ Submodule.opNorm_orthogonalScaling_le_one _ (abs_le.2 ⟨by linarith, hs1⟩))
    (hSeq ▸ Submodule.orthogonalScaling_of_mem s (Submodule.mem_span_singleton_self _))
  have hB : IsCompact hopfieldBall[L₁, β, m; k₀] := isCompact_closedBall _ _
  have hB0 : volume hopfieldBall[L₁, β, m; k₀] ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by positivity)).ne'
  have hB2 : ∀ z ∈ hopfieldBall[L₁, β, m; k₀], ‖z‖ ≤ 2 := fun z hz =>
    norm_le_two_of_mem_hopfieldBall hL₁ hβ.le hm.le hm1.le hz
  have hexp : ∀ D, 1 ≤ D → D ≤ max D₁ D₂ → ∀ Q : ℝ, D * Real.exp (-(Fintype.card ι / D)) * √Q ≤
      max D₁ D₂ * Real.exp (-(Fintype.card ι / max D₁ D₂)) * √Q := fun D h1 h2 Q => by gcongr
  have ht1 := ht1 k₀ hζ hN hl2 hs0 hs1 hSeq
  have ht2 := ht2 k₀ hζ hN hl3 hs0 hs1 hSeq
  refine ⟨by exact_mod_cast hl4, fun F A b hFc hA hlip hb => ?_, fun T A b hTc hA hlip hb => ?_, ?_⟩
  · have h1 := hF F A b hFc hA (fun y hy z hz => hlip y z (hB2 y hy) (hB2 z hz))
      fun z hz => hb z (hB2 z hz)
    exact ⟨_, (Real.norm_eq_abs _).symm.trans_le (norm_integral_integral_localizedGibbs_le
        (T := F) hB hB0 (fun z hz => hb z (hB2 z hz)) _ _),
      fun hmem => (ht1 (fun _ z => (F z - _) ^ 2) (fun _ _ => sq_nonneg _) hmem).trans
        (add_le_add h1 (hexp _ hD₁ (le_max_left _ _) _))⟩
  · have h1 := hT _ T A b hTc hA (fun y hy z hz => hlip y z (hB2 y hy) (hB2 z hz))
      fun z hz => hb z (hB2 z hz)
    refine ⟨_, (Real.norm_eq_abs _).symm.trans_le (norm_integral_integral_localizedGibbs_prod_le
        (f := fun _ p => ⟪T p.1, T p.2⟫) hB hB0 fun _ y hy z hz => ?_),
      fun hmem => (ht2 (fun _ p => (⟪T p.1, T p.2⟫ - _) ^ 2) (fun _ _ => sq_nonneg _)
        hmem).trans (add_le_add h1 (hexp _ hD₂ (le_max_right _ _) _))⟩
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul (hb y (hB2 y hy)) (hb z (hB2 z hz))
      (norm_nonneg _) ((norm_nonneg _).trans (hb y (hB2 y hy)))).trans_eq (sq b).symm)
  · refine ⟨_, ?_, fun hmem => (ht2 (fun x p => (∑ i,
      Real.tanh (β * ⟪S (x i), p.1⟫ + h) *
        Real.tanh (β * ⟪S (x i), p.2⟫ + h)
          - _) ^ 2) (fun _ _ => sq_nonneg _) hmem).trans (add_le_add hR (hexp _ hD₂
        (le_max_right _ _) _))⟩
    exact (Real.norm_eq_abs _).symm.trans_le (norm_integral_integral_localizedGibbs_prod_le
      hB hB0 fun _ y _ z _ => (Real.norm_eq_abs _).trans_le (abs_sum_tanh_mul_tanh_le _ _))

end Constants

/-- The errors of the Gaussian smoothing are absorbed in the constant. -/
private theorem div_add_sq_mul_div_le {u c K D N : ℝ} (hN : 0 ≤ N) (hu : u ≤ 400 * K)
    (hc : |c| ≤ 4) : u / N + D ^ 2 * (1536 * (1 + |c|)) ^ 2 / N ≤
      (400 * K + D ^ 2 * (1536 * 5) ^ 2 + (4 * D ^ 2 + 1)) / N := by
  rw [← add_div]
  gcongr ?_ / _
  exact (add_le_add hu (by gcongr; linarith)).trans (le_add_of_nonneg_right (by positivity))

/-- A bound of order `N` gives a bound of order `1 / N` after division by `N²`. -/
private theorem inv_sq_mul_le_div {x a b K N : ℝ} (hN : 0 < N) (hx : x ≤ a * N + b * N)
    (h : a + b ≤ K) : N⁻¹ ^ 2 * x ≤ K / N := by
  calc N⁻¹ ^ 2 * x ≤ N⁻¹ ^ 2 * (a * N + b * N) := by gcongr
    _ = (a + b) / N := by field_simp
    _ ≤ K / N := by gcongr

/-- **Fluctuations of order `K / N` of the overlaps, for scaled rows.** There is `L ≥ 1` such that
for `β > 1`, `h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following
property. Let the pattern `k₀` be identically one and the other entries of the patterns independent
uniform signs, let `N ≥ 1` and `M ≤ m⁴ N / (L β)`, and multiply all the patterns except `k₀` by
`s ∈ [0, 1]`. Let `z = N⁻¹ ∑ i, σ i • x i` be the magnetization for the rows `x i` obtained in this
way. Then `z_{k₀}`, `∑_{k ≠ k₀} z_k²`, `∑_{k ≠ k₀} z_k(σ¹) z_k(σ²)` and `R_{1,2}` have mean square
distance at most `K / N` to their means under the disorder and the Gibbs measure. The constant `K`
does not depend on `s`. -/
private theorem exists_const_scaledMagnetizationGibbs_overlap_fluctuation_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
      ∫ ω, ∫ z, (z k₀ - ∫ ω, ∫ z, z k₀
            ∂hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P) ^ 2
          ∂hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P ≤
        K / Fintype.card ι ∧
      ∫ ω, ∫ z, (∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2 -
            ∫ ω, ∫ z, ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2
              ∂hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P) ^ 2
          ∂hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω] ∂P ≤
        K / Fintype.card ι ∧
      ∫ ω, ∫ p, (∑ k ∈ Finset.univ.filter (· ≠ k₀), p.1 k * p.2 k -
            ∫ ω, ∫ p, ∑ k ∈ Finset.univ.filter (· ≠ k₀), p.1 k * p.2 k
              ∂(hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
                (hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]) ∂P) ^ 2
          ∂(hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]).prod
            (hopfieldMagnetizationGibbs β (fun _ => h) mappedPatternRows[S; ζ, ω]) ∂P ≤
        K / Fintype.card ι ∧
      ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
            ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
              ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
                hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P) ^ 2
          ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
            hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P ≤
              K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_smoothedGibbs_sq_sub_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, D, hD, H⟩ := H hβ hh hm hroot
  refine ⟨400 * K + D ^ 2 * (1536 * 5) ^ 2 + (4 * D ^ 2 + 1), by positivity, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq
  obtain ⟨hMN, hF, hT, hR⟩ := H k₀ hζ hN hM hs0 hs1 hSeq
  have hA : ‖S‖ ≤ 1 := hSeq ▸
    Submodule.opNorm_orthogonalScaling_le_one _ (abs_le.2 ⟨by linarith, hs1⟩)
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have : Nonempty κ := ⟨k₀⟩
  have hγ : ∀ j : κ, _ := fun j => integrable_and_integral_coord_map_smul_stdGaussian (κ := κ)
    (c := (√(β * Fintype.card ι))⁻¹) j
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, h1⟩ := hF (fun z => z k₀) 1 2 (by fun_prop) zero_le_one
      (fun y z _ _ => by simpa using PiLp.norm_apply_le (y - z) k₀)
      fun z hz => (PiLp.norm_apply_le z k₀).trans hz
    exact (integral_integral_sq_sub_mean_magnetizationGibbs_le k₀ hN hζ hMN hA hβ.le _
      (g := fun z => z k₀) (Continuous.measurable (by fun_prop)) (c₀ := 1)
      (fun z => (abs_apply_le_one_add_norm_sq k₀ z).trans_eq (one_mul _).symm)
      (fun x => (integrable_and_integral_coord_add_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_coord_add_of_centered hγ k₀ x).2) hD h1).trans
      (div_add_sq_mul_div_le hNr.le (by linarith) (hc.trans (by norm_num)))
  · obtain ⟨c, hc, h1⟩ := hF (fun z => ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2) (2 * 2) (2 ^ 2)
      (by fun_prop) (by norm_num) (fun y z hy hz => abs_sum_filter_ne_sq_sub_le_of_norm_le k₀ hy hz)
      fun z hz => (abs_sum_filter_ne_sq_le_norm_sq k₀ z).trans
        (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    exact (integral_integral_sq_sub_mean_magnetizationGibbs_le k₀ hN hζ hMN hA hβ.le _
      (g := fun z => ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2)
      (Continuous.measurable (by fun_prop)) (c₀ := 1)
      (fun z => (abs_sum_filter_ne_sq_le_norm_sq k₀ z).trans (by linarith))
      (fun x => (integrable_and_integral_offPivotSq_add_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_offPivotSq_add_of_centered hγ k₀ x).2) hD h1).trans
      (div_add_sq_mul_div_le hNr.le (by linarith) (hc.trans (by norm_num)))
  · obtain ⟨c, hc, h1⟩ := hT (offPivotProj k₀) 1 2 (offPivotProj k₀).continuous_of_finiteDimensional
      zero_le_one (fun y z _ _ => by
        rw [← map_sub, one_mul]
        exact norm_offPivotProj_le k₀ _) fun z hz => (norm_offPivotProj_le k₀ z).trans hz
    simp only [inner_offPivotProj_eq] at h1
    exact (integral_integral_sq_sub_mean_magnetizationGibbs_prod_le k₀ hN hζ hMN
      hA hβ.le _ (g := fun p => ∑ k ∈ Finset.univ.filter (· ≠ k₀), p.1 k * p.2 k)
      (Continuous.measurable (by fun_prop)) (c₀ := 1)
      (fun p => (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans (by
        nlinarith [norm_fst_le p, norm_snd_le p, norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]))
      (fun x => (integrable_and_integral_overlap_add_prod_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_overlap_add_prod_of_centered hγ k₀ x).2) hD h1).trans
      (div_add_sq_mul_div_le hNr.le (by linarith) (hc.trans (by norm_num)))
  · obtain ⟨c, hc, h1⟩ := hR
    simp only [integral_const_mul, ← mul_sub, mul_pow]
    exact inv_sq_mul_le_div hNr (integral_integral_sq_sub_mean_spinOverlap_le k₀ hN hζ.apply_pivot
      hζ.hasLaw _ (one_pos.trans hβ) _ hD hc h1) (by linarith [sq_nonneg (D * (1536 * 5))])

/-- **Fluctuations of order `K / N` of the overlaps, for scaled patterns.** Let the hypotheses be
those of `exists_const_hopfieldGibbs_overlap_fluctuation_le` and let `0 ≤ s ≤ 1`. Consider the Gibbs
measure for the energy in which all the patterns except `k₀` are multiplied by `s`, that is, in
which `m_k²` has the weight `s²` for `k ≠ k₀`. The mean square distance to the mean is at most
`K / N` for `m_{k₀}` and `R_{1,2}`, and at most `K / (s⁴ N)` for `∑_{k ≠ k₀} m_k²` and
`∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)`. The constant `K` does not depend on `s`. -/
theorem exists_const_scaledHopfieldGibbs_overlap_fluctuation_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
      ∀ {S : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ},
        S = orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s →
      ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ -
            ∫ ω, ∫ σ, hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀
              ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P) ^ 2
          ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤ K / Fintype.card ι ∧
      s ^ 4 * ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 -
            ∫ ω, ∫ σ, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
                hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2
              ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P) ^ 2
          ∂hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]] ∂P ≤ K / Fintype.card ι ∧
      s ^ 4 * ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
                hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k -
            ∫ ω, ∫ x, ∑ k ∈ Finset.univ.filter (· ≠ k₀),
                hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
                  hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k
              ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
                hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P) ^ 2
          ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
            hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P ≤
              K / Fintype.card ι ∧
      ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
            ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
              ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
                hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P) ^ 2
          ∂(hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]].prod
            hopfieldRowGibbs[ι, β, fun _ => h, mappedPatternRows[S; ζ, ω]]) ∂P ≤
              K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_scaledMagnetizationGibbs_overlap_fluctuation_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM s hs0 hs1 S hSeq
  obtain ⟨h1, h2, h3, h4⟩ := H k₀ hζ hN hM hs0 hs1 hSeq
  subst hSeq
  have t1 := fun (φ : EuclideanSpace ℝ κ → ℝ) (hφ : Measurable φ) =>
    integral_integral_sub_pow_eq_of_forall_integral_eq (P := P) _ (fun ω g hg =>
      integral_hopfieldMagnetizationGibbs_map_eq_spin
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s) β (fun _ => h)
          (fun i k => ζ (i, k) ω) (g := g) hg.stronglyMeasurable) hφ 2
  have t2 := fun (φ : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) (hφ : Measurable φ) =>
    integral_integral_sub_pow_eq_of_forall_integral_eq (P := P)
      (fun ω (x : (ι → ℤˣ) × (ι → ℤˣ)) =>
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
            (hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1),
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
              (hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2)))
      (fun ω g hg => integral_prod_hopfieldMagnetizationGibbs_map_eq_spin
        (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s) β (fun _ => h)
          (fun i k => ζ (i, k) ω) (g := g) hg.stronglyMeasurable) hφ 2
  have hs (a b : ℝ) : (s ^ 2 * a - s ^ 2 * b) ^ 2 = s ^ 4 * (a - b) ^ 2 := by ring
  rw [← t1 (fun z => z k₀) (by fun_prop)] at h1
  rw [← t1 (fun z => ∑ k ∈ Finset.univ.filter (· ≠ k₀), z k ^ 2) (by fun_prop)] at h2
  rw [← t2 (fun p => ∑ k ∈ Finset.univ.filter (· ≠ k₀), p.1 k * p.2 k) (by fun_prop)] at h3
  simp only [Submodule.orthogonalScaling_single_apply, ite_true] at h1
  have hsq (v : EuclideanSpace ℝ κ) : ∑ k ∈ Finset.univ.filter (· ≠ k₀),
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s v k ^ 2 =
        s ^ 2 * ∑ k ∈ Finset.univ.filter (· ≠ k₀), v k ^ 2 := by
    simpa only [← sq] using Submodule.sum_filter_ne_orthogonalScaling_single_mul k₀ s v v
  simp only [hsq, integral_const_mul, hs] at h2
  simp only [Submodule.sum_filter_ne_orthogonalScaling_single_mul, integral_const_mul, hs] at h3
  exact ⟨h1, h2, h3, h4⟩

/-- **Fluctuations of order `K / N` of the overlaps.** There is `L ≥ 1` such that for `β > 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following property. Let the
pattern `k₀` be identically one and the other entries of the patterns independent uniform signs, and
let `N ≥ 1` and `M ≤ m⁴ N / (L β)`. Then each of the following quantities has mean square distance
at most `K / N` to its mean under the disorder and the Gibbs measure:
* the magnetization `m_{k₀}`;
* the sum `∑_{k ≠ k₀} m_k²`;
* the overlap `∑_{k ≠ k₀} m_k(σ¹) m_k(σ²)` of the other magnetizations of two replicas;
* the overlap `R_{1,2} = N⁻¹ ∑ i, σ¹ i σ² i`. -/
theorem exists_const_hopfieldGibbs_overlap_fluctuation_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∫ ω, ∫ σ, (hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k₀ -
            hopfieldMeanMagnetization[P, β, fun _ => h, ζ; k₀]) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ σ, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) σ k ^ 2 -
            hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω] ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, (∑ k ∈ Finset.univ.filter (· ≠ k₀),
              hopfieldMagnetization (fun i k => ζ (i, k) ω) x.1 k *
                hopfieldMagnetization (fun i k => ζ (i, k) ω) x.2 k -
            hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι ∧
      ∫ ω, ∫ x, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) -
            hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]) ^ 2
          ∂(hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω].prod
            hopfieldGibbs[β, fun _ => h, fun i k => ζ (i, k) ω]) ∂P ≤ K / Fintype.card ι := by
  obtain ⟨L, hL, H⟩ := exists_const_scaledHopfieldGibbs_overlap_fluctuation_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, H⟩ := H hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hM
  have h1 := H k₀ hζ hN hM zero_le_one le_rfl rfl
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply, one_pow,
    one_mul] at h1
  simpa only [tilted_neg_hopfieldHamiltonian_eq_rowGibbs _ _ _ hN] using h1

end SpinGlasses
