/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionJensen
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressureLaw
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTwoReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.OrthogonalScaling
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.GaussianConvolution
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.NormMoments
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedOverlap

/-!
# Overlap moments under the magnetization Gibbs measure (Talagrand, Proposition 4.5.11)

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.11, (4.157)–(4.159). The smoothed Gibbs
measure is `Ḡ = G' ∗ γ`, with `G'` the law of the magnetization `m(σ)` under the Gibbs measure and
`γ` the centred Gaussian of covariance `(β N)⁻¹ Id`. The noise `γ` moves the means of `z_j`,
`U_{1,1}` and `U_{1,2}` only by constants, so by Jensen's inequality in `γ` the centred moments
under `G'` are at most those under `Ḡ` (Proposition 4.5.10).

* `integral_integral_pivot_array_sub_pow_le_of_eq_conv`: the comparison of the centred moments of
  `μ` and `μ ∗ γ` for any random probability measure `μ` that depends on the sign array.
* `integral_integral_magnetizationGibbs_sub_pow_le`,
  `integral_integral_magnetizationGibbs_prod_sub_pow_le`: the comparison
  `E ⟨(g - E ⟨g⟩')^(2k)⟩' ≤ E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻` for one replica and for two
  (`Ḡ ⊗ Ḡ = (G' ⊗ G') ∗ (γ ⊗ γ)`), from
  `MeasureTheory.integral_integral_sub_pow_le_integral_integral_conv`.
* `integrable_and_integral_coord_add_of_centered`,
  `integrable_and_integral_offPivotSq_add_of_centered`,
  `integrable_and_integral_overlap_add_prod_of_centered`: the means of `z_j`, `U_{1,1}`,
  `U_{1,2}` under the noise.
* `exists_const_integral_magnetizationGibbs_overlap_sub_pow_le`: (4.157)–(4.159).
* `hopfieldMagnetizationGibbs_map_linearIsometryEquiv`: `G'` of isometric rows is the image of `G'`.
* `integral_integral_coord_magnetizationGibbs_eq_zero`: `E ⟨z_j⟩' = 0` for `j ≠ k₀`, by flipping
  the signs of column `j` (`integral_comp_arrayColumnEquiv_eq_of_pivot`).
* `exists_const_integral_magnetizationGibbs_coord_pow_le`: Proposition 4.5.12 (4.162).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open Submodule (orthogonalScaling)
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

section Noise

variable {κ : Type*} [Fintype κ] [Nonempty κ] (c : ℝ)

/-- The coordinates of the scaled Gaussian noise are integrable, centred and square-integrable. -/
theorem integrable_and_integral_coord_map_smul_stdGaussian (j : κ) :
    Integrable (fun y : EuclideanSpace ℝ κ => y j) ((stdGaussian _).map (c • ·)) ∧
      ∫ y : EuclideanSpace ℝ κ, y j ∂(stdGaussian _).map (c • ·) = 0 ∧
      Integrable (fun y : EuclideanSpace ℝ κ => y j ^ 2) ((stdGaussian _).map (c • ·)) := by
  obtain ⟨h1, h0⟩ := integrable_and_integral_strongDual_map_smul_stdGaussian c
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ κ))
  refine ⟨by simpa using h1, by simpa using h0, ?_⟩
  refine (integral_norm_pow_map_smul_stdGaussian_le c 1).1.mono' (by fun_prop)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
  have h := PiLp.norm_apply_le y j
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end Noise

section CenteredNoise

variable {κ : Type*} {γ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure γ]
  (hγ : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ => y j) γ ∧ ∫ y, y j ∂γ = 0 ∧
    Integrable (fun y : EuclideanSpace ℝ κ => y j ^ 2) γ)
include hγ

/-- **The noise does not move `z_j`:** `∫ (x + y)_j dγ(y) = x_j`, for any probability measure `γ`
whose coordinates are integrable and centred (the scaled Gaussian noise by
`integrable_and_integral_coord_map_smul_stdGaussian`). -/
theorem integrable_and_integral_coord_add_of_centered (j : κ) (x : EuclideanSpace ℝ κ) :
    Integrable (fun y => (x + y) j) γ ∧
      ∫ y, (x + y) j ∂γ = x j + 0 := by
  obtain ⟨h1, h0, -⟩ := hγ j
  simp only [PiLp.add_apply]
  refine ⟨(integrable_const _).add h1, ?_⟩
  rw [integral_add (integrable_const _) h1, h0]
  simp

/-- **The noise moves `U_{1,1}` by a constant:**
`∫ U_{1,1}(x + y) dγ(y) = U_{1,1}(x) + ∑_{j ≠ k₀} ∫ y_j² dγ`, for any probability measure `γ` with
integrable, centred, square-integrable coordinates. -/
theorem integrable_and_integral_offPivotSq_add_of_centered [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (x : EuclideanSpace ℝ κ) :
    Integrable (fun y => ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y) j ^ 2)
        γ ∧
      ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y) j ^ 2 ∂γ =
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2 +
          ∑ j ∈ Finset.univ.filter (· ≠ k₀),
            ∫ y : EuclideanSpace ℝ κ, y j ^ 2 ∂γ := by
  have hj : ∀ j, (fun y : EuclideanSpace ℝ κ => (x + y) j ^ 2) =
      fun y => x j ^ 2 + (2 * x j * y j + y j ^ 2) := fun j => funext fun y => by
    simp only [PiLp.add_apply]; ring
  have hI : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ => 2 * x j * y j + y j ^ 2)
      γ := fun j => by
    obtain ⟨h1, -, h2⟩ := hγ j
    exact (h1.const_mul _).add h2
  have hij : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ => (x + y) j ^ 2)
      γ := fun j => by
    rw [hj]
    exact (integrable_const _).add (hI j)
  have hint : ∀ j, ∫ y : EuclideanSpace ℝ κ, (x + y) j ^ 2 ∂γ =
      x j ^ 2 + ∫ y : EuclideanSpace ℝ κ, y j ^ 2 ∂γ := fun j => by
    obtain ⟨h1, h0, h2⟩ := hγ j
    have h1' : Integrable (fun y : EuclideanSpace ℝ κ => 2 * x j * y j)
        γ := h1.const_mul _
    have h12 : ∫ y : EuclideanSpace ℝ κ, (2 * x j * y j + y j ^ 2) ∂γ = ∫ y, y j ^ 2 ∂γ := by
      rw [integral_add h1' h2, integral_const_mul, h0]
      ring
    rw [hj, integral_const_add_of_isProbabilityMeasure _ _ _ (hI j), h12]
  refine ⟨integrable_finsetSum _ fun j _ => hij j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hij j]
  simp_rw [hint]
  rw [Finset.sum_add_distrib]

/-- **The noise does not move `U_{1,2}`:** for two independent noises,
`∫ U_{1,2}(x + y) d(γ ⊗ γ)(y) = U_{1,2}(x)`, for any probability measure `γ` with integrable,
centred coordinates. -/
theorem integrable_and_integral_overlap_add_prod_of_centered [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (x : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :
    Integrable (fun y => ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y).1 j * (x + y).2 j)
        (γ.prod γ) ∧
      ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y).1 j * (x + y).2 j
          ∂γ.prod γ =
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), x.1 j * x.2 j + 0 := by
  have hj : ∀ j, (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => (x + y).1 j * (x + y).2 j) =
      fun y => x.1 j * x.2 j + (x.1 j * y.2 j + (x.2 j * y.1 j + y.1 j * y.2 j)) :=
    fun j => funext fun y => by simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
  have hI : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      x.1 j * y.2 j + (x.2 j * y.1 j + y.1 j * y.2 j)) (γ.prod γ) := fun j => by
    obtain ⟨h1, -, -⟩ := hγ j
    exact ((h1.comp_snd γ).const_mul _).add (((h1.comp_fst γ).const_mul _).add (h1.mul_prod h1))
  have hij : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      (x + y).1 j * (x + y).2 j) (γ.prod γ) := fun j => by
    rw [hj]; exact (integrable_const _).add (hI j)
  have hint : ∀ j, ∫ y, (x + y).1 j * (x + y).2 j ∂γ.prod γ = x.1 j * x.2 j := fun j => by
    obtain ⟨h1, h0, -⟩ := hγ j
    have a1 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => x.1 j * y.2 j)
        (γ.prod γ) := (h1.comp_snd γ).const_mul _
    have a2 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => x.2 j * y.1 j)
        (γ.prod γ) := (h1.comp_fst γ).const_mul _
    have a3 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => y.1 j * y.2 j)
        (γ.prod γ) := h1.mul_prod h1
    have a23 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
        x.2 j * y.1 j + y.1 j * y.2 j) (γ.prod γ) := a2.add a3
    have i1 : ∫ y, x.1 j * y.2 j ∂γ.prod γ = 0 := by
      rw [integral_const_mul, integral_fun_snd (fun y : EuclideanSpace ℝ κ => y j), h0]; simp
    have i2 : ∫ y, x.2 j * y.1 j ∂γ.prod γ = 0 := by
      rw [integral_const_mul, integral_fun_fst (fun y : EuclideanSpace ℝ κ => y j), h0]; simp
    have i3 : ∫ y, y.1 j * y.2 j ∂γ.prod γ = 0 := by
      rw [integral_prod_mul (fun y : EuclideanSpace ℝ κ => y j) (fun y : EuclideanSpace ℝ κ => y j),
        h0]
      simp
    rw [hj, integral_const_add_of_isProbabilityMeasure _ _ _ (hI j), integral_add a1 a23,
      integral_add a2 a3]
    simp only [i1, i2, i3, add_zero]
  refine ⟨integrable_finsetSum _ fun j _ => hij j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hij j]
  simp_rw [hint]
  simp

end CenteredNoise

/-- **The comparison of Proposition 4.5.11, in general.** Let `μ b` be probability measures on an
additive group, indexed by the sign arrays, let `ν b = μ b ∗ γ`, and take the pivot pattern array
`ζ`. If the noise `γ` moves the mean of `g` by a constant `C` (`∫ g (x + y) dγ(y) = g x + C`), then
`E ⟨(g - E ⟨g⟩_μ)^(2k)⟩_μ ≤ E ⟨(g - E ⟨g⟩_ν)^(2k)⟩_ν` for every `k`. -/
theorem integral_integral_pivot_array_sub_pow_le_of_eq_conv {Ω ι κ F : Type*} [Finite ι]
    [Finite κ] [MeasurableSpace Ω] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {P : Measure Ω} [IsProbabilityMeasure P]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hζ : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    {μ ν : (ι × κ → ℤˣ) → Measure F} [∀ b, IsProbabilityMeasure (μ b)] {γ : Measure F}
    [IsProbabilityMeasure γ] (hν : ∀ b, ν b = μ b ∗ γ) {g : F → ℝ} {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y)) γ) (hmean : ∀ x, ∫ y, g (x + y) ∂γ = g x + C)
    (hint : ∀ b a n, Integrable (fun z => (g z - a) ^ n) (ν b)) (k : ℕ) :
    ∫ ω, ∫ x, (g x - ∫ ω', ∫ y, g y ∂μ (fun p => ζ p ω') ∂P) ^ (2 * k)
        ∂μ (fun p => ζ p ω) ∂P ≤
      ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂ν (fun p => ζ p ω') ∂P) ^ (2 * k)
        ∂ν (fun p => ζ p ω) ∂P := by
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv hζ
  simp only [hν] at hint ⊢
  exact integral_integral_sub_pow_le_integral_integral_conv (fun ω => μ fun p => ζ p ω) γ hgi
    hmean (fun ω => by simpa using hint _ 0 1) (hfin fun b => ∫ z, g z ∂(μ b ∗ γ)) k
    (fun ω => hint _ _ _) (hfin fun b => ∫ z, (g z - _) ^ (2 * k) ∂(μ b ∗ γ))

/-- **Proposition 4.5.11, one replica: the comparison of `G'` with `Ḡ`.** For the pivot pattern
array and the images `A (η i)` of its rows under a linear map `A`, `β > 0`, a measurable
`g` with `|g z| ≤ c₀ (1 + ‖z‖²)` whose mean the noise `γ` moves by a
constant `C` (`∫ g (x + y) dγ(y) = g x + C`), and every `k`,
`E ⟨(g - E ⟨g⟩')^(2k)⟩' ≤ E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻`. -/
theorem integral_integral_magnetizationGibbs_sub_pow_le {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) {β : ℝ} (hβ : 0 < β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y))
    (hmean : ∀ x, ∫ y, g (x + y) ∂(stdGaussian (EuclideanSpace ℝ κ)).map
      (fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) = g x + C) (k : ℕ) :
    ∫ ω, ∫ x, (g x - ∫ ω', ∫ y, g y ∂hopfieldMagnetizationGibbs β h
        mappedPatternRows[A; ζ, ω'] ∂P) ^
        (2 * k) ∂hopfieldMagnetizationGibbs β h
        mappedPatternRows[A; ζ, ω] ∂P ≤
      ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂hopfieldSmoothedGibbs β h
        mappedPatternRows[A; ζ, ω'] ∂P) ^
        (2 * k) ∂hopfieldSmoothedGibbs β h
        mappedPatternRows[A; ζ, ω] ∂P := by
  have : Nonempty κ := ⟨k₀⟩
  exact integral_integral_pivot_array_sub_pow_le_of_eq_conv k₀ hpiv
    (fun q => (hlaw q).aemeasurable)
    (μ := fun b => hopfieldMagnetizationGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))
    (ν := fun b => hopfieldSmoothedGibbs β h fun i =>
      A (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))
    (fun b => hopfieldSmoothedGibbs_def β h _) hgi hmean
    (fun b a n => integrable_sub_pow_hopfieldSmoothedGibbs _ hβ hN h hgm hg a n) k

/-- **Proposition 4.5.11, two replicas: the comparison of `G' ⊗ G'` with `Ḡ ⊗ Ḡ`.** For the pivot
pattern array and the images `A (η i)` of its rows under a linear map `A`, `β > 0`, a
measurable `g` on pairs with `|g p| ≤ c₀ (1 + ‖p‖²)` (sup norm) whose
mean the noise `γ ⊗ γ` moves by a constant `C`, and every `k`,
`E ⟨(g - E ⟨g⟩')^(2k)⟩' ≤ E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻`, the averages being over two replicas. -/
theorem integral_integral_magnetizationGibbs_prod_sub_pow_le {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ) {β : ℝ} (hβ : 0 < β) (h : ι → ℝ)
    {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hgm : Measurable g) {c₀ : ℝ}
    (hg : ∀ p, |g p| ≤ c₀ * (1 + ‖p‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      (((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y)))
    (hmean : ∀ x, ∫ y, g (x + y) ∂((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) =
        g x + C) (k : ℕ) :
    ∫ ω, ∫ x, (g x - ∫ ω', ∫ y, g y ∂(hopfieldMagnetizationGibbs β h
        mappedPatternRows[A; ζ, ω']).prod
        (hopfieldMagnetizationGibbs β h
        mappedPatternRows[A; ζ, ω']) ∂P) ^
        (2 * k) ∂(hopfieldMagnetizationGibbs β h
        mappedPatternRows[A; ζ, ω]).prod
        (hopfieldMagnetizationGibbs β h
        mappedPatternRows[A; ζ, ω]) ∂P ≤
      ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂(hopfieldSmoothedGibbs β h
        mappedPatternRows[A; ζ, ω']).prod
        (hopfieldSmoothedGibbs β h
        mappedPatternRows[A; ζ, ω']) ∂P) ^
        (2 * k) ∂(hopfieldSmoothedGibbs β h
        mappedPatternRows[A; ζ, ω]).prod
        (hopfieldSmoothedGibbs β h
        mappedPatternRows[A; ζ, ω]) ∂P := by
  have : Nonempty κ := ⟨k₀⟩
  let η (b : ι × κ → ℤˣ) (i : ι) : EuclideanSpace ℝ κ :=
    A (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ))
  exact integral_integral_pivot_array_sub_pow_le_of_eq_conv k₀ hpiv
    (fun q => (hlaw q).aemeasurable)
    (μ := fun b => (hopfieldMagnetizationGibbs β h (η b)).prod (hopfieldMagnetizationGibbs β h
        (η b)))
    (ν := fun b => (hopfieldSmoothedGibbs β h (η b)).prod (hopfieldSmoothedGibbs β h (η b)))
    (fun b => by rw [hopfieldSmoothedGibbs_def, Measure.conv_prod_conv]) hgi hmean
    (fun b a n => integrable_sub_pow_prod_hopfieldSmoothedGibbs _ hβ hN h hgm hg a n) k

/-- **Talagrand, Proposition 4.5.11 (4.157)–(4.159).** There is `L ≥ 1` such that for `β > 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following property. Let
the pivot column `k₀` be `1` and the other pattern entries independent uniform signs (measurable),
`N ≥ 1` and `M ≤ m⁴ N / (L β)`, and let `G'` be the law of the magnetization `m(σ)` under the Gibbs
measure. For `1 ≤ k ≤ N`,
`E ⟨(U_{1,1} - E ⟨U_{1,1}⟩')^(2k)⟩' ≤ √(K k / N)^k` (4.157),
`E ⟨(z_j - E ⟨z_j⟩')^(2k)⟩' ≤ √(K k / N)^k` for every `j` (4.158), and
`E ⟨(U_{1,2} - E ⟨U_{1,2}⟩')^(2k)⟩' ≤ √(K k / N)^k` (4.159), where the last
average is over two replicas, `G' ⊗ G'`. -/
theorem exists_const_integral_magnetizationGibbs_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 -
          ∫ ω', ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2
            ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω']) ∂P) ^ (2 * k)
          ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤ √(K * k / Fintype.card
              ι) ^ k ∧
      (∀ j : κ, ∫ ω, ∫ z, (z j -
          ∫ ω', ∫ z, z j ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω']) ∂P) ^
              (2 * k)
          ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤ √(K * k / Fintype.card
              ι) ^ k) ∧
      ∫ ω, ∫ p, (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j -
          ∫ ω', ∫ p, ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j
            ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω']).prod
              (hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω']) ∂P) ^ (2 * k)
          ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω]).prod
            (hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω]) ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_const_integral_smoothedGibbs_overlap_sub_pow_le.{u, v, w}
  obtain ⟨L₂, hL₂, h2⟩ := exists_const_integral_smoothedGibbs_prod_overlap_sub_pow_le.{u, v, w}
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 hβ hh hm hroot
  obtain ⟨K₂, hK₂, h2'⟩ := h2 hβ hh hm hroot
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload k hk hkN
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hLβ (L' : ℝ) (h1L : 1 ≤ L') (h2L : L' ≤ max L₁ L₂) :
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L' * β) * Fintype.card ι :=
    hopfield_load_mono (one_pos.trans_le h1L) h2L hβ0 (Nat.cast_nonneg _) hload
  have hK : ∀ K', K' ≤ max K₁ K₂ → 0 < K' →
      √(K' * k / Fintype.card ι) ^ k ≤ √(max K₁ K₂ * k / Fintype.card ι) ^ k := fun K' hle hK' => by
    gcongr
  have hT := h2' k₀ hζ hN (hLβ L₂ hL₂ (le_max_right _ _)) k hk hkN
  obtain ⟨hU, hZ⟩ := h1' k₀ hζ hN (hLβ L₁ hL₁ (le_max_left _ _)) k hk hkN
  set c : ℝ := (Real.sqrt (β * Fintype.card ι))⁻¹
  have hγ := integrable_and_integral_coord_map_smul_stdGaussian (κ := κ) c
  refine ⟨?_, fun j => ?_, ?_⟩
  · -- (4.157)
    refine (integral_integral_magnetizationGibbs_sub_pow_le k₀ hN hζ.apply_pivot hζ.hasLaw
      (.id ℝ _) hβ0 (fun _ => h) (c₀ := 1)
      (g := fun z => ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2)
      (Continuous.measurable (by fun_prop))
      (fun z => (abs_sum_filter_ne_sq_le_norm_sq k₀ z).trans (by linarith))
      (fun x => (integrable_and_integral_offPivotSq_add_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_offPivotSq_add_of_centered hγ k₀ x).2) k).trans
      (hU.trans (hK K₁ (le_max_left _ _) hK₁))
  · -- (4.158)
    refine (integral_integral_magnetizationGibbs_sub_pow_le k₀ hN hζ.apply_pivot hζ.hasLaw
      (.id ℝ _) hβ0 (fun _ => h) (c₀ := 1)
      (g := fun z => z j) (Continuous.measurable (by fun_prop))
      (fun z => (abs_apply_le_one_add_norm_sq j z).trans_eq (one_mul _).symm)
      (fun x => (integrable_and_integral_coord_add_of_centered hγ j x).1)
      (fun x => (integrable_and_integral_coord_add_of_centered hγ j x).2) k).trans
      ((hZ j).trans (hK K₁ (le_max_left _ _) hK₁))
  · -- (4.159)
    refine (integral_integral_magnetizationGibbs_prod_sub_pow_le k₀ hN hζ.apply_pivot hζ.hasLaw
      (.id ℝ _) hβ0 (fun _ => h) (c₀ := 1)
      (g := fun p => ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j)
      (Continuous.measurable (by fun_prop))
      (fun p => ?_)
      (fun x => (integrable_and_integral_overlap_add_prod_of_centered hγ k₀ x).1)
      (fun x => (integrable_and_integral_overlap_add_prod_of_centered hγ k₀ x).2) k).trans
      (hT.trans (hK K₂ (le_max_right _ _) hK₂))
    refine (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans ?_
    have a1 := norm_fst_le p
    have a2 := norm_snd_le p
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]

/-- **`G'` of isometric rows.** For a linear isometry equivalence `L`,
`G'(L η) = L_* G'(η)`: the magnetization of the rows `L (η i)` is `L` of the magnetization, and the
Gibbs weight only sees its norm. -/
theorem hopfieldMagnetizationGibbs_map_linearIsometryEquiv {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : E ≃ₗᵢ[ℝ] E) (β : ℝ) (h : ι → ℝ) (η : ι → E) :
    hopfieldMagnetizationGibbs β h (fun i => L (η i)) =
      (hopfieldMagnetizationGibbs β h η).map L := by
  have hm : ∀ σ : ι → ℤˣ, (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • L (η i) =
      L ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i) := fun σ => by
    simp [map_sum, map_smul]
  simp only [hopfieldMagnetizationGibbs_def, hm, LinearIsometryEquiv.norm_map]
  rw [Measure.map_map L.continuous.measurable (measurable_of_finite _)]
  rfl

/-- **Sign symmetry: `E ⟨z_j⟩' = 0` off the pivot.** For the pivot pattern array, the
rows with all coordinates except `k₀` multiplied by `s`, any `β` and field `h`, and a column
`j ≠ k₀`, flipping the signs of column `j` preserves the law of the array and reflects `G'` in the
coordinate `z_j`, so `E ⟨z_j⟩' = 0`. -/
theorem integral_integral_coord_magnetizationGibbs_eq_zero {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hζ : IsPivotSignArray k₀ ζ P)
    [DecidableEq κ] (s : ℝ) (β : ℝ) (h : ι → ℝ) {j : κ} (hj : j ≠ k₀) :
    ∫ ω, ∫ z, z j ∂hopfieldMagnetizationGibbs β h
      mappedPatternRows[
          orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s; ζ, ω] ∂P = 0 := by
  let ε : κ → ℤˣ := fun l => if l = j then -1 else 1
  have hε : ε k₀ = 1 := by simp [ε, Ne.symm hj]
  let R : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ := LinearIsometryEquiv.piLpCongrRight 2
    fun l => if l = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hR : ∀ (z : EuclideanSpace ℝ κ) (l : κ), R z l = if l = j then -z l else z l := fun z l => by
    by_cases hl : l = j <;> simp [R, LinearIsometryEquiv.piLpCongrRight_apply, hl]
  have hrows : ∀ a : ι × κ → ℤˣ, (fun i =>
      orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
      (WithLp.toLp 2 fun l => ((arrayColumnEquiv (Equiv.refl κ) ε a (i, l) : ℤ) : ℝ))) =
      fun i => R (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ))) := fun a => by
    funext i
    apply WithLp.ofLp_injective
    funext l
    rw [hR, Submodule.orthogonalScaling_single_apply,
      Submodule.orthogonalScaling_single_apply]
    by_cases hl : l = j
    · simp [ε, arrayColumnEquiv_apply, hl, hj]
    · simp [ε, arrayColumnEquiv_apply, hl]
  let Φ : (ι × κ → ℤˣ) → ℝ := fun a => ∫ z, z j ∂hopfieldMagnetizationGibbs β h
    (fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ)))
  have hflip : ∀ a, Φ (arrayColumnEquiv (Equiv.refl κ) ε a) = -Φ a := fun a => by
    simp only [Φ]
    rw [hrows, hopfieldMagnetizationGibbs_map_linearIsometryEquiv,
      integral_map R.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [hR, ite_true, integral_neg]
  have key := integral_comp_arrayColumnEquiv_eq_of_pivot k₀ hζ (Equiv.refl κ) ε
    rfl hε Φ
  simp only [hflip, integral_neg] at key
  have h0 : ∫ ω, Φ (fun p => ζ p ω) ∂P = 0 := by linarith
  simpa only [Φ] using h0

/-- **Talagrand, Proposition 4.5.12 (4.162).** With `L` and `K` from Proposition 4.5.11: for
`β > 1`, `h > 0`, the positive root `m = tanh (β m + h)`, the pivot pattern array,
`N ≥ 1`, `M ≤ m⁴ N / (L β)`, `1 ≤ k ≤ N` and every column `j ≠ k₀`,
`E ⟨z_j^(2k)⟩' ≤ √(K k / N)^k`. -/
theorem exists_const_integral_magnetizationGibbs_coord_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → ∀ j : κ, j ≠ k₀ →
      ∫ ω, ∫ z, z j ^ (2 * k) ∂hopfieldMagnetizationGibbs β (fun _ => h)
        patternRows[ζ, ω] ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hprop⟩ := exists_const_integral_magnetizationGibbs_overlap_sub_pow_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, hK'⟩ := hprop hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload k hk hkN j hj
  have h1 := hK' k₀ hζ hN hload k hk hkN
  have h2 := h1.2.1 j
  have h3 := integral_integral_coord_magnetizationGibbs_eq_zero k₀ hζ 1 β
    (fun _ => h) hj
  simp only [Submodule.orthogonalScaling_one, ContinuousLinearMap.id_apply] at h3
  simpa only [h3, sub_zero] using h2

end SpinGlasses
