/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TwoReplicaOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTransfer

/-!
# Spin correlations as averages for the smoothed Gibbs measure

The smoothed Gibbs measure `Ḡ` of the Hopfield model is the second marginal of the measure on pairs
`(σ, z)` with density `exp (-H(σ) - β N ‖z - m(σ)‖² / 2)`. Given `z`, the spins are independent with
means `tanh (β ⟪η i, z⟫ + h i)`. So the Gibbs average of a product of different spins is the average
for `Ḡ` of the product of these means.

## Main results

* `SpinGlasses.integral_prod_spins_eq_integral_smoothedGibbs`: the identity for products of spins.
* `SpinGlasses.integral_prod_overlap_eq_integral_smoothedGibbs`: the mean of `∑ i, σ¹ i σ² i` for
  two replicas is the mean of `∑ i, tanh (…z¹…) tanh (…z²…)`.
* `SpinGlasses.integral_sq_overlap_sub_le_integral_smoothedGibbs`: the mean square distance of
  `∑ i, σ¹ i σ² i` to a constant is at most the one of `∑ i, tanh (…z¹…) tanh (…z²…)`, plus `N`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum over the spins of `(∏ i ∈ S, σ i) exp (∑ i, σ i y i)`. -/
private theorem sum_prod_spins_mul_exp [DecidableEq ι] (S : Finset ι) (y : ι → ℝ) :
    ∑ σ : ι → ℤˣ, (∏ i ∈ S, ((σ i : ℤ) : ℝ)) * Real.exp (∑ i, ((σ i : ℤ) : ℝ) * y i) =
      2 ^ Fintype.card ι * (∏ i ∈ S, Real.tanh (y i)) *
        Real.exp (∑ i, Real.log (Real.cosh (y i))) := by
  have h1 : ∀ σ : ι → ℤˣ, (∏ i ∈ S, ((σ i : ℤ) : ℝ)) * Real.exp (∑ i, ((σ i : ℤ) : ℝ) * y i) =
      ∏ i, (if i ∈ S then ((σ i : ℤ) : ℝ) else 1) * Real.exp (((σ i : ℤ) : ℝ) * y i) := fun σ => by
    rw [Finset.prod_mul_distrib, Real.exp_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp only [h1]
  rw [hypercube_sum_prod_eq_prod_add fun i s => (if i ∈ S then ((s : ℤ) : ℝ) else 1) *
    Real.exp (((s : ℤ) : ℝ) * y i)]
  have h2 : ∀ i, (if i ∈ S then (((1 : ℤˣ) : ℤ) : ℝ) else 1) * Real.exp ((((1 : ℤˣ) : ℤ) : ℝ) * y i)
      +
      (if i ∈ S then (((-1 : ℤˣ) : ℤ) : ℝ) else 1) * Real.exp ((((-1 : ℤˣ) : ℤ) : ℝ) * y i) =
      2 * (if i ∈ S then Real.tanh (y i) else 1) * Real.exp (Real.log (Real.cosh (y i))) := fun i =>
          by
    rw [Real.exp_log (Real.cosh_pos _)]
    by_cases hi : i ∈ S
    · have := (Real.cosh_pos (y i)).ne'
      simp only [hi, ite_true, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq] at this ⊢
      field_simp
      simp
      ring
    · simp [hi, Real.cosh_eq]
      ring
  simp only [h2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_ite_mem,
    Finset.univ_inter]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian integral of the completed square: the weighted sum over the spins of
`exp (-H(σ))` is an integral over `z` of the weighted sum over independent spins. -/
private theorem gaussian_integral_mul_sum_prod_spins [DecidableEq ι] (η : ι → E) {β : ℝ}
    (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) (S : Finset ι) :
    (∫ z : E, Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2)) *
      ∑ σ : ι → ℤˣ, (∏ i ∈ S, ((σ i : ℤ) : ℝ)) * Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
        ∑ i, h i * ((σ i : ℤ) : ℝ)) =
      2 ^ Fintype.card ι * ∫ z, (∏ i ∈ S, Real.tanh (β * ⟪η i, z⟫ + h i)) *
        Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2) := by
  have ha : 0 < β * Fintype.card ι / 2 := by positivity
  have hI : Integrable fun z : E => Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2) := by
    refine by_contra fun hcon => ?_
    have := (integral_undef hcon).symm.trans (GaussianFourier.integral_rexp_neg_mul_sq_norm ha)
    exact absurd this (by positivity)
  have hpt : ∀ (σ : ι → ℤˣ) (z : E), Real.exp (-(β * Fintype.card ι / 2) *
        ‖z - (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2) *
      Real.exp (β * Fintype.card ι / 2 *
        ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 + ∑ i, h i * ((σ i : ℤ) : ℝ)) =
      Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2) *
        Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i)) := fun σ z => by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    linear_combination neg_hamiltonian_sub_eq_exponent η β h σ z
  have hint : ∀ σ : ι → ℤˣ, Integrable fun z : E => (∏ i ∈ S, ((σ i : ℤ) : ℝ)) *
      (Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2) *
        Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i))) := fun σ => by
    simp only [← hpt]
    exact ((hI.comp_sub_right _).mul_const _).const_mul _
  calc _ = ∑ σ : ι → ℤˣ, ∫ z : E, (∏ i ∈ S, ((σ i : ℤ) : ℝ)) *
        (Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2) *
          Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (β * ⟪η i, z⟫ + h i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [← hpt]
        rw [integral_const_mul, integral_mul_const, integral_sub_right_eq_self
          (fun z : E => Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2))]
        ring
    _ = ∫ z : E, 2 ^ Fintype.card ι * ((∏ i ∈ S, Real.tanh (β * ⟪η i, z⟫ + h i)) *
        Real.exp (∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) -
          β * Fintype.card ι / 2 * ‖z‖ ^ 2)) := by
        rw [← integral_finsetSum _ fun σ _ => hint σ]
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [mul_left_comm _ (Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2))]
        rw [← Finset.mul_sum, sum_prod_spins_mul_exp, sub_eq_neg_add, Real.exp_add, ← neg_mul]
        ring
    _ = _ := integral_const_mul _ _

/-- **Products of spins under the Gibbs measure.** For `β > 0` and any set `S` of sites,
`⟨∏ i ∈ S, σ i⟩ = ∫ ∏ i ∈ S, tanh (β ⟪η i, z⟫ + h i) dḠ(z)`, where `⟨·⟩` is the average for the
weights `exp (β N ‖m(σ)‖² / 2 + ∑ i, h i σ i)` and `Ḡ` is the smoothed Gibbs measure. -/
theorem integral_prod_spins_eq_integral_smoothedGibbs (η : ι → E) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) (S : Finset ι) :
    ∫ σ : ι → ℤˣ, ∏ i ∈ S, ((σ i : ℤ) : ℝ) ∂(Measure.count.tilted fun σ : ι → ℤˣ =>
        β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i‖ ^ 2 +
          ∑ i, h i * ((σ i : ℤ) : ℝ)) =
      ∫ z, ∏ i ∈ S, Real.tanh (β * ⟪η i, z⟫ + h i) ∂hopfieldSmoothedGibbs β h η := by
  classical
  have ha : 0 < β * Fintype.card ι / 2 := by positivity
  have hI : 0 < ∫ z : E, Real.exp (-(β * Fintype.card ι / 2) * ‖z‖ ^ 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
    positivity
  have h1 := gaussian_integral_mul_sum_prod_spins η hβ hN h S
  have h0 := gaussian_integral_mul_sum_prod_spins η hβ hN h ∅
  simp only [Finset.prod_empty, one_mul] at h0
  have hψ : hopfieldSmoothedGibbs β h η = (volume : Measure E).tilted fun z =>
      ∑ i, Real.log (Real.cosh (β * ⟪η i, z⟫ + h i)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2 := by
    rw [hopfield_gibbs_map_conv_gaussian_eq_withDensity η hβ hN h, Measure.tilted]
    simp only [mul_div_right_comm]
  rw [hψ, integral_tilted, integral_tilted]
  simp only [div_mul_eq_mul_div] at h1 h0
  simp only [smul_eq_mul, integral_count, div_mul_eq_mul_div, mul_comm (Real.exp _)]
  rw [← Finset.sum_div, integral_div]
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [← mul_div_mul_left _ _ hI.ne', h1, h0, mul_div_mul_left _ _ h2.ne']

variable {κ : Type*} [Fintype κ]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The mean spin `tanh (β ⟪η i, z⟫ + h i)` is a bounded continuous function of `z`. -/
private theorem memLp_tanh (η : ι → E) (β : ℝ) (h : ι → ℝ) {μ : Measure E} [IsFiniteMeasure μ]
    (i : ι) (p : ENNReal) : MemLp (fun z => Real.tanh (β * ⟪η i, z⟫ + h i)) p μ :=
  MemLp.of_bound (Real.continuous_tanh.comp (by fun_prop)).aestronglyMeasurable 1
    (.of_forall fun _ => (Real.norm_eq_abs _).trans_le (Real.abs_tanh_lt_one _).le)

/-- **Means and mixed second moments of the spins** as averages for the smoothed Gibbs measure. -/
theorem integral_spin_eq_and_integral_spin_mul_spin_eq (η : ι → κ → ℤˣ) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {r : ι → EuclideanSpace ℝ κ}
    (hr : ∀ i k, r i k = ((η i k : ℤ) : ℝ)) :
    (∀ i, ∫ σ, ((σ i : ℤ) : ℝ) ∂hopfieldGibbs[β, h, η] =
      ∫ z, Real.tanh (β * ⟪r i, z⟫ + h i)
        ∂hopfieldSmoothedGibbs β h r) ∧
    ∀ i j, i ≠ j → ∫ σ, ((σ i : ℤ) : ℝ) * ((σ j : ℤ) : ℝ) ∂hopfieldGibbs[β, h, η] =
      ∫ z, Real.tanh (β * ⟪r i, z⟫ + h i) *
          Real.tanh (β * ⟪r j, z⟫ + h j)
        ∂hopfieldSmoothedGibbs β h r := by
  classical
  obtain rfl : r = fun i => WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) :=
    funext fun i => PiLp.ext fun k => hr i k
  have hG := fun S : Finset ι => integral_prod_spins_eq_integral_smoothedGibbs
    (fun i => (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ) : EuclideanSpace ℝ κ)) hβ hN h S
  simp only [← neg_hopfieldHamiltonian_eq_magnetization β h η _ hN] at hG
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have := hG {i}
    simpa only [Finset.prod_singleton] using this
  · have := hG {i, j}
    simpa only [Finset.prod_pair hij] using this

/-- **The mean overlap of two replicas** as an average for the smoothed Gibbs measure. -/
theorem integral_prod_overlap_eq_integral_smoothedGibbs (η : ι → κ → ℤˣ) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {r : ι → EuclideanSpace ℝ κ}
    (hr : ∀ i k, r i k = ((η i k : ℤ) : ℝ)) :
    ∫ x, ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(hopfieldGibbs[β, h, η].prod hopfieldGibbs[β, h, η]) =
      ∫ p, ∑ i, Real.tanh (β * ⟪r i, p.1⟫ + h i) *
          Real.tanh (β * ⟪r i, p.2⟫ + h i)
        ∂((hopfieldSmoothedGibbs β h r).prod
          (hopfieldSmoothedGibbs β h r)) := by
  classical
  rw [integral_prod_sum_mul_eq_sum_sq_integral hopfieldGibbs[β, h, η] Finset.univ
      (fun (i : ι) (σ : ι → ℤˣ) => ((σ i : ℤ) : ℝ)),
    integral_prod_sum_mul_eq_sum_sq_integral_of_integrable _ _
      (fun i z => Real.tanh (β * ⟪r i, z⟫ + h i))
      fun i _ => memLp_one_iff_integrable.1 (memLp_tanh _ β h i 1)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2)
      ((integral_spin_eq_and_integral_spin_mul_spin_eq η hβ hN h hr).1 i)

/-- **The fluctuations of the overlap of two replicas**: the distance of `∑ i, σ¹ i σ² i` to a
constant `c` in mean square is at most the one of the overlap of the mean spins, plus `N`. -/
theorem integral_sq_overlap_sub_le_integral_smoothedGibbs (η : ι → κ → ℤˣ) {β : ℝ} (hβ : 0 < β)
    (hN : 0 < Fintype.card ι) (h : ι → ℝ) {r : ι → EuclideanSpace ℝ κ}
    (hr : ∀ i k, r i k = ((η i k : ℤ) : ℝ)) (c : ℝ) :
    ∫ x, (∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ) - c) ^ 2
        ∂(hopfieldGibbs[β, h, η].prod hopfieldGibbs[β, h, η]) ≤
      ∫ p, (∑ i, Real.tanh (β * ⟪r i, p.1⟫ + h i) *
          Real.tanh (β * ⟪r i, p.2⟫ + h i) - c) ^ 2
        ∂((hopfieldSmoothedGibbs β h r).prod
          (hopfieldSmoothedGibbs β h r)) +
        Fintype.card ι := by
  classical
  have hprob : IsProbabilityMeasure hopfieldGibbs[β, h, η] := isProbabilityMeasure_tilted .of_finite
  have h3 : ∀ i, ∫ σ, ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) ∂hopfieldGibbs[β, h, η] ≤ 1 := fun i => by
    have hsq : ∀ σ : ι → ℤˣ, ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := fun σ => by
      rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    simp only [hsq, integral_const, probReal_univ, one_smul, le_refl]
  exact integral_prod_sq_sum_mul_sub_const_le_add_card (T := hopfieldGibbs[β, h, η])
    (U := hopfieldSmoothedGibbs β h r) (v := fun i σ => ((σ i : ℤ) : ℝ))
    (w := fun i z => Real.tanh (β * ⟪r i, z⟫ + h i))
    (fun i => .of_discrete) (fun i => memLp_tanh _ β h i 2)
        (integral_spin_eq_and_integral_spin_mul_spin_eq η hβ hN h hr).1
    (integral_spin_eq_and_integral_spin_mul_spin_eq η hβ hN h hr).2 h3 c

end SpinGlasses
