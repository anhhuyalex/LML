/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

/-!
# The Gibbs-mean trick (Talagrand, proof of Proposition 1.8.7)

Let `μ` be a probability measure on a finite set `Ω` (in the book the Gibbs measure
`count.tilted A` on `Fin M → ℤˣ`), let `φ_i : Ω → ℝ` (`i ∈ ι`) be real coordinates (the spins
`σ_i`) with means `b_i = ⟨φ_i⟩`, and let `c` be a scale (the book's `M⁻¹`).  The quantities
`T_{ℓℓ'} = c ∑_i (φ_i(σ^ℓ) - b_i)(φ_i(σ^ℓ') - b_i)` of Eq. (1.245) depend on the measure through
`b`, so Lemma 1.6.3 does not apply to them directly.  The book's remedy is to "replace each
occurrence of `b` by a replica that has never been used before".  Here this is proved by
coordinates: both `⟨T_{12}²⟩` and the six-replica average
`⟨c ∑_i (φ_i(σ¹)-φ_i(σ²))(φ_i(σ⁴)-φ_i(σ⁵)) · c ∑_j (φ_j(σ¹)-φ_j(σ³))(φ_j(σ⁴)-φ_j(σ⁶))⟩` equal
`c² ∑_{ij} C_ij²`, where `C_ij = ⟨φ_iφ_j⟩ - ⟨φ_i⟩⟨φ_j⟩` is the covariance
(`integral_dev_dot_sq_eq_six_replicas`).  The six replicas are two independent blocks of three
(`integral_pi_fin_add_mul`), and each block averages to `C_ij` (`integral_three_replicas_cov`).

## Main declarations

* `SpinGlasses.integral_dev_mul_dev`: `⟨(φ_i-b_i)(φ_j-b_j)⟩ = ⟨φ_iφ_j⟩ - b_ib_j = C_ij` (any
  probability measure, `L²` coordinates).
* `SpinGlasses.integral_dev_pair_sq`: `⟨(φ_i(σ¹)-b_i)(φ_i(σ²)-b_i)(φ_j(σ¹)-b_j)(φ_j(σ²)-b_j)⟩ =
  C_ij²`.
* `SpinGlasses.integral_three_replicas_cov`: `⟨(φ_i(σ¹)-φ_i(σ²))(φ_j(σ¹)-φ_j(σ³))⟩ = C_ij`.
* `SpinGlasses.integral_six_replicas_cov_sq`: the six-replica average is `C_ij²`.
* `SpinGlasses.integral_dev_dot_sq_eq_six_replicas`: the sum over sites, and
  `SpinGlasses.integral_disorder_dev_dot_sq_eq_six_replicas`: averaged over a disorder.
* `SpinGlasses.integral_rect_sq_eq_four_mul_dev_dot_sq`: `⟨rect²⟩ = 4 ⟨T_{12}²⟩`.

## Implementation notes

Apart from `integral_dev_mul_dev`, the state space is finite, so every integral is a finite sum
and integrability is free.  The identities hold for any probability measure under fourth-moment
hypotheses, but the only users are Gibbs measures on `{±1}^M`, so the finite statements are kept.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Proposition 1.8.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace SpinGlasses

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : ι → Ω → ℝ) (b : ι → ℝ)
  (hb : ∀ i, b i = ∫ y, φ i y ∂μ)

omit [MeasurableSingletonClass Ω] [Finite Ω] in
include hb in
/-- The covariance `C_ij = ⟨φ_iφ_j⟩ - ⟨φ_i⟩⟨φ_j⟩` is the average of `(φ_i - b_i)(φ_j - b_j)`,
where `b_i = ⟨φ_i⟩`.  This is `ProbabilityTheory.covariance_eq_sub` written with the means `b`; it
holds for any probability measure and square-integrable coordinates. -/
theorem integral_dev_mul_dev {i j : ι} (hi : MemLp (φ i) 2 μ) (hj : MemLp (φ j) 2 μ) :
    ∫ x, (φ i x - b i) * (φ j x - b j) ∂μ = (∫ x, φ i x * φ j x ∂μ) - b i * b j := by
  rw [hb i, hb j]
  exact covariance_eq_sub hi hj

include hb in
/-- **Two replicas deviating from the mean:**
`⟨(φ_i(σ¹) - b_i)(φ_i(σ²) - b_i)(φ_j(σ¹) - b_j)(φ_j(σ²) - b_j)⟩ = C_ij²`. -/
theorem integral_dev_pair_sq (i j : ι) :
    ∫ τ : Fin 2 → Ω, ((φ i (τ 0) - b i) * (φ i (τ 1) - b i)) *
        ((φ j (τ 0) - b j) * (φ j (τ 1) - b j)) ∂(Measure.pi fun _ : Fin 2 => μ) =
      ((∫ x, φ i x * φ j x ∂μ) - b i * b j) ^ 2 := by
  set K := ∫ x, (φ i x - b i) * (φ j x - b j) ∂μ with hK
  rw [← integral_dev_mul_dev μ φ b hb .of_discrete .of_discrete, ← hK]
  rw [integral_pi_fin_two μ (fun x y => ((φ i x - b i) * (φ i y - b i)) *
    ((φ j x - b j) * (φ j y - b j)))]
  have e : ∀ x, ∫ y, ((φ i x - b i) * (φ i y - b i)) * ((φ j x - b j) * (φ j y - b j)) ∂μ =
      ((φ i x - b i) * (φ j x - b j)) * K := fun x => by
    rw [hK, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  simp_rw [e]
  rw [integral_mul_const, ← hK]
  ring

include hb in
/-- **The second moment of `T_{12}`:** with `C_ij = ⟨φ_iφ_j⟩ - b_i b_j`, the average of
`(c ∑_i (φ_i(σ¹) - b_i)(φ_i(σ²) - b_i))²` over two replicas is `c² ∑_{ij} C_ij²`. -/
theorem integral_dev_dot_dev_sq_eq [Fintype ι] (c : ℝ) :
    ∫ τ : Fin 2 → Ω, (c * ∑ i, (φ i (τ 0) - b i) * (φ i (τ 1) - b i)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => μ) =
      c ^ 2 * ∑ i, ∑ j, ((∫ x, φ i x * φ j x ∂μ) - b i * b j) ^ 2 := by
  simp_rw [mul_pow, sq (∑ i, _), Finset.sum_mul_sum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_dev_pair_sq μ φ b hb]

include hb in
/-- **The second moment of `T_1`:** with `C_ij = ⟨φ_iφ_j⟩ - b_i b_j`, the average of
`(c ∑_i (φ_i(σ¹) - b_i) b_i)²` is `c² ∑_{ij} C_ij b_i b_j`. -/
theorem integral_dev_dot_mean_sq_eq [Fintype ι] {R : Type*} [Fintype R] (r : R) (c : ℝ) :
    ∫ τ : R → Ω, (c * ∑ i, (φ i (τ r) - b i) * b i) ^ 2 ∂(Measure.pi fun _ : R => μ) =
      c ^ 2 * ∑ i, ∑ j, ((∫ x, φ i x * φ j x ∂μ) - b i * b j) * (b i * b j) := by
  refine (integral_comp_eval (μ := fun _ : R => μ) (i := r)
    (f := fun x : Ω => (c * ∑ i, (φ i x - b i) * b i) ^ 2)
    Integrable.of_finite.aestronglyMeasurable).trans ?_
  simp_rw [mul_pow, sq (∑ i, _), Finset.sum_mul_sum, mul_mul_mul_comm _ (b _)]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_mul_const,
    integral_dev_mul_dev μ φ b hb .of_discrete .of_discrete]

include hb in
/-- **Three replicas and a covariance:**
`⟨(φ_i(σ¹) - φ_i(σ²))(φ_j(σ¹) - φ_j(σ³))⟩ = ⟨φ_iφ_j⟩ - b_i b_j`. -/
theorem integral_three_replicas_cov (i j : ι) :
    ∫ τ : Fin 3 → Ω, (φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 2))
        ∂(Measure.pi fun _ : Fin 3 => μ) = (∫ x, φ i x * φ j x ∂μ) - b i * b j := by
  have e : ∀ τ : Fin 3 → Ω, (φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 2)) =
      φ i (τ 0) * φ j (τ 0) - φ i (τ 0) * φ j (τ 2) - φ i (τ 1) * φ j (τ 0) +
        φ i (τ 1) * φ j (τ 2) := fun τ => by ring
  simp_rw [e]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite]
  have hprod : ∀ (u v : Ω → ℝ), ∫ x, ∫ y, u x * v y ∂μ ∂μ = (∫ x, u x ∂μ) * ∫ y, v y ∂μ :=
    fun u v => by
      simp_rw [integral_const_mul]
      rw [integral_mul_const]
  rw [integral_pi_two_coordinates (fun _ => μ) (show (0 : Fin 3) ≠ 1 by decide)
      (g := fun x _ => φ i x * φ j x) .of_finite,
    integral_pi_two_coordinates (fun _ => μ) (show (0 : Fin 3) ≠ 2 by decide)
      (g := fun x y => φ i x * φ j y) .of_finite,
    integral_pi_two_coordinates (fun _ => μ) (show (1 : Fin 3) ≠ 0 by decide)
      (g := fun x y => φ i x * φ j y) .of_finite,
    integral_pi_two_coordinates (fun _ => μ) (show (1 : Fin 3) ≠ 2 by decide)
      (g := fun x y => φ i x * φ j y) .of_finite]
  simp only [hprod, ← hb, integral_const, probReal_univ, one_smul]
  ring

include hb in
/-- **Six replicas and a covariance:** two independent blocks of three replicas give
`⟨(φ_i(σ¹)-φ_i(σ²))(φ_j(σ¹)-φ_j(σ³))(φ_i(σ⁴)-φ_i(σ⁵))(φ_j(σ⁴)-φ_j(σ⁶))⟩ = C_ij²`. -/
theorem integral_six_replicas_cov_sq (i j : ι) :
    ∫ τ : Fin 6 → Ω, ((φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 2))) *
        ((φ i (τ 3) - φ i (τ 4)) * (φ j (τ 3) - φ j (τ 5))) ∂(Measure.pi fun _ : Fin 6 => μ) =
      ((∫ x, φ i x * φ j x ∂μ) - b i * b j) ^ 2 := by
  let F : (Fin 3 → Ω) → ℝ := fun ρ => (φ i (ρ 0) - φ i (ρ 1)) * (φ j (ρ 0) - φ j (ρ 2))
  have h6 := integral_pi_fin_add_mul μ 3 3 F F
  rw [integral_three_replicas_cov μ φ b hb i j] at h6
  exact h6.trans (sq _).symm

include hb in
/-- **The Gibbs-mean trick for `T_{12}²` (proof of Proposition 1.8.7).**  With `b = ⟨φ⟩` and
`T_{12} = c ∑_i (φ_i(σ¹) - b_i)(φ_i(σ²) - b_i)`, the average of `T_{12}²` equals the six-replica
average of `c ∑_i (φ_i(σ¹)-φ_i(σ²))(φ_i(σ⁴)-φ_i(σ⁵)) · c ∑_j (φ_j(σ¹)-φ_j(σ³))(φ_j(σ⁴)-φ_j(σ⁶))`:
both are `c² ∑_{ij} C_ij²`. -/
theorem integral_dev_dot_sq_eq_six_replicas [Fintype ι] (c : ℝ) :
    ∫ τ : Fin 2 → Ω, (c * ∑ i, (φ i (τ 0) - b i) * (φ i (τ 1) - b i)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => μ) =
      ∫ τ : Fin 6 → Ω, (c * ∑ i, (φ i (τ 0) - φ i (τ 1)) * (φ i (τ 3) - φ i (τ 4))) *
          (c * ∑ j, (φ j (τ 0) - φ j (τ 2)) * (φ j (τ 3) - φ j (τ 5)))
        ∂(Measure.pi fun _ : Fin 6 => μ) := by
  have hR (τ : Fin 6 → Ω) : (c * ∑ i, (φ i (τ 0) - φ i (τ 1)) * (φ i (τ 3) - φ i (τ 4))) *
      (c * ∑ j, (φ j (τ 0) - φ j (τ 2)) * (φ j (τ 3) - φ j (τ 5))) =
      c ^ 2 * ∑ i, ∑ j, ((φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 2))) *
        ((φ i (τ 3) - φ i (τ 4)) * (φ j (τ 3) - φ j (τ 5))) := by
    simp_rw [mul_mul_mul_comm c, ← sq, Finset.sum_mul_sum, mul_mul_mul_comm (φ _ (τ 0) - _)]
  simp_rw [integral_dev_dot_dev_sq_eq μ φ b hb, hR]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite,
    integral_six_replicas_cov_sq μ φ b hb]

omit [Finite Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
/-- **The Gibbs-mean trick, averaged over a disorder.**  For a family of probability measures
`μ η` on a finite set with means `b η`, the disorder average of `T_{12}²` equals the six-replica
average of Proposition 1.8.5's shape. -/
theorem integral_disorder_dev_dot_sq_eq_six_replicas [Finite Ω] [MeasurableSingletonClass Ω]
    [Fintype ι] {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (μ : Ω₀ → Measure Ω)
    [∀ η, IsProbabilityMeasure (μ η)] (b : Ω₀ → ι → ℝ) (hb : ∀ η i, b η i = ∫ y, φ i y ∂μ η)
    (c : ℝ) :
    ∫ η, ∫ τ : Fin 2 → Ω, (c * ∑ i, (φ i (τ 0) - b η i) * (φ i (τ 1) - b η i)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => μ η) ∂P₀ =
      ∫ η, ∫ τ : Fin 6 → Ω, (c * ∑ i, (φ i (τ 0) - φ i (τ 1)) * (φ i (τ 3) - φ i (τ 4))) *
          (c * ∑ j, (φ j (τ 0) - φ j (τ 2)) * (φ j (τ 3) - φ j (τ 5)))
        ∂(Measure.pi fun _ : Fin 6 => μ η) ∂P₀ :=
  integral_congr_ae (ae_of_all _ fun η =>
    integral_dev_dot_sq_eq_six_replicas (μ η) φ (b η) (hb η) c)

include hb in
/-- **`rect² = 4 T_{12}²` in the mean:** the average of the squared rectangle
`(c ∑_i (φ_i(σ¹)-φ_i(σ²))(φ_i(σ³)-φ_i(σ⁴)))²` over four replicas is four times the average of
`T_{12}²`.  (The cross terms `⟨T_{13}T_{14}⟩`, ... of the expansion
`rect = T_{13} - T_{14} - T_{23} + T_{24}` vanish by integrating over a replica occurring in one
factor only; here this is read off from `c² ∑_{ij} C_ij²` on both sides.) -/
theorem integral_rect_sq_eq_four_mul_dev_dot_sq [Fintype ι] (c : ℝ) :
    ∫ τ : Fin 4 → Ω, (c * ∑ i, (φ i (τ 0) - φ i (τ 1)) * (φ i (τ 2) - φ i (τ 3))) ^ 2
        ∂(Measure.pi fun _ : Fin 4 => μ) =
      4 * ∫ τ : Fin 2 → Ω, (c * ∑ i, (φ i (τ 0) - b i) * (φ i (τ 1) - b i)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => μ) := by
  have hL (τ : Fin 4 → Ω) : (c * ∑ i, (φ i (τ 0) - φ i (τ 1)) * (φ i (τ 2) - φ i (τ 3))) ^ 2 =
      c ^ 2 * ∑ i, ∑ j, ((φ i (τ 0) - φ i (τ 1)) * (φ j (τ 0) - φ j (τ 1))) *
        ((φ i (τ 2) - φ i (τ 3)) * (φ j (τ 2) - φ j (τ 3))) := by
    simp_rw [mul_pow, sq (∑ i, _), Finset.sum_mul_sum, mul_mul_mul_comm (φ _ (τ 0) - _)]
  simp_rw [integral_dev_dot_dev_sq_eq μ φ b hb, hL]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp_rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_four_replicas_cov_sq,
    ← hb, ← Finset.mul_sum]
  ring

end SpinGlasses
