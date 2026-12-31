/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Shift
import LeanMachineLearning.SpinGlasses.Panchenko.AizenmanSimsStarr.OneCoordinateIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.RegularizingPerturbation
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Poisson.Basic
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentFieldCombination

/-!
# Cavity coordinates in a system with the regularizing perturbation

A system has the regularizing perturbation `∑ k < π, log cosh z k + ∑ k < π', y k`, where `π` and
`π'` are independent Poisson variables. This file compares the averages of replicas of the system
with `m + n` coordinates and of the system with `m` coordinates:

* the `n` cavity coordinates are signs in the fields `z k`, up to an explicit error;
* if an observable does not depend on them, then they are `n` more terms `log cosh z k`.

All statements are for finite sets of configurations with an overlap in `[-1, 1]`, and the energies
are any centered Gaussian fields. The proofs compare covariances.

## Main declarations

* `SpinGlasses.abs_integral_poisson_regularizing_sub_le`: comparison of two perturbed systems.
* `SpinGlasses.integral_pi_regularizing_add_sum_units_mul_eq`: signs in the fields `z k` are terms
  of the perturbation.
* `SpinGlasses.abs_integral_poisson_cavity_sub_le`: the system with more coordinates.
* `SpinGlasses.abs_integral_poisson_cavity_fst_sub_le`: observables without cavity coordinates.
* `SpinGlasses.abs_integral_poisson_sub_le_of_covariance_sub_mul`: the terms `y k` absorb a change
  of the covariance of the energy, and `SpinGlasses.abs_cavityMean_sub_le_of_covariance_sub_mul` is
  the same for systems with cavity coordinates.

## Notation

In the namespace `SpinGlasses.CavityPerturbation`:
* `perturbedMean[P, H, A, B; c; Φ]` is the mean average of `Φ` over replicas, for the energy `H` on
  the probability space of `P`, the covariances `A` and `B` of the fields `z k` and `y k`, and
  Poisson variables with the mean `c`;
* `cavityMean[P, H, A, B; n, c; Φ]` is the same for the configurations with `n` cavity coordinates.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.2, proof of
  Theorem 4.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace SpinGlasses

open scoped CavityPerturbation

/-- The mean average of `Φ` over replicas of the Gibbs measure of `H` with the regularizing
perturbation, where the numbers of terms are independent Poisson variables with the mean `c`. -/
scoped[CavityPerturbation] notation "perturbedMean[" P ", " H ", " A ", " B "; " c "; " Φ "]" =>
  ∫ p : ℕ × ℕ, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted fun a =>
    H (Prod.fst ω) a + regularizing(Prod.fst p, Prod.snd p, Prod.snd ω; a))
      ∂(Measure.prod P copies(A, B)) ∂(Measure.prod (poissonMeasure c) (poissonMeasure c))

/-- The mean average of `Φ` over replicas for the configurations with `n` cavity coordinates. The
energy of `(a, ε)` is `H a + ∑ k < n, ε k * z k a` and the regularizing perturbation at `a`, where
`z k` are independent copies of the field with the covariance `A`. -/
scoped[CavityPerturbation] notation "cavityMean[" P ", " H ", " A ", " B "; " n ", " c "; " Φ "]" =>
  ∫ p : ℕ × ℕ, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted fun x : _ × (Fin n → ℤˣ) =>
    (H (Prod.fst (Prod.fst ω)) (Prod.fst x) + ∑ k : Fin n, (((Prod.snd x) k : ℤ) : ℝ) *
      (Prod.snd (Prod.fst ω) (k : ℕ) : EuclideanSpace ℝ _) (Prod.fst x)) +
        regularizing(Prod.fst p, Prod.snd p, Prod.snd ω; x))
      ∂(Measure.prod (Measure.prod P (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A))
        copies(Matrix.submatrix A Prod.fst Prod.fst, Matrix.submatrix B Prod.fst Prod.fst))
      ∂(Measure.prod (poissonMeasure c) (poissonMeasure c))

variable {α β R Ω₀ Ω₁ : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [MeasurableSingletonClass β] [Fintype R] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} {H : Ω₀ → α → ℝ} {H₁ : Ω₁ → β → ℝ} {A B : Matrix α α ℝ}
  {A₁ B₁ : Matrix β β ℝ}

/-- **Comparison of two systems with a Poisson number of terms.** -/
theorem abs_integral_poisson_regularizing_sub_le (hH : HasGaussianLaw H P₀)
    (hH₁ : HasGaussianLaw H₁ P₁) (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hH₁0 : ∀ b, ∫ ω, H₁ ω b ∂P₁ = 0)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef)
    (e : α ≃ β) {δ δA δB : ℝ}
    (hδ : ∀ a b, |∫ ω, H ω a * H ω b ∂P₀ - ∫ ω, H₁ ω (e a) * H₁ ω (e b) ∂P₁| ≤ δ)
    (hδA : ∀ a b, |A a b - A₁ (e a) (e b)| ≤ δA) (hδB : ∀ a b, |B a b - B₁ (e a) (e b)| ≤ δB)
    {Φ : (R → β) → ℝ} {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) (c : ℝ≥0) :
    |perturbedMean[P₀, H, A, B; c; fun σ : R → α => Φ fun r => e (σ r)] -
        perturbedMean[P₁, H₁, A₁, B₁; c; Φ]| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * (δ + c * (δA + δB)) := by
  have := hH.isProbabilityMeasure
  have := hH₁.isProbabilityMeasure
  have : Nonempty β := ⟨e (Classical.arbitrary α)⟩
  set K := (Fintype.card R : ℝ) * (2 * Fintype.card R + 1) * M with hK
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => e (Classical.arbitrary α))
  rw [show K * (δ + c * (δA + δB)) = K * δ + c * (K * δA) + c * (K * δB) by ring]
  refine norm_integral_prod_poissonMeasure_sub_le_of_affine_bound (C := M)
    (f := fun i j => ∫ ω, ∫ σ : R → α, Φ (fun r => e (σ r)) ∂(Measure.pi fun _ =>
      Measure.count.tilted fun a => H (Prod.fst ω) a + regularizing(i, j, Prod.snd ω; a))
        ∂(P₀.prod copies(A, B)))
    (g := fun i j => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ =>
      Measure.count.tilted fun b => H₁ (Prod.fst ω) b + regularizing(i, j, Prod.snd ω; b))
        ∂(P₁.prod copies(A₁, B₁)))
    (fun i j => abs_integral_integral_le_of_forall_le _ _ _ fun σ => hM _)
    (fun i j => abs_integral_integral_le_of_forall_le _ _ _ hM) (fun i j => ?_) c c
  · refine (abs_integral_pi_regularizing_sub_le (δ := δ + i * δA + j * δB) hH hH₁ hH0 hH₁0 hA hB
      hA₁ hB₁ (i := i) (j := j) (i₁ := i) (j₁ := j) (e.prodCongr (Equiv.refl _))
      (Φ := fun σ => Φ fun r => e (σ r)) (Φ₁ := Φ) (fun x x' => ?_) (fun τ => rfl)
      fun σ => hM _).trans_eq (by rw [← hK]; ring)
    have hs := Int.abs_sum_units_mul_units_le (R := ℝ) x.2 x'.2
    rw [Fintype.card_fin] at hs
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id]
    calc _ = |(∫ ω, H ω x.1 * H ω x'.1 ∂P₀ - ∫ ω, H₁ ω (e x.1) * H₁ ω (e x'.1) ∂P₁) +
          (∑ k, ((x.2 k : ℤ) : ℝ) * ((x'.2 k : ℤ) : ℝ)) * (A x.1 x'.1 - A₁ (e x.1) (e x'.1)) +
            j * (B x.1 x'.1 - B₁ (e x.1) (e x'.1))| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hδ _ _) ?_)) ?_)
    · exact abs_mul_le_mul_of_abs_le hs (hδA _ _)
    · rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hδB _ _) (Nat.cast_nonneg _)

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **The cavity field.** Let `H` and `z k` be independent centered Gaussian fields on a finite set,
where every `z k` has the covariance `A`. Then `H a + ∑ k < n, ε k * z k a` is a centered Gaussian
field on the configurations with `n` more signs, and its covariance is
`𝔼 H a H b + (∑ k, ε k ε' k) A a b`. -/
theorem hasGaussianLaw_add_sum_units_mul (hH : HasGaussianLaw H P₀)
    (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hA : A.PosSemidef) (n : ℕ) :
    HasGaussianLaw (fun (ω : Ω₀ × (ℕ → EuclideanSpace ℝ α)) (x : α × (Fin n → ℤˣ)) =>
      H ω.1 x.1 + ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * ω.2 k x.1)
        (P₀.prod (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A)) ∧
    (∀ x : α × (Fin n → ℤˣ), ∫ ω : Ω₀ × (ℕ → EuclideanSpace ℝ α),
      (H ω.1 x.1 + ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * ω.2 k x.1)
        ∂(P₀.prod (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A)) = 0) ∧
    ∀ x y : α × (Fin n → ℤˣ), ∫ ω : Ω₀ × (ℕ → EuclideanSpace ℝ α),
      (H ω.1 x.1 + ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * ω.2 k x.1) *
        (H ω.1 y.1 + ∑ k : Fin n, ((y.2 k : ℤ) : ℝ) * ω.2 k y.1)
        ∂(P₀.prod (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A)) =
      ∫ ω, H ω x.1 * H ω y.1 ∂P₀ +
        (∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ)) * A x.1 y.1 := by
  have hz := hasGaussianLaw_sum_mul_infinitePi_of_centered (ι := ℕ) (κ := Fin n)
    (X := fun (x : EuclideanSpace ℝ α) a => x a) (by fun_prop)
    (hasGaussianLaw_ofLp_multivariateGaussian A)
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 A)
    Fin.val_injective (fun (x : α × (Fin n → ℤˣ)) k => ((x.2 k : ℤ) : ℝ)) Prod.fst
  have h := HasGaussianLaw.add_prod_of_centered (X := fun a ω => H ω a) (Y := fun x w => _) hH hz.1
    hH0 hz.2.1 (Prod.fst : α × (Fin n → ℤˣ) → α) id
  refine ⟨h.1, h.2.1, fun x y => (h.2.2 x y).trans ?_⟩
  rw [hz.2.2, integral_mul_eval_multivariateGaussian hA]
  rfl

/-- **The cavity coordinates are terms of the perturbation.** The marginal on the configurations of
the system with `n` more signs, in the fields `z k`, is the system with `n` more terms
`log cosh z k` in the perturbation. -/
theorem integral_pi_regularizing_add_sum_units_mul_eq (hH : HasGaussianLaw H P₀)
    (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef) (n i j : ℕ)
    (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ : R → α × (Fin n → ℤˣ), Φ (fun r => (σ r).1) ∂(Measure.pi fun _ =>
        Measure.count.tilted fun x : α × (Fin n → ℤˣ) =>
          (H ω.1.1 x.1 + ∑ k : Fin n, ((x.2 k : ℤ) : ℝ) * (ω.1.2 k : EuclideanSpace ℝ α) x.1) +
            regularizing(i, j, ω.2; x))
        ∂((P₀.prod (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A)).prod
          copies(A.submatrix Prod.fst Prod.fst, B.submatrix Prod.fst Prod.fst)) =
      ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted fun a =>
        H ω.1 a + regularizing(n + i, j, ω.2; a)) ∂(P₀.prod copies(A, B)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  obtain ⟨h1, h2, h3⟩ := hasGaussianLaw_add_sum_units_mul hH hH0 hA n
  have key := abs_integral_pi_regularizing_sub_le (δ := 0) (M := M) h1 hH h2 hH0
    (hA.submatrix Prod.fst) (hB.submatrix Prod.fst) hA hB (i := i) (j := j) (i₁ := n + i) (j₁ := j)
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl α).prodCongr (Fin.appendEquiv n i)))
    (Φ := fun σ => Φ fun r => (σ r).1) (Φ₁ := Φ) (fun x x' => le_of_eq ?_) (fun τ => rfl)
    fun σ => hM _
  · rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at key
    exact key
  · rw [h3, abs_eq_zero, sub_eq_zero]
    simp [Fin.sum_univ_add, Fin.appendEquiv, add_mul, add_assoc]

/-- **The cavity coordinates do not change the law of the other coordinates,** up to
`n M / √c`: they are `n` more terms in the perturbation, and a Poisson variable with a large mean
changes little if it is shifted by `n`. -/
theorem abs_integral_poisson_cavity_fst_sub_le (hH : HasGaussianLaw H P₀)
    (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef) (n : ℕ) {c : ℝ≥0}
    (hc : c ≠ 0) {Φ : (R → α) → ℝ} {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) :
    |cavityMean[P₀, H, A, B; n, c; fun σ : R → α × (Fin n → ℤˣ) => Φ fun i => (σ i).1] -
        perturbedMean[P₀, H, A, B; c; Φ]| ≤ n * (M / √c) := by
  have := hH.isProbabilityMeasure
  simp only [integral_pi_regularizing_add_sum_units_mul_eq hH hH0 hA hB]
  let V := fun i j => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted fun a =>
    H (Prod.fst ω) a + regularizing(i, j, Prod.snd ω; a)) ∂(P₀.prod copies(A, B))
  have h : |∫ p : ℕ × ℕ, V (n + p.1) p.2 ∂((poissonMeasure c).prod (poissonMeasure c)) -
      ∫ p : ℕ × ℕ, V p.1 p.2 ∂((poissonMeasure c).prod (poissonMeasure c))| ≤ n * (M / √c) := by
    simpa only [Nat.add_comm n, add_zero, Nat.cast_zero, zero_mul, Real.norm_eq_abs] using
      norm_integral_prod_poissonMeasure_add_sub_le (g := V)
        (fun i j => abs_integral_integral_le_of_forall_le _ _ _ hM) hc hc n 0
  exact h

/-- **The terms `y k` absorb a change of the covariance of the energy.** If the covariances of the
energies `H₁` and `H` differ by `n B` up to `δ`, then their averages with the regularizing
perturbation are equal up to an explicit error. -/
theorem abs_integral_poisson_sub_le_of_covariance_sub_mul {H₁ : Ω₁ → α → ℝ}
    (hH : HasGaussianLaw H P₀) (hH₁ : HasGaussianLaw H₁ P₁) (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0)
    (hH₁0 : ∀ a, ∫ ω, H₁ ω a ∂P₁ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef) (n : ℕ) {c : ℝ≥0}
    (hc : c ≠ 0) {δ : ℝ}
    (hδ : ∀ a b, |∫ ω, H₁ ω a * H₁ ω b ∂P₁ - ∫ ω, H ω a * H ω b ∂P₀ - n * B a b| ≤ δ)
    {Φ : (R → α) → ℝ} {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) :
    |perturbedMean[P₁, H₁, A, B; c; Φ] - perturbedMean[P₀, H, A, B; c; Φ]| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * δ + n * (M / √c) := by
  have := hH.isProbabilityMeasure
  have := hH₁.isProbabilityMeasure
  let V := fun i j => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted fun a =>
    H (Prod.fst ω) a + regularizing(i, j, Prod.snd ω; a)) ∂(P₀.prod copies(A, B))
  have hV : ∀ i j, |V i j| ≤ M := fun i j => abs_integral_integral_le_of_forall_le _ _ _ hM
  have h1 := norm_integral_prod_poissonMeasure_add_sub_le (g := V) hV hc hc 0 n
  have h2 := norm_integral_prod_poissonMeasure_sub_le_of_affine_bound (C := M) (b₁ := 0) (b₂ := 0)
    (f := fun i j => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ => Measure.count.tilted fun a =>
      H₁ (Prod.fst ω) a + regularizing(i, j, Prod.snd ω; a)) ∂(P₁.prod copies(A, B)))
    (g := fun i j => V (i + 0) (j + n)) (a := Fintype.card R * (2 * Fintype.card R + 1) * M * δ)
    (fun i j => abs_integral_integral_le_of_forall_le _ _ _ hM) (fun i j => hV _ _) (fun i j => by
      simp only [mul_zero, add_zero, V]
      refine abs_integral_pi_regularizing_sub_le hH₁ hH hH₁0 hH0 hA hB hA hB (j := j) (j₁ := j + n)
        (Equiv.refl (α × (Fin i → ℤˣ)))
        (fun x x' => (le_of_eq (congrArg abs ?_)).trans (hδ x.1 x'.1)) (fun τ => rfl) hM
      simp only [Equiv.refl_apply]
      push_cast
      ring) c c
  rw [mul_zero, add_zero, add_zero] at h2
  rw [Nat.cast_zero, zero_mul, zero_add] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)

/-- **The cavity coordinates for two energies.** If the covariances of the energies `H₁` and `H`
differ by `j B` up to `δ`, then the averages of functions of the configurations with `n` cavity
coordinates are equal up to an explicit error. -/
theorem abs_cavityMean_sub_le_of_covariance_sub_mul {H₁ : Ω₁ → α → ℝ}
    (hH : HasGaussianLaw H P₀) (hH₁ : HasGaussianLaw H₁ P₁) (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0)
    (hH₁0 : ∀ a, ∫ ω, H₁ ω a ∂P₁ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef) (n j : ℕ) {c : ℝ≥0}
    (hc : c ≠ 0) {δ : ℝ}
    (hδ : ∀ a b, |∫ ω, H₁ ω a * H₁ ω b ∂P₁ - ∫ ω, H ω a * H ω b ∂P₀ - j * B a b| ≤ δ)
    {Φ : (R → α × (Fin n → ℤˣ)) → ℝ} {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) :
    |cavityMean[P₁, H₁, A, B; n, c; Φ] - cavityMean[P₀, H, A, B; n, c; Φ]| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * δ + j * (M / √c) := by
  obtain ⟨h1, h2, h3⟩ := hasGaussianLaw_add_sum_units_mul hH hH0 hA n
  obtain ⟨k1, k2, k3⟩ := hasGaussianLaw_add_sum_units_mul hH₁ hH₁0 hA n
  refine abs_integral_poisson_sub_le_of_covariance_sub_mul h1 k1 h2 k2 (hA.submatrix Prod.fst)
    (hB.submatrix Prod.fst) j hc (fun x y => ?_) hM
  rw [h3, k3, Matrix.submatrix_apply]
  exact (le_of_eq (congrArg abs (by ring))).trans (hδ x.1 y.1)

/-- **Adding `n` coordinates to a system with the regularizing perturbation.** The configurations
`φ (a, ε)` of the larger system have the overlap `(m R(a, b) + ε ⬝ ε') / (m + n)`. The covariances
of its energy, of `z k` and of `y k` are `(m + n) ξ + g₁`, `ξ'` and `θ` at this overlap. Then the
averages of replicas of the larger system are those of the cavity field, up to an explicit error:
the energy has the covariance `(m + n) ξ(m R / (m + n)) + g₀(R)` with `n` more signs in the fields
`z k`, and the perturbation has the covariances `ξ'(R)` and `θ(R)`. -/
theorem abs_integral_poisson_cavity_sub_le {n : ℕ} (hn : 0 < n) (φ : α × (Fin n → ℤˣ) ≃ β)
    {r : α → α → ℝ} {r₁ : β → β → ℝ} (hr : ∀ a b, r a b ∈ Icc (-1 : ℝ) 1) {m : ℝ} (hm : 0 ≤ m)
    (hr₁ : ∀ x y, r₁ (φ x) (φ y) =
      (m * r x.1 y.1 + ∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ)) / (m + n))
    {ξ ξ' θ g₀ g₁ : ℝ → ℝ} {δ η : ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hδ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |x - y| ≤ 2 * n / (m + n) →
      |ξ' x - ξ' y| ≤ δ)
    (hδθ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |x - y| ≤ 2 * n / (m + n) →
      |θ x - θ y| ≤ δ)
    (hη : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |x - y| ≤ 2 * n / (m + n) →
      |g₁ x - g₀ y| ≤ η)
    (hH : HasGaussianLaw H P₀) (hH₁ : HasGaussianLaw H₁ P₁) (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0)
    (hH₁0 : ∀ b, ∫ ω, H₁ ω b ∂P₁ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef)
    (hHc : ∀ a b, ∫ ω, H ω a * H ω b ∂P₀ = (m + n) * ξ (m * r a b / (m + n)) + g₀ (r a b))
    (hH₁c : ∀ a b, ∫ ω, H₁ ω a * H₁ ω b ∂P₁ = (m + n) * ξ (r₁ a b) + g₁ (r₁ a b))
    (hAc : ∀ a b, A a b = ξ' (r a b)) (hBc : ∀ a b, B a b = θ (r a b))
    (hA₁c : ∀ a b, A₁ a b = ξ' (r₁ a b)) (hB₁c : ∀ a b, B₁ a b = θ (r₁ a b))
    {Φ : (R → β) → ℝ} {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) (c : ℝ≥0) :
    |cavityMean[P₀, H, A, B; n, c; fun σ : R → α × (Fin n → ℤˣ) => Φ fun i => φ (σ i)] -
        perturbedMean[P₁, H₁, A₁, B₁; c; Φ]| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * (n * δ + η + c * (δ + δ)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨h1, h2, h3⟩ := hasGaussianLaw_add_sum_units_mul hH hH0 hA n
  have hs : ∀ x y : Fin n → ℤˣ,
      ∑ k, ((x k : ℤ) : ℝ) * ((y k : ℤ) : ℝ) ∈ Icc (-(n : ℝ)) n := fun x y =>
    abs_le.1 (by simpa using Int.abs_sum_units_mul_units_le x y)
  have hmem := fun x y => mul_add_div_add_mem_Icc_and_abs_sub_le hm hn'
    (hr (Prod.fst x) (Prod.fst y)) (hs (Prod.snd x) (Prod.snd y))
  refine abs_integral_poisson_regularizing_sub_le h1 hH₁ h2 hH₁0 (hA.submatrix Prod.fst)
    (hB.submatrix Prod.fst) hA₁ hB₁ φ (fun x y => ?_) (fun x y => ?_) (fun x y => ?_) hM c
  · have e1 := abs_mul_overlap_increment_sub_le hm hn' hξ (hr x.1 y.1) (hs x.2 y.2)
      fun z hz h => hδ z hz _ (hr _ _) h
    have e2 := hη _ (hmem x y).1 _ (hr _ _) (hmem x y).2
    simp only [h3, hHc, hH₁c, hr₁, hAc]
    rw [abs_sub_comm]
    refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_le _ _).trans (add_le_add e1 e2))
    ring
  · simp only [Matrix.submatrix_apply, hAc, hA₁c, hr₁]
    exact (abs_sub_comm _ _).trans_le <| hδ _ (hmem x y).1 _ (hr _ _) (hmem x y).2
  · simp only [Matrix.submatrix_apply, hBc, hB₁c, hr₁]
    exact (abs_sub_comm _ _).trans_le <| hδθ _ (hmem x y).1 _ (hr _ _) (hmem x y).2

end SpinGlasses
