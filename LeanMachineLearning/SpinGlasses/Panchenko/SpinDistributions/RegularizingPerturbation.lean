/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTiltedUnits
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentFieldCombination
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure

/-!
# The regularizing perturbation of a Gaussian Hamiltonian

Let `H` be a centered Gaussian field on a finite set of configurations. The regularizing
perturbation of `H` is the random energy `∑ k < i, log cosh z k + ∑ k < j, y k`, where the `z k`
are independent copies of a centered Gaussian field with the covariance `A`, and the `y k` are
independent copies of one with the covariance `B`.

A term `log cosh z k` comes from a sum over one more sign `δ k` with the energy `δ k z k`. So the
averages of replicas are those of a Gaussian energy on configurations with signs, and this energy
has the covariance `𝔼 H a H b + (∑ k, δ k δ' k) A a b + j B a b`. Hence the averages of two
perturbed systems can be compared by their covariances. This replaces the interpolations in the
proofs of Theorems 4.1 and 4.2 of the book.

## Main declarations

* `SpinGlasses.hasGaussianLaw_add_sum_units_mul_add`: the Gaussian energy with signs.
* `SpinGlasses.exists_hasGaussianLaw_integral_pi_regularizing_eq`: the averages of replicas in terms
  of signs.
* `SpinGlasses.abs_integral_pi_regularizing_sub_le`: comparison of two perturbed systems.

## Notation

In the namespace `SpinGlasses.CavityPerturbation`:
* `copies(A, B)` is the law of the independent copies `(z, y)`;
* `regularizing(i, j, w; a)` is the perturbation with `i` and `j` terms at the configuration `a`,
  for `w = (z, y)`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace SpinGlasses

/-- The joint law of the independent copies of two centered Gaussian fields with the covariances
`A` and `B`. -/
scoped[CavityPerturbation] notation "copies(" A ", " B ")" =>
  Measure.prod (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 A)
    (Measure.infinitePi fun _ : ℕ => multivariateGaussian 0 B)

/-- The regularizing perturbation `∑ k < i, log cosh (z k a) + ∑ k < j, y k a`, where
`w = (z, y)`. -/
scoped[CavityPerturbation] notation "regularizing(" i ", " j ", " w "; " a ")" =>
  ∑ k : Fin i, log (cosh ((Prod.fst w : ℕ → EuclideanSpace ℝ _) (k : ℕ) a)) +
    ∑ k : Fin j, (Prod.snd w : ℕ → EuclideanSpace ℝ _) (k : ℕ) a

open scoped CavityPerturbation

variable {α β R Ω₀ Ω₁ Ω : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω] {P₀ : Measure Ω₀} {H : Ω₀ → α → ℝ} {A B : Matrix α α ℝ}

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **The Gaussian energy with signs.** Let `H`, `z k`, `y k` be independent centered Gaussian
fields on a finite set, where the `z k` have the covariance `A` and the `y k` the covariance `B`.
Then `H a + ∑ k, u k δ k z k a + ∑ k, v k y k a` is a centered Gaussian field of `(a, δ)`, and its
covariance is `𝔼 H a H a' + (∑ k, u k² δ k δ' k) A a a' + (∑ k, v k²) B a a'`. -/
theorem hasGaussianLaw_add_sum_units_mul_add (hH : HasGaussianLaw H P₀)
    (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef) {i j : ℕ}
    (u : Fin i → ℝ) (v : Fin j → ℝ) {X : (Ω₀ × (ℕ → EuclideanSpace ℝ α) ×
      (ℕ → EuclideanSpace ℝ α)) → α × (Fin i → ℤˣ) → ℝ}
    (hX : ∀ ω x, X ω x = H ω.1 x.1 + (∑ k : Fin i, u k * ((x.2 k : ℤ) : ℝ) * ω.2.1 k x.1 +
      ∑ k : Fin j, v k * ω.2.2 k x.1)) :
    HasGaussianLaw X (P₀.prod copies(A, B)) ∧
    (∀ x, ∫ ω, X ω x ∂(P₀.prod copies(A, B)) = 0) ∧
    ∀ x x', ∫ ω, X ω x * X ω x' ∂(P₀.prod copies(A, B)) =
      ∫ ω, H ω x.1 * H ω x'.1 ∂P₀ +
        (∑ k, u k ^ 2 * (((x.2 k : ℤ) : ℝ) * ((x'.2 k : ℤ) : ℝ))) * A x.1 x'.1 +
          (∑ k, v k ^ 2) * B x.1 x'.1 := by
  have hz := hasGaussianLaw_sum_mul_infinitePi_of_centered (ι := ℕ) (κ := Fin i)
    (X := fun (x : EuclideanSpace ℝ α) a => x a) (by fun_prop)
    (hasGaussianLaw_ofLp_multivariateGaussian A)
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 A)
    Fin.val_injective (fun (x : α × (Fin i → ℤˣ)) k => u k * ((x.2 k : ℤ) : ℝ)) Prod.fst
  have hy := hasGaussianLaw_sum_mul_infinitePi_of_centered (ι := ℕ) (κ := Fin j)
    (X := fun (x : EuclideanSpace ℝ α) a => x a) (by fun_prop)
    (hasGaussianLaw_ofLp_multivariateGaussian B)
    (TauCeti.Probability.integral_eval_multivariateGaussian 0 B)
    Fin.val_injective (fun (_ : α × (Fin i → ℤˣ)) => v) Prod.fst
  have h1 := HasGaussianLaw.add_prod_of_centered (X := fun x w => _) (Y := fun x w => _) hz.1 hy.1
    hz.2.1 hy.2.1 id id
  have h2 := HasGaussianLaw.add_prod_of_centered (X := fun a ω => H ω a) (Y := fun x w => _) hH h1.1
    hH0 h1.2.1 (Prod.fst : α × (Fin i → ℤˣ) → α) id
  obtain rfl : X = _ := funext₂ hX
  refine ⟨h2.1, h2.2.1, fun x x' => (h2.2.2 x x').trans ?_⟩
  rw [h1.2.2, hz.2.2, hy.2.2]
  simp only [integral_mul_eval_multivariateGaussian hA, integral_mul_eval_multivariateGaussian hB,
    add_assoc, id, sq, mul_mul_mul_comm]

/-- **The perturbation in terms of signs.** Let `H`, `z k`, `y k` be independent centered Gaussian
fields on a finite set, where the `z k` have the covariance `A` and the `y k` the covariance `B`.
Consider the Gibbs measure of the energy `H + ∑ k < i, log cosh z k + ∑ k < j, y k`. The mean
averages of replicas of this measure are those of any centered Gaussian field on the product of the
set with `{-1, 1}^i` that has the covariance `𝔼 H a H b + (∑ k, δ k δ' k) A a b + j B a b`. -/
theorem exists_hasGaussianLaw_integral_pi_regularizing_eq (hH : HasGaussianLaw H P₀)
    (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hA : A.PosSemidef) (hB : B.PosSemidef) (i j : ℕ) :
    ∃ X : (Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α)) → α × (Fin i → ℤˣ) → ℝ,
      HasGaussianLaw X (P₀.prod copies(A, B)) ∧
      (∀ x, ∫ ω, X ω x ∂(P₀.prod copies(A, B)) = 0) ∧
      (∀ x x', ∫ ω, X ω x * X ω x' ∂(P₀.prod copies(A, B)) =
        ∫ ω, H ω x.1 * H ω x'.1 ∂P₀ +
          (∑ k, ((x.2 k : ℤ) : ℝ) * ((x'.2 k : ℤ) : ℝ)) * A x.1 x'.1 + j * B x.1 x'.1) ∧
      ∀ (ω : Ω₀ × (ℕ → EuclideanSpace ℝ α) × (ℕ → EuclideanSpace ℝ α)) (Φ : (R → α) → ℝ),
        ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a =>
          H ω.1 a + regularizing(i, j, ω.2; a)) =
        ∫ τ, Φ (fun r => (τ r).1) ∂(Measure.pi fun _ : R => Measure.count.tilted (X ω)) := by
  obtain ⟨h1, h2, h3⟩ := hasGaussianLaw_add_sum_units_mul_add hH hH0 hA hB (fun _ : Fin i => 1)
    (fun _ : Fin j => 1) fun ω x => rfl
  refine ⟨_, h1, h2, fun x x' => (h3 x x').trans (by simp), fun ω Φ => ?_⟩
  · have e : ∀ a, H ω.1 a + regularizing(i, j, ω.2; a) = (H ω.1 a + ∑ k : Fin j,
        (ω.2.2 (k : ℕ)).ofLp a) + ∑ k : Fin i, log (cosh ((ω.2.1 (k : ℕ)).ofLp a)) := fun a => by
      ring
    simp only [e]
    rw [← integral_pi_count_tilted_add_sum_units_mul]
    refine congrArg (fun f => ∫ τ : R → α × (Fin i → ℤˣ), Φ (fun r => (τ r).1)
      ∂(Measure.pi fun _ : R => Measure.count.tilted f)) (funext fun x => ?_)
    simp only [one_mul]
    ring

/-- **Comparison of two perturbed systems.** The mean averages of replicas of the Gibbs measure with
the perturbation `∑ k < i, log cosh z k + ∑ k < j, y k` depend on the covariance
`𝔼 H a H b + (∑ k, δ k δ' k) A a b + j B a b` in a Lipschitz way. The two systems can have different
sets of configurations and different numbers `i`, `j`, if the sets of configurations with signs are
identified. -/
theorem abs_integral_pi_regularizing_sub_le [Nonempty α] [Fintype β] [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {P₁ : Measure Ω₁} {H₁ : Ω₁ → β → ℝ}
    {A₁ B₁ : Matrix β β ℝ} (hH : HasGaussianLaw H P₀) (hH₁ : HasGaussianLaw H₁ P₁)
    (hH0 : ∀ a, ∫ ω, H ω a ∂P₀ = 0) (hH₁0 : ∀ b, ∫ ω, H₁ ω b ∂P₁ = 0) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hA₁ : A₁.PosSemidef) (hB₁ : B₁.PosSemidef) {i j i₁ j₁ : ℕ}
    (e : α × (Fin i → ℤˣ) ≃ β × (Fin i₁ → ℤˣ)) {δ : ℝ}
    (hδ : ∀ x x', |∫ ω, H ω x.1 * H ω x'.1 ∂P₀ +
        (∑ k, ((x.2 k : ℤ) : ℝ) * ((x'.2 k : ℤ) : ℝ)) * A x.1 x'.1 + j * B x.1 x'.1 -
      (∫ ω, H₁ ω (e x).1 * H₁ ω (e x').1 ∂P₁ +
        (∑ k, (((e x).2 k : ℤ) : ℝ) * (((e x').2 k : ℤ) : ℝ)) * A₁ (e x).1 (e x').1 +
          j₁ * B₁ (e x).1 (e x').1)| ≤ δ)
    {Φ : (R → α) → ℝ} {Φ₁ : (R → β) → ℝ} (hΦ : ∀ τ : R → α × (Fin i → ℤˣ),
      Φ (fun r => (τ r).1) = Φ₁ fun r => (e (τ r)).1) {M : ℝ} (hM : ∀ σ, |Φ σ| ≤ M) :
    |∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a =>
          H ω.1 a + regularizing(i, j, ω.2; a)) ∂(P₀.prod copies(A, B)) -
      ∫ ω, ∫ σ, Φ₁ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun b =>
          H₁ ω.1 b + regularizing(i₁, j₁, ω.2; b)) ∂(P₁.prod copies(A₁, B₁))| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * δ := by
  obtain ⟨X, hX, hX0, hXc, hXe⟩ := exists_hasGaussianLaw_integral_pi_regularizing_eq (R := R)
    hH hH0 hA hB i j
  obtain ⟨Y, hY, hY0, hYc, hYe⟩ := exists_hasGaussianLaw_integral_pi_regularizing_eq (R := R)
    hH₁ hH₁0 hA₁ hB₁ i₁ j₁
  have key := abs_integral_pi_count_tilted_sub_le_of_covariance (R := R) (δ := δ) (M := M)
    (X := fun x ω => Y ω (e x)) (Y := fun x ω => X ω x) (hY.reindex e) hX (fun x => hY0 _) hX0
    (fun x x' => by rw [hXc, hYc]; exact hδ x x') (fun _ => 0)
    (Φ := fun τ => Φ fun r => (τ r).1) fun τ => hM _
  simp only [add_zero] at key
  simp only [hXe, hYe]
  refine (congrArg abs (congrArg₂ (· - ·) rfl
    (integral_congr_ae (.of_forall fun ω => ?_)))).trans_le key
  simp only [hΦ]
  exact integral_pi_count_tilted_equiv e (Y ω) fun τ => Φ₁ fun r => (τ r).1

end SpinGlasses
