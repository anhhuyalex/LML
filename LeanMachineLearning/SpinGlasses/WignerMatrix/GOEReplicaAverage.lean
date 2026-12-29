/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.SymmetrizedQuadraticForm
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiExp
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Averaging the replicas over the Gaussian orthogonal ensemble

Krzakala--Zdeborová, Section 3.2.1.  The Wigner matrix of the notes is `A = (G + Gᵀ) / √(2N)`
with `G` an `N × N` array of independent standard Gaussians (the `GOE(N)` ensemble).  The
disorder average of the replicated Gaussian weight is a product of one-dimensional Gaussian
moment generating functions, one for each entry of `G`:

`𝔼 exp (-½ ∑ₐ xᵃ ⬝ A xᵃ) = ∏_{ij} exp ((∑ₐ xᵃᵢ xᵃⱼ)² / (4N)) = exp (N/4 ∑_{a,b} (xᵃ ⬝ xᵇ / N)²)`.

* The GOE matrix is `σ (G + Gᵀ)`, `A_{ij} = σ (G_{ij} + G_{ji})`, with Wigner scaling
  `σ = 1 / √(2N)`; it is written entrywise, with no separate name.  `G` is a Gaussian matrix in
  the repository's convention: `W : ι → ι → ℝ` under `Measure.pi fun _ => Measure.pi fun _ =>
  gaussianReal 0 1`.
* `integral_exp_neg_half_sum_dotProduct_symmetrize`: the average for an arbitrary scale `σ` and
  replicas indexed by an arbitrary finite type, equal to `exp (σ² / 2 ∑_{a,b} (xᵃ ⬝ xᵇ)²)`.
* `integral_exp_neg_half_sum_dotProduct_wigner`: the Wigner case `N/4 ∑ (xᵃ ⬝ xᵇ / N)²`.

The averaged identity is the only rigorous step of the replica computation in this section:
the left side of `(3.3)` is infinite with positive probability, since `A - λ` is not positive
definite, so the later steps (the delta functions and the saddle point) are formal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Averaging the replicas over the GOE** (Krzakala--Zdeborová, Section 3.2.1): for a matrix `G`
of i.i.d. standard Gaussians the disorder average of the replicated Gaussian weight is
`exp (σ² / 2 ∑_{a,b} (xᵃ ⬝ xᵇ)²)`, for `A = σ (G + Gᵀ)` and any finite index types. -/
theorem integral_exp_neg_half_sum_dotProduct_symmetrize (σ : ℝ) (x : κ → ι → ℝ) :
    ∫ G : ι → ι → ℝ, Real.exp (-(1 / 2 : ℝ) *
        ∑ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (G i j + G j i)) *ᵥ x a))
        ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) =
      Real.exp (σ ^ 2 / 2 * ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2) := by
  let e := MeasurableEquiv.curry ι ι ℝ
  let H : (ι × ι → ℝ) → ℝ := fun g => Real.exp (-(1 / 2 : ℝ) *
    ∑ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (g (i, j) + g (j, i))) *ᵥ x a))
  have h1 : ∫ G : ι → ι → ℝ, H (e.symm G)
      ∂(Measure.pi fun _ : ι => Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ g, H g ∂(Measure.pi fun _ : ι × ι => gaussianReal 0 1) :=
    (measurePreserving_curry_symm (fun (_ : ι) (_ : ι) => gaussianReal 0 1)).integral_comp'
      (f := e.symm) (g := H)
  have h2 : ∫ g, H g ∂(Measure.pi fun _ : ι × ι => gaussianReal 0 1) =
      Real.exp (σ ^ 2 / 2 * ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2) := by
    simp only [H, sum_dotProduct_mulVec_symmetrize]
    have hexp := integral_exp_sum_mul_gaussianReal
      (fun p : ι × ι => -σ * ∑ a, x a p.1 * x a p.2)
    have hcoef : ∀ g : ι × ι → ℝ, -(1 / 2 : ℝ) * (2 * ∑ p : ι × ι,
        (σ * ∑ a, x a p.1 * x a p.2) * g p) = ∑ p : ι × ι, (-σ * ∑ a, x a p.1 * x a p.2) * g p :=
      fun g => by
        rw [← mul_assoc, show (-(1 / 2 : ℝ) * 2) = -1 by norm_num, neg_one_mul,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    simp only [hcoef]
    rw [hexp, ← sum_sq_sum_mul_eq_sum_dotProduct_sq, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  exact h1.trans h2

/-- The Wigner case `σ = 1 / √(2N)`: the average is `exp (N/4 ∑_{a,b} (xᵃ ⬝ xᵇ / N)²)`. -/
theorem integral_exp_neg_half_sum_dotProduct_wigner (N : ℕ) (hN : N ≠ 0) (x : κ → Fin N → ℝ) :
    ∫ G : Fin N → Fin N → ℝ, Real.exp (-(1 / 2 : ℝ) * ∑ a, x a ⬝ᵥ
        ((Matrix.of fun i j => 1 / √(2 * N) * (G i j + G j i)) *ᵥ x a))
        ∂(Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      Real.exp (N / 4 * ∑ a, ∑ b, ((x a ⬝ᵥ x b) / N) ^ 2) := by
  rw [integral_exp_neg_half_sum_dotProduct_symmetrize]
  congr 1
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  simp only [div_pow, ← Finset.sum_div]
  field_simp
  ring

end SpinGlasses
