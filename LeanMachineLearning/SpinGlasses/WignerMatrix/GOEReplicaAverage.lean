/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiExp
public import Mathlib.Data.Matrix.Mul

/-!
# Averaging the replicas over the Gaussian orthogonal ensemble

Krzakala--Zdeborová, Section 3.2.1.  The Wigner matrix of the notes is `A = (G + Gᵀ) / √(2N)`
with `G` an `N × N` array of independent standard Gaussians (the `GOE(N)` ensemble).  The
disorder average of the replicated Gaussian weight is a product of one-dimensional Gaussian
moment generating functions, one for each entry of `G`:

`𝔼 exp (-½ ∑ₐ xᵃ ⬝ A xᵃ) = ∏_{ij} exp ((∑ₐ xᵃᵢ xᵃⱼ)² / (4N)) = exp (N/4 ∑_{a,b} (xᵃ ⬝ xᵇ / N)²)`.

* The GOE matrix is `σ (G + Gᵀ)`, `A_{ij} = σ (g_{ij} + g_{ji})`, with Wigner scaling
  `σ = 1 / √(2N)`; it is written entrywise, with no separate name.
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

/-- The replicated quadratic form of the GOE matrix is linear in the Gaussian array. -/
theorem neg_half_sum_dotProduct_symmetrize (σ : ℝ) (x : κ → ι → ℝ) (g : ι × ι → ℝ) :
    -(1 / 2 : ℝ) * ∑ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (g (i, j) + g (j, i))) *ᵥ x a) =
      ∑ p : ι × ι, (-σ * ∑ a, x a p.1 * x a p.2) * g p := by
  have hT : ∀ a, ∑ i, ∑ j, x a i * (σ * g (j, i) * x a j) =
      ∑ i, ∑ j, x a i * (σ * g (i, j) * x a j) := fun a => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∀ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (g (i, j) + g (j, i))) *ᵥ x a) =
      2 * ∑ i, ∑ j, x a i * (σ * g (i, j) * x a j) := fun a => by
    have hsplit : ∀ i j, x a i * (σ * (g (i, j) + g (j, i)) * x a j) =
        x a i * (σ * g (i, j) * x a j) + x a i * (σ * g (j, i) * x a j) := fun i j => by ring
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, hsplit,
      Finset.sum_add_distrib]
    rw [hT, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h2, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

/-- The sum of the squared coefficients in the replicated Gaussian weight is the sum of the
squared replica overlaps: `∑_{ij} (∑ₐ xᵃᵢ xᵃⱼ)² = ∑_{a,b} (xᵃ ⬝ xᵇ)²`. -/
theorem sum_sq_sum_mul_eq_sum_dotProduct_sq (x : κ → ι → ℝ) :
    ∑ p : ι × ι, (∑ a, x a p.1 * x a p.2) ^ 2 = ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2 := by
  set F : ι → ι → κ → κ → ℝ := fun i j a b => x a i * x a j * (x b i * x b j) with hF
  have hL : ∑ p : ι × ι, (∑ a, x a p.1 * x a p.2) ^ 2 = ∑ i, ∑ j, ∑ a, ∑ b, F i j a b := by
    simp only [Fintype.sum_prod_type, sq, Finset.sum_mul_sum, hF]
  have hR : ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2 = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := by
    simp only [sq, dotProduct, Finset.sum_mul_sum, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR]
  calc ∑ i, ∑ j, ∑ a, ∑ b, F i j a b
      = ∑ i, ∑ a, ∑ j, ∑ b, F i j a b := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, F i j a b := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **Averaging the replicas over the GOE** (Krzakala--Zdeborová, Section 3.2.1): for i.i.d.
standard Gaussians `g` the disorder average of the replicated Gaussian weight is
`exp (σ² / 2 ∑_{a,b} (xᵃ ⬝ xᵇ)²)`. -/
theorem integral_exp_neg_half_sum_dotProduct_symmetrize (σ : ℝ) (x : κ → ι → ℝ) :
    ∫ g : ι × ι → ℝ, Real.exp (-(1 / 2 : ℝ) * ∑ a, x a ⬝ᵥ ((Matrix.of fun i j => σ * (g (i, j) + g (j, i))) *ᵥ x a))
        ∂(Measure.pi fun _ : ι × ι => gaussianReal 0 1) =
      Real.exp (σ ^ 2 / 2 * ∑ a, ∑ b, (x a ⬝ᵥ x b) ^ 2) := by
  simp only [neg_half_sum_dotProduct_symmetrize]
  rw [integral_exp_sum_mul_gaussianReal, ← sum_sq_sum_mul_eq_sum_dotProduct_sq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The Wigner case `σ = 1 / √(2N)`: the average is `exp (N/4 ∑_{a,b} (xᵃ ⬝ xᵇ / N)²)`. -/
theorem integral_exp_neg_half_sum_dotProduct_wigner (N : ℕ) (hN : N ≠ 0) (x : κ → Fin N → ℝ) :
    ∫ g : Fin N × Fin N → ℝ,
        Real.exp (-(1 / 2 : ℝ) * ∑ a, x a ⬝ᵥ ((Matrix.of fun i j => 1 / Real.sqrt (2 * N) * (g (i, j) + g (j, i))) *ᵥ x a))
        ∂(Measure.pi fun _ : Fin N × Fin N => gaussianReal 0 1) =
      Real.exp (N / 4 * ∑ a, ∑ b, ((x a ⬝ᵥ x b) / N) ^ 2) := by
  rw [integral_exp_neg_half_sum_dotProduct_symmetrize]
  congr 1
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  simp only [div_pow, ← Finset.sum_div]
  field_simp
  ring

end SpinGlasses
