/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Geometry.Manifold.HessianCurvature
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ReplicaSymmetric
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ScalarCurvature
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Scalar curvature of radial Hessian metrics

The metric `g_ij(x) = F(‖x‖²) δ_ij + 2 F'(‖x‖²) x_i x_j` on `ℝⁿ` is the Hessian of a radial
potential. It is the metric induced by an infinitely wide shallow network with a rotation
invariant weight prior. We compute its scalar curvature.

With `F = exp Ω` this is Eq. (J.112), with the error-function and monomial kernels Eqs. (J.117)
and (J.135), of
J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024). The formulas there carry an additional factor of `3`, which the theorems below show to
be an error.

## Main results

* `TauCeti.Manifold.scalarCurvatureOfJet_radial`: the statement on coordinate jets.
* `TauCeti.coordinateScalarCurvature_radialHessian`: for the metric as a function on `ℝⁿ`.
* `TauCeti.coordinateScalarCurvature_radialHessian_exp`: Eq. (J.112).
* `TauCeti.coordinateScalarCurvature_radialHessian_erf`: Eq. (J.117).
* `TauCeti.coordinateScalarCurvature_radialHessian_monomial`: Eq. (J.135).
-/

public section

open Matrix Real
open Filter
open scoped Topology

namespace TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma radialJet_swap_left {x : ι → ℝ} {b c : ℝ}
    {dg : ι → ι → ι → ℝ}
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
        (k i j : ι) : dg k i j = dg i k j := by
  have hδ : ∀ i j : ι, (1 : Matrix ι ι ℝ) j i = (1 : Matrix ι ι ℝ) i j := isSymm_one.apply
  simp only [hdg, hδ]; ring

omit [Fintype ι] in
private lemma radialJet_swap_right {x : ι → ℝ} {b c : ℝ}
    {dg : ι → ι → ι → ℝ}
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
        (k i j : ι) : dg k i j = dg k j i := by
  have hδ : ∀ i j : ι, (1 : Matrix ι ι ℝ) j i = (1 : Matrix ι ι ℝ) i j := isSymm_one.apply
  simp only [hdg, hδ]; ring

/-- The contraction of a symmetric matrix with the derivative of a radial Hessian jet. -/
private lemma sum_mul_radialJet {x : ι → ℝ} {b c : ℝ} {dg : ι → ι → ι → ℝ}
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    {W : Matrix ι ι ℝ} (hW : W.IsSymm) (k : ι) : ∑ p, ∑ q, W p q * dg p q k
      = 2 * b * (W.trace * x k + 2 * (W *ᵥ x) k) + 4 * c * (x ⬝ᵥ W *ᵥ x) * x k := by
  have h1 := radialJet_swap_left hdg
  have h2 := radialJet_swap_right hdg
  have e : ∀ p q, W p q * dg p q k = (2 * b * x k) * (W p q * (1 : Matrix ι ι ℝ) q k
        * 0 + W p q * (1 : Matrix ι ι ℝ) p q) + (2 * b) * (W p q * x q
        * (1 : Matrix ι ι ℝ) p k) + (2 * b) * (W p q * x p * (1 : Matrix ι ι ℝ) q k)
      + (4 * c * x k) * (x p * (W p q * x q)) := fun p q => by
    rw [h1 p q k, h2 q p k, h1 q k p, h2 k q p, hdg]
    ring
  have hb : ∑ p, ∑ q, W p q * x q * (1 : Matrix ι ι ℝ) p k = (W *ᵥ x) k := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have hc : ∑ p, ∑ q, W p q * x p * (1 : Matrix ι ι ℝ) q k = (W *ᵥ x) k := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact Finset.sum_congr rfl fun p _ => by rw [hW.apply k p]
  have ht : ∑ p, ∑ q, W p q * (1 : Matrix ι ι ℝ) p q = W.trace := by
    simp [Matrix.one_apply, trace]
  have hq : ∑ p, x p * ∑ q, W p q * x q = x ⬝ᵥ W *ᵥ x := rfl
  simp only [e, mul_zero, zero_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.mul_sum (a := 2 * b * x k), Finset.mul_sum (a := 2 * b),
    Finset.mul_sum (a := 4 * c * x k)] at *
  simp only [← Finset.mul_sum, hb, hc, ht, hq]
  ring

private lemma of_radialJet_mulVec {x : ι → ℝ} {b c s : ℝ} {dg : ι → ι → ι → ℝ}
    (hs : x ⬝ᵥ x = s)
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    (j : ι) : of (dg j) *ᵥ x = Pi.single j (2 * b * s) + ((4 * b + 4 * c * s) * x j) • x := by
  funext q
  have e : ∀ p, dg j q p * x p = 2 * b * ((1 : Matrix ι ι ℝ) q p * (x j * x p))
      + 2 * b * (1 : Matrix ι ι ℝ) q j * (x p * x p)
      + 2 * b * ((1 : Matrix ι ι ℝ) p j * (x q * x p)) + (4 * c * x q * x j) * (x p * x p) :=
    fun p => by rw [hdg]; ring
  have hs' : ∑ p, x p * x p = s := hs
  simp only [mulVec, dotProduct, of_apply, e, Finset.sum_add_distrib, ← Finset.mul_sum, hs',
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · ring

private lemma radialMetric_inverse_mulVec {x : ι → ℝ} {a b s A : ℝ} {G : Matrix ι ι ℝ}
    (hs : x ⬝ᵥ x = s) (ha : a ≠ 0) (hA : A ≠ 0) (hAdef : A = a + 2 * b * s)
    (hGdef : G = a⁻¹ • 1 - (2 * b / (a * A)) • vecMulVec x x) : G *ᵥ x = A⁻¹ • x := by
  rw [hGdef, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, hs,
    op_smul_eq_smul, smul_smul, ← sub_smul]
  congr 1
  field_simp
  rw [hAdef]
  ring

private lemma inv_radialMetric {x : ι → ℝ} {a b s A : ℝ} {g G : Matrix ι ι ℝ}
    (hs : x ⬝ᵥ x = s) (ha : a ≠ 0) (hA : A ≠ 0) (hAdef : A = a + 2 * b * s)
    (hg : g = a • 1 + (2 * b) • vecMulVec x x)
    (hGdef : G = a⁻¹ • 1 - (2 * b / (a * A)) • vecMulVec x x) : g⁻¹ = G := by
  have hA' : a + x ⬝ᵥ ((2 * b) • x) = A := by
    rw [dotProduct_smul, hs, hAdef, smul_eq_mul]
  refine inv_eq_right_inv ?_
  have h := smul_one_add_vecMulVec_mul_eq_one ((2 * b) • x) x (mul_inv_cancel₀ ha)
    (mul_inv_cancel₀ (by rwa [hA'] : a + x ⬝ᵥ ((2 * b) • x) ≠ 0))
  rw [hA', smul_vecMulVec, smul_smul, smul_sub, smul_smul] at h
  rw [hg, hGdef]
  convert h using 4
  field_simp

private lemma trace_radialMetric_inverse {x : ι → ℝ} {a b s A : ℝ} {G : Matrix ι ι ℝ}
    (hs : x ⬝ᵥ x = s) (hGdef : G = a⁻¹ • 1 - (2 * b / (a * A)) • vecMulVec x x) :
    G.trace = Fintype.card ι * a⁻¹ - 2 * b / (a * A) * s := by
  rw [hGdef, trace_sub, trace_smul, trace_smul, trace_one, trace_vecMulVec, hs]
  simp [mul_comm]

private lemma trace_radialMetric_inverse_sq {x : ι → ℝ} {a b s A : ℝ} {G : Matrix ι ι ℝ}
    (hs : x ⬝ᵥ x = s) (ha : a ≠ 0) (hA : A ≠ 0) (hAdef : A = a + 2 * b * s)
    (hGdef : G = a⁻¹ • 1 - (2 * b / (a * A)) • vecMulVec x x) (hGs : G.IsSymm)
      (hGx : G *ᵥ x = A⁻¹ • x) :
    (G * G).trace = (Fintype.card ι - 1) * (a⁻¹) ^ 2 + (A⁻¹) ^ 2 := by
  have htG := trace_radialMetric_inverse hs hGdef
  have e : G * G = a⁻¹ • G - (2 * b / (a * A) * A⁻¹) • vecMulVec x x := by
    conv_lhs => arg 1; rw [hGdef]
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, vecMulVec_mul, ← mulVec_transpose,
      hGs.eq, hGx, vecMulVec_smul, smul_smul]
  rw [e, trace_sub, trace_smul, trace_smul, htG, trace_vecMulVec, hs, smul_eq_mul,
    smul_eq_mul]
  field_simp
  rw [hAdef]
  ring

private lemma trace_radialJet_sandwich {x : ι → ℝ} {b c s A : ℝ} {dg : ι → ι → ι → ℝ}
    {G : Matrix ι ι ℝ} (hs : x ⬝ᵥ x = s)
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    (hGs : G.IsSymm) (hGx : G *ᵥ x = A⁻¹ • x)
    (j : ι) :(G * of (dg j) * G).trace
      = (2 * b * ((G * G).trace + 2 * (A⁻¹ * A⁻¹)) + 4 * c * (A⁻¹ * A⁻¹ * s)) * x j := by
  have h1 := radialJet_swap_left hdg
  have h2 := radialJet_swap_right hdg
  have hTs : ∀ j, (of (dg j)).IsSymm := fun j => IsSymm.ext fun p q => h2 j q p
  have hW : ∀ j, (G * of (dg j) * G).IsSymm := fun j => by
    rw [IsSymm, transpose_mul, transpose_mul, hGs.eq, (hTs j).eq, Matrix.mul_assoc]
  have hGG : (G * G) *ᵥ x = (A⁻¹ * A⁻¹) • x := by
    rw [← mulVec_mulVec, hGx, mulVec_smul, hGx, smul_smul]
  have hGGs : (G * G).IsSymm := by rw [IsSymm, transpose_mul, hGs.eq]
  have e : (G * of (dg j) * G).trace = ∑ p, ∑ q, (G * G) p q * dg j p q := by
    rw [trace_mul_cycle, trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [of_apply, h2 j q p]
  rw [e]
  simp only [fun p q => show dg j p q = dg p q j by rw [h1, h2, h1, h2]]
  rw [sum_mul_radialJet hdg hGGs, hGG, dotProduct_smul, hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma radialJet_sandwich_mulVec {x : ι → ℝ} {b c s A : ℝ} {dg : ι → ι → ι → ℝ}
    {G : Matrix ι ι ℝ} (hs : x ⬝ᵥ x = s)
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    (hGs : G.IsSymm) (hGx : G *ᵥ x = A⁻¹ • x)
    (j : ι) :(G * of (dg j) * G) *ᵥ x
      = A⁻¹ • ((2 * b * s) • (fun k => G k j) + ((4 * b + 4 * c * s) * x j * A⁻¹) • x) := by
  have h1 := radialJet_swap_left hdg
  have h2 := radialJet_swap_right hdg
  have hTs : ∀ j, (of (dg j)).IsSymm := fun j => IsSymm.ext fun p q => h2 j q p
  have hW : ∀ j, (G * of (dg j) * G).IsSymm := fun j => by
    rw [IsSymm, transpose_mul, transpose_mul, hGs.eq, (hTs j).eq, Matrix.mul_assoc]
  rw [← mulVec_mulVec, hGx, mulVec_smul, ← mulVec_mulVec, of_radialJet_mulVec hs hdg, mulVec_add,
      mulVec_smul, hGx,
    mulVec_single, smul_smul]
  congr 2
  funext k
  simp [mul_comm]

private lemma dotProduct_radialJet_sandwich {x : ι → ℝ} {b c s A : ℝ} {dg : ι → ι → ι → ℝ}
    {G : Matrix ι ι ℝ} (hs : x ⬝ᵥ x = s)
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    (hGs : G.IsSymm) (hGx : G *ᵥ x = A⁻¹ • x)
    (j : ι) :x ⬝ᵥ (G * of (dg j) * G) *ᵥ x
      = A⁻¹ * A⁻¹ * ((6 * b * s + 4 * c * s ^ 2) * x j) := by
  have h1 := radialJet_swap_left hdg
  have h2 := radialJet_swap_right hdg
  have hTs : ∀ j, (of (dg j)).IsSymm := fun j => IsSymm.ext fun p q => h2 j q p
  have hW : ∀ j, (G * of (dg j) * G).IsSymm := fun j => by
    rw [IsSymm, transpose_mul, transpose_mul, hGs.eq, (hTs j).eq, Matrix.mul_assoc]
  have hxx : ∀ j, ∑ p, ∑ q, vecMulVec x x p q * dg j p q = (6 * b * s + 4 * c * s ^ 2) * x j := by
    intro j
    simp only [fun p q => show dg j p q = dg p q j by rw [h1, h2, h1, h2]]
    rw [sum_mul_radialJet hdg (transpose_vecMulVec x x), trace_vecMulVec, vecMulVec_mulVec, hs,
      op_smul_eq_smul,
      dotProduct_smul, hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [← mulVec_mulVec, hGx, mulVec_smul, dotProduct_smul, dotProduct_mulVec,
    ← mulVec_transpose, transpose_mul, hGs.eq, (hTs j).eq, ← mulVec_mulVec, hGx, mulVec_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hxx j, mul_assoc]
  congr 2
  simp only [dotProduct, mulVec, vecMulVec_apply, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The contraction of `∂g` with itself for a radial Hessian jet. -/
private lemma sum_radialJet_contraction {x : ι → ℝ} {b c s A : ℝ} {dg : ι → ι → ι → ℝ}
    {G : Matrix ι ι ℝ} (hs : x ⬝ᵥ x = s)
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    (hGs : G.IsSymm) (hGx : G *ᵥ x = A⁻¹ • x) :
    ∑ j, ∑ k, G j k * ∑ p, ∑ q, (G * of (dg j) * G) p q * dg k p q
      = (2 * b * (2 * b * ((G * G).trace + 2 * (A⁻¹ * A⁻¹)) + 4 * c * (A⁻¹ * A⁻¹ * s))
          + 4 * c * (A⁻¹ * A⁻¹ * (6 * b * s + 4 * c * s ^ 2))) * (A⁻¹ * s)
        + 4 * b * A⁻¹ * (2 * b * s * (G * G).trace
          + (4 * b + 4 * c * s) * A⁻¹ * (A⁻¹ * s)) := by
  have h1 := radialJet_swap_left hdg
  have h2 := radialJet_swap_right hdg
  have hTs : ∀ j, (of (dg j)).IsSymm := fun j => IsSymm.ext fun p q => h2 j q p
  have hW : ∀ j, (G * of (dg j) * G).IsSymm := fun j => by
    rw [IsSymm, transpose_mul, transpose_mul, hGs.eq, (hTs j).eq, Matrix.mul_assoc]
  have hC : ∀ j k, ∑ p, ∑ q, (G * of (dg j) * G) p q * dg k p q
      = 2 * b * ((G * of (dg j) * G).trace * x k + 2 * ((G * of (dg j) * G) *ᵥ x) k)
        + 4 * c * (x ⬝ᵥ (G * of (dg j) * G) *ᵥ x) * x k := by
    intro j k
    simp only [fun p q => show dg k p q = dg p q k by rw [h1, h2, h1, h2]]
    exact sum_mul_radialJet hdg (hW j) k
  have hGxx : ∑ j, ∑ k, G j k * (x j * x k) = A⁻¹ * s := by
    have e : ∑ j, ∑ k, G j k * (x j * x k) = x ⬝ᵥ G *ᵥ x := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, hGx, dotProduct_smul, hs, smul_eq_mul]
  have hGG2 : ∑ j, ∑ k, G j k * G k j = (G * G).trace := by
    simp only [trace, diag_apply, Matrix.mul_apply]
  have htr := trace_radialJet_sandwich hs hdg hGs hGx
  have hWx := radialJet_sandwich_mulVec hs hdg hGs hGx
  have hxWx := dotProduct_radialJet_sandwich hs hdg hGs hGx
  have key : ∀ j k, G j k * ∑ p, ∑ q, (G * of (dg j) * G) p q * dg k p q
      = (2 * b * (2 * b * ((G * G).trace + 2 * (A⁻¹ * A⁻¹)) + 4 * c * (A⁻¹ * A⁻¹ * s))
          + 4 * c * (A⁻¹ * A⁻¹ * (6 * b * s + 4 * c * s ^ 2))) * (G j k * (x j * x k))
        + 4 * b * A⁻¹ * (2 * b * s * (G j k * G k j)
          + (4 * b + 4 * c * s) * A⁻¹ * (G j k * (x j * x k))) := by
    intro j k
    rw [hC, htr, hxWx, hWx]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hGxx, hGG2]

/-- **Scalar curvature of a radial Hessian jet**: `g = a I + 2 b x xᵀ` with first derivatives
`∂ₖ g_ij = 2 b (δ_ij x_k + δ_ik x_j + δ_jk x_i) + 4 c x_i x_j x_k`, and any totally symmetric
second derivatives. -/
theorem scalarCurvatureOfJet_radial {x : ι → ℝ} {a b c s : ℝ} (hs : x ⬝ᵥ x = s) (ha : a ≠ 0)
    (hA : a + 2 * b * s ≠ 0) {g : Matrix ι ι ℝ} {dg : ι → ι → ι → ℝ}
    {ddg : ι → ι → ι → ι → ℝ} (hg : g = a • 1 + (2 * b) • vecMulVec x x)
    (hdg : ∀ k i j, dg k i j = 2 * b * ((1 : Matrix ι ι ℝ) i j * x k
      + (1 : Matrix ι ι ℝ) i k * x j + (1 : Matrix ι ι ℝ) j k * x i) + 4 * c * (x i * x j * x k))
    (h3 : ∀ a b i j, ddg a b i j = ddg b a i j) (h4 : ∀ a b i j, ddg a b i j = ddg a i b j)
    (h5 : ∀ a b i j, ddg a b i j = ddg a b j i) :
    scalarCurvatureOfJet g dg ddg = -((Fintype.card ι - 1) * b * s *
        ((Fintype.card ι + 2) * a * b + 2 * (Fintype.card ι - 4) * b ^ 2 * s + 4 * a * c * s)) /
      (a ^ 2 * (a + 2 * b * s) ^ 2) := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = a + 2 * b * s := ⟨_, rfl⟩
  rw [← hAdef] at hA ⊢
  obtain ⟨G, hGdef⟩ : ∃ G : Matrix ι ι ℝ, G = a⁻¹ • 1 - (2 * b / (a * A)) • vecMulVec x x :=
    ⟨_, rfl⟩
  have h1 := radialJet_swap_left hdg
  have h2 := radialJet_swap_right hdg
  have hgs : g.IsSymm := by
    rw [hg]
    exact (isSymm_one.smul _).add (IsSymm.smul (transpose_vecMulVec x x) _)
  have hGs : G.IsSymm := by
    rw [hGdef]
    exact (isSymm_one.smul _).sub (IsSymm.smul (transpose_vecMulVec x x) _)
  have hGx := radialMetric_inverse_mulVec hs ha hA hAdef hGdef
  have hgG := inv_radialMetric hs ha hA hAdef hg hGdef
  have ht : ∀ q, (2 * b * (G.trace + 2 * A⁻¹) + 4 * c * (A⁻¹ * s)) * x q
      = ∑ i, ∑ p, g⁻¹ i p * dg i p q := by
    intro q
    rw [hgG, sum_mul_radialJet hdg hGs, hGx, dotProduct_smul, hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [scalarCurvatureOfJet_of_symmetric hgs h1 h2 h3 h4 h5 ht, hgG]
  have hGxx : ∑ j, ∑ k, G j k * (x j * x k) = A⁻¹ * s := by
    have e : ∑ j, ∑ k, G j k * (x j * x k) = x ⬝ᵥ G *ᵥ x := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, hGx, dotProduct_smul, hs, smul_eq_mul]
  have hsecond : ∑ q, ∑ r, G q r * ((2 * b * (G.trace + 2 * A⁻¹) + 4 * c * (A⁻¹ * s)) * x q)
        * ((2 * b * (G.trace + 2 * A⁻¹) + 4 * c * (A⁻¹ * s)) * x r)
      = (2 * b * (G.trace + 2 * A⁻¹) + 4 * c * (A⁻¹ * s)) ^ 2 * (A⁻¹ * s) := by
    rw [← hGxx]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  rw [sum_radialJet_contraction hs hdg hGs hGx, hsecond, trace_radialMetric_inverse hs hGdef,
    trace_radialMetric_inverse_sq hs ha hA hAdef hGdef hGs hGx]
  field_simp
  rw [hAdef]
  ring

end TauCeti.Manifold

namespace TauCeti

open _root_.TauCeti.Manifold

variable {n : ℕ}

private lemma fderiv_radialMetric {n : ℕ} {F F1 F2 : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (h0 : HasDerivAt F (F1 (‖y‖ ^ 2)) (‖y‖ ^ 2))
    (h1 : HasDerivAt F1 (F2 (‖y‖ ^ 2)) (‖y‖ ^ 2)) (k i j : Fin n) :
    let δ : Matrix (Fin n) (Fin n) ℝ := 1
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
        F (‖z‖ ^ 2) * δ i j + 2 * F1 (‖z‖ ^ 2) * z i * z j) y (EuclideanSpace.single k 1)
      = 2 * F1 (‖y‖ ^ 2) * (δ i j * y k + δ i k * y j + δ j k * y i)
        + 4 * F2 (‖y‖ ^ 2) * (y i * y j * y k) := by
  intro δ
  have hp : ∀ i : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hn : HasFDerivAt (fun z => ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hin : ∀ k : Fin n, inner ℝ y (EuclideanSpace.single k (1 : ℝ)) = y k :=
    fun k => by simp [EuclideanSpace.inner_single_right]
  have hδ : ∀ i j, δ j i = δ i j := isSymm_one.apply
  have hite : ∀ (i k : Fin n) (r : ℝ), (if i = k then r else 0) = δ i k * r := fun i k r => by
    simp [δ, Matrix.one_apply]
  have h := ((h0.comp_hasFDerivAt y hn).mul_const (δ i j)).add
    ((((h1.comp_hasFDerivAt y hn).const_mul 2).mul (hp i)).mul (hp j))
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  simp [hin, hite, hδ]
  ring

private lemma fderiv_radialMetricDeriv {n : ℕ} {F1 F2 : ℝ → ℝ} {F3 : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF1 : HasDerivAt F1 (F2 (‖x‖ ^ 2)) (‖x‖ ^ 2))
    (hF2 : HasDerivAt F2 F3 (‖x‖ ^ 2)) (m k i j : Fin n) :
    let δ : Matrix (Fin n) (Fin n) ℝ := 1
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) =>
        2 * F1 (‖y‖ ^ 2) * (δ i j * y k + δ i k * y j + δ j k * y i)
          + 4 * F2 (‖y‖ ^ 2) * (y i * y j * y k)) x (EuclideanSpace.single m 1)
      = 4 * F2 (‖x‖ ^ 2) * x m * (δ i j * x k + δ i k * x j + δ j k * x i)
        + 2 * F1 (‖x‖ ^ 2) * (δ i j * δ k m + δ i k * δ j m + δ j k * δ i m)
        + 8 * F3 * x m * (x i * x j * x k)
        + 4 * F2 (‖x‖ ^ 2) * (δ i m * x j * x k + δ j m * x i * x k + δ k m * x i * x j) := by
  intro δ
  have hp : ∀ i : Fin n,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hn : HasFDerivAt (fun z => ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hin : ∀ k : Fin n, inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k :=
    fun k => by simp [EuclideanSpace.inner_single_right]
  have hite : ∀ (i k : Fin n) (r : ℝ), (if i = k then r else 0) = δ i k * r := fun i k r => by
    simp [δ, Matrix.one_apply]
  have h1 := (hF1.comp_hasFDerivAt x hn).const_mul 2
  have h2 := (hF2.comp_hasFDerivAt x hn).const_mul 4
  have h := (h1.mul ((((hp k).const_mul (δ i j)).add ((hp j).const_mul (δ i k))).add
    ((hp i).const_mul (δ j k)))).add (h2.mul (((hp i).mul (hp j)).mul (hp k)))
  refine (DFunLike.congr_fun h.fderiv _).trans ?_
  simp [hin, hite]
  ring

/-- **Scalar curvature of the radial Hessian metric** `F(‖x‖²) δ + 2 F'(‖x‖²) x xᵀ` on `ℝⁿ`,
with `F' = F1`, `F'' = F2`. -/
theorem coordinateScalarCurvature_radialHessian {F F1 F2 : ℝ → ℝ} {F3 : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt F (F1 t) t)
    (hF1 : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt F1 (F2 t) t) (hF2 : HasDerivAt F2 F3 (‖x‖ ^ 2))
    (ha : F (‖x‖ ^ 2) ≠ 0) (hA : F (‖x‖ ^ 2) + 2 * F1 (‖x‖ ^ 2) * ‖x‖ ^ 2 ≠ 0) :
    coordinateScalarCurvature (fun y i j => F (‖y‖ ^ 2) * (1 : Matrix (Fin n) (Fin n) ℝ) i j
        + 2 * F1 (‖y‖ ^ 2) * y i * y j) x
      = -((n - 1) * F1 (‖x‖ ^ 2) * ‖x‖ ^ 2 * ((n + 2) * F (‖x‖ ^ 2) * F1 (‖x‖ ^ 2)
          + 2 * (n - 4) * F1 (‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2
          + 4 * F (‖x‖ ^ 2) * F2 (‖x‖ ^ 2) * ‖x‖ ^ 2)) /
        (F (‖x‖ ^ 2) ^ 2 * (F (‖x‖ ^ 2) + 2 * F1 (‖x‖ ^ 2) * ‖x‖ ^ 2) ^ 2) := by
  set δ : Matrix (Fin n) (Fin n) ℝ := 1 with hδdef
  have hδ : ∀ i j, δ j i = δ i j := isSymm_one.apply
  let T : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → Fin n → ℝ := fun y k i j =>
    2 * F1 (‖y‖ ^ 2) * (δ i j * y k + δ i k * y j + δ j k * y i)
      + 4 * F2 (‖y‖ ^ 2) * (y i * y j * y k)
  have hT : ∀ k i j, ∀ᶠ y in 𝓝 x, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
      F (‖z‖ ^ 2) * δ i j + 2 * F1 (‖z‖ ^ 2) * z i * z j) y (EuclideanSpace.single k 1)
        = T y k i j := by
    intro k i j
    have hc : Tendsto (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) (𝓝 x) (𝓝 (‖x‖ ^ 2)) :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.continuousAt
    filter_upwards [hc.eventually hF, hc.eventually hF1] with y h0 h1
    exact fderiv_radialMetric h0 h1 k i j
  let U : Fin n → Fin n → Fin n → Fin n → ℝ := fun m k i j =>
    4 * F2 (‖x‖ ^ 2) * x m * (δ i j * x k + δ i k * x j + δ j k * x i)
      + 2 * F1 (‖x‖ ^ 2) * (δ i j * δ k m + δ i k * δ j m + δ j k * δ i m)
      + 8 * F3 * x m * (x i * x j * x k)
      + 4 * F2 (‖x‖ ^ 2) * (δ i m * x j * x k + δ j m * x i * x k + δ k m * x i * x j)
  have hU : ∀ m k i j, fderiv ℝ (fun y => T y k i j) x (EuclideanSpace.single m 1) = U m k i j :=
    fun m k i j => fderiv_radialMetricDeriv hF1.self_of_nhds hF2 m k i j
  have hsq : (fun i => x i) ⬝ᵥ (fun i => x i) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hdd : ∀ m k i j, fderiv ℝ (fun y => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) =>
      F (‖z‖ ^ 2) * δ i j + 2 * F1 (‖z‖ ^ 2) * z i * z j) y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single m 1) = U m k i j := fun m k i j => by
    rw [Filter.EventuallyEq.fderiv_eq (hT k i j), hU]
  rw [coordinateScalarCurvature_def]
  simp only [hdd, fun k i j => (hT k i j).self_of_nhds]
  rw [scalarCurvatureOfJet_radial (x := fun i => x i) (a := F (‖x‖ ^ 2)) (b := F1 (‖x‖ ^ 2))
    (c := F2 (‖x‖ ^ 2)) hsq ha hA ?_ (fun _ _ _ => rfl) ?_ ?_ ?_]
  · rw [Fintype.card_fin]
  · ext i j
    simp only [of_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      ← hδdef]
    ring
  all_goals
    intro a b i j
    simp only [U, hδ]
    ring

/-- **Scalar curvature of the metric `e^Ω (δ + 2 Ω' x xᵀ)`**, Eq. (J.112) of Zavatone-Veth with
the factor `3` removed. -/
theorem coordinateScalarCurvature_radialHessian_exp {Ω Ω1 Ω2 : ℝ → ℝ} {Ω3 : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩ : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt Ω (Ω1 t) t)
    (hΩ1 : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt Ω1 (Ω2 t) t) (hΩ2 : HasDerivAt Ω2 Ω3 (‖x‖ ^ 2))
    (hA : 1 + 2 * ‖x‖ ^ 2 * Ω1 (‖x‖ ^ 2) ≠ 0) :
    coordinateScalarCurvature (fun y i j => exp (Ω (‖y‖ ^ 2))
        * ((1 : Matrix (Fin n) (Fin n) ℝ) i j + 2 * Ω1 (‖y‖ ^ 2) * y i * y j)) x
      = -((n - 1) * exp (-Ω (‖x‖ ^ 2)) * Ω1 (‖x‖ ^ 2) * ‖x‖ ^ 2
          * ((n + 2) * Ω1 (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2
              * ((n - 2) * Ω1 (‖x‖ ^ 2) ^ 2 + 2 * Ω2 (‖x‖ ^ 2)))) /
        (1 + 2 * ‖x‖ ^ 2 * Ω1 (‖x‖ ^ 2)) ^ 2 := by
  have hF : ∀ᶠ t in 𝓝 (‖x‖ ^ 2),
      HasDerivAt (fun u => exp (Ω u)) (exp (Ω t) * Ω1 t) t := hΩ.mono fun t ht => ht.exp
  have hF1 : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt (fun u => exp (Ω u) * Ω1 u)
      (exp (Ω t) * Ω1 t * Ω1 t + exp (Ω t) * Ω2 t) t :=
    (hΩ.and hΩ1).mono fun t ht => ht.1.exp.mul ht.2
  have hF2 := ((hF1.self_of_nhds.mul hΩ1.self_of_nhds).add
    (hΩ.self_of_nhds.exp.mul hΩ2))
  have hA' : exp (Ω (‖x‖ ^ 2)) + 2 * (exp (Ω (‖x‖ ^ 2)) * Ω1 (‖x‖ ^ 2)) * ‖x‖ ^ 2 ≠ 0 := by
    have : exp (Ω (‖x‖ ^ 2)) * (1 + 2 * ‖x‖ ^ 2 * Ω1 (‖x‖ ^ 2)) ≠ 0 :=
      mul_ne_zero (exp_ne_zero _) hA
    exact fun h => this (by linear_combination h)
  have h := coordinateScalarCurvature_radialHessian (n := n) hF hF1 hF2 (exp_ne_zero _) hA'
  have e : (fun (y : EuclideanSpace ℝ (Fin n)) i j => exp (Ω (‖y‖ ^ 2))
        * ((1 : Matrix (Fin n) (Fin n) ℝ) i j + 2 * Ω1 (‖y‖ ^ 2) * y i * y j))
      = fun y i j => exp (Ω (‖y‖ ^ 2)) * (1 : Matrix (Fin n) (Fin n) ℝ) i j
        + 2 * (exp (Ω (‖y‖ ^ 2)) * Ω1 (‖y‖ ^ 2)) * y i * y j := by
    funext y i j
    ring
  rw [e, h, exp_neg]
  have := exp_ne_zero (Ω (‖x‖ ^ 2))
  field_simp
  ring

/-- **Scalar curvature of the infinite-width metric of the error-function network**, Eq. (J.117)
of Zavatone-Veth with the factor `3` removed. Here `σ²` and `ζ²` are the variances of the weight
and bias priors. -/
theorem coordinateScalarCurvature_radialHessian_erf {σ ζ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordinateScalarCurvature (fun y i j =>
        exp (-(1 / 2) * log (1 + 2 * (σ ^ 2 * ‖y‖ ^ 2 + ζ ^ 2)) + log (2 * σ ^ 2 / π))
        * ((1 : Matrix (Fin n) (Fin n) ℝ) i j
          + 2 * (-σ ^ 2 / (1 + 2 * (σ ^ 2 * ‖y‖ ^ 2 + ζ ^ 2))) * y i * y j)) x
      = -(π * (n - 1) * (n + 2) * σ ^ 2 * ‖x‖ ^ 2) /
        (2 * (2 * ζ ^ 2 + 1) * √(1 + 2 * (σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2))) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ t, D t = 1 + 2 * (σ ^ 2 * t + ζ ^ 2) := ⟨_, fun _ => rfl⟩
  have hD0 : 0 < D (‖x‖ ^ 2) := by rw [hD]; positivity
  have hDd : ∀ t, HasDerivAt D (2 * σ ^ 2) t := fun t => by
    rw [funext hD]
    simpa using (((hasDerivAt_id t).const_mul (σ ^ 2)).add_const (ζ ^ 2)).const_mul 2
      |>.const_add 1
  have hev : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), D t ≠ 0 :=
    (hDd _).continuousAt.eventually_ne hD0.ne'
  have hΩ : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt
      (fun u => -(1 / 2) * log (D u) + log (2 * σ ^ 2 / π)) (-σ ^ 2 / D t) t :=
    hev.mono fun t ht => by
      refine ((((hDd t).log ht).const_mul (-(1 / 2))).add_const _).congr_deriv ?_
      field_simp
  have hΩ1 : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt (fun u => -σ ^ 2 / D u)
      (2 * σ ^ 4 / D t ^ 2) t := hev.mono fun t ht => by
    refine ((hasDerivAt_const t (-σ ^ 2)).div (hDd t) ht).congr_deriv ?_
    ring
  have hΩ2 := (hasDerivAt_const (‖x‖ ^ 2) (2 * σ ^ 4)).div ((hDd (‖x‖ ^ 2)).pow 2)
    (pow_ne_zero 2 hD0.ne')
  have hz : 0 < 1 + 2 * ζ ^ 2 := by positivity
  have hA : 1 + 2 * ‖x‖ ^ 2 * (-σ ^ 2 / D (‖x‖ ^ 2)) = (1 + 2 * ζ ^ 2) / D (‖x‖ ^ 2) := by
    rw [eq_div_iff hD0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hD0.ne', hD]
    ring
  have h := coordinateScalarCurvature_radialHessian_exp (n := n) hΩ hΩ1 hΩ2
    (by rw [hA]; exact (div_pos hz hD0).ne')
  have hE : exp (-(-(1 / 2) * log (D (‖x‖ ^ 2)) + log (2 * σ ^ 2 / π)))
      = √(D (‖x‖ ^ 2)) * π / (2 * σ ^ 2) := by
    have hc : 0 < 2 * σ ^ 2 / π := by positivity
    rw [neg_add, exp_add, exp_neg (log _), exp_log hc, sqrt_eq_rpow,
      rpow_def_of_pos hD0, inv_div, mul_div_assoc]
    ring_nf
  simp only [← hD]
  rw [h, hA, hE]
  have hs : √(D (‖x‖ ^ 2)) ^ 2 = D (‖x‖ ^ 2) := sq_sqrt hD0.le
  have hs0 : √(D (‖x‖ ^ 2)) ≠ 0 := (sqrt_pos.2 hD0).ne'
  have hDx : D (‖x‖ ^ 2) = 1 + 2 * (σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2) := hD _
  have hz' : 1 + ζ ^ 2 * 2 ≠ 0 := by positivity
  have hz'' : 2 * ζ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  rw [hs, hDx]
  ring

/-- **Scalar curvature of the infinite-width metric of a monomial network**, Eq. (J.135) of
Zavatone-Veth with the factor `3` removed, for any real degree `q > 1/2`. -/
theorem coordinateScalarCurvature_radialHessian_monomial {σ ζ q : ℝ} (hσ : σ ≠ 0)
    (hq : 1 / 2 < q) (x : EuclideanSpace ℝ (Fin n)) (hx : 0 < σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2) :
    coordinateScalarCurvature (fun y i j =>
        exp (log (σ ^ 2 * q ^ 2 / (2 * q - 1)) + (q - 1) * log (σ ^ 2 * ‖y‖ ^ 2 + ζ ^ 2))
        * ((1 : Matrix (Fin n) (Fin n) ℝ) i j
          + 2 * ((q - 1) * σ ^ 2 / (σ ^ 2 * ‖y‖ ^ 2 + ζ ^ 2)) * y i * y j)) x
      = -((n - 1) * (q - 1) ^ 2 * (2 * q - 1) * σ ^ 2 * ‖x‖ ^ 2
          * ((n + 2) * ζ ^ 2 + (n - 2) * (2 * q - 1) * σ ^ 2 * ‖x‖ ^ 2)) /
        (q ^ 2 * (σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2) ^ q
          * ((2 * q - 1) * σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ t, u t = σ ^ 2 * t + ζ ^ 2 := ⟨_, fun _ => rfl⟩
  have hu0 : 0 < u (‖x‖ ^ 2) := by rwa [hu]
  have hud : ∀ t, HasDerivAt u (σ ^ 2) t := fun t => by
    rw [funext hu]
    simpa using ((hasDerivAt_id t).const_mul (σ ^ 2)).add_const (ζ ^ 2)
  have hev : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), u t ≠ 0 := (hud _).continuousAt.eventually_ne hu0.ne'
  have hq1 : 0 < 2 * q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hΩ : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt
      (fun v => log (σ ^ 2 * q ^ 2 / (2 * q - 1)) + (q - 1) * log (u v))
      ((q - 1) * σ ^ 2 / u t) t := hev.mono fun t ht => by
    refine ((((hud t).log ht).const_mul (q - 1)).const_add _).congr_deriv ?_
    ring
  have hΩ1 : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), HasDerivAt (fun v => (q - 1) * σ ^ 2 / u v)
      (-((q - 1) * σ ^ 4) / u t ^ 2) t := hev.mono fun t ht => by
    refine ((hasDerivAt_const t ((q - 1) * σ ^ 2)).div (hud t) ht).congr_deriv ?_
    ring
  have hΩ2 := (hasDerivAt_const (‖x‖ ^ 2) (-((q - 1) * σ ^ 4))).div ((hud (‖x‖ ^ 2)).pow 2)
    (pow_ne_zero 2 hu0.ne')
  have hw : 0 < (2 * q - 1) * σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2 := by
    rcases (sq_nonneg ‖x‖).eq_or_lt with h | h
    · rw [← h] at hx ⊢
      simpa using hx
    · have : 0 < (2 * q - 1) * σ ^ 2 * ‖x‖ ^ 2 := by positivity
      positivity
  have hA : 1 + 2 * ‖x‖ ^ 2 * ((q - 1) * σ ^ 2 / u (‖x‖ ^ 2))
      = ((2 * q - 1) * σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2) / u (‖x‖ ^ 2) := by
    rw [eq_div_iff hu0.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hu0.ne', hu]
    ring
  have h := coordinateScalarCurvature_radialHessian_exp (n := n) hΩ hΩ1 hΩ2
    (by rw [hA]; exact (div_pos hw hu0).ne')
  have hc : 0 < σ ^ 2 * q ^ 2 / (2 * q - 1) := by positivity
  have hE : exp (-(log (σ ^ 2 * q ^ 2 / (2 * q - 1)) + (q - 1) * log (u (‖x‖ ^ 2))))
      = (2 * q - 1) / (σ ^ 2 * q ^ 2) * (u (‖x‖ ^ 2) / u (‖x‖ ^ 2) ^ q) := by
    rw [neg_add, exp_add, exp_neg (log _), exp_log hc, inv_div, mul_comm (q - 1), exp_neg,
      ← rpow_def_of_pos hu0, rpow_sub hu0, rpow_one, inv_div]
  simp only [← hu]
  rw [h, hA, hE]
  have hux : u (‖x‖ ^ 2) = σ ^ 2 * ‖x‖ ^ 2 + ζ ^ 2 := hu _
  have hpow : u (‖x‖ ^ 2) ^ q ≠ 0 := (rpow_pos_of_pos hu0 q).ne'
  have := hw.ne'
  have := hu0.ne'
  field_simp
  rw [hux]
  ring

end TauCeti
