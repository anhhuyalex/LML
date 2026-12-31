/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.SampleMeanWeight
import LeanMachineLearning.Optimization.Renormalization.Quartic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The average hidden kernel of a depth two linear network

The hidden units of a depth two linear network are i.i.d. centred Gaussian vectors `z` on the
training set, with covariance `S = σ₁² G_xx`, so the hidden kernel is the sample mean of `z zᵀ`.
The posterior reweights it by the Gaussian likelihood of `m` outputs. The leading correction of its
mean is `m S Ψ S / n`, with `Γ = S + c`, `Ψ = Γ⁻¹ Q Γ⁻¹ - Γ⁻¹`.

J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), Eq. (D.176) at depth two, from the general expansion (D.262); the case follows
Zavatone-Veth, Canatar, Ruben and Pehlevan, *Asymptotics of representation learning in finite
Bayesian neural networks* (2021). There `c = 1 / (β σ₂²)` and `Q = G_yy / σ₂²`. The `S` need not
be invertible.

## Main results

* `NeuralNetwork.DeepLinear.tendsto_mul_depthTwo_kernel_sub`
-/

public section

open Finpartition (wick_four wick_pair)
open MeasureTheory ProbabilityTheory Filter Matrix Renormalization
open scoped Topology

namespace NeuralNetwork.DeepLinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

private lemma memLp_coord_mul_coord (i j : ι) :
    MemLp (fun z : EuclideanSpace ℝ ι => z i * z j) 4 (multivariateGaussian 0 S) := by
  have h : ∀ k : ι, MemLp (fun z : EuclideanSpace ℝ ι => z k) 8 (multivariateGaussian 0 S) :=
    fun k => IsGaussian.memLp_dual (multivariateGaussian 0 S) (EuclideanSpace.proj k) 8 (by simp)
  have : ENNReal.HolderTriple 8 8 4 := by
    simpa only [show (2 : ENNReal) * 4 = 8 by norm_num] using ENNReal.holderTriple_two_mul 4
  exact (h i).fun_mul (h j) (r := 4)

private lemma integral_coord_mul_coord (hS : S.PosSemidef) (i j : ι) :
    ∫ z, z i * z j ∂multivariateGaussian 0 S = S i j := by
  have hsym : ∀ r s : ι, S r s = S s r := fun r s => by simpa using hS.isHermitian.apply s r
  have h := Renormalization.EvenCoupling.integral_coordinateMonomial_eq_wick S hS ![i, j]
  simp only [Renormalization.coordinateMonomial, Fin.prod_univ_two, cons_val_zero,
    cons_val_one] at h
  rw [h, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    wick_pair _ (fun r s => hsym _ _) (by decide)]
  rfl

private lemma covariance_coord_mul_coord (hS : S.PosSemidef) (i j k l : ι) :
    cov[fun z => z i * z j, fun z => z k * z l; multivariateGaussian 0 S]
      = S i k * S j l + S i l * S j k := by
  have hsym : ∀ r s : ι, S r s = S s r := fun r s => by simpa using hS.isHermitian.apply s r
  have h4 : ∫ z, (z i * z j) * (z k * z l) ∂multivariateGaussian 0 S
      = S i j * S k l + S i k * S j l + S i l * S j k := by
    have h := Renormalization.EvenCoupling.integral_coordinateMonomial_eq_wick S hS ![i, j, k, l]
    have hz : ∀ z : EuclideanSpace ℝ ι,
        Renormalization.coordinateMonomial ![i, j, k, l] z = (z i * z j) * (z k * z l)
          := fun z => by
      simp [Renormalization.coordinateMonomial, Fin.prod_univ_four, mul_assoc]
    simp only [hz] at h
    rw [h, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide,
      wick_four _ (fun r s => hsym _ _) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    rfl
  rw [covariance_eq_sub ((memLp_coord_mul_coord i j).mono_exponent (by norm_num))
    ((memLp_coord_mul_coord k l).mono_exponent (by norm_num))]
  simp only [Pi.mul_apply, h4, integral_coord_mul_coord hS]
  ring

private lemma covariance_trace_mul_vecMulVec (hS : S.PosSemidef) {Ψ : Matrix ι ι ℝ}
    (hΨ : Ψ.IsSymm) (a b : ι) :
    cov[fun z : EuclideanSpace ℝ ι => (Ψ * vecMulVec z z).trace, fun z => z a * z b;
        multivariateGaussian 0 S] = 2 * (S * Ψ * S) a b := by
  have hsym : ∀ r s : ι, S r s = S s r := fun r s => by simpa using hS.isHermitian.apply s r
  have h2 : ∀ k l : ι, MemLp (fun z : EuclideanSpace ℝ ι => z k * z l) 2
      (multivariateGaussian 0 S) := fun k l => (memLp_coord_mul_coord k l).mono_exponent
    (by norm_num)
  have htr : (fun z : EuclideanSpace ℝ ι => (Ψ * vecMulVec z z).trace)
      = fun z => ∑ k, ∑ l, Ψ k l * (z l * z k) := by
    funext z
    simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply]
  have hmat : (S * Ψ * S) a b = ∑ k, ∑ l, Ψ k l * (S a k * S l b) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hswap : ∑ k, ∑ l, Ψ k l * (S a l * S k b) = ∑ k, ∑ l, Ψ k l * (S a k * S l b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hΨ.apply]
  rw [htr, covariance_fun_sum_left
    (fun k => memLp_finsetSum Finset.univ fun l _ => (h2 l k).const_mul (Ψ k l)) (h2 a b)]
  simp only [fun k => covariance_fun_sum_left (μ := multivariateGaussian 0 S)
    (fun l => (h2 l k).const_mul (Ψ k l)) (h2 a b), covariance_const_mul_left,
    covariance_coord_mul_coord hS]
  have hterm : ∀ k l : ι, Ψ k l * (S l a * S k b + S l b * S k a)
      = Ψ k l * (S a l * S k b) + Ψ k l * (S a k * S l b) := fun k l => by
    rw [hsym l a, hsym l b, hsym k a, hsym k b]; ring
  simp only [hterm, Finset.sum_add_distrib]
  rw [hswap, hmat, two_mul]

/-- **The average hidden kernel of a depth two linear network**, Eq. (D.176) at `ℓ = 1`, `d = 2`:
with `n` hidden units and `m` outputs, `n (⟨K⟩ - S) → m S Ψ S`. -/
theorem tendsto_mul_depthTwo_kernel_sub (hS : S.PosSemidef) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {c : ℝ} (hc : 0 < c) (m : ℕ) (a b : ι) :
    let h : Matrix ι ι ℝ → ℝ := fun K =>
      Real.exp (m / 2 * (-Real.log (K + c • 1).det - ((K + c • 1)⁻¹ * Q).trace))
    let Ψ := (S + c • 1)⁻¹ * Q * (S + c • 1)⁻¹ - (S + c • 1)⁻¹
    Tendsto (fun n : ℕ => (n : ℝ) *
        ((∫ y : Fin n → EuclideanSpace ℝ ι, ((n : ℝ)⁻¹ * ∑ i, y i a * y i b)
              * h ((n : ℝ)⁻¹ • ∑ i, vecMulVec (y i) (y i))
              ∂Measure.pi fun _ => multivariateGaussian 0 S)
            / (∫ y : Fin n → EuclideanSpace ℝ ι, h ((n : ℝ)⁻¹ • ∑ i, vecMulVec (y i) (y i))
              ∂Measure.pi fun _ => multivariateGaussian 0 S)
          - S a b)) atTop
      (𝓝 (m * (S * Ψ * S) a b)) := by
  intro h Ψ
  have hA : ∀ i j : ι, MemLp (fun z : EuclideanSpace ℝ ι => vecMulVec z z i j) 4
      (multivariateGaussian 0 S) := fun i j => by
    simpa [vecMulVec_apply] using memLp_coord_mul_coord i j
  have hA0 : ∀ᵐ z : EuclideanSpace ℝ ι ∂multivariateGaussian 0 S, (vecMulVec (⇑z) ⇑z).PosSemidef :=
    .of_forall fun z => by simpa using posSemidef_vecMulVec_self_star (R := ℝ) (⇑z)
  have key := tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub
    (ν := multivariateGaussian 0 S) (A := fun z : EuclideanSpace ℝ ι => vecMulVec (⇑z) ⇑z)
    (B := fun z : EuclideanSpace ℝ ι => z a * z b) hA ((memLp_coord_mul_coord a
      b).mono_exponent (by norm_num)) hA0 m Q
    hc
  have hmean : (Matrix.of fun i j : ι => ∫ z : EuclideanSpace ℝ ι, vecMulVec (⇑z) (⇑z) i j
      ∂multivariateGaussian 0 S) = S := by
    ext i j
    simpa [vecMulVec_apply] using integral_coord_mul_coord hS i j
  have hinv : ((S + c • 1)⁻¹).IsSymm := by
    have hSt : Sᵀ = S := by simpa using hS.isHermitian.eq
    rw [IsSymm, transpose_nonsing_inv, transpose_add, transpose_smul, transpose_one, hSt]
  have hΨ : Ψ.IsSymm := by
    refine IsSymm.sub ?_ hinv
    rw [IsSymm, transpose_mul, transpose_mul, hinv.eq, hQ.eq, Matrix.mul_assoc]
  dsimp only at key
  rw [hmean, integral_coord_mul_coord hS, covariance_trace_mul_vecMulVec hS hΨ] at key
  rwa [← mul_assoc, div_mul_cancel₀ _ two_ne_zero] at key

end NeuralNetwork.DeepLinear
