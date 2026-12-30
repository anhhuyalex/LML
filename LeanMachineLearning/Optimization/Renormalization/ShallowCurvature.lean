/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Geometry.Manifold.RankOneSumCurvature
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ScalarCurvature

/-!
# The curvature of the feature map of a shallow network with two inputs

The pullback metric of the feature map of a shallow network has the entries
`g y i j = s ∑ m, φ1 (w m ⬝ᵥ y + b m) ^ 2 w m i w m j`, with `s` the inverse width. Eq. (16.10) of
J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), gives its scalar curvature with the coefficient `-3 / N³`; the coefficient is `-1 / N³`.

## Main results

* `TauCeti.det_sq_mul_coordinateScalarCurvature_shallowMetric`: (16.10), corrected.
* `TauCeti.det_sq_mul_coordinateScalarCurvature_shallowMetric_three`: (J.35), corrected.
-/

@[expose] public section

open Matrix

namespace TauCeti

section Shallow

variable {κ : Type*} [Fintype κ] (w : κ → Fin 2 → ℝ) (b : κ → ℝ) (s : ℝ) {φ1 φ2 φ3 : ℝ → ℝ}

private lemma hasFDerivAt_preactivation (v : Fin 2 → ℝ) (b : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y => v ⬝ᵥ y.ofLp + b) (innerSL ℝ (WithLp.toLp 2 v)) y := by
  have h : (fun y : EuclideanSpace ℝ (Fin 2) => v ⬝ᵥ y.ofLp)
      = innerSL ℝ (WithLp.toLp 2 v) := by
    ext z
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact (h ▸ (innerSL ℝ (WithLp.toLp 2 v)).hasFDerivAt).add_const b

private lemma innerSL_toLp_single (v : Fin 2 → ℝ) (k : Fin 2) :
    innerSL ℝ (WithLp.toLp 2 v) (EuclideanSpace.single k 1) = v k := by
  simp [EuclideanSpace.inner_single_right]

private lemma fderiv_shallowMetric (h1 : ∀ z, HasDerivAt φ1 (φ2 z) z)
    (y : EuclideanSpace ℝ (Fin 2)) (k i j : Fin 2) :
    fderiv ℝ (fun y => s * ∑ m, φ1 (w m ⬝ᵥ y.ofLp + b m) ^ 2 * (w m i * w m j)) y
        (EuclideanSpace.single k 1)
      = ∑ m, 2 * s * (φ1 (w m ⬝ᵥ y.ofLp + b m) * φ2 (w m ⬝ᵥ y.ofLp + b m))
        * (w m k * w m i * w m j) := by
  have h := HasFDerivAt.const_mul (HasFDerivAt.fun_sum (u := Finset.univ) fun m _ =>
    (((h1 _).comp_hasFDerivAt y (hasFDerivAt_preactivation (w m) (b m) y)).pow 2).mul_const
      (w m i * w m j)) s
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, _root_.sum_apply, innerSL_toLp_single,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp
  ring

private lemma fderiv_fderiv_shallowMetric (h1 : ∀ z, HasDerivAt φ1 (φ2 z) z)
    (h2 : ∀ z, HasDerivAt φ2 (φ3 z) z) (x : EuclideanSpace ℝ (Fin 2)) (a k i j : Fin 2) :
    fderiv ℝ (fun y => ∑ m, 2 * s * (φ1 (w m ⬝ᵥ y.ofLp + b m) * φ2 (w m ⬝ᵥ y.ofLp + b m))
        * (w m k * w m i * w m j)) x (EuclideanSpace.single a 1)
      = ∑ m, 2 * s * (φ2 (w m ⬝ᵥ x.ofLp + b m) ^ 2
          + φ1 (w m ⬝ᵥ x.ofLp + b m) * φ3 (w m ⬝ᵥ x.ofLp + b m))
        * (w m a * w m k * w m i * w m j) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ =>
    (HasFDerivAt.const_mul
      (((h1 _).comp_hasFDerivAt x (hasFDerivAt_preactivation (w m) (b m) x)).mul
        ((h2 _).comp_hasFDerivAt x (hasFDerivAt_preactivation (w m) (b m) x)))
      (2 * s)).mul_const (w m k * w m i * w m j)
  simp only [Function.comp_def, Pi.mul_apply] at h
  rw [h.fderiv]
  simp only [_root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, _root_.add_apply,
    innerSL_toLp_single, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- **The curvature of the metric of a shallow network with two inputs**, Eq. (16.10) with the
coefficient corrected. The metric is `g y = s ∑ m, φ1 (w m ⬝ y + b m) ^ 2 w m (w m)ᵀ`, where `φ1`
is the derivative of the activation and `s` the inverse width; `M` are the minors of the weights. -/
theorem det_sq_mul_coordinateScalarCurvature_shallowMetric
    (h1 : ∀ z, HasDerivAt φ1 (φ2 z) z) (h2 : ∀ z, HasDerivAt φ2 (φ3 z) z)
    (g : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ y i j, g y i j = s * ∑ m, φ1 (w m ⬝ᵥ y.ofLp + b m) ^ 2 * (w m i * w m j))
    (x : EuclideanSpace ℝ (Fin 2)) (h0 : (Matrix.of (g x)).det ≠ 0) :
    let z := fun m => w m ⬝ᵥ x.ofLp + b m
    let M := fun m n => w m 0 * w n 1 - w m 1 * w n 0
    (Matrix.of (g x)).det ^ 2 * coordinateScalarCurvature g x
      = -s ^ 3 * ∑ m, ∑ n, ∑ k, M m n ^ 2 * M m k * M n k * φ1 (z k) ^ 2
        * (φ1 (z m) * φ2 (z m)) * (φ1 (z n) * φ2 (z n)) := by
  intro z M
  set c := fun (y : EuclideanSpace ℝ (Fin 2)) m =>
    2 * s * (φ1 (w m ⬝ᵥ y.ofLp + b m) * φ2 (w m ⬝ᵥ y.ofLp + b m)) with hc
  have hd1 : ∀ y k i j, fderiv ℝ (fun y => g y i j) y (EuclideanSpace.single k 1)
      = ∑ m, c y m * (w m k * w m i * w m j) := fun y k i j => by
    rw [funext fun y => hg y i j]
    exact fderiv_shallowMetric w b s h1 y k i j
  set e := fun m => 2 * s * (φ2 (z m) ^ 2 + φ1 (z m) * φ3 (z m)) with he
  have hd2 : ∀ a k i j, fderiv ℝ (fun y => ∑ m, c y m * (w m k * w m i * w m j)) x
      (EuclideanSpace.single a 1) = ∑ m, e m * (w m a * w m k * w m i * w m j) :=
    fderiv_fderiv_shallowMetric w b s h1 h2 x
  have hG : Matrix.of (g x) = ∑ m, (s * φ1 (z m) ^ 2) • vecMulVec (w m) (w m) := by
    ext i j
    simp only [of_apply, hg, Finset.mul_sum, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul, z, mul_assoc]
  have key := Manifold.det_sq_mul_scalarCurvatureOfJet_sum_vecMulVec
    (fun m => s * φ1 (z m) ^ 2) (c x) w hG h0
    (dg := fun k i j => ∑ m, c x m * (w m k * w m i * w m j)) (fun _ _ _ => rfl)
    (ddg := fun a k i j => ∑ m, e m * (w m a * w m k * w m i * w m j))
    (fun _ _ _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    (fun _ _ _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [coordinateScalarCurvature_def]
  simp only [hd1, hd2]
  refine key.trans ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, z, M]
  ring

/-- **Three units**, Eq. (J.35) with the coefficient corrected: the thesis has `2 / 9` where
`2 * (1 / 3) ^ 3 = 2 / 27` stands. -/
theorem det_sq_mul_coordinateScalarCurvature_shallowMetric_three
    (w : Fin 3 → Fin 2 → ℝ) (b : Fin 3 → ℝ) (s : ℝ) {φ1 φ2 φ3 : ℝ → ℝ}
    (h1 : ∀ z, HasDerivAt φ1 (φ2 z) z) (h2 : ∀ z, HasDerivAt φ2 (φ3 z) z)
    (g : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ)
    (hg : ∀ y i j, g y i j = s * ∑ m, φ1 (w m ⬝ᵥ y.ofLp + b m) ^ 2 * (w m i * w m j))
    (x : EuclideanSpace ℝ (Fin 2)) (h0 : (Matrix.of (g x)).det ≠ 0) :
    let z := fun m => w m ⬝ᵥ x.ofLp + b m
    let M := fun m n => w m 0 * w n 1 - w m 1 * w n 0
    (Matrix.of (g x)).det ^ 2 * coordinateScalarCurvature g x
      = 2 * s ^ 3 * (M 0 1 * M 1 2 * M 2 0) * (φ1 (z 0) * φ1 (z 1) * φ1 (z 2))
        * (M 0 1 * φ1 (z 2) * φ2 (z 0) * φ2 (z 1) + M 1 2 * φ1 (z 0) * φ2 (z 1) * φ2 (z 2)
          + M 2 0 * φ1 (z 1) * φ2 (z 0) * φ2 (z 2)) := by
  intro z M
  rw [det_sq_mul_coordinateScalarCurvature_shallowMetric w b s h1 h2 g hg x h0]
  simp only [Fin.sum_univ_three, z, M]
  ring

end Shallow

end TauCeti
