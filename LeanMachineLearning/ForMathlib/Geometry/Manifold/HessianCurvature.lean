/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

/-!
# Curvature of Hessian metrics

A metric jet whose first and second coordinate derivatives are totally symmetric (the jet of a
*Hessian metric* `g = ∇²Φ`) has curvature quadratic in the first derivatives: all second
derivatives cancel. In the notation of Tau Ceti's coordinate jets, with `Tₖ = ∂ₖ g`, the scalar
curvature is `¼ (Σ g^{jk} tr (g⁻¹ Tⱼ g⁻¹ Tₖ) - |g^{ip} T_{ip·}|²)`.

This is the classical formula for the curvature of Hessian manifolds (H. Shima, *The geometry of
Hessian structures*, 2007, Proposition 3.2). It underlies the simplification of the Riemann tensor
of infinite-width network metrics in Appendix J.1 of J. Zavatone-Veth, *Statistical mechanics of
Bayesian inference and learning in neural networks* (2024).

## Main results

* `TauCeti.Manifold.riemannOfJet_of_symmetric`
* `TauCeti.Manifold.scalarCurvatureOfJet_of_symmetric`
-/

public section

open Matrix

namespace TauCeti.Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℝ} {dg : ι → ι → ι → ℝ}
  {ddg : ι → ι → ι → ι → ℝ}

/-- **The curvature of a Hessian metric** is quadratic in the first derivatives of the metric. -/
theorem riemannOfJet_of_symmetric (h1 : ∀ a i j, dg a i j = dg i a j)
    (h2 : ∀ a i j, dg a i j = dg a j i) (h3 : ∀ a b i j, ddg a b i j = ddg b a i j)
    (h4 : ∀ a b i j, ddg a b i j = ddg a i b j) (h5 : ∀ a b i j, ddg a b i j = ddg a b j i)
    (i j k l : ι) :
    riemannOfJet g dg ddg i j k l = -4⁻¹ * ∑ p, g⁻¹ l p * ∑ q, ∑ r, g⁻¹ q r *
      (dg i p q * dg j k r - dg j p q * dg i k r) := by
  have hΓ : ∀ a b c, christoffelOfJet g dg a b c = 2⁻¹ * ∑ r, g⁻¹ c r * dg a b r := by
    intro a b c
    rw [christoffelOfJet_def]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : dg b a r = dg a b r := (h1 b a r)
    have e2 : dg r a b = dg a b r := by rw [h1 r a b, h2 a r b]
    rw [e1, e2]
    ring
  have hU : ∀ a b c d, ddg a b c d + ddg a c b d - ddg a d b c = ddg a b c d := by
    intro a b c d
    have e1 : ddg a c b d = ddg a b c d := (h4 a b c d).symm
    have e2 : ddg a d b c = ddg a b c d := by rw [h4 a d b c, h5 a b d c]
    rw [e1, e2]
    ring
  have hD : ∀ a b c d, christoffelDerivOfJet g dg ddg a b c d
      = ∑ p, g⁻¹ d p * (2⁻¹ * ddg a b c p - ∑ q, dg a q p * christoffelOfJet g dg b c q) := by
    intro a b c d
    rw [christoffelDerivOfJet_def]
    exact Finset.sum_congr rfl fun p _ => by rw [hU]
  obtain ⟨X, hX⟩ : ∃ X : ι → ι → ι → ℝ, ∀ a b c,
      X a b c = ∑ p, g⁻¹ l p * ∑ q, dg a p q * christoffelOfJet g dg b c q := ⟨_, fun _ _ _ => rfl⟩
  have hD' : ∀ a b c, christoffelDerivOfJet g dg ddg a b c l
      = 2⁻¹ * (∑ p, g⁻¹ l p * ddg a b c p) - X a b c := by
    intro a b c
    rw [hD, hX, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [fun q => h2 a q p]
    ring
  have hprod : ∀ a b c : ι, ∑ m, christoffelOfJet g dg b c m * christoffelOfJet g dg a m l
      = 2⁻¹ * X a b c := by
    intro a b c
    simp only [hΓ a _ l, hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [h2 a q p]
    ring
  have hdiff : X i j k - X j i k = 2⁻¹ * ∑ p, g⁻¹ l p * ∑ q, ∑ r, g⁻¹ q r *
      (dg i p q * dg j k r - dg j p q * dg i k r) := by
    simp only [hX, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum (a := (2 : ℝ)⁻¹)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_left_comm, Finset.mul_sum (a := (2 : ℝ)⁻¹)]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [hΓ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hsw : ∑ p, g⁻¹ l p * ddg i j k p = ∑ p, g⁻¹ l p * ddg j i k p :=
    Finset.sum_congr rfl fun p _ => by rw [h3 i j k p]
  rw [riemannOfJet_def, hD', hD', Finset.sum_sub_distrib, hprod i j k, hprod j i k, hsw]
  linear_combination (-2⁻¹ : ℝ) * hdiff

omit [DecidableEq ι] in
private lemma sum_contraction_trace (G : Matrix ι ι ℝ) {t : ι → ℝ}
    (ht : ∀ q, t q = ∑ i, ∑ p, G i p * dg i p q) (j k : ι) :
    ∑ i, ∑ p, G i p * ∑ q, ∑ r, G q r * (dg i p q * dg j k r)
      = ∑ r, (∑ q, G q r * t q) * dg j k r := by
  have e : ∀ i p, G i p * ∑ q, ∑ r, G q r * (dg i p q * dg j k r)
      = ∑ r, ∑ q, G q r * (G i p * dg i p q) * dg j k r := by
    intro i p
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [e]
  rw [show (∑ i, ∑ p, ∑ r, ∑ q, G q r * (G i p * dg i p q) * dg j k r)
      = ∑ r, ∑ i, ∑ p, ∑ q, G q r * (G i p * dg i p q) * dg j k r from
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]

omit [DecidableEq ι] in
private lemma sum_contraction_full (G : Matrix ι ι ℝ) (h1 : ∀ a i j, dg a i j = dg i a j)
    (j k : ι) : ∑ i, ∑ p, G i p * ∑ q, ∑ r, G q r * (dg j p q * dg i k r)
      = ∑ i, ∑ r, (G * of (dg j) * G) i r * dg k i r := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ r, (G * of (dg j) * G) i r * dg k i r
      = ∑ q, ∑ p, G i p * (G q r * (dg j p q * dg i k r)) := by
    intro r
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [of_apply, h1 i k r]
    ring
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- **The scalar curvature of a Hessian metric**, in terms of the matrices `Tₖ = ∂ₖ g` and the
contracted vector `t = g^{ip} T_{ip·}`. -/
theorem scalarCurvatureOfJet_of_symmetric (hg : g.IsSymm) (h1 : ∀ a i j, dg a i j = dg i a j)
    (h2 : ∀ a i j, dg a i j = dg a j i) (h3 : ∀ a b i j, ddg a b i j = ddg b a i j)
    (h4 : ∀ a b i j, ddg a b i j = ddg a i b j) (h5 : ∀ a b i j, ddg a b i j = ddg a b j i)
    {t : ι → ℝ} (ht : ∀ q, t q = ∑ i, ∑ p, g⁻¹ i p * dg i p q) :
    scalarCurvatureOfJet g dg ddg = 4⁻¹ *
      ((∑ j, ∑ k, g⁻¹ j k * ∑ p, ∑ q, (g⁻¹ * of (dg j) * g⁻¹) p q * dg k p q)
        - ∑ q, ∑ r, g⁻¹ q r * t q * t r) := by
  have hGs : ∀ a b, g⁻¹ a b = g⁻¹ b a := fun a b => (hg.inv.apply a b).symm
  have hR : ∀ j k, ∑ i, riemannOfJet g dg ddg i j k i
      = -4⁻¹ * ((∑ r, (∑ q, g⁻¹ q r * t q) * dg j k r)
        - ∑ i, ∑ r, (g⁻¹ * of (dg j) * g⁻¹) i r * dg k i r) := by
    intro j k
    rw [← sum_contraction_trace g⁻¹ ht, ← sum_contraction_full g⁻¹ h1, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [riemannOfJet_of_symmetric h1 h2 h3 h4 h5, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have hC : ∑ j, ∑ k, g⁻¹ j k * ∑ r, (∑ q, g⁻¹ q r * t q) * dg j k r
      = ∑ q, ∑ r, g⁻¹ q r * t q * t r := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm_cycle, Finset.sum_comm (f := fun q r => g⁻¹ q r * t q * t r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, ht r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [scalarCurvatureOfJet_def]
  simp only [hR, mul_left_comm _ (-4⁻¹ : ℝ), ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [hC]
  ring

end TauCeti.Manifold
