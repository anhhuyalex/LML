/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Geometry.Manifold.HessianCurvature
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.ScalarCurvature

/-!
# The scalar curvature of the metric of a shallow network

The metric `g = ∑ m, a m • w m w mᵀ`, with totally symmetric first derivative
`∂ₖ g = ∑ m, c m (w m)ₖ • w m w mᵀ`, has the scalar curvature
`¼ ∑ m n, c m c n P m n (P m n ² - P m m P n n)`, where `P m n = w mᵀ g⁻¹ w n`. In two dimensions
this is `-¼ (det g)⁻² ∑ m n k, c m c n a k M m n ² M m k M n k`, with `M` the `2 × 2` minors of
the vectors `w m`. No source states the formula at this generality.

## Main results

* `TauCeti.Manifold.riemannOfJet_sum_vecMulVec`: the Riemann tensor.
* `TauCeti.Manifold.scalarCurvatureOfJet_sum_vecMulVec`: the formula in any dimension.
* `TauCeti.Manifold.det_sq_mul_scalarCurvatureOfJet_sum_vecMulVec`: the two dimensional case.
-/

@[expose] public section

open Matrix

namespace TauCeti

namespace Manifold

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
private lemma isSymm_sum_vecMulVec (a : κ → ℝ) (w : κ → ι → ℝ) :
    (∑ m, a m • vecMulVec (w m) (w m)).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, mul_comm (w _ i)]

private lemma sum_comm_pairs {α β : Type*} [Fintype α] [Fintype β] (F : α → α → β → β → ℝ) :
    ∑ j, ∑ k, ∑ m, ∑ n, F j k m n = ∑ m, ∑ n, ∑ j, ∑ k, F j k m n := by
  calc ∑ j, ∑ k, ∑ m, ∑ n, F j k m n = ∑ j, ∑ m, ∑ k, ∑ n, F j k m n :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ k, ∑ n, F j k m n := Finset.sum_comm
    _ = ∑ m, ∑ j, ∑ n, ∑ k, F j k m n :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m, ∑ n, ∑ j, ∑ k, F j k m n := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq ι] in
private lemma mul_sum_vecMulVec_mul {G : Matrix ι ι ℝ} (hG : Gᵀ = G) (c : κ → ℝ)
    (w : κ → ι → ℝ) :
    G * (∑ m, c m • vecMulVec (w m) (w m)) * G
      = ∑ m, c m • vecMulVec (G *ᵥ w m) (G *ᵥ w m) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hG]

omit [DecidableEq ι] in
private lemma sum_mul_sum_pairs (G : Matrix ι ι ℝ) (α : κ → κ → ℝ) (w : κ → ι → ℝ) :
    ∑ j, ∑ k, G j k * ∑ m, ∑ n, α m n * (w m j * w n k)
      = ∑ m, ∑ n, α m n * (w m ⬝ᵥ (G *ᵥ w n)) := by
  simp only [Finset.mul_sum]
  rw [sum_comm_pairs]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The Riemann tensor of a metric whose derivative is a sum of rank one tensors**
`∂ₖ g = ∑ m, c m (w m)ₖ • w m w mᵀ`, for any metric `g`, such as `g = ∑ m, a m • w m w mᵀ`. -/
theorem riemannOfJet_sum_vecMulVec (c : κ → ℝ) (w : κ → ι → ℝ) (g : Matrix ι ι ℝ)
    {dg : ι → ι → ι → ℝ}
    (hdg : ∀ k i j, dg k i j = ∑ m, c m * (w m k * w m i * w m j))
    {ddg : ι → ι → ι → ι → ℝ} (h3 : ∀ a b i j, ddg a b i j = ddg b a i j)
    (h4 : ∀ a b i j, ddg a b i j = ddg a i b j) (h5 : ∀ a b i j, ddg a b i j = ddg a b j i)
    (i j k l : ι) :
    let P := fun m n => w m ⬝ᵥ (g⁻¹ *ᵥ w n)
    riemannOfJet g dg ddg i j k l
      = -4⁻¹ * ∑ m, ∑ n, c m * c n * (P m n * (g⁻¹ *ᵥ w m) l * w n k
          * (w m i * w n j - w m j * w n i)) := by
  intro P
  have hsym : ∀ a i j, dg a i j = dg i a j ∧ dg a i j = dg a j i := fun a i j => by
    simp only [hdg]
    exact ⟨Finset.sum_congr rfl fun m _ => by ring, Finset.sum_congr rfl fun m _ => by ring⟩
  have hpair : ∀ i p j, ∑ q, ∑ r, g⁻¹ q r * (dg i p q * dg j k r)
      = ∑ m, ∑ n, c m * c n * P m n * (w m i * w n j * w n k) * w m p := fun i p j => by
    simp only [hdg, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [sum_comm_pairs]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    simp only [P, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  rw [riemannOfJet_of_symmetric (fun a i j => (hsym a i j).1) (fun a i j => (hsym a i j).2)
    h3 h4 h5]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib, hpair, mulVec, dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr 1 <;>
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => by ring

/-- **The scalar curvature of a sum of rank one metrics** with totally symmetric derivatives. -/
theorem scalarCurvatureOfJet_sum_vecMulVec (a c : κ → ℝ) (w : κ → ι → ℝ) {g : Matrix ι ι ℝ}
    (hg : g = ∑ m, a m • vecMulVec (w m) (w m)) {dg : ι → ι → ι → ℝ}
    (hdg : ∀ k i j, dg k i j = ∑ m, c m * (w m k * w m i * w m j))
    {ddg : ι → ι → ι → ι → ℝ} (h3 : ∀ a b i j, ddg a b i j = ddg b a i j)
    (h4 : ∀ a b i j, ddg a b i j = ddg a i b j) (h5 : ∀ a b i j, ddg a b i j = ddg a b j i) :
    let P := fun m n => w m ⬝ᵥ (g⁻¹ *ᵥ w n)
    scalarCurvatureOfJet g dg ddg
      = 4⁻¹ * ∑ m, ∑ n, c m * c n * (P m n * (P m n ^ 2 - P m m * P n n)) := by
  intro P
  have hgs : g.IsSymm := hg ▸ isSymm_sum_vecMulVec a w
  have hP : ∀ m n, ∑ i, ∑ p, g⁻¹ i p * (w m i * w n p) = P m n := fun m n => by
    simp only [P, dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  set t : ι → ℝ := fun q => ∑ m, c m * P m m * w m q with ht
  have htq : ∀ q, t q = ∑ i, ∑ p, g⁻¹ i p * dg i p q := fun q => by
    simp only [ht, hdg, ← hP, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => by ring
  have hsym : ∀ a i j, dg a i j = dg i a j ∧ dg a i j = dg a j i := fun a i j => by
    simp only [hdg]
    exact ⟨Finset.sum_congr rfl fun m _ => by ring, Finset.sum_congr rfl fun m _ => by ring⟩
  have hGi : (g⁻¹)ᵀ = g⁻¹ := hgs.inv
  have hT : ∀ j, g⁻¹ * of (dg j) * g⁻¹
      = ∑ m, (c m * w m j) • vecMulVec (g⁻¹ *ᵥ w m) (g⁻¹ *ᵥ w m) := fun j => by
    have h : of (dg j) = ∑ m, (c m * w m j) • vecMulVec (w m) (w m) := by
      ext i k
      simp only [of_apply, hdg, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [h, mul_sum_vecMulVec_mul hGi]
  have hPv : ∀ m n, w n ⬝ᵥ (g⁻¹ *ᵥ w m) = P m n := fun m n => by
    simp only [P]
    rw [dotProduct_mulVec, ← mulVec_transpose, hGi, dotProduct_comm]
  have hin : ∀ j k, ∑ p, ∑ q, (g⁻¹ * of (dg j) * g⁻¹) p q * dg k p q
      = ∑ m, ∑ n, c m * c n * P m n ^ 2 * (w m j * w n k) := fun j k => by
    simp only [hT, hdg, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Finset.sum_mul_sum]
    rw [sum_comm_pairs]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [← hPv m n, sq]
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have htt : ∀ q r, g⁻¹ q r * t q * t r
      = g⁻¹ q r * ∑ m, ∑ n, (c m * P m m * (c n * P n n)) * (w m q * w n r) := fun q r => by
    rw [mul_assoc, show t q = ∑ m, c m * P m m * w m q from rfl,
      show t r = ∑ n, c n * P n n * w n r from rfl, Finset.sum_mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring)
  have h2 : ∀ a i j, dg a i j = dg a j i := fun a i j => (hsym a i j).2
  rw [scalarCurvatureOfJet_of_symmetric hgs (fun a i j => (hsym a i j).1) h2 h3 h4 h5 htq]
  simp only [hin, htt, sum_mul_sum_pairs]
  simp only [← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring)

/-- **The two dimensional case**: `(det g)² R` as a sum over triples of units. -/
theorem det_sq_mul_scalarCurvatureOfJet_sum_vecMulVec (a c : κ → ℝ) (w : κ → Fin 2 → ℝ)
    {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g = ∑ m, a m • vecMulVec (w m) (w m)) (h0 : g.det ≠ 0)
    {dg : Fin 2 → Fin 2 → Fin 2 → ℝ}
    (hdg : ∀ k i j, dg k i j = ∑ m, c m * (w m k * w m i * w m j))
    {ddg : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ} (h3 : ∀ a b i j, ddg a b i j = ddg b a i j)
    (h4 : ∀ a b i j, ddg a b i j = ddg a i b j) (h5 : ∀ a b i j, ddg a b i j = ddg a b j i) :
    let M := fun m n => w m 0 * w n 1 - w m 1 * w n 0
    g.det ^ 2 * scalarCurvatureOfJet g dg ddg
      = -4⁻¹ * ∑ m, ∑ n, ∑ k, c m * c n * a k * (M m n ^ 2 * M m k * M n k) := by
  intro M
  set P := fun m n => w m ⬝ᵥ (g⁻¹ *ᵥ w n) with hPdef
  have hgij : ∀ i j, g i j = ∑ k, a k * (w k i * w k j) := fun i j => by
    simp only [hg, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  have h10 : g 1 0 = g 0 1 := by
    simp only [hgij, mul_comm (w _ 1)]
  have hadj : ∀ m n, g.det * P m n = g 1 1 * (w m 0 * w n 0)
      - g 0 1 * (w m 0 * w n 1 + w m 1 * w n 0) + g 0 0 * (w m 1 * w n 1) := fun m n => by
    have h : g.det * P m n = w m ⬝ᵥ (g.adjugate *ᵥ w n) := by
      rw [hPdef]
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [mul_inv_cancel_left₀ h0]
    rw [h, adjugate_fin_two]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, h10]
    ring
  have hQ : ∀ m n, g.det * P m n = ∑ k, a k * (M m k * M n k) := fun m n => by
    rw [hadj, hgij, hgij, hgij]
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [M]; ring
  have hGram : ∀ m n, g.det * (P m m * P n n - P m n ^ 2) = M m n ^ 2 := fun m n => by
    refine mul_left_cancel₀ h0 ?_
    have h : g.det * (g.det * (P m m * P n n - P m n ^ 2))
        = g.det * P m m * (g.det * P n n) - (g.det * P m n) ^ 2 := by ring
    rw [h, hadj, hadj, hadj, show g.det = g 0 0 * g 1 1 - g 0 1 ^ 2 by
      rw [det_fin_two, h10, sq]]
    simp only [M]
    ring
  have hterm : ∀ m n, g.det ^ 2 * (c m * c n * (P m n * (P m n ^ 2 - P m m * P n n)))
      = -∑ k, c m * c n * a k * (M m n ^ 2 * M m k * M n k) := fun m n => by
    have h : g.det ^ 2 * (c m * c n * (P m n * (P m n ^ 2 - P m m * P n n)))
        = -(c m * c n * (g.det * P m n) * (g.det * (P m m * P n n - P m n ^ 2))) := by ring
    rw [h, hQ, hGram, Finset.mul_sum, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have hsum : g.det ^ 2 * ∑ m, ∑ n, c m * c n * (P m n * (P m n ^ 2 - P m m * P n n))
      = -∑ m, ∑ n, ∑ k, c m * c n * a k * (M m n ^ 2 * M m k * M n k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ => hterm m n
  rw [scalarCurvatureOfJet_sum_vecMulVec a c w hg hdg h3 h4 h5, mul_left_comm, neg_mul,
    ← mul_neg]
  exact congrArg _ hsum

end Manifold

end TauCeti
