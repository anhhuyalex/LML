/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Matrix.PositivelyStable

/-!
# Stability of damped second order systems

For positive definite `K`, `P` and `P⁻¹ R`, the block matrix `[[0, K], [-P, -R]]` is Hurwitz: every
complex eigenvalue has negative real part. An eigenvector `(x, y)` with eigenvalue `μ` satisfies the
quadratic eigenvalue problem `(μ² P⁻¹ + μ P⁻¹ R + K) y = 0`, whose Hermitian form is a quadratic in
`μ` with positive coefficients. This is the Kelvin–Tait–Chetaev theorem for a damped system with
positive mass, damping and stiffness.

It applies to the linearisation of the circuit `q̇ = K (p - p_*)`, `ṗ = s - p ⊙ (r₀ + q)` at its
fixed point, with `P = diag p_*` and `R = diag (r₀ + q_*)` (Appendix I.3 of J. Zavatone-Veth,
*Statistical mechanics of Bayesian inference and learning in neural networks*, 2024).

## Main results

* `Matrix.isHurwitz_fromBlocks_of_posDef`
-/

public section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

/-- A real positive definite matrix is positive definite over `ℂ`. -/
private lemma PosDef.map_ofReal {m : Type*} [Finite m] {S : Matrix m m ℝ} (hS : S.PosDef) :
    (S.map (algebraMap ℝ ℂ)).PosDef := by
  have := Fintype.ofFinite m
  classical
  obtain ⟨B, hB, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1
    hS.isStrictlyPositive
  have h : (star B * B).map (algebraMap ℝ ℂ)
      = (B.map (algebraMap ℝ ℂ))ᴴ * B.map (algebraMap ℝ ℂ) := by
    rw [Matrix.map_mul, star_eq_conjTranspose, conjTranspose_map]
    intro x
    simp
  rw [h]
  exact PosDef.conjTranspose_mul_self _
    (mulVec_injective_of_isUnit (hB.map (algebraMap ℝ ℂ).mapMatrix))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The roots of a quadratic with positive coefficients have negative real part. -/
private lemma re_neg_of_quadratic_eq_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {μ : ℂ} (h : μ ^ 2 * a + μ * b + c = 0) : μ.re < 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, mul_zero, sub_zero, Complex.zero_re, Complex.add_im, zero_add, add_zero,
    Complex.zero_im] at hr hi
  have hi' : μ.im * (2 * a * μ.re + b) = 0 := by linear_combination hi
  rcases mul_eq_zero.1 hi' with h0 | h0
  · rw [h0] at hr
    by_contra hcon
    nlinarith [mul_nonneg ha.le (sq_nonneg μ.re), mul_nonneg hb.le (not_lt.1 hcon)]
  · nlinarith

/-- **Stability of a damped second order system.** For positive definite `K`, `P` and `P⁻¹ R`,
every eigenvalue of `[[0, K], [-P, -R]]` has negative real part. -/
theorem isHurwitz_fromBlocks_of_posDef {K P R : Matrix n n ℝ} (hK : K.PosDef) (hP : P.PosDef)
    (hR : (P⁻¹ * R).PosDef) : (fromBlocks 0 K (-P) (-R)).IsHurwitz := by
  rw [isHurwitz_iff]
  intro μ hμ
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    ← exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv0, hv⟩ := hμ
  rw [sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
    fromBlocks_map, fromBlocks_mulVec] at hv
  set x := v ∘ Sum.inl with hx
  set y := v ∘ Sum.inr with hy
  set f := algebraMap ℝ ℂ with hf
  have h1 : μ • x = K.map f *ᵥ y := by
    funext i
    simpa [hx, Matrix.map_zero] using congrFun hv (Sum.inl i)
  have h2 : μ • y = -(P.map f *ᵥ x) - R.map f *ᵥ y := by
    funext i
    have hneg : ∀ A : Matrix n n ℝ, (-A).map f = -(A.map f) := fun A => by
      ext; simp
    simpa [hy, hneg, neg_mulVec, sub_eq_add_neg] using congrFun hv (Sum.inr i)
  have hx0 : y = 0 → μ • x = 0 := fun h => by rw [h1, h, mulVec_zero]
  have hy0 : y ≠ 0 := by
    intro h
    have hPx : P.map f *ᵥ x = 0 := by
      rw [h, smul_zero, mulVec_zero, sub_zero, eq_comm, neg_eq_zero] at h2
      exact h2
    have hx' : x = 0 := mulVec_injective_of_isUnit hP.map_ofReal.isUnit
      (by rw [hPx, mulVec_zero])
    refine hv0 (funext fun i => ?_)
    rcases i with i | i
    exacts [congrFun hx' i, congrFun h i]
  have hPP : (P⁻¹).map f * P.map f = 1 := by
    rw [← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hP.isUnit),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hpencil : μ ^ 2 • ((P⁻¹).map f *ᵥ y) + μ • ((P⁻¹ * R).map f *ᵥ y) + K.map f *ᵥ y = 0 := by
    have h := congrArg (fun w => (P⁻¹).map f *ᵥ (μ • w)) h2
    simp only [smul_sub, smul_neg, mulVec_sub, mulVec_neg, mulVec_smul] at h
    rw [mulVec_mulVec x, hPP, one_mulVec, h1, mulVec_mulVec y ((P⁻¹).map f), ← Matrix.map_mul,
      smul_smul, ← sq] at h
    rw [h]
    abel
  have hform := congrArg (star y ⬝ᵥ ·) hpencil
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at hform
  have hreal : ∀ {S : Matrix n n ℝ}, S.PosDef → ∃ a : ℝ, 0 < a ∧ star y ⬝ᵥ S.map f *ᵥ y = a :=
    fun hS => by
      have h := hS.map_ofReal.dotProduct_mulVec_pos hy0
      exact ⟨_, (Complex.pos_iff.1 h).1, Complex.ext rfl (Complex.pos_iff.1 h).2.symm⟩
  obtain ⟨a, ha, ea⟩ := hreal hP.inv
  obtain ⟨b, hb, eb⟩ := hreal hR
  obtain ⟨c, hc, ec⟩ := hreal hK
  rw [ea, eb, ec] at hform
  exact re_neg_of_quadratic_eq_zero ha hb hc hform

end Matrix
