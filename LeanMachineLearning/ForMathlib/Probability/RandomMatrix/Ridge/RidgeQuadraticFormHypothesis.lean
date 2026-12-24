/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Random vectors whose quadratic forms have small variance

Deterministic equivalents of resolvents of a sample covariance matrix need one property of the
samples `x`: a quadratic form `xᵀ B x` is close to its mean `tr (S B)`, where `S = E x xᵀ`. The
structure `ProbabilityTheory.HasQuadraticFormVarianceLE P S C` states this in mean square, for the
law `P` of `x`: for every positive semidefinite matrix `B`,

  `E (xᵀ B x - tr (S B))² ≤ C tr (S B S B)`.

The right-hand side is `C` times the squared Frobenius norm of `S^(1/2) B S^(1/2)`. The dimension
does not occur in it. The mean of `x` need not be zero.

## Main results

* `ProbabilityTheory.hasQuadraticFormVarianceLE_pi`: independent centred coordinates with unit
  variance and `E xᵢ⁴ ≤ 3 + κ` have the property with `S = 1` and `C = 2 + κ`. The standard Gaussian
  law is the case `κ = 0`.
* `ProbabilityTheory.HasQuadraticFormVarianceLE.map_mulVec`: the property is preserved by linear
  maps, with the same `C`.
* `ProbabilityTheory.HasQuadraticFormVarianceLE.integral_dotProduct_pow_four_le`: fourth moments of
  linear forms.
* `ProbabilityTheory.ae_inner_eq_zero_of_measureReal_abs_inner_ge_le`: a hypothesis on linear forms
  with the wrong scaling, as it is printed in the literature, forces the vector to vanish.

## References

* C. Cheng, A. Montanari, *Dimension free ridge regression*, arXiv:2210.08571, Assumption 1.
* T. Misiakiewicz, B. Saeed, *A non-asymptotic theory of kernel ridge regression: deterministic
  equivalents, test error, and GCV estimator*, arXiv:2403.08938, Assumptions 1, 5 and 7.

Both papers assume exponential tails for the quadratic forms.
-/

@[expose] public section

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {P : Measure (ι → ℝ)} {S : Matrix ι ι ℝ} {C : ℝ}

/-- **Variance bound for quadratic forms.** The law `P` on `ℝ^ι` has finite fourth moments and
second moments `E xᵢ xⱼ = S i j`, and for every positive semidefinite `B` the quadratic form
`xᵀ B x` satisfies `E (xᵀ B x - tr (S B))² ≤ C tr (S B S B)`. -/
structure HasQuadraticFormVarianceLE (P : Measure (ι → ℝ)) (S : Matrix ι ι ℝ) (C : ℝ) : Prop where
  memLp : ∀ i, MemLp (fun x : ι → ℝ => x i) 4 P
  integral_mul : ∀ i j, ∫ x, x i * x j ∂P = S i j
  integral_sq_sub_trace_le : ∀ B : Matrix ι ι ℝ, B.PosSemidef →
    ∫ x, (x ⬝ᵥ B *ᵥ x - (S * B).trace) ^ 2 ∂P ≤ C * (S * B * (S * B)).trace

namespace HasQuadraticFormVarianceLE

/-- A quadratic form written as a double sum. -/
private theorem dotProduct_mulVec_eq_sum (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ B *ᵥ x = ∑ i, ∑ j, B i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The second moment matrix is symmetric. -/
theorem isSymm (h : HasQuadraticFormVarianceLE P S C) : S.IsSymm := by
  ext i j
  rw [transpose_apply, ← h.integral_mul, ← h.integral_mul]
  simp only [mul_comm]

/-- Linear forms have finite fourth moments. -/
theorem memLp_dotProduct (h : HasQuadraticFormVarianceLE P S C) (b : ι → ℝ) :
    MemLp (fun x => b ⬝ᵥ x) 4 P := by
  simpa only [dotProduct] using memLp_finsetSum _ fun i _ => (h.memLp i).const_mul (b i)

/-- Quadratic forms are square integrable. -/
theorem memLp_two_dotProduct_mulVec (h : HasQuadraticFormVarianceLE P S C) (B : Matrix ι ι ℝ) :
    MemLp (fun x => x ⬝ᵥ B *ᵥ x) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]⟩
  simp only [dotProduct_mulVec_eq_sum]
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    ((h.memLp i).fun_mul (h.memLp j)).const_mul (B i j)

variable [IsProbabilityMeasure P]

/-- The mean of a quadratic form is `tr (S B)`. -/
theorem integral_dotProduct_mulVec (h : HasQuadraticFormVarianceLE P S C) (B : Matrix ι ι ℝ) :
    ∫ x, x ⬝ᵥ B *ᵥ x ∂P = (S * B).trace := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]⟩
  have hi : ∀ i j, Integrable (fun x : ι → ℝ => B i j * (x i * x j)) P := fun i j =>
    (((h.memLp i).fun_mul (h.memLp j) : MemLp _ 2 P).integrable one_le_two).const_mul _
  simp only [dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul, h.integral_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.isSymm.apply, mul_comm]

private theorem dotProduct_vecMulVec_mulVec (b c x : ι → ℝ) :
    x ⬝ᵥ vecMulVec b c *ᵥ x = (b ⬝ᵥ x) * (c ⬝ᵥ x) := by
  rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x b, op_smul_eq_smul, smul_eq_mul,
    mul_comm]

/-- The bilinear second moment `E (b ⬝ x) (c ⬝ x) = bᵀ S c`. -/
theorem integral_dotProduct_mul_dotProduct (h : HasQuadraticFormVarianceLE P S C) (b c : ι → ℝ) :
    ∫ x, (b ⬝ᵥ x) * (c ⬝ᵥ x) ∂P = b ⬝ᵥ S *ᵥ c := by
  simp only [← dotProduct_vecMulVec_mulVec]
  rw [h.integral_dotProduct_mulVec, mul_vecMulVec, trace_vecMulVec, dotProduct_mulVec,
    ← mulVec_transpose, h.isSymm.eq]

/-- **Fourth moments of linear forms:** `E (b ⬝ x)⁴ ≤ (1 + C) (bᵀ S b)²`. -/
theorem integral_dotProduct_pow_four_le (h : HasQuadraticFormVarianceLE P S C) (b : ι → ℝ) :
    ∫ x, (b ⬝ᵥ x) ^ 4 ∂P ≤ (1 + C) * (b ⬝ᵥ S *ᵥ b) ^ 2 := by
  have hB : (vecMulVec b b).PosSemidef := by simpa using posSemidef_vecMulVec_self_star b
  have h1 := h.integral_sq_sub_trace_le _ hB
  have h2 := h.memLp_two_dotProduct_mulVec (vecMulVec b b)
  have hm := h.integral_dotProduct_mulVec (vecMulVec b b)
  have htr : (S * vecMulVec b b).trace = b ⬝ᵥ S *ᵥ b := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have htr2 : (S * vecMulVec b b * (S * vecMulVec b b)).trace = (b ⬝ᵥ S *ᵥ b) ^ 2 := by
    rw [mul_vecMulVec, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      dotProduct_comm (S *ᵥ b), smul_eq_mul, sq]
  rw [htr] at h1 hm
  rw [htr2] at h1
  have h3 : ∫ x, (x ⬝ᵥ vecMulVec b b *ᵥ x - b ⬝ᵥ S *ᵥ b) ^ 2 ∂P =
      ∫ x, (x ⬝ᵥ vecMulVec b b *ᵥ x) ^ 2 ∂P - (b ⬝ᵥ S *ᵥ b) ^ 2 := by
    have hv := variance_eq_sub h2
    rw [variance_eq_integral h2.aemeasurable, hm] at hv
    simpa using hv
  have h4 : ∀ x : ι → ℝ, (b ⬝ᵥ x) ^ 4 = (x ⬝ᵥ vecMulVec b b *ᵥ x) ^ 2 := fun x => by
    rw [dotProduct_vecMulVec_mulVec]; ring
  simp only [h4]
  linarith

/-- The second moment matrix is positive semidefinite. -/
theorem posSemidef (h : HasQuadraticFormVarianceLE P S C) : S.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa using h.isSymm) fun b => ?_
  rw [star_trivial, ← h.integral_dotProduct_mul_dotProduct]
  exact integral_nonneg fun x => mul_self_nonneg _

omit [IsProbabilityMeasure P] in
/-- Products of two linear forms are square integrable. -/
theorem memLp_two_dotProduct_mul_dotProduct (h : HasQuadraticFormVarianceLE P S C) (b c : ι → ℝ) :
    MemLp (fun x => (b ⬝ᵥ x) * (c ⬝ᵥ x)) 2 P := by
  simpa only [← dotProduct_vecMulVec_mulVec] using h.memLp_two_dotProduct_mulVec (vecMulVec b c)

/-- The fourth mixed moment of two linear forms:
`E (b ⬝ x)² (c ⬝ x)² ≤ (1 + C) (bᵀ S b) (cᵀ S c)`. -/
theorem integral_dotProduct_mul_dotProduct_sq_le (h : HasQuadraticFormVarianceLE P S C)
    (hC : 0 ≤ C) (b c : ι → ℝ) :
    ∫ x, ((b ⬝ᵥ x) * (c ⬝ᵥ x)) ^ 2 ∂P ≤ (1 + C) * ((b ⬝ᵥ S *ᵥ b) * (c ⬝ᵥ S *ᵥ c)) := by
  have hS : ∀ b, 0 ≤ b ⬝ᵥ S *ᵥ b := fun b => by simpa using h.posSemidef.dotProduct_mulVec_nonneg b
  have hL : ∀ b : ι → ℝ, MemLp (fun x => (b ⬝ᵥ x) ^ 2) 2 P := fun b => by
    simpa only [sq] using h.memLp_two_dotProduct_mul_dotProduct b b
  have hb : ∀ b : ι → ℝ, ∫ x, ((b ⬝ᵥ x) ^ 2) ^ 2 ∂P ≤ (√(1 + C) * (b ⬝ᵥ S *ᵥ b)) ^ 2 := fun b => by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simpa only [← pow_mul] using h.integral_dotProduct_pow_four_le b
  have key := (le_abs_self _).trans (abs_integral_mul_le_of_integral_sq_le (hL b) (hL c)
    (mul_nonneg (Real.sqrt_nonneg _) (hS b)) (mul_nonneg (Real.sqrt_nonneg _) (hS c)) (hb b) (hb c))
  simp only [mul_pow]
  refine key.trans_eq ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]

end HasQuadraticFormVarianceLE

/-- **Independent coordinates.** Independent centred coordinates with unit variance and fourth
moments at most `3 + κ` satisfy the variance bound with `S = 1` and `C = 2 + κ`. -/
theorem hasQuadraticFormVarianceLE_pi [DecidableEq ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) :
    HasQuadraticFormVarianceLE (Measure.pi ν) 1 (2 + κ) := by
  refine ⟨fun i => memLp_eval_pi i (h4 i), fun i j => ?_, fun B hB => ?_⟩
  · rw [integral_mul_eval_pi h1 h2, Matrix.one_apply]
  · have h := integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom B
    have hB' : ∀ i j, B i j = B j i := fun i j => by simpa using (hB.1.apply i j).symm
    have e1 : (1 * B * (1 * B)).trace = ∑ i, ∑ j, B i j ^ 2 := by
      simp only [Matrix.one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hB' j i, sq]
    have e2 : ∀ x : ι → ℝ, x ⬝ᵥ B *ᵥ x - (1 * B).trace =
        ∑ p : ι × ι, B p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0) := fun x => by
      simp [HasQuadraticFormVarianceLE.dotProduct_mulVec_eq_sum, mul_sub, Fintype.sum_prod_type,
        Matrix.trace]
    simpa only [e1, e2] using h

/-- **Linear maps** preserve the variance bound for quadratic forms, with the same constant. -/
theorem HasQuadraticFormVarianceLE.map_mulVec [IsProbabilityMeasure P]
    (h : HasQuadraticFormVarianceLE P S C) (L : Matrix ι' ι ℝ) :
    HasQuadraticFormVarianceLE (P.map fun x => L *ᵥ x) (L * S * Lᵀ) C := by
  have hL : Measurable fun x : ι → ℝ => L *ᵥ x := by
    refine measurable_pi_iff.2 fun i => ?_
    simp only [mulVec, dotProduct]
    fun_prop
  refine ⟨fun i => ?_, fun i j => ?_, fun B hB => ?_⟩
  · rw [memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hL.aemeasurable]
    exact h.memLp_dotProduct (L i)
  · rw [integral_map hL.aemeasurable (by fun_prop)]
    refine (h.integral_dotProduct_mul_dotProduct (L i) (L j)).trans ?_
    rw [Matrix.mul_assoc]
    rfl
  · have hm : Measurable fun x : ι' → ℝ => (x ⬝ᵥ B *ᵥ x - (L * S * Lᵀ * B).trace) ^ 2 := by
      simp only [mulVec, dotProduct]
      fun_prop
    rw [integral_map hL.aemeasurable hm.aestronglyMeasurable]
    have h1 := h.integral_sq_sub_trace_le (Lᵀ * B * L) (by
      simpa using hB.conjTranspose_mul_mul_same L)
    have e1 : ∀ x : ι → ℝ, (L *ᵥ x) ⬝ᵥ B *ᵥ (L *ᵥ x) = x ⬝ᵥ (Lᵀ * B * L) *ᵥ x := fun x => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    have e2 : (L * S * Lᵀ * B).trace = (S * (Lᵀ * B * L)).trace := by
      rw [Matrix.mul_assoc L S, Matrix.mul_assoc L, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have e3 : (L * S * Lᵀ * B * (L * S * Lᵀ * B)).trace =
        (S * (Lᵀ * B * L) * (S * (Lᵀ * B * L))).trace := by
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simpa only [e1, e2, e3] using h1

/-- **A tail hypothesis with the wrong scaling is degenerate.** If
`P (|⟪v, x⟫| ≥ t E ⟪v, x⟫²) ≤ C exp (-c t ^ r)` for all `v` and all `t > 0`, then `⟪v, x⟫ = 0`
almost surely, for every `v`: replace `v` by a small multiple of itself. This is hypothesis (a1) in
Assumption 1 of arXiv:2403.08938 as printed; the threshold should be `t (E ⟪v, x⟫²) ^ (1/2)`. -/
theorem ae_inner_eq_zero_of_measureReal_abs_inner_ge_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P] {x : Ω → E}
    {C c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h : ∀ (v : E) (t : ℝ), 0 < t →
      P.real {ω | t * ∫ ω', ⟪v, x ω'⟫_ℝ ^ 2 ∂P ≤ |⟪v, x ω⟫_ℝ|} ≤ C * Real.exp (-c * t ^ r))
    (v : E) : ∀ᵐ ω ∂P, ⟪v, x ω⟫_ℝ = 0 := by
  set V := ∫ ω', ⟪v, x ω'⟫_ℝ ^ 2 ∂P
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 < t → P.real {ω | ⟪v, x ω⟫_ℝ ≠ 0} ≤ C * Real.exp (-c * t ^ r) := by
    intro t ht
    let A : ℕ → Set Ω := fun k => {ω | t * ((k : ℝ) + 1)⁻¹ * V ≤ |⟪v, x ω⟫_ℝ|}
    have hA : ∀ k, P.real (A k) ≤ C * Real.exp (-c * t ^ r) := fun k => by
      have hk : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      have h1 := h (((k : ℝ) + 1)⁻¹ • v) t ht
      simp only [real_inner_smul_left, mul_pow, integral_const_mul, abs_mul, abs_of_pos hk] at h1
      refine (measureReal_mono fun ω hω => ?_).trans h1
      have hω' : t * ((k : ℝ) + 1)⁻¹ * V ≤ |⟪v, x ω⟫_ℝ| := hω
      change t * (((k : ℝ) + 1)⁻¹ ^ 2 * V) ≤ ((k : ℝ) + 1)⁻¹ * |⟪v, x ω⟫_ℝ|
      calc t * (((k : ℝ) + 1)⁻¹ ^ 2 * V) = ((k : ℝ) + 1)⁻¹ * (t * ((k : ℝ) + 1)⁻¹ * V) := by ring
        _ ≤ _ := by gcongr
    have hmono : Monotone A := fun k l hkl ω hω => by
      refine le_trans ?_ (show t * ((k : ℝ) + 1)⁻¹ * V ≤ _ from hω)
      gcongr
    have hlim := (ENNReal.continuousAt_toReal (measure_ne_top P (⋃ k, A k))).tendsto.comp
      (tendsto_measure_iUnion_atTop (μ := P) hmono)
    refine le_trans (measureReal_mono fun ω hω => ?_) (le_of_tendsto' hlim hA)
    have h0 : Tendsto (fun k : ℕ => t * ((k : ℝ) + 1)⁻¹ * V) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t |>.mul_const V
    obtain ⟨k, hk⟩ := (h0.eventually (gt_mem_nhds (abs_pos.2 hω))).exists
    exact mem_iUnion.2 ⟨k, hk.le⟩
  have hexp : Tendsto (fun t : ℝ => C * Real.exp (-c * t ^ r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_rpow_atTop hr).const_mul_atTop_of_neg (neg_lt_zero.2 hc))).const_mul C
  have hle : P.real {ω | ⟪v, x ω⟫_ℝ ≠ 0} ≤ 0 :=
    ge_of_tendsto hexp ((eventually_gt_atTop 0).mono key)
  exact (measureReal_eq_zero_iff).1 (le_antisymm hle measureReal_nonneg)

end ProbabilityTheory
