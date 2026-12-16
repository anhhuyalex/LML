/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.BorderedInverse
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.InvSubInv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ParametrizedL2
public import LeanMachineLearning.ForMathlib.Probability.Moments.QuadraticFormVariance

/-!
# The cavity method for the resolvent (Zdeborová–Krzakala, Section 3.3)

Add one row and one column `a = σ x` (and the diagonal entry `d`) to a Hermitian matrix `A`, where
the entries `xᵢ` are independent, centred, of unit variance and with fourth moment at most `3 + κ`.
The corner entry of the new resolvent is `(d - z - aᵀ R a)⁻¹` with `R = (A - z)⁻¹`, and it is close
in `L¹` to `(-z - σ² tr R)⁻¹`:

`E |… | ≤ η⁻² (|d| + σ² √((2 + κ) ∑ |Rᵢⱼ|²)) ≤ η⁻² (|d| + σ² √((2 + κ) N) / η)`, `η = Im z`.

This replaces two heuristics of the notes: the off-diagonal entries of `R` are not assumed small,
and `E[1/X] ≈ 1/E[X]` is proved with an explicit error.
-/

@[expose] public section

open MeasureTheory Matrix Complex

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {z : ℂ}
  {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **The corner entry of the bordered resolvent** (cofactor formula, Schur complement). -/
theorem inv_fromBlocks_sub_smul_one_apply_inr (hA : A.IsHermitian) (hz : 0 < z.im) (a : ι → ℝ)
    (d : ℝ) :
    (fromBlocks A (replicateCol Unit fun i => (a i : ℂ)) (replicateRow Unit fun i => (a i : ℂ))
        (of fun _ _ => (d : ℂ)) - z • 1)⁻¹ (Sum.inr ()) (Sum.inr ()) =
      (d - z - (fun i => (a i : ℂ)) ⬝ᵥ (A - z • 1)⁻¹ *ᵥ (fun i => (a i : ℂ)))⁻¹ ∧
    z.im ≤ ‖(d : ℂ) - z - (fun i => (a i : ℂ)) ⬝ᵥ (A - z • 1)⁻¹ *ᵥ (fun i => (a i : ℂ))‖ := by
  set v : ι → ℂ := fun i => (a i : ℂ) with hv
  have hstar : star v = v := by
    funext i
    simp [hv]
  have him : 0 ≤ (v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v).im := by
    have h := hA.im_star_dotProduct_inv_mulVec hz.ne' v
    rw [hstar] at h
    rw [h]
    exact mul_nonneg hz.le (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hX : z.im ≤ ‖(d : ℂ) - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    have : ((d : ℂ) - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v).im =
        -(z.im + (v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v).im) := by
      rw [sub_im, sub_im, ofReal_im]
      ring
    rw [this, abs_neg, abs_of_nonneg (add_nonneg hz.le him)]
    linarith
  refine ⟨?_, hX⟩
  have hM : fromBlocks A (replicateCol Unit v) (replicateRow Unit v) (of fun _ _ => (d : ℂ)) -
      z • 1 = fromBlocks (A - z • 1) (replicateCol Unit v) (replicateRow Unit v)
        (of fun _ _ => (d : ℂ) - z) := by
    ext (i | i) (j | j) <;> simp [fromBlocks, Matrix.one_apply]
  have hS : (d : ℂ) - z - v ⬝ᵥ (A - z • 1)⁻¹ *ᵥ v ≠ 0 :=
    norm_pos_iff.1 (hz.trans_le hX)
  rw [hM]
  exact inv_fromBlocks_replicate_apply_inr (k := Unit) (A - z • 1) v v ((d : ℂ) - z)
    (hA.det_sub_smul_one_ne_zero hz.ne').isUnit hS

/-- **The cavity estimate** (Zdeborová–Krzakala, Section 3.3): the corner entry of the resolvent
of the bordered matrix is close in `L¹` to `(-z - σ² tr R)⁻¹`, `R = (A - z)⁻¹`. -/
theorem integral_norm_cavity_resolvent_sub_le (hA : A.IsHermitian) (hz : 0 < z.im)
    (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (σ d : ℝ) :
    ∫ x : ι → ℝ, ‖(fromBlocks A (replicateCol Unit fun i => ((σ * x i : ℝ) : ℂ))
          (replicateRow Unit fun i => ((σ * x i : ℝ) : ℂ)) (of fun _ _ => (d : ℂ)) - z • 1)⁻¹
          (Sum.inr ()) (Sum.inr ()) - (-z - (σ : ℂ) ^ 2 * ((A - z • 1)⁻¹).trace)⁻¹‖
        ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (|d| + σ ^ 2 * √((2 + κ) * ∑ i, ∑ j, ‖(A - z • 1)⁻¹ i j‖ ^ 2)) := by
  set R : Matrix ι ι ℂ := (A - z • 1)⁻¹ with hR
  set S : (ι → ℝ) → ℂ := fun x =>
    ∑ p : ι × ι, R p.1 p.2 * ((x p.1 * x p.2 - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ) with hS
  set X : (ι → ℝ) → ℂ := fun x => (d : ℂ) - z -
    (fun i => ((σ * x i : ℝ) : ℂ)) ⬝ᵥ R *ᵥ (fun i => ((σ * x i : ℝ) : ℂ)) with hXdef
  set m : ℂ := -z - (σ : ℂ) ^ 2 * R.trace with hm
  -- the quadratic form is `σ² (S + tr R)`
  have hquad : ∀ x, (fun i => ((σ * x i : ℝ) : ℂ)) ⬝ᵥ R *ᵥ (fun i => ((σ * x i : ℝ) : ℂ)) =
      (σ : ℂ) ^ 2 * (S x + R.trace) := by
    intro x
    have htr : R.trace = ∑ p : ι × ι, R p.1 p.2 * if p.1 = p.2 then 1 else 0 := by
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag]
    rw [hS, htr, ← Finset.sum_add_distrib, Finset.mul_sum, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  have hXm : ∀ x, X x - m = d - (σ : ℂ) ^ 2 * S x := fun x => by
    simp only [hXdef, hm, hquad]
    ring
  have hXη : ∀ x, z.im ≤ ‖X x‖ := fun x =>
    (inv_fromBlocks_sub_smul_one_apply_inr hA hz (fun i => σ * x i) d).2
  have hmη : z.im ≤ ‖m‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    have htr := hA.im_trace_inv_nonneg hz
    rw [← hR] at htr
    have : m.im = -(z.im + σ ^ 2 * R.trace.im) := by
      rw [hm, sub_im, neg_im, ← ofReal_pow, im_ofReal_mul]
      ring
    rw [this, abs_neg, abs_of_nonneg (add_nonneg hz.le (mul_nonneg (sq_nonneg _) htr))]
    nlinarith [mul_nonneg (sq_nonneg σ) htr]
  -- square integrability of `S` and its variance bound
  have hprod : ∀ a b : ι, MemLp (fun x : ι → ℝ => x a * x b) 2 (Measure.pi ν) := fun a b => by
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]⟩
    exact (ProbabilityTheory.memLp_eval_pi a (h4 a)).fun_mul
      (ProbabilityTheory.memLp_eval_pi b (h4 b))
  have hcomp : ∀ C : Matrix ι ι ℝ, MemLp (fun x : ι → ℝ =>
      ∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)) 2 (Measure.pi ν) :=
    fun C => memLp_finsetSum _ fun p _ => ((hprod p.1 p.2).sub (memLp_const _)).const_mul _
  set Cre : Matrix ι ι ℝ := Matrix.of fun i j => (R i j).re
  set Cim : Matrix ι ι ℝ := Matrix.of fun i j => (R i j).im
  set Qre : (ι → ℝ) → ℝ := fun x =>
    ∑ p : ι × ι, Cre p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)
  set Qim : (ι → ℝ) → ℝ := fun x =>
    ∑ p : ι × ι, Cim p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)
  have hSsq : ∀ x, ‖S x‖ ^ 2 = Qre x ^ 2 + Qim x ^ 2 := fun x => by
    have hre : (S x).re = Qre x := by
      simp only [hS, re_sum, re_mul_ofReal, Qre, Cre, of_apply]
    have him : (S x).im = Qim x := by
      simp only [hS, im_sum, im_mul_ofReal, Qim, Cim, of_apply]
    rw [Complex.sq_norm, normSq_apply, hre, him]
    ring
  have hSint : Integrable (fun x => ‖S x‖ ^ 2) (Measure.pi ν) := by
    simp only [hSsq]
    exact (hcomp Cre).integrable_sq.add (hcomp Cim).integrable_sq
  have hSm : Measurable S := by
    simp only [hS]
    fun_prop
  have hS2 : ∫ x, ‖S x‖ ^ 2 ∂(Measure.pi ν) ≤ (2 + κ) * ∑ i, ∑ j, ‖R i j‖ ^ 2 := by
    simp only [hSsq]
    rw [integral_add (hcomp Cre).integrable_sq (hcomp Cim).integrable_sq]
    refine (add_le_add
      (ProbabilityTheory.integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom Cre)
      (ProbabilityTheory.integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom Cim)).trans_eq ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, normSq_apply]
    simp only [Cre, Cim, of_apply, sq]
  have hS1 : ∫ x, ‖S x‖ ∂(Measure.pi ν) ≤ √((2 + κ) * ∑ i, ∑ j, ‖R i j‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact (MeasureTheory.sq_integral_le_integral_sq hSm.norm hSint).trans hS2
  have hSi : Integrable (fun x => ‖S x‖) (Measure.pi ν) :=
    ((memLp_two_iff_integrable_sq hSm.norm.aestronglyMeasurable).2 hSint).integrable
      (by norm_num)
  have hbound : ∀ x, ‖X x - m‖ ≤ |d| + σ ^ 2 * ‖S x‖ := fun x => by
    rw [hXm]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  have hXm_int : Integrable (fun x => ‖X x - m‖) (Measure.pi ν) := by
    refine ((integrable_const |d|).add (hSi.const_mul (σ ^ 2))).mono' ?_
      (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hbound x)
    simp only [hXm]
    exact ((measurable_const.sub (measurable_const.mul hSm)).norm).aestronglyMeasurable
  -- assemble
  have hentry : ∀ x, (fromBlocks A (replicateCol Unit fun i => ((σ * x i : ℝ) : ℂ))
      (replicateRow Unit fun i => ((σ * x i : ℝ) : ℂ)) (of fun _ _ => (d : ℂ)) - z • 1)⁻¹
      (Sum.inr ()) (Sum.inr ()) = (X x)⁻¹ := fun x =>
    (inv_fromBlocks_sub_smul_one_apply_inr hA hz (fun i => σ * x i) d).1
  simp only [hentry]
  refine (integral_norm_inv_sub_inv_le (Y := fun _ => m) hz (Filter.Eventually.of_forall hXη)
    (Filter.Eventually.of_forall fun _ => hmη) hXm_int).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
  calc ∫ x, ‖X x - m‖ ∂(Measure.pi ν) ≤ ∫ x, (|d| + σ ^ 2 * ‖S x‖) ∂(Measure.pi ν) :=
        integral_mono hXm_int ((integrable_const _).add (hSi.const_mul _)) hbound
    _ = |d| + σ ^ 2 * ∫ x, ‖S x‖ ∂(Measure.pi ν) := by
        rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const_mul]
        simp
    _ ≤ _ := by gcongr

/-- **The cavity estimate at Wigner scaling** `σ² = 1/N`: the error is at most
`η⁻² (|d| + √((2 + κ)/N) / η)`, uniformly in the Hermitian matrix `A`. -/
theorem integral_norm_cavity_resolvent_sub_le_wigner [Nonempty ι] (hA : A.IsHermitian)
    (hz : 0 < z.im) (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (d : ℝ) :
    ∫ x : ι → ℝ, ‖(fromBlocks A
          (replicateCol Unit fun i => (((√(Fintype.card ι))⁻¹ * x i : ℝ) : ℂ))
          (replicateRow Unit fun i => (((√(Fintype.card ι))⁻¹ * x i : ℝ) : ℂ))
          (of fun _ _ => (d : ℂ)) - z • 1)⁻¹ (Sum.inr ()) (Sum.inr ()) -
          (-z - (Fintype.card ι : ℂ)⁻¹ * ((A - z • 1)⁻¹).trace)⁻¹‖ ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (|d| + √((2 + κ) / Fintype.card ι) / z.im) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsq : ((√(Fintype.card ι : ℝ))⁻¹) ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hN.le]
  have hsqC : (((√(Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) ^ 2 = (Fintype.card ι : ℂ)⁻¹ := by
    rw [← ofReal_pow, hsq]
    push_cast
    rfl
  have h := integral_norm_cavity_resolvent_sub_le hA hz h1 h2 h4 hκ hmom
    (√(Fintype.card ι))⁻¹ d
  rw [hsqC, hsq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
    (inv_nonneg.2 (sq_nonneg _)))
  have hfrob : ∑ i, ∑ j, ‖(A - z • 1)⁻¹ i j‖ ^ 2 ≤ Fintype.card ι * ((z.im)⁻¹) ^ 2 := by
    rw [Finset.sum_comm]
    exact hA.sum_norm_sq_inv_le hz.ne'
  have hle : √((2 + κ) * ∑ i, ∑ j, ‖(A - z • 1)⁻¹ i j‖ ^ 2) ≤
      √((2 + κ) * Fintype.card ι) * (z.im)⁻¹ := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrob (by linarith))).trans_eq ?_
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (by linarith) hN.le),
      Real.sqrt_sq (inv_nonneg.2 hz.le)]
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hN.le)).trans_eq ?_
  rw [Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith), div_eq_mul_inv,
    div_eq_mul_inv]
  have hs : (Fintype.card ι : ℝ)⁻¹ * √(Fintype.card ι) = (√(Fintype.card ι : ℝ))⁻¹ := by
    rw [inv_mul_eq_div, Real.sqrt_div_self]
  rw [← hs]
  ring

end SpinGlasses
