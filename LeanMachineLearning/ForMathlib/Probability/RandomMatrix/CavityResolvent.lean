/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.BorderedResolvent
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.InvSubInv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance

/-!
# The cavity method for the resolvent (Zdeborová–Krzakala, Section 3.3)

Add one row and one column `aᵢ = σᵢ xᵢ` (and the diagonal entry `d`) to a Hermitian matrix `A`,
where the entries `xᵢ` are independent, centred, of unit variance and with fourth moment at most
`3 + κ`, and `σ` is a variance profile. The corner entry of the new resolvent is
`(d - z - aᵀ R a)⁻¹` with `R = (A - z)⁻¹`, and it is close in `L¹` to `(-z - ∑ᵢ σᵢ² R_ii)⁻¹`:

`E |… | ≤ η⁻² (|d| + √((2 + κ) ∑ σᵢ² σⱼ² |R_ij|²))`, `η = Im z`.

This replaces two heuristics of the notes: the off-diagonal entries of `R` are not assumed small,
and `E[1/X] ≈ 1/E[X]` is proved with an explicit error. If `|σᵢ| ≤ s`, the error is at most
`η⁻² (|d| + s² √((2 + κ) N) / η)` (`integral_norm_cavity_resolvent_sub_le_of_abs_le`). The constant
profile `σᵢ² = 1/N` gives Wigner matrices; the row estimate `integral_norm_resolvent_apply_sub_le`
integrates this one over the rest of the matrix.
-/

@[expose] public section

open MeasureTheory Matrix Complex

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {z : ℂ}
  {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- **The cavity estimate** (Zdeborová–Krzakala, Section 3.3): the corner entry of the resolvent
of the bordered matrix is close in `L¹` to `(-z - ∑ᵢ σᵢ² R_ii)⁻¹`, `R = (A - z)⁻¹`. -/
theorem integral_norm_cavity_resolvent_sub_le (hA : A.IsHermitian) (hz : 0 < z.im)
    (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (σ : ι → ℝ) (d : ℝ) :
    ∫ x : ι → ℝ, ‖(fromBlocks A (replicateCol Unit fun i => ((σ i * x i : ℝ) : ℂ))
          (replicateRow Unit fun i => ((σ i * x i : ℝ) : ℂ)) (of fun _ _ => (d : ℂ)) - z • 1)⁻¹
          (Sum.inr ()) (Sum.inr ()) -
          (-z - ∑ i, (σ i : ℂ) ^ 2 * (A - z • 1)⁻¹ i i)⁻¹‖ ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ *
        (|d| + √((2 + κ) * ∑ i, ∑ j, (σ i * σ j) ^ 2 * ‖(A - z • 1)⁻¹ i j‖ ^ 2)) := by
  set R : Matrix ι ι ℂ := (A - z • 1)⁻¹ with hR
  set C : Matrix ι ι ℂ := Matrix.of fun i j => (σ i : ℂ) * R i j * σ j with hC
  set S : (ι → ℝ) → ℂ := fun x =>
    ∑ p : ι × ι, C p.1 p.2 * ((x p.1 * x p.2 - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ) with hS
  set X : (ι → ℝ) → ℂ := fun x => (d : ℂ) - z -
    (fun i => ((σ i * x i : ℝ) : ℂ)) ⬝ᵥ R *ᵥ (fun i => ((σ i * x i : ℝ) : ℂ)) with hXdef
  set m : ℂ := -z - ∑ i, (σ i : ℂ) ^ 2 * R i i with hm
  -- the quadratic form is the centred one plus `∑ σᵢ² R_ii`
  have hquad : ∀ x, (fun i => ((σ i * x i : ℝ) : ℂ)) ⬝ᵥ R *ᵥ (fun i => ((σ i * x i : ℝ) : ℂ)) =
      S x + ∑ i, (σ i : ℂ) ^ 2 * R i i := by
    intro x
    have htr : ∑ i, (σ i : ℂ) ^ 2 * R i i =
        ∑ p : ι × ι, C p.1 p.2 * if p.1 = p.2 then 1 else 0 := by
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      exact Finset.sum_congr rfl fun i _ => by rw [hC, Matrix.of_apply, sq, mul_right_comm]
    rw [hS, htr, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    simp only [hC, Matrix.of_apply, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  have hXm : ∀ x, X x - m = d - S x := fun x => by
    simp only [hXdef, hm, hquad]
    ring
  have hstar : ∀ x : ι → ℝ, star (fun i => ((σ i * x i : ℝ) : ℂ)) =
      fun i => ((σ i * x i : ℝ) : ℂ) := fun x => funext fun i => Complex.conj_ofReal _
  have hXη : ∀ x, z.im ≤ ‖X x‖ := fun x =>
    le_trans (le_mul_of_one_le_right hz.le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => sq_nonneg _))) (hA.le_norm_bordered_schur hz (hstar x) d)
  have hmη : z.im ≤ ‖m‖ := by
    have h := hA.le_norm_neg_sub_sum_mul_inv_apply hz (w := fun i => σ i ^ 2) fun i => sq_nonneg _
    simpa only [ofReal_pow] using h
  -- square integrability of `S` and its variance bound
  obtain ⟨hSLp, hS2⟩ :=
    ProbabilityTheory.integral_norm_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom C
  have hCnorm : ∑ i, ∑ j, ‖C i j‖ ^ 2 = ∑ i, ∑ j, (σ i * σ j) ^ 2 * ‖R i j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [hC, Matrix.of_apply, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  rw [hCnorm] at hS2
  have hSm : Measurable S := by
    simp only [hS]
    fun_prop
  have hS1 : ∫ x, ‖S x‖ ∂(Measure.pi ν) ≤
      √((2 + κ) * ∑ i, ∑ j, (σ i * σ j) ^ 2 * ‖R i j‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact (MeasureTheory.sq_integral_le_integral_sq
      ((memLp_two_iff_integrable_sq_norm hSm.aestronglyMeasurable).1 hSLp)).trans hS2
  have hSi : Integrable (fun x => ‖S x‖) (Measure.pi ν) := (hSLp.integrable (by norm_num)).norm
  have hbound : ∀ x, ‖X x - m‖ ≤ |d| + ‖S x‖ := fun x => by
    rw [hXm]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_real, Real.norm_eq_abs]
  have hXm_int : Integrable (fun x => ‖X x - m‖) (Measure.pi ν) := by
    refine ((integrable_const |d|).add hSi).mono' ?_
      (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hbound x)
    simp only [hXm]
    exact (measurable_const.sub hSm).norm.aestronglyMeasurable
  -- assemble
  have hentry : ∀ x, (fromBlocks A (replicateCol Unit fun i => ((σ i * x i : ℝ) : ℂ))
      (replicateRow Unit fun i => ((σ i * x i : ℝ) : ℂ)) (of fun _ _ => (d : ℂ)) - z • 1)⁻¹
      (Sum.inr ()) (Sum.inr ()) = (X x)⁻¹ := fun x =>
    hA.inv_fromBlocks_sub_smul_one_apply_inr hz (hstar x) d
  simp only [hentry]
  refine (integral_norm_inv_sub_inv_le (Y := fun _ => m) hz (Filter.Eventually.of_forall hXη)
    (Filter.Eventually.of_forall fun _ => hmη) hXm_int).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
  calc ∫ x, ‖X x - m‖ ∂(Measure.pi ν) ≤ ∫ x, (|d| + ‖S x‖) ∂(Measure.pi ν) :=
        integral_mono hXm_int ((integrable_const _).add hSi) hbound
    _ = |d| + ∫ x, ‖S x‖ ∂(Measure.pi ν) := by
        rw [integral_add (integrable_const _) hSi]
        simp
    _ ≤ _ := by gcongr

/-- **The cavity estimate for a bounded profile**: if `|σᵢ| ≤ s`, the error is at most
`η⁻² (|d| + s² √((2 + κ) N) / η)`, uniformly in the Hermitian matrix `A`. -/
theorem integral_norm_cavity_resolvent_sub_le_of_abs_le (hA : A.IsHermitian) (hz : 0 < z.im)
    (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) {σ : ι → ℝ} {s : ℝ} (hσ : ∀ i, |σ i| ≤ s) (d : ℝ) :
    ∫ x : ι → ℝ, ‖(fromBlocks A (replicateCol Unit fun i => ((σ i * x i : ℝ) : ℂ))
          (replicateRow Unit fun i => ((σ i * x i : ℝ) : ℂ)) (of fun _ _ => (d : ℂ)) - z • 1)⁻¹
          (Sum.inr ()) (Sum.inr ()) -
          (-z - ∑ i, (σ i : ℂ) ^ 2 * (A - z • 1)⁻¹ i i)⁻¹‖ ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (|d| + s ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im)) := by
  refine (integral_norm_cavity_resolvent_sub_le hA hz h1 h2 h4 hκ hmom σ d).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (inv_nonneg.2 (sq_nonneg _)))
  have hfrob : ∑ i, ∑ j, (σ i * σ j) ^ 2 * ‖(A - z • 1)⁻¹ i j‖ ^ 2 ≤
      (s ^ 2) ^ 2 * (Fintype.card ι * (z.im⁻¹) ^ 2) := by
    have hle : ∀ i j, (σ i * σ j) ^ 2 * ‖(A - z • 1)⁻¹ i j‖ ^ 2 ≤
        (s ^ 2) ^ 2 * ‖(A - z • 1)⁻¹ i j‖ ^ 2 := fun i j => by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [mul_pow, sq (s ^ 2)]
      exact mul_le_mul (sq_le_sq' (abs_le.1 (hσ i)).1 (abs_le.1 (hσ i)).2)
        (sq_le_sq' (abs_le.1 (hσ j)).1 (abs_le.1 (hσ j)).2) (sq_nonneg _) (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j).trans ?_
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (hA.sum_norm_sq_inv_le hz.ne') (sq_nonneg _)
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrob (by linarith))).trans_eq ?_
  rw [show (2 + κ) * ((s ^ 2) ^ 2 * (Fintype.card ι * (z.im⁻¹) ^ 2)) =
      (s ^ 2 * z.im⁻¹) ^ 2 * ((2 + κ) * Fintype.card ι) by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hz.le)), mul_assoc, inv_mul_eq_div]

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
    rw [← ofReal_pow, hsq, ofReal_inv, ofReal_natCast]
  have h := integral_norm_cavity_resolvent_sub_le_of_abs_le hA hz h1 h2 h4 hκ hmom
    (σ := fun _ => (√(Fintype.card ι : ℝ))⁻¹) (fun _ => (abs_of_nonneg (by positivity)).le) d
  simp only [hsqC, hsq, ← Finset.mul_sum] at h
  refine h.trans_eq ?_
  rw [← mul_div_assoc, show (2 + κ) / (Fintype.card ι : ℝ) =
      ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ((2 + κ) * Fintype.card ι) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end ProbabilityTheory
