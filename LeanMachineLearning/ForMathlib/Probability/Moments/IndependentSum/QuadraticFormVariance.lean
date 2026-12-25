/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Real.HolderTripleExponents
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Basic

/-!
# The variance of a quadratic form in independent coordinates

For `x` with independent coordinates of law `ν`, centred, of unit variance and finite fourth moment
`μ₄`, and any real matrix `C`,

`E (∑ᵢⱼ Cᵢⱼ (xᵢ xⱼ - δᵢⱼ))² = ∑ᵢⱼ Cᵢⱼ (Cᵢⱼ + Cⱼᵢ) + (μ₄ - 3) ∑ᵢ Cᵢᵢ²`,

hence it is at most `(2 + (μ₄ - 3)₊) ‖C‖_F²`; the bound also holds for complex `C`. No Gaussianity
is used.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (ν i)]

omit [DecidableEq ι] in
/-- A coordinate of a vector with independent entries has the integrability of its marginal. -/
theorem memLp_eval_pi {p : ℝ≥0∞} (i : ι) (h : MemLp (fun y => y) p (ν i)) :
    MemLp (fun x : ι → ℝ => x i) p (Measure.pi ν) :=
  h.comp_measurePreserving (measurePreserving_eval ν i)

/-- Integral of a monomial in independent coordinates: it factorizes over the coordinates. -/
theorem integral_mul_eval_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (i j : ι) :
    ∫ x : ι → ℝ, x i * x j ∂(Measure.pi ν) = if i = j then 1 else 0 := by
  have hx : ∀ x : ι → ℝ, x i * x j =
      ∏ m, x m ^ ((if m = i then 1 else 0) + if m = j then 1 else 0 : ℕ) := fun x => by
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hx]
  rw [integral_fintype_prod_eq_prod (fun m y => y ^ ((if m = i then 1 else 0) +
    if m = j then 1 else 0 : ℕ))]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun m _ => ?_
    by_cases hm : m = i <;> simp [hm, h2 i]
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [h, h1 i]

omit [DecidableEq ι] in
/-- **The mean of a quadratic form** in independent centred unit-variance coordinates is the trace
of its matrix. -/
theorem integral_quadForm_eq_trace_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0)
    (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (hL2 : ∀ i, MemLp (fun y => y) 2 (ν i))
    (C : Matrix ι ι ℝ) :
    ∫ x : ι → ℝ, ∑ i, ∑ j, C i j * (x i * x j) ∂(Measure.pi ν) = C.trace := by
  classical
  have hi : ∀ i j, Integrable (fun x : ι → ℝ => C i j * (x i * x j)) (Measure.pi ν) := fun i j =>
    ((memLp_eval_pi i (hL2 i)).integrable_mul (memLp_eval_pi j (hL2 j))).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp [integral_const_mul, integral_mul_eval_pi h1 h2, Matrix.diag]

/-- **The four-point function of independent centred unit-variance coordinates.** -/
theorem integral_mul_four_eval_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (i j k l : ι) :
    ∫ x : ι → ℝ, x i * x j * x k * x l ∂(Measure.pi ν) =
      (if i = j ∧ k = l then 1 else 0) + (if i = k ∧ j = l then 1 else 0) +
        (if i = l ∧ j = k then 1 else 0) +
        ((∫ y, y ^ 4 ∂ν i) - 3) * if i = j ∧ j = k ∧ k = l then 1 else 0 := by
  set e : ι → ℕ := fun m => (if m = i then 1 else 0) + (if m = j then 1 else 0) +
    (if m = k then 1 else 0) + (if m = l then 1 else 0) with he
  have hx : ∀ x : ι → ℝ, x i * x j * x k * x l = ∏ m, x m ^ e m := fun x => by
    simp only [he, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hx]
  rw [integral_fintype_prod_eq_prod (fun m y => y ^ e m)]
  have pair : ∀ a b, a ≠ b → (∀ m, e m = 2 * ((if m = a then 1 else 0) + if m = b then 1 else 0)) →
      ∏ m, ∫ y, y ^ e m ∂ν m = 1 := fun a b hab h => Finset.prod_eq_one fun m _ => by
    rw [h m]
    by_cases ha : m = a
    · subst ha; simp [hab, h2]
    · by_cases hb : m = b
      · subst hb; simp [ha, h2]
      · simp [ha, hb]
  have zero : ∀ m, e m = 1 → ∏ m, ∫ y, y ^ e m ∂ν m = 0 := fun m h =>
    Finset.prod_eq_zero (Finset.mem_univ m) (by simp [h, h1 m])
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik
        rw [Finset.prod_eq_single i]
        · have : e i = 4 := by simp [he]
          simp [this]
          ring
        · exact fun m _ hm => by simp [show e m = 0 by simp [he, hm]]
        · simp
      · rw [pair _ _ hik fun m => by simp only [he]; ring]
        simp [hik]
    · by_cases hik : i = k
      · subst hik
        simp [zero l (by simp [he, Ne.symm hkl]), hkl]
      · simp [zero k (by simp [he, Ne.symm hik, hkl]), hkl, hik]
  · by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        rw [pair _ _ hij fun m => by simp only [he]; ring]
        simp [hij, Ne.symm hij]
      · simp [zero j (by simp [he, Ne.symm hij, hjl]), hij, hjl, Ne.symm hij]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          rw [pair _ _ hij fun m => by simp only [he]; ring]
          simp [hij]
        · simp [zero j (by simp [he, Ne.symm hij, hjk]), hij, hik, hjk]
      · simp [zero i (by simp [he, hij, hik, hil]), hij, hik, hil]

omit [DecidableEq ι] in
/-- Products of four coordinates are integrable. -/
theorem integrable_mul_four_eval_pi (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) (i j k l : ι) :
    Integrable (fun x : ι → ℝ => x i * x j * x k * x l) (Measure.pi ν) := by
  have m := fun i => memLp_eval_pi (ν := ν) i (h4 i)
  have hij : MemLp (fun x : ι → ℝ => x i * x j) 2 (Measure.pi ν) := (m i).fun_mul (m j)
  have hkl : MemLp (fun x : ι → ℝ => x k * x l) 2 (Measure.pi ν) := (m k).fun_mul (m l)
  refine (hij.integrable_mul hkl).congr (Filter.Eventually.of_forall fun x => ?_)
  simp [mul_assoc]

/-- **The covariance of two centred products** `xᵢ xⱼ - δᵢⱼ` and `xₖ xₗ - δₖₗ` of independent
centred unit-variance coordinates. -/
theorem integral_centered_mul_centered_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0)
    (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) (i j k l : ι) :
    Integrable (fun x : ι → ℝ => (x i * x j - if i = j then 1 else 0) *
        (x k * x l - if k = l then 1 else 0)) (Measure.pi ν) ∧
      ∫ x : ι → ℝ, (x i * x j - if i = j then 1 else 0) * (x k * x l - if k = l then 1 else 0)
          ∂(Measure.pi ν) =
        (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) +
          ((∫ y, y ^ 4 ∂ν i) - 3) * if i = j ∧ j = k ∧ k = l then 1 else 0 := by
  have h2int : ∀ i j : ι, Integrable (fun x : ι → ℝ => x i * x j) (Measure.pi ν) := fun i j =>
    (memLp_eval_pi i ((h4 i).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))).integrable_mul
      (memLp_eval_pi j ((h4 j).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)))
  have hterm : ∀ x : ι → ℝ,
      (x i * x j - if i = j then 1 else 0) * (x k * x l - if k = l then 1 else 0) =
      x i * x j * x k * x l - (if k = l then 1 else 0) * (x i * x j) -
        (if i = j then 1 else 0) * (x k * x l) +
        (if i = j then 1 else 0) * (if k = l then 1 else 0) := fun x => by ring
  simp_rw [hterm]
  have i4 := integrable_mul_four_eval_pi h4 i j k l
  have i2 := (h2int i j).const_mul (if k = l then 1 else 0)
  have i3 := (h2int k l).const_mul (if i = j then 1 else 0)
  refine ⟨((i4.sub i2).sub i3).add (integrable_const _), ?_⟩
  rw [integral_add (by exact (i4.sub i2).sub i3) (integrable_const _),
    integral_sub (by exact i4.sub i2) i3, integral_sub i4 i2]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_mul_four_eval_pi h1 h2, integral_mul_eval_pi h1 h2, ite_and]
  split_ifs <;> ring

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- The diagonal terms of the variance of a quadratic form. -/
private theorem sum_mul_ite_diagonal_eq (C : Matrix ι ι ℝ) :
    ∑ p : ι × ι, ∑ q : ι × ι, C p.1 p.2 * C q.1 q.2 * (((∫ y, y ^ 4 ∂ν p.1) - 3) *
        if p.1 = p.2 ∧ p.2 = q.1 ∧ q.1 = q.2 then 1 else 0) =
      ∑ i, ((∫ y, y ^ 4 ∂ν i) - 3) * (C i i * C i i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (i, i)]
    · simp
      ring
    · intro q _ hq
      rw [ite_eq_right, mul_zero, mul_zero]
      rintro ⟨-, h, h'⟩
      dsimp only at h h'
      exact hq (Prod.ext h.symm (h'.symm.trans h.symm))
    · simp
  · intro j _ hj
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right, mul_zero, mul_zero]
    rintro ⟨h, -⟩
    exact hj h.symm
  · simp

/-- **Variance of a quadratic form in independent coordinates** with mean zero, unit variance and
finite fourth moments. -/
theorem integral_sq_quadForm_sub_trace_eq_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0)
    (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (h4 : ∀ i, MemLp (fun y => y) 4 (ν i))
    (C : Matrix ι ι ℝ) :
    ∫ x : ι → ℝ, (∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)) ^ 2
        ∂(Measure.pi ν) =
      ∑ i, ∑ j, C i j * (C i j + C j i) + ∑ i, ((∫ y, y ^ 4 ∂ν i) - 3) * C i i ^ 2 := by
  have hsq : ∀ x : ι → ℝ,
      (∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)) ^ 2 =
      ∑ p : ι × ι, ∑ q : ι × ι, C p.1 p.2 * C q.1 q.2 *
        ((x p.1 * x p.2 - if p.1 = p.2 then 1 else 0) *
          (x q.1 * x q.2 - if q.1 = q.2 then 1 else 0)) := fun x => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hint := fun p q : ι × ι => (integral_centered_mul_centered_pi h1 h2 h4
    p.1 p.2 q.1 q.2).1.const_mul (C p.1 p.2 * C q.1 q.2)
  simp_rw [hsq]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
  simp_rw [integral_finsetSum _ fun q _ => hint _ q, integral_const_mul,
    (integral_centered_mul_centered_pi h1 h2 h4 _ _ _ _).2, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ p : ι × ι, ∑ q : ι × ι,
      C p.1 p.2 * C q.1 q.2 * (if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0) =
      ∑ i, ∑ j, C i j * C i j := by
    rw [← Fintype.sum_prod_type' (f := fun i j => C i j * C i j)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [← Prod.ext_iff]
  have e2 : ∑ p : ι × ι, ∑ q : ι × ι,
      C p.1 p.2 * C q.1 q.2 * (if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0) =
      ∑ i, ∑ j, C i j * C j i := by
    rw [← Fintype.sum_prod_type' (f := fun i j => C i j * C j i)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p.swap]
    · simp
    · intro q _ hq
      rw [ite_eq_right, mul_zero]
      rintro ⟨h, h'⟩
      exact hq (Prod.ext (by simp [h']) (by simp [h]))
    · simp
  rw [e1, e2, sum_mul_ite_diagonal_eq, ← Finset.sum_add_distrib]
  simp only [sq]

omit [DecidableEq ι] in
/-- **Variance of a diagonal quadratic form** in independent coordinates with mean zero, unit
variance and finite fourth moments. -/
theorem integral_sq_sum_mul_sq_sub_one_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0)
    (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) (t : ι → ℝ) :
    ∫ x : ι → ℝ, (∑ i, t i * (x i ^ 2 - 1)) ^ 2 ∂(Measure.pi ν) =
      ∑ i, ((∫ y, y ^ 4 ∂ν i) - 1) * t i ^ 2 := by
  classical
  have h := integral_sq_quadForm_sub_trace_eq_pi h1 h2 h4 (Matrix.diagonal t)
  simp only [Fintype.sum_prod_type, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two, ← Finset.sum_add_distrib] at h
  rw [h]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The variance bound** `(2 + κ) ‖C‖_F²` for `E[y⁴] ≤ 3 + κ`. -/
theorem integral_sq_quadForm_sub_trace_le_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0)
    (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (h4 : ∀ i, MemLp (fun y => y) 4 (ν i))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (C : Matrix ι ι ℝ) :
    ∫ x : ι → ℝ, (∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)) ^ 2
        ∂(Measure.pi ν) ≤ (2 + κ) * ∑ i, ∑ j, C i j ^ 2 := by
  rw [integral_sq_quadForm_sub_trace_eq_pi h1 h2 h4]
  have hcross : ∑ i, ∑ j, C i j * C j i ≤ ∑ i, ∑ j, C i j ^ 2 := by
    have h : ∑ i, ∑ j, C i j * C j i ≤ ∑ i, ∑ j, (C i j ^ 2 + C j i ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        nlinarith [sq_nonneg (C i j - C j i)]
    have hswap : ∑ i, ∑ j, C j i ^ 2 = ∑ i, ∑ j, C i j ^ 2 := Finset.sum_comm
    simp only [← Finset.sum_div, Finset.sum_add_distrib] at h
    rw [hswap] at h
    linarith
  have hdiag : ∑ i, ((∫ y, y ^ 4 ∂ν i) - 3) * C i i ^ 2 ≤ κ * ∑ i, ∑ j, C i j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((∫ y, y ^ 4 ∂ν i) - 3) * C i i ^ 2 ≤ κ * C i i ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hmom i]) (sq_nonneg _)
      _ ≤ κ * ∑ j, C i j ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => C i j ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hκ
  have hsplit : ∑ i, ∑ j, C i j * (C i j + C j i) =
      ∑ i, ∑ j, C i j ^ 2 + ∑ i, ∑ j, C i j * C j i := by
    simp only [mul_add, sq, Finset.sum_add_distrib]
  rw [hsplit]
  linarith

/-- A centred quadratic form in independent coordinates with finite fourth moments is
square-integrable. -/
theorem memLp_quadForm_pi (h4 : ∀ i, MemLp (fun y => y) 4 (ν i))
    (C : Matrix ι ι ℝ) :
    MemLp (fun x : ι → ℝ => ∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0))
      2 (Measure.pi ν) := by
  refine memLp_finsetSum _ fun p _ => (MemLp.sub ?_ (memLp_const _)).const_mul _
  exact (memLp_eval_pi p.1 (h4 p.1)).fun_mul (memLp_eval_pi p.2 (h4 p.2))

open Matrix in
/-- The centred quadratic form `x ⬝ C x - tr C` written over the pairs of coordinates. -/
private lemma dotProduct_mulVec_sub_trace (C : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (C *ᵥ x) - C.trace =
      ∑ p : ι × ι, C p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0) := by
  simp only [mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, dotProduct, mulVec, Matrix.trace,
    diag_apply, Finset.mul_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring)

omit [DecidableEq ι] in
open Matrix in
/-- A quadratic form in independent coordinates with finite fourth moments is
square-integrable. -/
theorem memLp_dotProduct_mulVec_pi (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) (C : Matrix ι ι ℝ) :
    MemLp (fun x : ι → ℝ => x ⬝ᵥ (C *ᵥ x)) 2 (Measure.pi ν) := by
  classical
  refine ((memLp_quadForm_pi h4 C).add (memLp_const C.trace)).ae_eq (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, ← dotProduct_mulVec_sub_trace, sub_add_cancel]

omit [DecidableEq ι] in
open Matrix in
/-- **Chebyshev's inequality for a quadratic form:** `x ⬝ C x` deviates from `tr C` by `η` with
probability at most `(2 + κ) ∑ Cᵢⱼ² / η²`. -/
theorem measure_abs_quadForm_sub_trace_ge_le_pi
    (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (C : Matrix ι ι ℝ) {η : ℝ} (hη : 0 < η) :
    Measure.pi ν {x | η ≤ |x ⬝ᵥ (C *ᵥ x) - C.trace|} ≤
      ENNReal.ofReal ((2 + κ) * (∑ i, ∑ j, C i j ^ 2) / η ^ 2) := by
  classical
  have hsq : {x : ι → ℝ | η ≤ |x ⬝ᵥ (C *ᵥ x) - C.trace|} =
      {x | η ^ 2 ≤ (x ⬝ᵥ (C *ᵥ x) - C.trace) ^ 2} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← sq_abs (x ⬝ᵥ (C *ᵥ x) - C.trace),
      pow_le_pow_iff_left₀ hη.le (abs_nonneg _) two_ne_zero]
  have hint : Integrable (fun x => (x ⬝ᵥ (C *ᵥ x) - C.trace) ^ 2) (Measure.pi ν) := by
    simp only [dotProduct_mulVec_sub_trace]
    exact (memLp_quadForm_pi h4 C).integrable_sq
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint (η ^ 2)
  rw [hsq, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 (h.trans ?_))
  simp only [dotProduct_mulVec_sub_trace]
  exact integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom C

omit [DecidableEq ι] in
open Matrix in
/-- **Chebyshev's inequality for a linear plus a centred quadratic form:**
`2 w ⬝ x + (x ⬝ A x - tr A)` exceeds `η` with probability at most
`16 ‖w‖² / η² + 4 (2 + κ) ∑ Aᵢⱼ² / η²`. -/
theorem measure_le_abs_two_mul_dotProduct_add_quadForm_pi
    (h1 : ∀ i, ∫ y, y ∂ν i = 0) (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1)
    (h4 : ∀ i, MemLp (fun y => y) 4 (ν i)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (w : ι → ℝ) (A : Matrix ι ι ℝ) {η : ℝ}
    (hη : 0 < η) :
    Measure.pi ν {x | η ≤ |2 * (w ⬝ᵥ x) + (x ⬝ᵥ (A *ᵥ x) - A.trace)|} ≤
      ENNReal.ofReal (16 * (w ⬝ᵥ w) / η ^ 2 + 4 * (2 + κ) * (∑ i, ∑ j, A i j ^ 2) / η ^ 2) := by
  classical
  have hww (x : ι → ℝ) : x ⬝ᵥ (vecMulVec w w *ᵥ x) = (w ⬝ᵥ x) ^ 2 := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul]
    rw [smul_eq_mul, dotProduct_comm x w, sq]
  have hlin : Measure.pi ν {x | (η / 4) ^ 2 ≤ (w ⬝ᵥ x) ^ 2} ≤
      ENNReal.ofReal (16 * (w ⬝ᵥ w) / η ^ 2) := by
    have hint : Integrable (fun x => (w ⬝ᵥ x) ^ 2) (Measure.pi ν) := by
      simp only [← hww]
      exact (memLp_dotProduct_mulVec_pi h4 _).integrable one_le_two
    have hE : ∫ x, (w ⬝ᵥ x) ^ 2 ∂(Measure.pi ν) = w ⬝ᵥ w := by
      have h := integral_quadForm_eq_trace_pi h1 h2
        (fun i => (h4 i).mono_exponent (by norm_num)) (vecMulVec w w)
      rw [trace_vecMulVec] at h
      refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h
      rw [sq, dotProduct, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [vecMulVec_apply]
        ring
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hint
      ((η / 4) ^ 2)
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hE, ← le_div_iff₀' (by positivity)] at h
    exact h.trans_eq (by field_simp; ring)
  have hquad := measure_abs_quadForm_sub_trace_ge_le_pi h1 h2 h4 hκ hmom A (half_pos hη)
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le
    {x | (η / 4) ^ 2 ≤ (w ⬝ᵥ x) ^ 2} {x | η / 2 ≤ |x ⬝ᵥ (A *ᵥ x) - A.trace|}).trans
    ((add_le_add hlin hquad).trans_eq ?_))
  · by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h hx
    have h1' : |w ⬝ᵥ x| < η / 4 := abs_lt_of_sq_lt_sq h.1 (by positivity)
    have h3 := abs_add_le (2 * (w ⬝ᵥ x)) (x ⬝ᵥ (A *ᵥ x) - A.trace)
    rw [abs_mul, abs_two] at h3
    linarith [h.2]
  · have h0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h1' : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- **The variance bound for complex coefficients:**
`E ‖∑ Cᵢⱼ (xᵢ xⱼ - δᵢⱼ)‖² ≤ (2 + κ) ∑ ‖Cᵢⱼ‖²`, together with the square integrability. -/
theorem integral_norm_sq_quadForm_sub_trace_le_pi (h1 : ∀ i, ∫ y, y ∂ν i = 0)
    (h2 : ∀ i, ∫ y, y ^ 2 ∂ν i = 1) (h4 : ∀ i, MemLp (fun y => y) 4 (ν i))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ i, ∫ y, y ^ 4 ∂ν i ≤ 3 + κ) (C : Matrix ι ι ℂ) :
    MemLp (fun x : ι → ℝ => ∑ p : ι × ι,
        C p.1 p.2 * ((x p.1 * x p.2 - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ)) 2 (Measure.pi ν) ∧
      ∫ x : ι → ℝ, ‖∑ p : ι × ι,
          C p.1 p.2 * ((x p.1 * x p.2 - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ)‖ ^ 2
          ∂(Measure.pi ν) ≤ (2 + κ) * ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
  set S : (ι → ℝ) → ℂ := fun x =>
    ∑ p : ι × ι, C p.1 p.2 * ((x p.1 * x p.2 - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ) with hS
  set Cre : Matrix ι ι ℝ := Matrix.of fun i j => (C i j).re
  set Cim : Matrix ι ι ℝ := Matrix.of fun i j => (C i j).im
  have hre := memLp_quadForm_pi h4 Cre
  have him := memLp_quadForm_pi h4 Cim
  have hSsq : ∀ x, ‖S x‖ ^ 2 =
      (∑ p : ι × ι, Cre p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)) ^ 2 +
        (∑ p : ι × ι, Cim p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0)) ^ 2 := fun x => by
    have hr : (S x).re = ∑ p : ι × ι,
        Cre p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0) := by
      simp only [hS, Complex.re_sum, Complex.re_mul_ofReal, Cre, Matrix.of_apply]
    have hi : (S x).im = ∑ p : ι × ι,
        Cim p.1 p.2 * (x p.1 * x p.2 - if p.1 = p.2 then 1 else 0) := by
      simp only [hS, Complex.im_sum, Complex.im_mul_ofReal, Cim, Matrix.of_apply]
    rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
    ring
  have hSm : Measurable S := by
    simp only [hS]
    fun_prop
  refine ⟨(memLp_two_iff_integrable_sq_norm hSm.aestronglyMeasurable).2 ?_, ?_⟩
  · exact (hre.integrable_sq.add him.integrable_sq).congr
      (Filter.Eventually.of_forall fun x => (hSsq x).symm)
  · refine (integral_congr_ae (Filter.Eventually.of_forall hSsq)).trans_le ?_
    rw [integral_add hre.integrable_sq him.integrable_sq]
    refine (add_le_add (integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom Cre)
      (integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom Cim)).trans_eq ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Cre, Cim, Matrix.of_apply, sq]

end ProbabilityTheory
