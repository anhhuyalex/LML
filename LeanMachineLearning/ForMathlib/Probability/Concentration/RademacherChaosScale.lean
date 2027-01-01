/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.HansonWright

/-!
# The scale in the exponential inequality for a Rademacher chaos

Let `x` be a vector of independent signs, and let `M` be a symmetric matrix with a zero diagonal.
The quadratic form `Z = x ⬝ᵥ M *ᵥ x` is sub-gamma with the variance factor `16 E |M x|²` and a scale
proportional to the operator norm of `M`, by
`ProbabilityTheory.hasSubgammaMGF_ciSup_dotProduct_mulVec_pi`. Exercise 6.9 of the book of
Boucheron, Lugosi and Massart has a scale proportional to the square `B` of this norm. Such a bound
would have the wrong homogeneity. If `M` is multiplied by a small number `c` and `s` by `c⁻¹`, then
`B s` tends to zero, and the bound becomes `log E exp (s Z) ≤ 8 s² E |M x|²` for all `s`. This fails
for a multiple of the matrix with the entries one outside the diagonal: with `n` signs the event
that all signs agree has the probability `2 ^ (1 - n)`, and on this event `Z` is of the order `n²`.

## Main results

* `ProbabilityTheory.exists_lt_log_mgf_dotProduct_mulVec_pi_rademacherMeasure`: a counterexample
  with 65 signs.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 6.9.
-/

public section

open MeasureTheory Real Matrix TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The expectation of a quadratic form in independent signs is the trace. -/
private theorem integrable_and_integral_dotProduct_mulVec_pi_rademacherMeasure (A : Matrix ι ι ℝ) :
    Integrable (fun x : ι → ℝ ↦ x ⬝ᵥ A *ᵥ x) (Measure.pi fun _ ↦ rademacherMeasure) ∧
      ∫ x, x ⬝ᵥ A *ᵥ x ∂Measure.pi (fun _ : ι ↦ rademacherMeasure) = A.trace := by
  have hlaw (i : ι) : HasLaw (fun x : ι → ℝ ↦ x i) rademacherMeasure
      (Measure.pi fun _ ↦ rademacherMeasure) :=
    (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).hasLaw
  have h := iIndepFun.integral_dotProduct_mulVec_eq_sum_diag
    (iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
    (fun i ↦ hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      (measurable_pi_apply i).aemeasurable
      ((hlaw i).ae_norm_eq_one_of_rademacherMeasure.mono fun x hx ↦
        abs_le.1 (by simpa using hx.le)) (hlaw i).integral_rademacherMeasure) A
  refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  have h2 := (hlaw i).integral_pow_rademacherMeasure 2
  simp only [id_eq] at h2 ⊢
  rw [h2]
  simp

/-- The event that all signs are one gives a lower bound for the exponential moments of a continuous
function of independent signs. -/
private theorem inv_two_pow_mul_exp_le_mgf_pi_rademacherMeasure {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) (s : ℝ) :
    (2 ^ Fintype.card ι)⁻¹ * exp (s * f 1) ≤ mgf f (Measure.pi fun _ ↦ rademacherMeasure) s := by
  set P : Measure (ι → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have hcube : ∀ᵐ x ∂P, x ∈ Metric.closedBall (0 : ι → ℝ) 1 := by
    have h (i : ι) : ∀ᵐ x ∂P, ‖x i‖ = 1 :=
      (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).hasLaw
        |>.ae_norm_eq_one_of_rademacherMeasure
    filter_upwards [ae_all_iff.2 h] with x hx
    exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ (hx i).le)
  have hi : Integrable (fun x ↦ exp (s * f x)) P := by
    have h := (by fun_prop : Continuous fun x ↦ exp (s * f x)).continuousOn.integrableOn_compact
      (μ := P) (isCompact_closedBall 0 1)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hcube] at h
  have hP : P.real {1} = (2 ^ Fintype.card ι)⁻¹ := by
    have h : ({1} : Set (ι → ℝ)) = Set.univ.pi fun _ ↦ {1} := by
      ext x
      simp [funext_iff]
    rw [measureReal_def, h, Measure.pi_pi]
    simp [rademacherMeasure_singleton]
  have h := setIntegral_le_integral (s := {1}) hi (.of_forall fun x ↦ (exp_pos _).le)
  rwa [integral_singleton, hP, smul_eq_mul] at h

/-- The matrix with the entries `c` outside the diagonal maps `x` to `c (S - x)`, where `S` is the
sum of the coordinates. -/
private theorem smul_one_sub_one_mulVec_apply [DecidableEq ι] (c : ℝ) (x : ι → ℝ) (i : ι) :
    ((c • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1)) *ᵥ x) i = c * (∑ j, x j - x i) := by
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct]

/-- The squared length of the image under this matrix, for 65 coordinates. -/
private theorem sum_sq_smul_one_sub_one_mulVec (c : ℝ) (x : Fin 65 → ℝ) :
    ∑ i : Fin 65, ((c • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1)) *ᵥ x) i ^ 2 =
      c ^ 2 * (63 * (∑ i, x i) ^ 2 + ∑ i, x i ^ 2) := by
  have h (S : ℝ) : ∑ i : Fin 65, (c * (S - x i)) ^ 2 =
      c ^ 2 * (65 * S ^ 2 - 2 * S * ∑ i, x i + ∑ i, x i ^ 2) := by
    have h1 (i : Fin 65) : (c * (S - x i)) ^ 2 =
        c ^ 2 * (S ^ 2 - 2 * S * x i + x i ^ 2) := by ring
    simp only [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  simp only [smul_one_sub_one_mulVec_apply, h]
  ring

/-- **The scale `64 B` in the book is wrong.** There are a symmetric matrix `M` with a zero diagonal
and a number `s` with `64 B s < 1`, where `B` is a bound for the squared operator norm of `M`, such
that `log E exp (s (Z - E Z))` is larger than `16 s² / (2 (1 - 64 B s)) E |M x|²` for the quadratic
form `Z = x ⬝ᵥ M *ᵥ x` in independent signs. -/
theorem exists_lt_log_mgf_dotProduct_mulVec_pi_rademacherMeasure :
    ∃ (M : Matrix (Fin 65) (Fin 65) ℝ) (B : ℝ≥0) (s : ℝ), M.IsSymm ∧ (∀ i, M i i = 0) ∧
      (∀ x, ∑ i, (M *ᵥ x) i ^ 2 ≤ B * ∑ i, x i ^ 2) ∧ 0 < s ∧ 64 * B * s < 1 ∧
      16 * s ^ 2 / (2 * (1 - 64 * B * s)) *
          ∫ x, ∑ i, (M *ᵥ x) i ^ 2 ∂Measure.pi (fun _ ↦ rademacherMeasure) <
        log (mgf (fun x ↦ x ⬝ᵥ M *ᵥ x -
          ∫ y, y ⬝ᵥ M *ᵥ y ∂Measure.pi (fun _ ↦ rademacherMeasure))
          (Measure.pi fun _ ↦ rademacherMeasure) s) := by
  set J : Matrix (Fin 65) (Fin 65) ℝ := Matrix.of fun _ _ ↦ 1
  set c : ℝ := 1 / 2 ^ 14
  set P : Measure (Fin 65 → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have hM0 (i : Fin 65) : (c • (J - 1)) i i = 0 := by simp [J]
  refine ⟨c • (J - 1), 1 / 2 ^ 16, 2 ^ 9, ?_, hM0, fun x ↦ ?_, by positivity, by norm_num, ?_⟩
  · exact (IsSymm.sub (by ext; simp [J]) isSymm_one).smul c
  · have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    rw [sum_sq_smul_one_sub_one_mulVec]
    push_cast [c]
    linarith
  -- The mean squared length is `65 · 64 c²`.
  have hW : ∫ x, ∑ i, ((c • (J - 1)) *ᵥ x) i ^ 2 ∂P = 4160 * c ^ 2 := by
    have h (x : Fin 65 → ℝ) : ∑ i, ((c • (J - 1)) *ᵥ x) i ^ 2 =
        x ⬝ᵥ (c ^ 2 • ((63 : ℝ) • J + 1)) *ᵥ x := by
      rw [sum_sq_smul_one_sub_one_mulVec]
      have hJ : J *ᵥ x = fun _ ↦ ∑ i, x i := by ext; simp [J, mulVec, dotProduct]
      have h3 : x ⬝ᵥ (fun _ ↦ ∑ i, x i) = (∑ i, x i) ^ 2 := by
        rw [dotProduct, ← Finset.sum_mul, sq]
      have h4 : x ⬝ᵥ x = ∑ i, x i ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq _).symm
      simp only [smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add, hJ, h3, h4,
        smul_eq_mul]
    simp only [h]
    rw [(integrable_and_integral_dotProduct_mulVec_pi_rademacherMeasure _).2]
    simp [trace, J]
    ring
  have hZ : ∫ y, y ⬝ᵥ (c • (J - 1)) *ᵥ y ∂P = 0 := by
    rw [(integrable_and_integral_dotProduct_mulVec_pi_rademacherMeasure _).2, trace]
    exact Finset.sum_eq_zero fun i _ ↦ hM0 i
  simp only [hW, hZ, sub_zero]
  -- On the event that all signs are one, `Z = 65 · 64 c`.
  have hone : (1 : Fin 65 → ℝ) ⬝ᵥ (c • (J - 1)) *ᵥ 1 = 4160 * c := by
    simp only [dotProduct, smul_one_sub_one_mulVec_apply, J]
    simp
    ring
  have hmgf := inv_two_pow_mul_exp_le_mgf_pi_rademacherMeasure
    (by fun_prop : Continuous fun x ↦ x ⬝ᵥ (c • (J - 1)) *ᵥ x) (2 ^ 9)
  rw [hone, Fintype.card_fin] at hmgf
  refine lt_of_lt_of_le ?_ (log_le_log (by positivity) hmgf)
  rw [log_mul (by positivity) (exp_ne_zero _), log_exp, log_inv, log_pow]
  have := log_two_lt_d9
  norm_num [c]
  linarith

end ProbabilityTheory
