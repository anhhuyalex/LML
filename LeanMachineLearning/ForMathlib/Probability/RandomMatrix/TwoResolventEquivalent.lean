/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.DeterministicEquivalent
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import Mathlib.Probability.Moments.Variance

/-!
# Deterministic equivalents for a general regulariser and for two resolvents

In the setting of `DeterministicEquivalent`, let `Ĉ` be the sample covariance, `S` the common
second moment matrix and `n` the number of samples.

First, the resolvent with a general regulariser `P + λ`, `P` positive semidefinite, satisfies
`(Ĉ + P + λ)⁻¹ ≈ (κ S + P + λ)⁻¹`, where `κ (1 + tr (S (κ S + P + λ)⁻¹) / n) = 1`. It follows
from the case `P = 0` by rescaling the samples.

Second, differentiating in `P = h B` at `h = 0` gives the equivalent of two resolvents:
`tr (A R B R) ≈ tr (A T (κ' S + B) T)`, with `R = (Ĉ + λ)⁻¹`, `T = (κ S + λ)⁻¹` and
`κ' = κ² tr (S T B T) / n / (1 - κ² tr (S T S T) / n)`. The bound is explicit at every size.

## Main results

* `ProbabilityTheory.integral_sq_trace_resolvent_add_sub_le`: a general regulariser.
* `ProbabilityTheory.integral_abs_trace_two_resolvents_sub_le`: two resolvents, at finite size.
* `ProbabilityTheory.tendsto_integral_abs_trace_two_resolvents_sub`: two resolvents, in the
  proportional limit.
* `Matrix.PosSemidef.le_one_sub_sq_mul_trace_resolvent`: the denominator of `κ'` is at least `κ`.

## References

* F. Rubio and X. Mestre, *Spectral convergence for a general class of random matrices*,
  Statistics & Probability Letters 81 (2011): deterministic equivalents with a general
  regulariser.
* F. Bach, *High-dimensional analysis of double descent for linear regression with random
  projections*, SIAM Journal on Mathematics of Data Science 6 (2024), Proposition 1: the
  two-resolvent equivalents, obtained by differentiation. There the convergence is asymptotic and
  the design is `z S^{1/2}` with independent entries.
-/

public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] {lam s v : ℝ}

/-- The sample covariance matrix. -/
local notation "𝐒[" z "]" => ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))

/-- The mean square of `qᵢ - δ` which the two moment bounds give. -/
local notation "𝐕[" v ", " s ", " lam ", " n "]" =>
  3 / lam ^ 2 * ((v + s ^ 2) / n ^ 2 + s ^ 2 / n)

/-- The error bound of the deterministic equivalent, in dimension `p` with `n` samples. -/
local notation "𝐄[" a ", " v ", " s ", " lam ", " p ", " n "]" =>
  n * a ^ 2 / (lam ^ 2 * p ^ 2) +
    (a / lam ^ 2 * (1 + p / n * (s ^ 2 / lam ^ 2)) *
      (√((s ^ 2 + v / p ^ 2) * 𝐕[v, s, lam, n]) + s / p)) ^ 2

section Rescaling

omit [Fintype ι]

/-- For `P` positive semidefinite there is a symmetric contraction `L` with
`L (P + λ) L = λ`. -/
private lemma exists_rescaling {P : Matrix d d ℝ} (hP : P.PosSemidef) (hlam : 0 < lam) :
    ∃ L : Matrix d d ℝ, L.transpose = L ∧ ‖L‖ ≤ 1 ∧ L * (P + lam • 1) * L = lam • 1 ∧
      IsUnit L.det := by
  set M := P + lam • (1 : Matrix d d ℝ) with hM
  have hMpd : M.PosDef := hP.posDef_add_smul_one hlam
  have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 hMpd.isUnit
  set L := CFC.sqrt (lam • M⁻¹) with hL
  have hpsd : (lam • M⁻¹).PosSemidef := hMpd.inv.posSemidef.smul hlam.le
  have hLpsd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have hLL : L * L = lam • M⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.2 hpsd)
  have hLT : L.transpose = L := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hLpsd.isHermitian.eq
  have h1 : (lam⁻¹ • L) * (L * M) = 1 := by
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, hLL, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hMu,
      smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  have h2 := mul_eq_one_comm.1 h1
  have hLML : L * M * L = lam • 1 := by
    rw [Matrix.mul_smul] at h2
    have h3 := congrArg (lam • ·) h2
    simpa only [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul] using h3
  refine ⟨L, hLT, ?_, hLML, ?_⟩
  · have hn : ‖L‖ * ‖L‖ = ‖lam • M⁻¹‖ := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hLpsd.isHermitian.eq, hLL]
    have hle : ‖lam • M⁻¹‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      refine (mul_le_mul_of_nonneg_left (hP.l2_opNorm_inv_add_smul_one_le hlam) hlam.le).trans_eq ?_
      exact mul_inv_cancel₀ hlam.ne'
    nlinarith [norm_nonneg L]
  · have h := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_one, Matrix.det_mul] at h
    exact IsUnit.of_mul_eq_one (M.det * (lam⁻¹ • L).det) (by rw [← mul_assoc]; exact h)

/-- The resolvent of the rescaled second moment matrix. -/
private lemma inv_rescaled {L M C N : Matrix d d ℝ} (hLML : L * M * L = N) (c : ℝ)
    (hN : N = c • 1) :
    (L * C * L + c • 1)⁻¹ = L⁻¹ * (C + M)⁻¹ * L⁻¹ := by
  have h : L * C * L + c • 1 = L * (C + M) * L := by
    rw [mul_add, add_mul, hLML, hN]
  rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]

/-- The trace against a rescaled test matrix. -/
private lemma trace_rescaled {L : Matrix d d ℝ} (hL : IsUnit L.det) (A R : Matrix d d ℝ) :
    (L * A * L * (L⁻¹ * R * L⁻¹)).trace = (A * R).trace := by
  have h : L * A * L * (L⁻¹ * R * L⁻¹) = L * (A * R) * L⁻¹ := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hL]
  rw [h, Matrix.trace_mul_comm, Matrix.nonsing_inv_mul_cancel_left _ _ hL]

/-- After rescaling, the ridge resolvent of `L S L` at `lam / κ` is that of `κ S + P + lam`. -/
private lemma inv_rescaled_ridge {L P S : Matrix d d ℝ} {κ : ℝ}
    (hLML : L * (P + lam • 1) * L = lam • 1) (hLu : IsUnit L.det) (hκ : 0 < κ)
    (hu : IsUnit (κ • S + P + lam • 1).det) :
    (L * S * L + (lam / κ) • 1)⁻¹ = κ • (L⁻¹ * (κ • S + P + lam • 1)⁻¹ * L⁻¹) := by
  have h : L * S * L + (lam / κ) • 1 = κ⁻¹ • (L * (κ • S + P + lam • 1) * L) := by
    rw [add_assoc, mul_add, add_mul, hLML, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
      inv_mul_cancel₀ hκ.ne', one_smul, smul_smul, inv_mul_eq_div]
  refine Matrix.inv_eq_right_inv ?_
  rw [h, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
  set T := κ • S + P + lam • 1
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hLu, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
    Matrix.mul_nonsing_inv _ hLu]

end Rescaling

/-- The constant of the deterministic part of the two-resolvent bound: `a`, `b`, `s` bound the
test matrix, the perturbation and the second moments, and `c` bounds `d / n`. -/
local notation "𝐂₁[" b ", " s ", " lam ", " c "]" => c * s * b / lam ^ 2 / (lam / (lam + c * s))
local notation "𝐂₂[" b ", " s ", " lam ", " c "]" => (𝐂₁[b, s, lam, c] * s + b) / lam ^ 2
local notation "𝐂₃[" b ", " s ", " lam ", " c "]" =>
  𝐂₁[b, s, lam, c] * (c * s * b / lam ^ 2) + c * s * b * 𝐂₂[b, s, lam, c] / lam
local notation "𝐂₄[" b ", " s ", " lam ", " c "]" =>
  𝐂₁[b, s, lam, c] * (c * s ^ 2 / lam ^ 2) + c * s ^ 2 * 𝐂₂[b, s, lam, c] / lam
local notation "𝐂₅[" b ", " s ", " lam ", " c "]" =>
  𝐂₃[b, s, lam, c] / (lam / (lam + c * s)) +
    c * s * b / lam ^ 2 * 𝐂₄[b, s, lam, c] / (lam / (lam + c * s)) ^ 2
local notation "𝐂[" a ", " b ", " s ", " lam ", " c "]" =>
  a * b ^ 2 / lam ^ 3 +
    a * (𝐂₅[b, s, lam, c] * s / lam ^ 2 + (𝐂₁[b, s, lam, c] * s + b) * 𝐂₂[b, s, lam, c] / lam)

section FixedPoint

variable {S B : Matrix d d ℝ}

/-- The resolvent `(κ S + λ)⁻¹` satisfies `S T S ≼ S / κ`, a parallel sum identity. -/
private lemma posSemidef_sub_mul_resolvent_mul (hS : S.PosSemidef) (hlam : 0 < lam) {κ : ℝ}
    (hκ : 0 < κ) : (κ⁻¹ • S - S * (κ • S + lam • 1)⁻¹ * S).PosSemidef := by
  have hW : (lam • (1 : Matrix d d ℝ)).PosSemidef := PosSemidef.one.smul hlam.le
  have h := ((hS.smul hκ.le).sub_mul_inv_add_mul hW
    ((hS.smul hκ.le).posDef_add_smul_one hlam)).smul (sq_nonneg κ⁻¹)
  set T := (κ • S + lam • (1 : Matrix d d ℝ))⁻¹ with hT
  have e : κ⁻¹ ^ 2 • (κ • S - κ • S * T * (κ • S)) = κ⁻¹ • S - S * T * S := by
    rw [smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      smul_smul]
    have e1 : κ⁻¹ ^ 2 * κ = κ⁻¹ := by field_simp
    rw [e1, inv_mul_cancel₀ hκ.ne', one_smul]
  rwa [e] at h

/-- A trace divided by the number of samples is bounded by the aspect ratio times the norm. -/
private lemma abs_trace_div_le {n c r : ℝ} (hn : 0 < n) (hc : Fintype.card d / n ≤ c)
    {X : Matrix d d ℝ} (hX : ‖X‖ ≤ r) : |X.trace / n| ≤ c * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hX
  rw [abs_div, abs_of_pos hn]
  refine (div_le_div_of_nonneg_right ((abs_trace_le X).trans
    (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))) hn.le).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hc hr

/-- The solution of the self-consistent equation lies between `λ / (λ + c s)` and `1`. -/
private lemma kappa_mem_Icc {P : Matrix d d ℝ} (hS : S.PosSemidef) (hP : P.PosSemidef)
    (hlam : 0 < lam) {n c κ : ℝ} (hn : 0 < n) (hc : Fintype.card d / n ≤ c) (hs : ‖S‖ ≤ s)
    (hκ : 0 < κ) (hκeq : κ * (1 + (S * (κ • S + P + lam • 1)⁻¹).trace / n) = 1) :
    κ ∈ Set.Icc (lam / (lam + c * s)) 1 := by
  have hPS : (κ • S + P).PosSemidef := (hS.smul hκ.le).add hP
  set t := (S * (κ • S + P + lam • 1)⁻¹).trace / n with ht
  have ht0 : 0 ≤ t :=
    div_nonneg (hS.trace_mul_nonneg (hPS.posDef_add_smul_one hlam).inv.posSemidef) hn.le
  have hts : t ≤ c * (s * lam⁻¹) := (le_abs_self _).trans
    (abs_trace_div_le hn hc (norm_mul_le_of_le hs (hPS.l2_opNorm_inv_add_smul_one_le hlam)))
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hn.le).trans hc
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  refine ⟨?_, by nlinarith [mul_nonneg hκ.le ht0]⟩
  rw [div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hts (mul_nonneg hκ.le hlam.le)
  have e : κ * lam * (c * (s * lam⁻¹)) = κ * (c * s) := by field_simp
  rw [e] at h
  have e' : κ * lam * t = lam - κ * lam := by linear_combination lam * hκeq
  nlinarith

/-- `κ κ' tr (S T S T') / n ≤ 1 - κ'`, so the denominators of the derivative stay away
from zero. -/
private lemma mul_trace_le (hS : S.PosSemidef) (hlam : 0 < lam) {P : Matrix d d ℝ}
    (hP : P.PosSemidef) {n κ κ' : ℝ} (hn : 0 < n) (hκ : 0 < κ) (hκ' : 0 < κ')
    (hκeq' : κ' * (1 + (S * (κ' • S + P + lam • 1)⁻¹).trace / n) = 1) :
    κ * κ' * ((S * (κ • S + lam • 1)⁻¹ * S * (κ' • S + P + lam • 1)⁻¹).trace / n)
      ≤ 1 - κ' := by
  set T := (κ • S + lam • 1)⁻¹ with hT
  set T' := (κ' • S + P + lam • 1)⁻¹ with hT'
  have hT'psd : T'.PosSemidef :=
    (((hS.smul hκ'.le).add hP).posDef_add_smul_one hlam).inv.posSemidef
  have h := (posSemidef_sub_mul_resolvent_mul hS hlam hκ).trace_mul_nonneg hT'psd
  rw [sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, sub_nonneg] at h
  have h' : κ * (S * T * S * T').trace ≤ (S * T').trace := by
    have h2 := mul_le_mul_of_nonneg_left h hκ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul] at h2
  have h'' := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' hn.le) hκ'.le
  have e : κ' * ((S * T').trace / n) = 1 - κ' := by linear_combination hκeq'
  rw [e] at h''
  refine le_of_eq_of_le ?_ h''
  ring

/-- With `κ (1 + tr (S T) / n) = 1` and `T = (κ S + λ)⁻¹`, the denominator
`1 - κ² tr (S T S T) / n` of the derivative of `κ` is at least `κ`. -/
theorem _root_.Matrix.PosSemidef.le_one_sub_sq_mul_trace_resolvent {S : Matrix d d ℝ}
    (hS : S.PosSemidef) {lam n κ : ℝ} (hlam : 0 < lam) (hn : 0 < n) (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) :
    κ ≤ 1 - κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * S * (κ • S + lam • 1)⁻¹).trace / n) := by
  have h := mul_trace_le hS hlam (P := 0) PosSemidef.zero hn hκ hκ (by rwa [add_zero])
  rw [add_zero] at h
  rw [sq]
  linarith

/-- The difference of the two deterministic resolvents. -/
private lemma resolvent_sub (hS : S.PosSemidef) (hlam : 0 < lam) {P : Matrix d d ℝ}
    (hP : P.PosSemidef) {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') :
    (κ' • S + P + lam • 1)⁻¹ - (κ • S + lam • 1)⁻¹ =
      -((κ • S + lam • 1)⁻¹ * ((κ' - κ) • S + P) * (κ' • S + P + lam • 1)⁻¹) := by
  have hu : IsUnit (κ • S + lam • 1).det := (Matrix.isUnit_iff_isUnit_det _).1
    ((hS.smul hκ.le).posDef_add_smul_one hlam).isUnit
  have hu' : IsUnit (κ' • S + P + lam • 1).det := (Matrix.isUnit_iff_isUnit_det _).1
    (((hS.smul hκ'.le).add hP).posDef_add_smul_one hlam).isUnit
  have e : (κ' - κ) • S + P = (κ' • S + P + lam • 1) - (κ • S + lam • 1) := by
    rw [sub_smul]; abel
  rw [e, ← neg_sub, Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).2 hu)
    ((Matrix.isUnit_iff_isUnit_det _).2 hu'))]

/-- The increment of `κ`: `(κh - κ) (1 - κ κh tr (S T S Th) / n) = h κ κh tr (S T B Th) / n`. -/
private lemma kappa_sub_mul (hS : S.PosSemidef) (hB : B.PosSemidef) (hlam : 0 < lam)
    {n κ κh h : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) (hκh : 0 < κh)
    (hκheq : κh * (1 + (S * (κh • S + h • B + lam • 1)⁻¹).trace / n) = 1) :
    (κh - κ) * (1 - κ * κh *
        ((S * (κ • S + lam • 1)⁻¹ * S * (κh • S + h • B + lam • 1)⁻¹).trace / n))
      = h * (κ * κh *
        ((S * (κ • S + lam • 1)⁻¹ * B * (κh • S + h • B + lam • 1)⁻¹).trace / n)) := by
  have hdiff := resolvent_sub hS hlam (hB.smul hh.le) hκ hκh
  set T := (κ • S + lam • 1)⁻¹ with hT
  set Th := (κh • S + h • B + lam • 1)⁻¹ with hTh
  have htr : (S * (Th - T)).trace / n
      = -((κh - κ) * ((S * T * S * Th).trace / n) + h * ((S * T * B * Th).trace / n)) := by
    rw [hdiff]
    simp only [Matrix.mul_neg, trace_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul, ← Matrix.mul_assoc]
    ring
  rw [mul_sub, trace_sub, sub_div] at htr
  linear_combination (-κ * κh) * htr + κ * hκheq - κh * hκeq

/-- The increments of `κ` and of the resolvent are of the order of the step. -/
private lemma abs_kappa_sub_div_le (hS : S.PosSemidef) (hB : B.PosSemidef) (hlam : 0 < lam)
    {n b c κ κh h : ℝ} (hn : 0 < n) (hc : Fintype.card d / n ≤ c) (hs : ‖S‖ ≤ s) (hb : ‖B‖ ≤ b)
    (hh : 0 < h) (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) (hκh : 0 < κh)
    (hκheq : κh * (1 + (S * (κh • S + h • B + lam • 1)⁻¹).trace / n) = 1) :
    |(κh - κ) / h| ≤ 𝐂₁[b, s, lam, c] ∧ |κh - κ| ≤ h * 𝐂₁[b, s, lam, c] ∧
      ‖(κh • S + h • B + lam • 1)⁻¹ - (κ • S + lam • 1)⁻¹‖ ≤ h * 𝐂₂[b, s, lam, c] := by
  have hP : (h • B).PosSemidef := hB.smul hh.le
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hn.le).trans hc
  have hk0 : 0 < lam / (lam + c * s) := by positivity
  have hκI := kappa_mem_Icc (P := 0) hS PosSemidef.zero hlam hn hc hs hκ (by rwa [add_zero])
  have hκhI := kappa_mem_Icc hS hP hlam hn hc hs hκh hκheq
  have hDh := mul_trace_le hS hlam hP hn hκ hκh hκheq
  have hΔ := kappa_sub_mul hS hB hlam hh hκ hκeq hκh hκheq
  have hTn : ‖(κ • S + lam • 1)⁻¹‖ ≤ lam⁻¹ := (hS.smul hκ.le).l2_opNorm_inv_add_smul_one_le hlam
  have hThn : ‖(κh • S + h • B + lam • 1)⁻¹‖ ≤ lam⁻¹ :=
    ((hS.smul hκh.le).add hP).l2_opNorm_inv_add_smul_one_le hlam
  have hdiff := resolvent_sub hS hlam hP hκ hκh
  set T := (κ • S + lam • 1)⁻¹ with hT
  set Th := (κh • S + h • B + lam • 1)⁻¹ with hTh
  set uh := (S * T * S * Th).trace / n with huh
  set wh := (S * T * B * Th).trace / n with hwh
  have hDhk : lam / (lam + c * s) ≤ 1 - κ * κh * uh := hκhI.1.trans (by linarith)
  have hDh0 : 0 < 1 - κ * κh * uh := hk0.trans_le hDhk
  have hslope : (κh - κ) / h = κ * κh * wh / (1 - κ * κh * uh) := by
    rw [div_eq_div_iff hh.ne' hDh0.ne', hΔ, mul_comm]
  have hwh_le : |wh| ≤ c * s * b / lam ^ 2 :=
    (abs_trace_div_le hn hc
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hs hTn) hb) hThn)).trans_eq
      (by ring)
  have h1 : |(κh - κ) / h| ≤ 𝐂₁[b, s, lam, c] := by
    rw [hslope, abs_div, abs_mul, abs_of_pos (mul_pos hκ hκh), abs_of_pos hDh0]
    exact div_le_div₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul hκI.2 hκhI.2 hκh.le zero_le_one).trans_eq (one_mul 1))).trans hwh_le) hk0 hDhk
  have hΔle : |κh - κ| ≤ h * 𝐂₁[b, s, lam, c] := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh] at h1
    rwa [mul_comm]
  refine ⟨h1, hΔle, ?_⟩
  have hmid : ‖(κh - κ) • S + h • B‖ ≤ h * 𝐂₁[b, s, lam, c] * s + h * b := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hΔle hs (norm_nonneg _) ((abs_nonneg _).trans hΔle)
    · rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hb hh.le
  rw [hdiff, norm_neg]
  refine (norm_mul_le_of_le (norm_mul_le_of_le hTn hmid) hThn).trans_eq ?_
  ring

/-- The perturbation of a product `κ κh x` of the increment type. -/
private lemma abs_mul_mul_sub_sq_mul_le {κ κh x xh D M K : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hΔ : |κh - κ| ≤ D) (hx : |xh| ≤ M) (hxx : |xh - x| ≤ K) :
    |κ * κh * xh - κ ^ 2 * x| ≤ D * M + K := by
  have e : κ * κh * xh - κ ^ 2 * x = κ * (κh - κ) * xh + κ ^ 2 * (xh - x) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg hκ, mul_assoc]
    refine (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hκ1).trans ?_
    exact mul_le_mul hΔ hx (abs_nonneg _) ((abs_nonneg _).trans hΔ)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg κ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hκ hκ1)).trans hxx

/-- The difference of two quotients with denominators bounded below. -/
private lemma abs_div_sub_div_le {N Nh D Dh k M E₁ E₂ : ℝ} (hk : 0 < k) (hD : k ≤ D)
    (hDh : k ≤ Dh) (hN : |N| ≤ M) (h₁ : |Nh - N| ≤ E₁) (h₂ : |D - Dh| ≤ E₂) :
    |Nh / Dh - N / D| ≤ E₁ / k + M * E₂ / k ^ 2 := by
  have hD0 : 0 < D := hk.trans_le hD
  have hDh0 : 0 < Dh := hk.trans_le hDh
  have hsplit : Nh / Dh - N / D = (Nh - N) / Dh + N * (D - Dh) / (D * Dh) := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hDh0]
    exact div_le_div₀ ((abs_nonneg _).trans h₁) h₁ hk hDh
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos hD0 hDh0), sq]
    exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hN) ((abs_nonneg _).trans h₂))
      (mul_le_mul hN h₂ (abs_nonneg _) ((abs_nonneg _).trans hN)) (mul_pos hk hk)
      (mul_le_mul hD hDh hk.le hD0.le)

/-- The first order expansion of the solution of the self-consistent equation. -/
private lemma abs_kappa_slope_sub_le (hS : S.PosSemidef) (hB : B.PosSemidef) (hlam : 0 < lam)
    {n b c κ κh h : ℝ} (hn : 0 < n) (hc : Fintype.card d / n ≤ c) (hs : ‖S‖ ≤ s) (hb : ‖B‖ ≤ b)
    (hh : 0 < h) (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) (hκh : 0 < κh)
    (hκheq : κh * (1 + (S * (κh • S + h • B + lam • 1)⁻¹).trace / n) = 1) :
    |(κh - κ) / h - κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * B * (κ • S + lam • 1)⁻¹).trace / n) /
        (1 - κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * S * (κ • S + lam • 1)⁻¹).trace / n))|
      ≤ h * 𝐂₅[b, s, lam, c] := by
  have hP : (h • B).PosSemidef := hB.smul hh.le
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hn.le).trans hc
  have hk0 : 0 < lam / (lam + c * s) := by positivity
  have hκeq0 : κ * (1 + (S * (κ • S + 0 + lam • 1)⁻¹).trace / n) = 1 := by rwa [add_zero]
  have hκI := kappa_mem_Icc (P := 0) hS PosSemidef.zero hlam hn hc hs hκ hκeq0
  have hκhI := kappa_mem_Icc hS hP hlam hn hc hs hκh hκheq
  have hD := mul_trace_le hS hlam (P := 0) PosSemidef.zero hn hκ hκ hκeq0
  rw [add_zero] at hD
  have hDh := mul_trace_le hS hlam hP hn hκ hκh hκheq
  obtain ⟨-, hΔle, h2⟩ := abs_kappa_sub_div_le hS hB hlam hn hc hs hb hh hκ hκeq hκh hκheq
  have hΔ := kappa_sub_mul hS hB hlam hh hκ hκeq hκh hκheq
  have hTn : ‖(κ • S + lam • 1)⁻¹‖ ≤ lam⁻¹ := (hS.smul hκ.le).l2_opNorm_inv_add_smul_one_le hlam
  have hThn : ‖(κh • S + h • B + lam • 1)⁻¹‖ ≤ lam⁻¹ :=
    ((hS.smul hκh.le).add hP).l2_opNorm_inv_add_smul_one_le hlam
  set T := (κ • S + lam • 1)⁻¹ with hT
  set Th := (κh • S + h • B + lam • 1)⁻¹ with hTh
  have hbound {X Y : Matrix d d ℝ} {x y : ℝ} (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) :
      |(S * T * X * Y).trace / n| ≤ c * (s * lam⁻¹ * x * y) :=
    abs_trace_div_le hn hc
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hs hTn) hX) hY)
  have hsub (X : Matrix d d ℝ) {x : ℝ} (hX : ‖X‖ ≤ x) :
      |(S * T * X * Th).trace / n - (S * T * X * T).trace / n|
        ≤ c * (s * lam⁻¹ * x * (h * 𝐂₂[b, s, lam, c])) := by
    rw [← sub_div, ← trace_sub, ← mul_sub]
    exact hbound hX h2
  set u := (S * T * S * T).trace / n with hu
  set uh := (S * T * S * Th).trace / n with huh
  set w := (S * T * B * T).trace / n with hw
  set wh := (S * T * B * Th).trace / n with hwh
  have hDhk : lam / (lam + c * s) ≤ 1 - κ * κh * uh := hκhI.1.trans (by linarith)
  have hDk : lam / (lam + c * s) ≤ 1 - κ ^ 2 * u := hκI.1.trans (by rw [sq]; linarith)
  have hslope : (κh - κ) / h = κ * κh * wh / (1 - κ * κh * uh) := by
    rw [div_eq_div_iff hh.ne' (hk0.trans_le hDhk).ne', hΔ, mul_comm]
  have hN : |κ * κh * wh - κ ^ 2 * w| ≤ h * 𝐂₃[b, s, lam, c] := by
    refine (abs_mul_mul_sub_sq_mul_le hκ.le hκI.2 hΔle
      ((hbound hb hThn).trans_eq (by ring : _ = c * s * b / lam ^ 2)) (hsub B hb)).trans_eq ?_
    ring
  have hE : |(1 - κ ^ 2 * u) - (1 - κ * κh * uh)| ≤ h * 𝐂₄[b, s, lam, c] := by
    rw [sub_sub_sub_cancel_left]
    refine (abs_mul_mul_sub_sq_mul_le hκ.le hκI.2 hΔle
      ((hbound hs hThn).trans_eq (by ring : _ = c * s ^ 2 / lam ^ 2)) (hsub S hs)).trans_eq ?_
    ring
  have hNle : |κ ^ 2 * w| ≤ c * s * b / lam ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg κ)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hκ.le hκI.2)).trans
      ((hbound hb hTn).trans_eq (by ring))
  rw [hslope]
  refine (abs_div_sub_div_le hk0 hDk hDhk hNle hN hE).trans_eq ?_
  ring

/-- The derivative of `κ` is bounded. -/
private lemma abs_kappa_derivative_le (hS : S.PosSemidef) (hlam : 0 < lam)
    {n b c κ : ℝ} (hn : 0 < n) (hc : Fintype.card d / n ≤ c) (hs : ‖S‖ ≤ s) (hb : ‖B‖ ≤ b)
    (hκ : 0 < κ) (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) :
    |κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * B * (κ • S + lam • 1)⁻¹).trace / n) /
        (1 - κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * S * (κ • S + lam • 1)⁻¹).trace / n))|
      ≤ 𝐂₁[b, s, lam, c] := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hn.le).trans hc
  have hκeq0 : κ * (1 + (S * (κ • S + 0 + lam • 1)⁻¹).trace / n) = 1 := by rwa [add_zero]
  have hκI := kappa_mem_Icc (P := 0) hS PosSemidef.zero hlam hn hc hs hκ hκeq0
  have hD := mul_trace_le hS hlam (P := 0) PosSemidef.zero hn hκ hκ hκeq0
  rw [add_zero] at hD
  have hTn : ‖(κ • S + lam • 1)⁻¹‖ ≤ lam⁻¹ := (hS.smul hκ.le).l2_opNorm_inv_add_smul_one_le hlam
  set T := (κ • S + lam • 1)⁻¹ with hT
  have hk0 : 0 < lam / (lam + c * s) := by positivity
  have hDk : lam / (lam + c * s) ≤ 1 - κ ^ 2 * ((S * T * S * T).trace / n) :=
    hκI.1.trans (by rw [sq]; linarith)
  have hw : |(S * T * B * T).trace / n| ≤ c * s * b / lam ^ 2 := by
    refine (abs_trace_div_le hn hc
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hs hTn) hb) hTn)).trans_eq ?_
    ring
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg κ), abs_of_pos (hk0.trans_le hDk)]
  exact div_le_div₀ (by positivity)
    ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hκ.le hκI.2)).trans hw) hk0 hDk

/-- The deterministic part: the difference quotient of `tr (A T) / d` against its derivative. -/
private lemma abs_two_resolvents_det_sub_le [Nonempty d] {S B : Matrix d d ℝ} (hS : S.PosSemidef)
    (hB : B.PosSemidef) {lam s : ℝ} (hlam : 0 < lam) {n b c κ κh h : ℝ} (hn : 0 < n)
    (hc : Fintype.card d / n ≤ c) (hs : ‖S‖ ≤ s) (hb : ‖B‖ ≤ b) (hh : 0 < h) (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / n) = 1) (hκh : 0 < κh)
    (hκheq : κh * (1 + (S * (κh • S + h • B + lam • 1)⁻¹).trace / n) = 1)
    (A : Matrix d d ℝ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    |((A * (κ • S + lam • 1)⁻¹).trace / Fintype.card d -
          (A * (κh • S + h • B + lam • 1)⁻¹).trace / Fintype.card d) / h -
        (A * (κ • S + lam • 1)⁻¹ *
          ((κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * B * (κ • S + lam • 1)⁻¹).trace / n) /
              (1 - κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * S * (κ • S + lam • 1)⁻¹).trace / n))) •
              S + B)
          * (κ • S + lam • 1)⁻¹).trace / Fintype.card d|
      ≤ h * (a * (𝐂₅[b, s, lam, c] * s / lam ^ 2 +
          (𝐂₁[b, s, lam, c] * s + b) * 𝐂₂[b, s, lam, c] / lam)) := by
  obtain ⟨-, -, h2⟩ := abs_kappa_sub_div_le hS hB hlam hn hc hs hb hh hκ hκeq hκh hκheq
  have h5 := abs_kappa_slope_sub_le hS hB hlam hn hc hs hb hh hκ hκeq hκh hκheq
  have hP : (h • B).PosSemidef := hB.smul hh.le
  have hdiff := resolvent_sub hS hlam hP hκ hκh
  have hTn : ‖(κ • S + lam • 1)⁻¹‖ ≤ lam⁻¹ := (hS.smul hκ.le).l2_opNorm_inv_add_smul_one_le hlam
  have hThn : ‖(κh • S + h • B + lam • 1)⁻¹‖ ≤ lam⁻¹ :=
    ((hS.smul hκh.le).add hP).l2_opNorm_inv_add_smul_one_le hlam
  set T := (κ • S + lam • 1)⁻¹ with hT
  set Th := (κh • S + h • B + lam • 1)⁻¹ with hTh
  set κ' := κ ^ 2 * ((S * T * B * T).trace / n) /
    (1 - κ ^ 2 * ((S * T * S * T).trace / n)) with hκ'
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  have hdiv {X : Matrix d d ℝ} {x : ℝ} (hX : ‖X‖ ≤ x) :
      |(A * X).trace / Fintype.card d| ≤ a * x := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, mul_comm (a * x)]
    exact (abs_trace_mul_le A X).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ha hX (norm_nonneg _) ((norm_nonneg _).trans ha)) hd.le)
  have e : ((A * T).trace / Fintype.card d - (A * Th).trace / Fintype.card d) / h -
      (A * T * (κ' • S + B) * T).trace / Fintype.card d
      = ((κh - κ) / h - κ') * ((A * (T * S * Th)).trace / Fintype.card d) +
        (A * (T * (κ' • S + B) * (Th - T))).trace / Fintype.card d := by
    have h0 : (A * T).trace - (A * Th).trace
        = (κh - κ) * (A * (T * S * Th)).trace + h * (A * (T * B * Th)).trace := by
      rw [← trace_sub, ← mul_sub, ← neg_sub Th, hdiff, neg_neg]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
        trace_smul, smul_eq_mul]
    have h0' : (A * (T * (κ' • S + B) * (Th - T))).trace
        = κ' * (A * (T * S * Th)).trace + (A * (T * B * Th)).trace
          - (A * T * (κ' • S + B) * T).trace := by
      rw [mul_sub, Matrix.mul_sub, trace_sub]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
        trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [← sub_div (A * T).trace, h0, h0']
    field_simp
    ring
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hκ'le : |κ'| ≤ 𝐂₁[b, s, lam, c] :=
    abs_kappa_derivative_le hS hlam hn hc hs hb hκ hκeq
  have hκ'S : ‖κ' • S + B‖ ≤ 𝐂₁[b, s, lam, c] * s + b := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hb)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hκ'le hs (norm_nonneg _) ((abs_nonneg _).trans hκ'le)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hA := hdiv (norm_mul_le_of_le (norm_mul_le_of_le hTn hs) hThn)
  have hB' := hdiv (norm_mul_le_of_le (norm_mul_le_of_le hTn hκ'S) h2)
  refine (add_le_add (mul_le_mul h5 hA (abs_nonneg _) ((abs_nonneg _).trans h5)) hB').trans_eq ?_
  ring

end FixedPoint

/-- A bounded measurable variable with second moment at most `e` has `L¹` norm at most `√e`. -/
private lemma integral_abs_le_sqrt_of_bound {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f : Ω → ℝ} {C e : ℝ} (hf : AEStronglyMeasurable f π)
    (hC : ∀ z, ‖f z‖ ≤ C) (he : ∫ z, f z ^ 2 ∂π ≤ e) : ∫ z, |f z| ∂π ≤ √e :=
  (integrable_and_integral_abs_le_sqrt hf
    (MemLp.of_bound (p := 2) hf C (ae_of_all _ hC)).integrable_sq he).2

/-- Integrating the pointwise bound of the two resolvents. -/
private lemma integral_abs_le_of_le_add {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {f g₁ g₂ : Ω → ℝ} {C h E : ℝ} (hh : 0 < h)
    (h₁ : Integrable (fun z => |g₁ z|) π) (h₂ : Integrable (fun z => |g₂ z|) π)
    (he₁ : ∫ z, |g₁ z| ∂π ≤ E) (he₂ : ∫ z, |g₂ z| ∂π ≤ E)
    (hf : ∀ z, |f z| ≤ C + (|g₁ z| + |g₂ z|) / h) : ∫ z, |f z| ∂π ≤ 2 * E / h + C := by
  have hsum : Integrable (fun z => (|g₁ z| + |g₂ z|) / h) π := (h₁.add h₂).div_const h
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _)
    ((integrable_const C).add hsum) (ae_of_all _ hf)).trans ?_
  rw [integral_add' (integrable_const _) hsum, integral_const, probReal_univ, one_smul,
    integral_div, integral_add h₁ h₂, add_comm (2 * E / h), two_mul]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add he₁ he₂) hh.le)

section Samples

variable {ρ : ι → Measure (d → ℝ)} [∀ i, IsProbabilityMeasure (ρ i)] {S : Matrix d d ℝ}

/-- The joint law of the samples. -/
local notation "π" => Measure.pi ρ

omit [Fintype ι] in
/-- Rescaling a sample by a contraction preserves the hypotheses on its quadratic forms. -/
private lemma rescaled_sample {L : Matrix d d ℝ} (hLT : L.transpose = L) (hL : ‖L‖ ≤ 1)
    {P : Measure (d → ℝ)} (h4 : MemLp (fun w => w ⬝ᵥ w) 2 P)
    (hmean : ∀ C : Matrix d d ℝ, ∫ w, w ⬝ᵥ (C *ᵥ w) ∂P = (C * S).trace)
    (hvar : ∀ C : Matrix d d ℝ,
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂P ≤ v * ‖C‖ ^ 2) (hv : 0 ≤ v) :
    MemLp (fun w => w ⬝ᵥ w) 2 (P.map (L *ᵥ ·)) ∧
      (∀ C : Matrix d d ℝ, ∫ w, w ⬝ᵥ (C *ᵥ w) ∂P.map (L *ᵥ ·) = (C * (L * S * L)).trace) ∧
      ∀ C : Matrix d d ℝ, ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * (L * S * L)).trace) ^ 2 ∂P.map (L *ᵥ ·)
        ≤ v * ‖C‖ ^ 2 := by
  have hm : Continuous fun w : d → ℝ => L *ᵥ w := continuous_const.matrix_mulVec continuous_id
  have hq (C : Matrix d d ℝ) (w : d → ℝ) :
      (L *ᵥ w) ⬝ᵥ (C *ᵥ (L *ᵥ w)) = w ⬝ᵥ ((L * C * L) *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w,
      ← Matrix.mulVec_transpose, hLT]
  have htr (C : Matrix d d ℝ) : (L * C * L * S).trace = (C * (L * S * L)).trace := by
    rw [Matrix.mul_assoc L C L, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hcont (C : Matrix d d ℝ) : Continuous fun w : d → ℝ => w ⬝ᵥ (C *ᵥ w) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hself : Continuous fun w : d → ℝ => w ⬝ᵥ w := continuous_id.dotProduct continuous_id
  refine ⟨?_, fun C => ?_, fun C => ?_⟩
  · refine (memLp_map_measure_iff hself.aestronglyMeasurable hm.aemeasurable).2 ?_
    refine h4.mono (hself.comp hm).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    have h0 (u : d → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h := hq 1 w
    rw [Matrix.one_mulVec, Matrix.mul_one] at h
    rw [Function.comp_apply, Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (h0 _), h]
    refine (le_abs_self _).trans ((abs_dotProduct_mulVec_le _ _ _).trans ?_)
    rw [Real.mul_self_sqrt (h0 w)]
    refine mul_le_of_le_one_left (h0 w) ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul hL hL (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [integral_map hm.aemeasurable (hcont C).aestronglyMeasurable]
    simp only [hq]
    rw [hmean, htr]
  · have h : Continuous fun w : d → ℝ => (w ⬝ᵥ (C *ᵥ w) - (C * (L * S * L)).trace) ^ 2 :=
      ((hcont C).sub continuous_const).pow 2
    rw [integral_map hm.aemeasurable h.aestronglyMeasurable]
    simp only [hq, ← htr]
    refine (hvar _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hv)
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) hL (norm_nonneg _)
      (by positivity)).trans ?_)
    rw [mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hL

/-- The self-consistent equation of a general regulariser has a positive solution. -/
private lemma exists_kappa [Nonempty ι] {P : Matrix d d ℝ} (hS : S.PosSemidef) (hlam : 0 < lam)
    (hP : P.PosSemidef) : ∃ κ : ℝ, 0 < κ ∧
      κ * (1 + (S * (κ • S + P + lam • 1)⁻¹).trace / Fintype.card ι) = 1 := by
  obtain ⟨L, hLT, -, hLML, hLu⟩ := exists_rescaling hP hlam
  have hpsd : (L * S * L).PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same L
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hLT] at h
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨ν, ⟨hν, hνeq⟩, -⟩ := hpsd.existsUnique_ridge_selfConsistent hn hlam
  have hκ : 0 < lam / ν := div_pos hlam hν
  refine ⟨lam / ν, hκ, ?_⟩
  have hu : IsUnit ((lam / ν) • S + P + lam • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (((hS.smul hκ.le).add hP).posDef_add_smul_one hlam).isUnit
  have h := inv_rescaled_ridge hLML hLu hκ hu
  rw [div_div_cancel₀ hlam.ne'] at h
  rw [h, Matrix.mul_smul, trace_smul, trace_rescaled hLu, smul_eq_mul] at hνeq
  set t := (S * ((lam / ν) • S + P + lam • 1)⁻¹).trace with ht
  field_simp at hνeq ⊢
  linear_combination -hνeq

/-- **The deterministic equivalent for a general regulariser:** `(Ĉ + P + λ)⁻¹` is close to
`(κ S + P + λ)⁻¹`, where `κ (1 + tr (S (κ S + P + λ)⁻¹) / n) = 1`. -/
theorem integral_sq_trace_resolvent_add_sub_le [Nonempty ι] [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hs : ‖S‖ ≤ s) (hlam : 0 < lam) {P : Matrix d d ℝ} (hP : P.PosSemidef) {κ : ℝ}
    (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + P + lam • 1)⁻¹).trace / Fintype.card ι) = 1)
    (A : Matrix d d ℝ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    ∫ z, ((A * (𝐒[z] + P + lam • 1)⁻¹).trace / Fintype.card d -
        (A * (κ • S + P + lam • 1)⁻¹).trace / Fintype.card d) ^ 2 ∂π ≤
      𝐄[a, v, s, lam, Fintype.card d, Fintype.card ι] := by
  classical
  have hv : 0 ≤ v := by
    simpa only [norm_one, one_pow, mul_one] using
      (integral_nonneg fun w => sq_nonneg _).trans (hvar (Classical.arbitrary ι) 1)
  obtain ⟨L, hLT, hL, hLML, hLu⟩ := exists_rescaling hP hlam
  have hm : Continuous fun w : d → ℝ => L *ᵥ w := continuous_const.matrix_mulVec continuous_id
  have : ∀ i, IsProbabilityMeasure ((ρ i).map (L *ᵥ ·)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have H (i : ι) := rescaled_sample hLT hL (h4 i) (hmean i) (hvar i) hv
  have hS : S.PosSemidef := posSemidef_of_integral_quadForm (hmean (Classical.arbitrary ι))
  have hu : IsUnit (κ • S + P + lam • 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (((hS.smul hκ.le).add hP).posDef_add_smul_one hlam).isUnit
  have hinv := inv_rescaled_ridge hLML hLu hκ hu
  set T := (κ • S + P + lam • 1)⁻¹ with hT
  have hcontr (X : Matrix d d ℝ) {x : ℝ} (hX : ‖X‖ ≤ x) : ‖L * X * L‖ ≤ x := by
    have h := norm_mul_le_of_le (norm_mul_le_of_le hL hX) hL
    rwa [one_mul, mul_one] at h
  have hνeq : lam / κ - lam = lam / κ * (L * S * L * (L * S * L + (lam / κ) • 1)⁻¹).trace /
      Fintype.card ι := by
    rw [hinv, Matrix.mul_smul, trace_smul, trace_rescaled hLu, smul_eq_mul]
    have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    set t := (S * T).trace with ht
    field_simp at hκeq ⊢
    linear_combination -hκeq
  have key := integral_sq_trace_resolvent_sub_le (ρ := fun i => (ρ i).map (L *ᵥ ·))
    (S := L * S * L) (fun i => (H i).1) (fun i => (H i).2.1) (fun i => (H i).2.2) (hcontr S hs)
    hlam (div_pos hlam hκ) hνeq (L * A * L) (hcontr A ha)
  rw [← Measure.pi_map_pi fun _ => hm.aemeasurable] at key
  have hmp : Measurable fun (z : ι → d → ℝ) i => L *ᵥ z i :=
    .of_eval fun i => hm.measurable.comp (measurable_pi_apply i)
  rw [integral_map hmp.aemeasurable] at key
  swap
  · have hcont := continuous_inv_add_smul_one (M := fun x : ι → d → ℝ => 𝐒[x]) (lam := lam)
      (by fun_prop) (fun x => posSemidef_smul_sum_vecMulVec (by positivity) x) hlam
    exact (by fun_prop : Continuous fun x : ι → d → ℝ => _).aestronglyMeasurable
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun z => ?_)) key
  have hC : 𝐒[fun i => L *ᵥ z i] = L * 𝐒[z] * L := by
    have h (x : d → ℝ) : vecMulVec (L *ᵥ x) (L *ᵥ x) = L * vecMulVec x x * L := by
      rw [mul_vecMulVec, vecMulVec_mul, ← Matrix.mulVec_transpose, hLT]
    simp only [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  have hR : (L * 𝐒[z] * L + lam • 1)⁻¹ = L⁻¹ * (𝐒[z] + P + lam • 1)⁻¹ * L⁻¹ := by
    rw [add_assoc]
    exact inv_rescaled hLML lam rfl
  have hA : lam / κ / lam * (L * A * L * (L * S * L + (lam / κ) • 1)⁻¹).trace
      = (A * T).trace := by
    rw [hinv, Matrix.mul_smul, trace_smul, trace_rescaled hLu, smul_eq_mul]
    field_simp
  simp only [hC, hR, trace_rescaled hLu, hA]

/-- The two resolvents against a difference quotient: if `R - Rh = h R B Rh`, then `tr (A R B R)`
is the difference quotient of `tr (A R)` up to an error of order `h`. -/
private lemma abs_two_resolvents_sub_le [Nonempty d] {A B R Rh : Matrix d d ℝ} {a b lam h g gh Q e :
    ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hR : ‖R‖ ≤ lam⁻¹) (hRh : ‖Rh‖ ≤ lam⁻¹) (hlam : 0 < lam)
    (hh : 0 < h) (hsub : R - Rh = R * (h • B) * Rh) (hdet : |(g - gh) / h - Q| ≤ e) :
    |(A * R * B * R).trace / Fintype.card d - Q|
      ≤ h * (a * b ^ 2 / lam ^ 3) + (|(A * R).trace / Fintype.card d - g| +
          |(A * Rh).trace / Fintype.card d - gh|) / h + e := by
  have h1 : |(A * R * B * R).trace / Fintype.card d - (A * R * B * Rh).trace / Fintype.card d|
      ≤ h * (a * b ^ 2 / lam ^ 3) := by
    rw [← sub_div, ← trace_sub, ← mul_sub, hsub]
    have hb' : ‖h • B‖ ≤ h * b := by
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hb hh.le
    have key := abs_trace_mul_div_card_le (X := R * B * (R * (h • B) * Rh)) ha
      (norm_mul_le_of_le (norm_mul_le_of_le hR hb)
        (norm_mul_le_of_le (norm_mul_le_of_le hR hb') hRh))
    rw [show A * R * B * (R * (h • B) * Rh) = A * (R * B * (R * (h • B) * Rh)) by
      simp only [Matrix.mul_assoc]]
    refine key.trans_eq ?_
    field_simp
  have h2 : (A * R * B * Rh).trace / Fintype.card d =
      ((A * R).trace / Fintype.card d - (A * Rh).trace / Fintype.card d) / h := by
    rw [← sub_div, ← trace_sub, ← mul_sub, hsub]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    field_simp
  set F := (A * R).trace / Fintype.card d with hF
  set Fh := (A * Rh).trace / Fintype.card d with hFh
  have h3 : (F - Fh) / h - Q = ((F - g) - (Fh - gh)) / h + ((g - gh) / h - Q) := by ring
  have h4 : |((F - g) - (Fh - gh)) / h| ≤ (|F - g| + |Fh - gh|) / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (abs_sub _ _) hh.le
  refine (abs_sub_le _ ((A * R * B * Rh).trace / Fintype.card d) _).trans ?_
  rw [h2] at h1 ⊢
  rw [h3, add_assoc]
  exact add_le_add h1 ((abs_add_le _ _).trans (add_le_add h4 hdet))

/-- A nonnegative sequence which is at most `2 eₖ / h + h C` for every step `h > 0`, with
`eₖ → 0`, tends to zero. -/
private lemma tendsto_zero_of_forall_pos_le_mul_add {f e : ℕ → ℝ} {C : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hf : ∀ᶠ k in atTop, 0 ≤ f k)
    (hle : ∀ h > 0, ∀ᶠ k in atTop, f k ≤ 2 * e k / h + h * C) : Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  have hC : 0 < 2 * (|C| + 1) := by positivity
  set h := η / (2 * (|C| + 1)) with hh
  have hhpos : 0 < h := div_pos hη hC
  have hhC : h * C ≤ η / 2 := by
    have hC' : C ≤ |C| + 1 := (le_abs_self C).trans (lt_add_one _).le
    refine (mul_le_mul_of_nonneg_left hC' hhpos.le).trans_eq ?_
    rw [hh]; field_simp
  have hlim : Tendsto (fun k => 2 * e k / h) atTop (𝓝 0) := by
    simpa using (he.const_mul 2).div_const h
  filter_upwards [hf, hle h hhpos, hlim.eventually_lt_const (half_pos hη)] with k h0 h1 h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- The resolvent identity for a positive perturbation. -/
private lemma inv_add_sub_inv_add {M P : Matrix d d ℝ} {lam : ℝ} (hM : M.PosSemidef)
    (hP : P.PosSemidef) (hlam : 0 < lam) :
    (M + lam • 1)⁻¹ - (M + P + lam • 1)⁻¹ = (M + lam • 1)⁻¹ * P * (M + P + lam • 1)⁻¹ := by
  rw [Matrix.inv_sub_inv (iff_of_true (hM.posDef_add_smul_one hlam).isUnit
    ((hM.add hP).posDef_add_smul_one hlam).isUnit)]
  congr 2
  abel

/-- **Two resolvents:** `tr (A R B R) / d` is close to `tr (A T (κ' S + B) T) / d`, where
`R = (Ĉ + λ)⁻¹`, `T = (κ S + λ)⁻¹` and `κ'` is the derivative of `κ` in the direction `B`. The
step `h > 0` is free; the best choice is of the order of the fourth root of the error. -/
theorem integral_abs_trace_two_resolvents_sub_le [Nonempty ι] [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hs : ‖S‖ ≤ s) (hlam : 0 < lam) {B : Matrix d d ℝ} (hB : B.PosSemidef) {b : ℝ}
    (hb : ‖B‖ ≤ b) {κ : ℝ} (hκ : 0 < κ)
    (hκeq : κ * (1 + (S * (κ • S + lam • 1)⁻¹).trace / Fintype.card ι) = 1)
    (A : Matrix d d ℝ) {a : ℝ} (ha : ‖A‖ ≤ a) {c : ℝ}
    (hc : (Fintype.card d : ℝ) / Fintype.card ι ≤ c) {h : ℝ} (hh : 0 < h) :
    ∫ z, |(A * (𝐒[z] + lam • 1)⁻¹ * B * (𝐒[z] + lam • 1)⁻¹).trace / Fintype.card d -
        (A * (κ • S + lam • 1)⁻¹ *
          ((κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * B * (κ • S + lam • 1)⁻¹).trace / Fintype.card ι) /
              (1 - κ ^ 2 * ((S * (κ • S + lam • 1)⁻¹ * S * (κ • S + lam • 1)⁻¹).trace /
                Fintype.card ι))) • S + B) *
          (κ • S + lam • 1)⁻¹).trace / Fintype.card d| ∂π ≤
      2 * √(𝐄[a, v, s, lam, Fintype.card d, Fintype.card ι]) / h + h * 𝐂[a, b, s, lam, c] := by
  have hS : S.PosSemidef := posSemidef_of_integral_quadForm (hmean (Classical.arbitrary ι))
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hP : (h • B).PosSemidef := hB.smul hh.le
  obtain ⟨κh, hκh, hκheq⟩ := exists_kappa (ι := ι) hS hlam hP
  set e := 𝐄[a, v, s, lam, Fintype.card d, Fintype.card ι] with he
  set R := fun z : ι → d → ℝ => (𝐒[z] + lam • 1)⁻¹ with hR
  set Rh := fun z : ι → d → ℝ => (𝐒[z] + h • B + lam • 1)⁻¹ with hRh
  set T := (κ • S + lam • 1)⁻¹ with hT
  set Th := (κh • S + h • B + lam • 1)⁻¹ with hTh
  have hpsd (z : ι → d → ℝ) : (𝐒[z]).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (by positivity) z
  have hRc : Continuous R := continuous_inv_add_smul_one (M := fun x : ι → d → ℝ => 𝐒[x])
    (by fun_prop) hpsd hlam
  have hRhc : Continuous Rh := continuous_inv_add_smul_one
    (M := fun x : ι → d → ℝ => 𝐒[x] + h • B) (by fun_prop) (fun x => (hpsd x).add hP) hlam
  have hRn (z : ι → d → ℝ) : ‖R z‖ ≤ lam⁻¹ := (hpsd z).l2_opNorm_inv_add_smul_one_le hlam
  have hRhn (z : ι → d → ℝ) : ‖Rh z‖ ≤ lam⁻¹ :=
    ((hpsd z).add hP).l2_opNorm_inv_add_smul_one_le hlam
  have hTn : ‖T‖ ≤ lam⁻¹ := (hS.smul hκ.le).l2_opNorm_inv_add_smul_one_le hlam
  have hThn : ‖Th‖ ≤ lam⁻¹ := ((hS.smul hκh.le).add hP).l2_opNorm_inv_add_smul_one_le hlam
  have hRsub (z : ι → d → ℝ) : R z - Rh z = R z * (h • B) * Rh z :=
    inv_add_sub_inv_add (hpsd z) hP hlam
  set D₀ := fun z => (A * R z).trace / Fintype.card d - (A * T).trace / Fintype.card d with hD₀
  set Dh := fun z => (A * Rh z).trace / Fintype.card d - (A * Th).trace / Fintype.card d with hDh
  have htr {X : (ι → d → ℝ) → Matrix d d ℝ} (hX : Continuous X) (Y : Matrix d d ℝ) :
      Continuous fun z => (A * X z).trace / Fintype.card d - (A * Y).trace / Fintype.card d :=
    (((continuous_const.matrix_mul hX).matrix_trace).div_const _).sub continuous_const
  have hbd {X Y : Matrix d d ℝ} (hX : ‖X‖ ≤ lam⁻¹) (hY : ‖Y‖ ≤ lam⁻¹) :
      ‖(A * X).trace / Fintype.card d - (A * Y).trace / Fintype.card d‖
        ≤ a * lam⁻¹ + a * lam⁻¹ :=
    (norm_sub_le _ _).trans (add_le_add (abs_trace_mul_div_card_le ha hX)
      (abs_trace_mul_div_card_le ha hY))
  have hE₀ : ∫ z, |D₀ z| ∂π ≤ √e := by
    refine integral_abs_le_sqrt_of_bound (htr hRc _).aestronglyMeasurable
      (fun z => hbd (hRn z) hTn) ?_
    have key := integral_sq_trace_resolvent_add_sub_le h4 hmean hvar hs hlam PosSemidef.zero hκ
      (by rwa [add_zero]) A ha
    simpa only [add_zero] using key
  have hEh : ∫ z, |Dh z| ∂π ≤ √e :=
    integral_abs_le_sqrt_of_bound (htr hRhc _).aestronglyMeasurable (fun z => hbd (hRhn z) hThn)
      (integral_sq_trace_resolvent_add_sub_le h4 hmean hvar hs hlam hP hκh hκheq A ha)
  have hi {f : (ι → d → ℝ) → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
      Integrable (fun z => |f z|) π := (Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ hC)).abs
  have hdet := abs_two_resolvents_det_sub_le hS hB hlam hn hc hs hb hh hκ hκeq hκh hκheq A ha
  refine integral_abs_le_of_le_add (C := h * 𝐂[a, b, s, lam, c]) (E := √e) hh
    (hi (htr hRc _) (fun z => hbd (hRn z) hTn)) (hi (htr hRhc _) (fun z => hbd (hRhn z) hThn))
    hE₀ hEh fun z => ?_
  refine (abs_two_resolvents_sub_le ha hb (hRn z) (hRhn z) hlam hh (hRsub z) hdet).trans_eq ?_
  ring

end Samples

section Limit

/-- **Two resolvents in the proportional limit:** if `d / n → α > 0` and the variance proxy is
`o(d²)`, then `tr (A R B R) / d - tr (A T (κ' S + B) T) / d → 0` in `L¹`. -/
theorem tendsto_integral_abs_trace_two_resolvents_sub {d ι : ℕ → Type*} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)] [∀ k, Fintype (ι k)] [∀ k, Nonempty (ι k)]
    {ρ : ∀ k, ι k → Measure (d k → ℝ)} [∀ k i, IsProbabilityMeasure (ρ k i)]
    {S A B : ∀ k, Matrix (d k) (d k) ℝ} {v κ : ℕ → ℝ} {s a b lam α : ℝ}
    (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam) (hB : ∀ k, (B k).PosSemidef)
    (hb : ∀ k, ‖B k‖ ≤ b) (ha : ∀ k, ‖A k‖ ≤ a) (hκ : ∀ k, 0 < κ k)
    (hκeq : ∀ k, κ k * (1 + (S k * (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (ι k)) = 1)
    (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, |(A k * ((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i) +
          lam • 1)⁻¹ * B k * ((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i) +
          lam • 1)⁻¹).trace / Fintype.card (d k) -
        (A k * (κ k • S k + lam • 1)⁻¹ *
          ((κ k ^ 2 * ((S k * (κ k • S k + lam • 1)⁻¹ * B k * (κ k • S k + lam • 1)⁻¹).trace /
                Fintype.card (ι k)) /
              (1 - κ k ^ 2 * ((S k * (κ k • S k + lam • 1)⁻¹ * S k *
                (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (ι k)))) • S k + B k) *
          (κ k • S k + lam • 1)⁻¹).trace / Fintype.card (d k)| ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  have herr := (tendsto_resolvent_trace_bound (s := s) (lam := lam) (a := a) hα hn hratio
    hvd).sqrt
  rw [Real.sqrt_zero] at herr
  refine tendsto_zero_of_forall_pos_le_mul_add (C := 𝐂[a, b, s, lam, α + 1]) herr
    (Eventually.of_forall fun k => integral_nonneg fun z => abs_nonneg _) fun h hh => ?_
  filter_upwards [hratio.eventually_le_const (lt_add_one α)] with k hk
  refine (integral_abs_trace_two_resolvents_sub_le (h4 k) (hmean k) (hvar k) (hs k) hlam
    (hB k) (hb k) (hκ k) (hκeq k) (A k) (ha k) hk hh).trans_eq ?_
  ring

end Limit

end ProbabilityTheory
