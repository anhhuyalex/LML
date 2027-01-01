/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DesignMixtureZeroTemperature
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The kernel correction of a deep linear network at zero temperature

The correction (10.36) to the average first layer kernel, at a fixed output coupling `L` and
averaged over the posterior law of a random `L`. For the average, the evidence times the
correction is bounded uniformly in the temperature and in `L` when the labels have full column
rank, so no moment of `L⁻¹` is assumed.

## Main results

* `ProbabilityTheory.tendsto_kernelCorrection_kronecker`: the kernel correction (10.39).
* `ProbabilityTheory.tendsto_posteriorKernelCorrection_kronecker`: the average of the correction
  over the posterior law of a random output coupling, with no moment of its inverse.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Section 10.4, equations (10.36)–(10.39). The thesis states
  the limit (10.39) pointwise in `L` and leaves the average (10.37) of the limit open.
-/

public section

open Filter MeasureTheory Matrix Real
open scoped Kronecker Topology

namespace ProbabilityTheory

variable {d : Type*} [Fintype d] [DecidableEq d]

section KernelCorrection

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- The correction (10.36) at inverse temperature `β` in terms of `(β⁻¹ + Q)⁻¹`. -/
private lemma kernelCorrection_eq_rescaled {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) (N : Matrix κ κ ℝ) (y : κ → ℝ) {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * (y ⬝ᵥ ((1 + β • Q)⁻¹ * N * (1 + β • Q)⁻¹) *ᵥ y) -
        β * ((1 + β • Q)⁻¹ * N).trace =
      y ⬝ᵥ ((β⁻¹ • 1 + Q)⁻¹ * N * (β⁻¹ • 1 + Q)⁻¹) *ᵥ y -
        ((β⁻¹ • 1 + Q)⁻¹ * N).trace := by
  simp only [inv_one_add_smul_eq hQ hβ, Matrix.smul_mul, Matrix.mul_smul, smul_mulVec,
    dotProduct_smul, trace_smul, smul_eq_mul]
  field_simp

/-- **The kernel correction at zero temperature** (Zavatone-Veth, (10.39)): the scale-dependent
correction (10.36) to the average first layer kernel, with `Γ = 1 + β (G ⊗ L)`, tends to
`Y L⁻¹ Yᵀ - n_d G`. -/
theorem tendsto_kernelCorrection_kronecker {G : Matrix p p ℝ} {L : Matrix d d ℝ} (hG : G.PosDef)
    (hL : L.PosDef) (Y : Matrix p d ℝ) (μ ν : p) :
    Tendsto (fun β : ℝ =>
        β ^ 2 * ((fun k : p × d => Y k.1 k.2) ⬝ᵥ
          ((1 + β • (G ⊗ₖ L))⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L) *
            (1 + β • (G ⊗ₖ L))⁻¹) *ᵥ fun k : p × d => Y k.1 k.2) -
          β * ((1 + β • (G ⊗ₖ L))⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L)).trace)
      atTop (𝓝 ((Y * L⁻¹ * Yᵀ) μ ν - Fintype.card d * G ν μ)) := by
  set y : p × d → ℝ := fun k => Y k.1 k.2 with hy
  set χ : Matrix p p ℝ := Matrix.single μ ν 1 with hχ
  set Q := G ⊗ₖ L with hQdef
  set N := (G * χ * G) ⊗ₖ L with hN
  have hQ : Q.PosDef := hG.kronecker hL
  have hGu := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hLu := (isUnit_iff_isUnit_det _).1 hL.isUnit
  have hQN : Q⁻¹ * N = (χ * G) ⊗ₖ (1 : Matrix d d ℝ) := by
    rw [hQdef, hN, inv_kronecker]
    rw [← mul_kronecker_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hGu]
    rw [nonsing_inv_mul _ hLu]
  have hQNQ : Q⁻¹ * N * Q⁻¹ = χ ⊗ₖ L⁻¹ := by
    rw [hQN, hQdef, inv_kronecker]
    rw [← mul_kronecker_mul, mul_nonsing_inv_cancel_right _ _ hGu, Matrix.one_mul]
  have hlim : y ⬝ᵥ (Q⁻¹ * N * Q⁻¹) *ᵥ y - (Q⁻¹ * N).trace =
      (Y * L⁻¹ * Yᵀ) μ ν - Fintype.card d * G ν μ := by
    have e : y = vec Yᵀ := rfl
    have hχT : χᵀ = Matrix.single ν μ 1 := by rw [hχ, transpose_single]
    rw [hQNQ, hQN, trace_kronecker]
    rw [trace_one, e]
    rw [kronecker_mulVec_vec, vec_dotProduct_vec, transpose_transpose, hχT]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_single]
    rw [hχ, trace_single_mul]
    simp [mul_comm]
  have hform : Continuous fun K : Matrix (p × d) (p × d) ℝ =>
      y ⬝ᵥ (K * N * K) *ᵥ y - (K * N).trace :=
    (continuous_const.dotProduct (((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_mulVec continuous_const)).sub
      (continuous_id.matrix_mul continuous_const).matrix_trace
  refine hlim ▸ ((hform.tendsto _).comp (tendsto_inv_smul_one_add hQ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  exact (kernelCorrection_eq_rescaled hQ.posSemidef N y hβ).symm

end KernelCorrection

section PosteriorKernelCorrection

variable {Θ p : Type*} [MeasurableSpace Θ] [Fintype p] [DecidableEq p] {ν : Measure Θ}
  {G : Matrix p p ℝ} {Y : Matrix p d ℝ}

/-- The rescaled evidence times `1 + pd` plus the quadratic form in its exponent is uniformly
bounded. -/
private lemma exists_evidence_kronecker_mul_le (hG : G.PosDef) (hY : (Yᵀ * Y).PosDef) :
    ∃ C, ∀ b : ℝ, 0 < b → ∀ L : Matrix d d ℝ, L.PosSemidef →
      (√(b • 1 + G ⊗ₖ L).det)⁻¹ *
          exp (-((fun k : p × d => Y k.1 k.2) ⬝ᵥ (b • 1 + G ⊗ₖ L)⁻¹ *ᵥ
            (fun k : p × d => Y k.1 k.2)) / 2) *
        ((fun k : p × d => Y k.1 k.2) ⬝ᵥ (b • 1 + G ⊗ₖ L)⁻¹ *ᵥ
          (fun k : p × d => Y k.1 k.2) + (Fintype.card (p × d) + 1)) ≤ C := by
  set c : ℝ := (√2)⁻¹ with hc
  have hc2 : c * c = 2⁻¹ := by rw [hc, ← mul_inv, mul_self_sqrt zero_le_two]
  have hY' : ((c • Y)ᵀ * (c • Y)).PosDef := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2]
    exact hY.smul (by norm_num)
  obtain ⟨C, hC⟩ := exists_evidence_kronecker_le hG hY'
  set N : ℝ := Fintype.card (p × d) + 1 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨C * (4 + N), fun b hb L hL => ?_⟩
  set y : p × d → ℝ := fun k => Y k.1 k.2 with hy
  set K := b • (1 : Matrix (p × d) (p × d) ℝ) + G ⊗ₖ L with hK
  have hKpd : K.PosDef :=
    (PosDef.one.smul hb).add_posSemidef (hG.posSemidef.kronecker hL)
  set q := y ⬝ᵥ K⁻¹ *ᵥ y with hq
  have hq0 : 0 ≤ q := by simpa using hKpd.inv.posSemidef.dotProduct_mulVec_nonneg y
  have h := hC b hb L hL
  have hy' : (fun k : p × d => (c • Y) k.1 k.2) = c • y := rfl
  have hq' : (c • y) ⬝ᵥ K⁻¹ *ᵥ (c • y) = q / 2 := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, hc2, smul_eq_mul, ← hq]
    ring
  rw [hy', ← hK, hq'] at h
  have hsplit : exp (-q / 2) = exp (-(q / 2) / 2) * exp (-(q / 4)) := by
    rw [← exp_add]
    ring_nf
  have hle : exp (-(q / 4)) * (q + N) ≤ 4 + N := by
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    have h1 := add_one_le_exp (q / 4)
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 4 + N),
      mul_nonneg hq0 hN0]
  have hC0 : 0 ≤ C := le_trans (by positivity) h
  calc (√K.det)⁻¹ * exp (-q / 2) * (q + N)
      = ((√K.det)⁻¹ * exp (-(q / 2) / 2)) * (exp (-(q / 4)) * (q + N)) := by
        rw [hsplit]
        ring
    _ ≤ C * (4 + N) := mul_le_mul h hle (by positivity) hC0

/-- The correction (10.36) at noise `b` is at most linear in the quadratic form of the evidence. -/
private lemma abs_kernelCorrection_le (hG : G.PosDef) {L : Matrix d d ℝ} (hL : L.PosSemidef)
    (y : p × d → ℝ) (μ ν : p) {b : ℝ} (hb : 0 < b) :
    |y ⬝ᵥ ((b • 1 + G ⊗ₖ L)⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L) *
        (b • 1 + G ⊗ₖ L)⁻¹) *ᵥ y -
        ((b • 1 + G ⊗ₖ L)⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L)).trace| ≤
      (G μ μ + G ν ν) / 2 *
        (y ⬝ᵥ (b • 1 + G ⊗ₖ L)⁻¹ *ᵥ y + (Fintype.card (p × d) + 1)) * 1 := by
  set Q := G ⊗ₖ L with hQ
  set N := (G * Matrix.single μ ν 1 * G) ⊗ₖ L with hN
  set K := b • (1 : Matrix (p × d) (p × d) ℝ) + Q with hK
  have hQpsd : Q.PosSemidef := hG.posSemidef.kronecker hL
  have hKpd : K.PosDef := (PosDef.one.smul hb).add_posSemidef hQpsd
  have hKu := (isUnit_iff_isUnit_det _).1 hKpd.isUnit
  have hKiT : (K⁻¹)ᵀ = K⁻¹ := by simpa using hKpd.inv.isHermitian.eq
  set u := K⁻¹ *ᵥ y with hu
  have hsum : 0 ≤ G μ μ + G ν ν := add_nonneg hG.diag_pos.le hG.diag_pos.le
  have hbound (P : Matrix (p × d) (p × d) ℝ) (hP : P.PosSemidef) :
      |(P * N).trace| ≤ (G μ μ + G ν ν) / 2 * (P * Q).trace := by
    have := hG.two_mul_abs_trace_mul_single_kronecker_le hL hP μ ν
    rw [← hN, ← hQ] at this
    linarith
  have hquad : y ⬝ᵥ (K⁻¹ * N * K⁻¹) *ᵥ y = (vecMulVec u u * N).trace := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hKiT, ← hu,
      vecMulVec_mul, trace_vecMulVec, dotProduct_comm u (u ᵥ* N), ← dotProduct_mulVec]
  have huQ : (vecMulVec u u * Q).trace ≤ y ⬝ᵥ u := by
    have h1 : (vecMulVec u u * Q).trace = u ⬝ᵥ Q *ᵥ u := by
      rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm u (u ᵥ* Q), ← dotProduct_mulVec]
    have h2 : u ⬝ᵥ K *ᵥ u = y ⬝ᵥ u := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ hKu, one_mulVec, dotProduct_comm]
    have h3 : u ⬝ᵥ K *ᵥ u = b * (u ⬝ᵥ u) + u ⬝ᵥ Q *ᵥ u := by
      rw [hK, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h4 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    nlinarith [mul_nonneg hb.le h4]
  have htr : (K⁻¹ * Q).trace ≤ Fintype.card (p × d) := by
    have h1 : K⁻¹ * Q = 1 - b • K⁻¹ := by
      have h : Q = K - b • 1 := by rw [hK, add_sub_cancel_left]
      rw [h, Matrix.mul_sub, nonsing_inv_mul _ hKu, Matrix.mul_smul, Matrix.mul_one]
    rw [h1, trace_sub, trace_one, trace_smul, smul_eq_mul]
    linarith [mul_nonneg hb.le hKpd.inv.posSemidef.trace_nonneg]
  have h1 := hbound _ (by simpa using posSemidef_vecMulVec_self_star u :
    (vecMulVec u u).PosSemidef)
  have h2 := hbound _ hKpd.inv.posSemidef
  rw [hquad, mul_one]
  refine (abs_sub _ _).trans ?_
  have h3 := mul_le_mul_of_nonneg_left huQ ((div_nonneg hsum zero_le_two))
  have h4 := mul_le_mul_of_nonneg_left htr ((div_nonneg hsum zero_le_two))
  nlinarith

/-- The correction (10.36) is measurable in the output coupling. -/
private lemma measurable_kernelCorrection {L : Θ → Matrix d d ℝ} (hLm : Measurable L)
    (G : Matrix p p ℝ) (y : p × d → ℝ) (μ ν : p) (β : ℝ) :
    Measurable fun θ =>
      β ^ 2 * (y ⬝ᵥ ((1 + β • (G ⊗ₖ L θ))⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L θ) *
          (1 + β • (G ⊗ₖ L θ))⁻¹) *ᵥ y) -
        β * ((1 + β • (G ⊗ₖ L θ))⁻¹ * ((G * Matrix.single μ ν 1 * G) ⊗ₖ L θ)).trace := by
  have hN : Measurable fun θ => (G * Matrix.single μ ν 1 * G) ⊗ₖ L θ :=
    Measurable.of_eval_matrix _ fun _ _ => measurable_const.mul hLm.eval_matrix
  have hK : Measurable fun θ => 1 + β • (G ⊗ₖ L θ) :=
    Measurable.of_eval_matrix _ fun i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply]
      exact measurable_const.add ((measurable_const.mul hLm.eval_matrix).const_smul β)
  have hinv : Measurable fun θ => (1 + β • (G ⊗ₖ L θ))⁻¹ := hK.inv
  exact ((measurable_const.dotProduct (((hinv.matrix_mul hN).matrix_mul hinv).matrix_mulVec
    measurable_const)).const_mul _).sub ((hinv.matrix_mul hN).matrix_trace.const_mul β)

/-- The posterior law at inverse temperature `β` is the tilt by the rescaled evidence. -/
private lemma tilted_log_evidence_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : Θ → Matrix κ κ ℝ} (hQ : ∀ᵐ θ ∂ν, (Q θ).PosSemidef) (y : κ → ℝ) {β : ℝ} (hβ : 0 < β) :
    (ν.tilted fun θ => Real.log ((√(1 + β • Q θ).det)⁻¹ *
        exp (-(β / 2) * (y ⬝ᵥ (1 + β • Q θ)⁻¹ *ᵥ y)))) =
      ν.tilted fun θ => Real.log ((√(β⁻¹ • 1 + Q θ).det)⁻¹ *
        exp (-(y ⬝ᵥ (β⁻¹ • 1 + Q θ)⁻¹ *ᵥ y) / 2)) := by
  have hZ : ∀ᵐ θ ∂ν, Real.log ((√(1 + β • Q θ).det)⁻¹ *
      exp (-(β / 2) * (y ⬝ᵥ (1 + β • Q θ)⁻¹ *ᵥ y))) =
      Real.log ((√(β⁻¹ • 1 + Q θ).det)⁻¹ * exp (-(y ⬝ᵥ (β⁻¹ • 1 + Q θ)⁻¹ *ᵥ y) / 2)) +
        Real.log (√(β ^ Fintype.card κ))⁻¹ := by
    refine hQ.mono fun θ h => ?_
    have hK : (β⁻¹ • 1 + Q θ).PosDef := (PosDef.one.smul (inv_pos.2 hβ)).add_posSemidef h
    rw [evidence_eq_rescaled h y hβ, Real.log_mul (by positivity)
      (mul_pos (inv_pos.2 (sqrt_pos.2 hK.det_pos)) (exp_pos _)).ne', add_comm]
  rw [tilted_congr hZ, Measure.tilted_add_const]

/-- The evidence times the correction (10.36) is bounded when the evidence times `1 + pd` plus
the quadratic form in its exponent is. -/
private lemma evidence_mul_abs_kernelCorrection_le (hG : G.PosDef) {L : Matrix d d ℝ}
    (hL : L.PosSemidef) (y : p × d → ℝ) (μ ν' : p) {β C : ℝ} (hβ : 0 < β)
    (hC : (√(β⁻¹ • 1 + G ⊗ₖ L).det)⁻¹ *
        exp (-(y ⬝ᵥ (β⁻¹ • 1 + G ⊗ₖ L)⁻¹ *ᵥ y) / 2) *
      (y ⬝ᵥ (β⁻¹ • 1 + G ⊗ₖ L)⁻¹ *ᵥ y + (Fintype.card (p × d) + 1)) ≤ C) :
    (√(β⁻¹ • 1 + G ⊗ₖ L).det)⁻¹ * exp (-(y ⬝ᵥ (β⁻¹ • 1 + G ⊗ₖ L)⁻¹ *ᵥ y) / 2) *
        |β ^ 2 * (y ⬝ᵥ ((1 + β • (G ⊗ₖ L))⁻¹ * ((G * Matrix.single μ ν' 1 * G) ⊗ₖ L) *
            (1 + β • (G ⊗ₖ L))⁻¹) *ᵥ y) -
          β * ((1 + β • (G ⊗ₖ L))⁻¹ * ((G * Matrix.single μ ν' 1 * G) ⊗ₖ L)).trace| ≤
      |(G μ μ + G ν' ν') / 2| * C := by
  have hQ : (G ⊗ₖ L).PosSemidef := hG.posSemidef.kronecker hL
  have hb := inv_pos.2 hβ
  have hK : (β⁻¹ • 1 + G ⊗ₖ L).PosDef := (PosDef.one.smul hb).add_posSemidef hQ
  rw [kernelCorrection_eq_rescaled hQ _ y hβ]
  have h1 := abs_kernelCorrection_le hG hL y μ ν' hb
  rw [mul_one] at h1
  have hq : 0 ≤ y ⬝ᵥ (β⁻¹ • 1 + G ⊗ₖ L)⁻¹ *ᵥ y := by
    simpa using hK.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hw : 0 ≤ (√(β⁻¹ • 1 + G ⊗ₖ L).det)⁻¹ *
      exp (-(y ⬝ᵥ (β⁻¹ • 1 + G ⊗ₖ L)⁻¹ *ᵥ y) / 2) := by positivity
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (add_nonneg hq (by positivity)))) hw).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)

/-- **The average kernel correction at zero temperature** (Zavatone-Veth, (10.37) with (10.39)).
Under the posterior law of the output coupling `L`, whose density against `ν` is proportional to
the evidence, the mean of the correction (10.36) tends to the mean of `Y L⁻¹ Yᵀ - n_d G` under the
density `det (G ⊗ L) ^ (-1/2) exp (-yᵀ (G ⊗ L)⁻¹ y / 2)`. No moment of `L⁻¹` is assumed. -/
theorem tendsto_posteriorKernelCorrection_kronecker [IsFiniteMeasure ν]
    {L : Θ → Matrix d d ℝ} (hLm : Measurable L) (hG : G.PosDef) (hY : (Yᵀ * Y).PosDef)
    (hL : ∀ᵐ θ ∂ν, (L θ).PosDef) (μ ν' : p) :
    Tendsto (fun β : ℝ => ∫ θ,
        (β ^ 2 * ((fun k : p × d => Y k.1 k.2) ⬝ᵥ
          ((1 + β • (G ⊗ₖ L θ))⁻¹ * ((G * Matrix.single μ ν' 1 * G) ⊗ₖ L θ) *
            (1 + β • (G ⊗ₖ L θ))⁻¹) *ᵥ fun k : p × d => Y k.1 k.2) -
          β * ((1 + β • (G ⊗ₖ L θ))⁻¹ * ((G * Matrix.single μ ν' 1 * G) ⊗ₖ L θ)).trace)
        ∂ν.tilted fun θ => Real.log ((√(1 + β • (G ⊗ₖ L θ)).det)⁻¹ *
          exp (-(β / 2) * ((fun k : p × d => Y k.1 k.2) ⬝ᵥ (1 + β • (G ⊗ₖ L θ))⁻¹ *ᵥ
            fun k : p × d => Y k.1 k.2)))) atTop
      (𝓝 (∫ θ, ((Y * (L θ)⁻¹ * Yᵀ) μ ν' - Fintype.card d * G ν' μ)
        ∂ν.tilted fun θ => Real.log ((√(G ⊗ₖ L θ).det)⁻¹ *
          exp (-((fun k : p × d => Y k.1 k.2) ⬝ᵥ (G ⊗ₖ L θ)⁻¹ *ᵥ
            fun k : p × d => Y k.1 k.2) / 2)))) := by
  set y : p × d → ℝ := fun k => Y k.1 k.2 with hy
  set w : ℝ → Θ → ℝ := fun b θ => (√(b • 1 + G ⊗ₖ L θ).det)⁻¹ *
    exp (-(y ⬝ᵥ (b • 1 + G ⊗ₖ L θ)⁻¹ *ᵥ y) / 2) with hw
  obtain ⟨C, hC⟩ := exists_evidence_kronecker_mul_le hG hY
  have hKpd {θ : Θ} (h : (L θ).PosDef) {b : ℝ} (hb : 0 < b) :
      (b • (1 : Matrix (p × d) (p × d) ℝ) + G ⊗ₖ L θ).PosDef :=
    (PosDef.one.smul hb).add_posSemidef (hG.kronecker h).posSemidef
  have hwpos {θ : Θ} (h : (L θ).PosDef) {b : ℝ} (hb : 0 < b) : 0 < w b θ :=
    mul_pos (inv_pos.2 (sqrt_pos.2 (hKpd h hb).det_pos)) (exp_pos _)
  have hwC {θ : Θ} (h : (L θ).PosDef) {b : ℝ} (hb : 0 < b) : w b θ ≤ C := by
    have hq : 0 ≤ y ⬝ᵥ (b • 1 + G ⊗ₖ L θ)⁻¹ *ᵥ y := by
      simpa using (hKpd h hb).inv.posSemidef.dotProduct_mulVec_nonneg y
    refine le_trans (le_mul_of_one_le_right (hwpos h hb).le ?_) (hC b hb _ h.posSemidef)
    exact le_add_of_nonneg_of_le hq (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hwm (b : ℝ) : Measurable (w b) := by
    have h := measurable_rescaledEvidenceOf (Q := fun θ => G ⊗ₖ L θ)
      (Measurable.of_eval_matrix _ fun _ _ => measurable_const.mul hLm.eval_matrix) y b
    exact h
  have hmain := tendsto_integral_tilted_of_dominated (μ := ν) (l := atTop)
    (f := fun β θ => Real.log (w β⁻¹ θ)) (f₀ := fun θ => Real.log ((√(G ⊗ₖ L θ).det)⁻¹ *
      exp (-(y ⬝ᵥ (G ⊗ₖ L θ)⁻¹ *ᵥ y) / 2)))
    (Y := fun β θ => β ^ 2 * (y ⬝ᵥ ((1 + β • (G ⊗ₖ L θ))⁻¹ *
        ((G * Matrix.single μ ν' 1 * G) ⊗ₖ L θ) * (1 + β • (G ⊗ₖ L θ))⁻¹) *ᵥ y) -
      β * ((1 + β • (G ⊗ₖ L θ))⁻¹ * ((G * Matrix.single μ ν' 1 * G) ⊗ₖ L θ)).trace)
    (Y₀ := fun θ => (Y * (L θ)⁻¹ * Yᵀ) μ ν' - Fintype.card d * G ν' μ)
    (g := fun _ => C) (h := fun _ => |(G μ μ + G ν' ν') / 2| * C)
    (.of_forall fun β => ((hwm β⁻¹).log.exp).aestronglyMeasurable)
    (.of_forall fun β => (measurable_kernelCorrection hLm G y μ ν' β).aestronglyMeasurable)
    (integrable_const _) (integrable_const _)
    ((eventually_gt_atTop 0).mono fun β hβ => hL.mono fun θ h => by
      rw [exp_log (hwpos h (inv_pos.2 hβ))]
      exact hwC h (inv_pos.2 hβ))
    ((eventually_gt_atTop 0).mono fun β hβ => hL.mono fun θ h => by
      rw [exp_log (hwpos h (inv_pos.2 hβ)), Real.norm_eq_abs]
      exact evidence_mul_abs_kernelCorrection_le hG h.posSemidef y μ ν' hβ
        (hC _ (inv_pos.2 hβ) _ h.posSemidef))
    (hL.mono fun θ h => by
      have hQ := hG.kronecker h
      exact (tendsto_rescaledEvidence hQ y).log
        (mul_pos (inv_pos.2 (sqrt_pos.2 hQ.det_pos)) (exp_pos _)).ne')
    (hL.mono fun θ h => tendsto_kernelCorrection_kronecker hG h Y μ ν')
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [tilted_log_evidence_eq (Q := fun θ => G ⊗ₖ L θ)
    (hL.mono fun θ h => (hG.kronecker h).posSemidef) y hβ]

end PosteriorKernelCorrection

end ProbabilityTheory
