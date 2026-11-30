/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Relative bounds after affine changes of the energy
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

/-- Uniform ratio bound for affine smoothing of an observable dominated by a Boltzmann
weight. The measure can be any nonzero law with the two indicated exponential moments. -/
theorem MeasureTheory.norm_integral_smul_comp_add_mul_div_exp_le_of_lipschitzWith
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [NeZero μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {u : ℝ → ℝ} {L S : ℝ≥0} (hu : LipschitzWith L u)
    {f : ℝ → E} (hf : StronglyMeasurable f) {C : ℝ}
    (hfB : ∀ x, ‖f x‖ ≤ C * Real.exp (u x))
    {p : Ω → ℝ} (hp : AEStronglyMeasurable p μ)
    (hE : Integrable (fun z => Real.exp ((L : ℝ) * S * |X z|)) μ)
    (hEp : Integrable (fun z => |p z| * Real.exp ((L : ℝ) * S * |X z|)) μ)
    (s : ℝ) {c : ℝ} (hc : |c| ≤ S) :
    ‖∫ z, p z • f (s + c * X z) ∂μ‖ / (∫ z, Real.exp (u (s + c * X z)) ∂μ) ≤
      C * (∫ z, |p z| * Real.exp ((L : ℝ) * S * |X z|) ∂μ) /
        (∫ z, Real.exp (-((L : ℝ) * S * |X z|)) ∂μ) := by
  let U (z : Ω) := u (s + c * X z)
  let B (z : Ω) := (L : ℝ) * S * |X z|
  let g (z : Ω) := Real.exp (-U z) • (p z • f (s + c * X z))
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hfB s)) (Real.exp_pos _)
  have haff : AEMeasurable (fun z => s + c * X z) μ := (hX.const_mul c).const_add s
  have hU : AEMeasurable U μ := hu.continuous.measurable.comp_aemeasurable haff
  have hcomp : AEStronglyMeasurable (fun z => f (s + c * X z)) μ := by
    refine (hf.comp_measurable haff.measurable_mk).aestronglyMeasurable.congr ?_
    filter_upwards [haff.ae_eq_mk] with z hz
    exact congrArg f hz.symm
  have hg : AEStronglyMeasurable g μ := hU.neg.exp.aestronglyMeasurable.smul (hp.smul hcomp)
  have hbound (z : Ω) : |U z - u s| ≤ B z := by
    have h := hu.dist_le_mul (s + c * X z) s
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_mul] at h
    dsimp only [B]
    rw [← mul_assoc] at h
    exact h.trans (by gcongr)
  have hn (z : Ω) : ‖g z‖ ≤ C * |p z| := by
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hfz := mul_le_mul_of_nonneg_left (hfB (s + c * X z)) (abs_nonneg (p z))
    refine (mul_le_mul_of_nonneg_left hfz (Real.exp_pos _).le).trans_eq ?_
    rw [show u (s + c * X z) = U z from rfl, Real.exp_neg]
    field_simp
  have hgi : Integrable (fun z => ‖g z‖ * Real.exp (B z)) μ := by
    have hBm : AEStronglyMeasurable (fun z => Real.exp (B z)) μ :=
      (hX.norm.const_mul ((L : ℝ) * S)).exp.aestronglyMeasurable
    refine (hEp.const_mul C).mono' (hg.norm.mul hBm) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hn z) (Real.exp_pos _).le
  have H := norm_integral_exp_smul_div_le_of_abs_sub_le hg hU (u s)
    (ae_of_all _ hbound) hE hgi
  have heq (z : Ω) : Real.exp (U z) • g z = p z • f (s + c * X z) := by
    rw [show g z = Real.exp (-U z) • (p z • f (s + c * X z)) by rfl,
      smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  simp_rw [heq] at H
  refine H.trans (div_le_div_of_nonneg_right ?_ (integral_nonneg fun _ => (Real.exp_pos _).le))
  rw [← integral_const_mul]
  exact integral_mono hgi (by simpa only [mul_assoc] using hEp.const_mul C)
    (fun z => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hn z) (Real.exp_pos _).le)


open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal
