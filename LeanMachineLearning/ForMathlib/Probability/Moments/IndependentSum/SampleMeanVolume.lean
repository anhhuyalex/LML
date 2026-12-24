/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.SampleMeanWeight
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Expansion of a volume element

The expansion of `√det` along a sequence of matrices with `n (Gₙ - A) → D`, and its application to
reweighted sample means: Eqs. (J.175)-(J.177) of J. Zavatone-Veth, *Statistical mechanics of
Bayesian inference and learning in neural networks* (2024), for one datapoint at positive noise
variance. The thesis's `χ` is `tr(ḡ⁻¹ E[A B]) / E A`.

## Main results

* `Matrix.tendsto_mul_sqrt_det_div_sqrt_det_sub_one`
* `ProbabilityTheory.tendsto_mul_sqrt_det_reweighted_mean_sub_one`
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- **The expansion of the volume element**, Eqs. (J.161)-(J.162): if `n (Gₙ - A) → D` with
`det A > 0`, then `n (√det Gₙ / √det A - 1) → tr (A⁻¹ D) / 2`. -/
theorem tendsto_mul_sqrt_det_div_sqrt_det_sub_one {G : ℕ → Matrix d d ℝ} {A D : Matrix d d ℝ}
    (hA : 0 < A.det)
    (hG : ∀ i j, Tendsto (fun n : ℕ => (n : ℝ) * (G n i j - A i j)) atTop (𝓝 (D i j))) :
    Tendsto (fun n : ℕ => (n : ℝ) * (√(G n).det / √A.det - 1)) atTop
      (𝓝 ((A⁻¹ * D).trace / 2)) := by
  set f : (d → d → ℝ) → ℝ := fun B => (of B).det with hf
  set a : d → d → ℝ := of.symm A with ha
  set v : d → d → ℝ := of.symm D with hv
  have hd : DifferentiableAt ℝ f a := by
    simp only [hf, det_apply', of_apply]
    fun_prop
  have hval : fderiv ℝ f a v = A.det * (A⁻¹ * D).trace := by
    have h1 : HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f a v) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
      rw [one_smul] at h
      exact HasFDerivAt.comp_hasDerivAt (l := f) 0 (by simpa using hd.hasFDerivAt) h
    have h2 := hasDerivAt_det_of_entries_adjugate (A := fun t : ℝ => of (a + t • v)) (A' := D)
      (t := (0 : ℝ)) fun i j => (hasDerivAt_mul_const (D i j)).const_add (A i j)
    rw [h1.unique h2, zero_smul, add_zero, show of a = A from rfl, inv_def, Matrix.smul_mul,
      trace_smul, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ (IsUnit.mk0 _ hA.ne'),
      one_mul]
  have hs : HasFDerivAt (fun B => √(f B)) ((1 / (2 * √(f a))) • fderiv ℝ f a) a :=
    hd.hasFDerivAt.sqrt (show A.det ≠ 0 from hA.ne')
  have hcd : Tendsto (fun n : ℕ => (n : ℝ) • (of.symm (G n) - a)) atTop (𝓝 v) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hG i j
  have hd0 : Tendsto (fun n : ℕ => of.symm (G n) - a) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul hcd
    rw [zero_smul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 hn) _
  have hlim := (hasFDerivWithinAt_univ.2 hs).lim (l := atTop) (c := fun n : ℕ => (n : ℝ)) hd0
    (.of_forall fun _ => Set.mem_univ _) hcd
  have hfA : f a = A.det := rfl
  have h3 := hlim.div_const (√A.det)
  have hs0 : √A.det ≠ 0 := (Real.sqrt_pos.2 hA).ne'
  refine (h3.congr fun n => ?_).trans_eq (congrArg 𝓝 ?_)
  · have : f (a + (of.symm (G n) - a)) = (G n).det := by
      rw [add_sub_cancel]; rfl
    rw [this, hfA, smul_eq_mul]
    field_simp
  · rw [_root_.smul_apply, hfA, hval, smul_eq_mul]
    field_simp
    rw [Real.sq_sqrt hA.le]

end Matrix

namespace ProbabilityTheory

variable {Ω d : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] [Fintype d]
  [DecidableEq d]

/-- **The finite width correction to the volume element**, Eqs. (J.175)-(J.177), one datapoint:
with `Gₙ` the reweighted sample mean of the matrix observable `B`, `ḡ = E B` and `a = E A`,
`n (√det Gₙ / √det ḡ - 1) → (m Ψ / 4) (tr (ḡ⁻¹ E[A B]) - d a)`. -/
theorem tendsto_mul_sqrt_det_reweighted_mean_sub_one {A : Ω → ℝ} {B : d → d → Ω → ℝ}
    (hA : MemLp A 4 ν) (hB : ∀ i j, MemLp (B i j) 2 ν) (hA0 : ∀ᵐ x ∂ν, 0 ≤ A x) (m : ℕ)
    {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c)
    (hdet : 0 < (Matrix.of fun i j => ∫ x, B i j x ∂ν).det) :
    let h : ℝ → ℝ := fun k => Real.exp (m / 2 * (-Real.log (k + c) - q / (k + c)))
    let a := ∫ x, A x ∂ν
    let gbar : Matrix d d ℝ := Matrix.of fun i j => ∫ x, B i j x ∂ν
    let G : ℕ → Matrix d d ℝ := fun n => Matrix.of fun i j =>
      (∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ k, B i j (y k)) * h ((n : ℝ)⁻¹ * ∑ k, A (y k))
          ∂Measure.pi fun _ => ν)
        / ∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ * ∑ k, A (y k)) ∂Measure.pi fun _ => ν
    Tendsto (fun n : ℕ => (n : ℝ) * (√(G n).det / √gbar.det - 1)) atTop
      (𝓝 (m / 4 * (q / (a + c) ^ 2 - 1 / (a + c))
        * ((gbar⁻¹ * Matrix.of fun i j => ∫ x, A x * B i j x ∂ν).trace
          - Fintype.card d * a))) := by
  intro h a gbar G
  set Ψ : ℝ := q / (a + c) ^ 2 - 1 / (a + c) with hΨ
  set E : Matrix d d ℝ := Matrix.of fun i j => ∫ x, A x * B i j x ∂ν with hE
  have hA2 : MemLp A 2 ν := hA.mono_exponent (by norm_num)
  have hG : ∀ i j, Tendsto (fun n : ℕ => (n : ℝ) * (G n i j - gbar i j)) atTop
      (𝓝 (((m / 2 * Ψ : ℝ) • (E - a • gbar)) i j)) := fun i j => by
    refine (tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub hA (hB i j) hA0 m hq
      hc).trans_eq (congrArg 𝓝 ?_)
    rw [covariance_eq_sub hA2 (hB i j)]
    simp [hE, hΨ, gbar, a, Pi.mul_apply]
  refine (Matrix.tendsto_mul_sqrt_det_div_sqrt_det_sub_one hdet hG).trans_eq (congrArg 𝓝 ?_)
  have hinv : gbar⁻¹ * gbar = 1 := Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hdet.ne')
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, hinv, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  ring

end ProbabilityTheory
