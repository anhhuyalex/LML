/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.SampleMeanWeight
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Moments.Covariance

/-!
# Expansion of a volume element

The expansion of `√det` along a sequence of matrices with `n (Gₙ - A) → D`, and its application to
reweighted sample means: Eqs. (J.175)-(J.177) of J. Zavatone-Veth, *Statistical mechanics of
Bayesian inference and learning in neural networks* (2024), at positive noise variance and for any
number of datapoints. For one datapoint the thesis's `χ` is `tr(ḡ⁻¹ E[A B]) / E A`.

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

variable {Ω d e : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] [Fintype d]
  [DecidableEq d] [Fintype e] [DecidableEq e]

/-- **The finite width correction to the volume element**, Eqs. (J.175)-(J.177), any number of
datapoints: with `Gₙ` the reweighted sample mean of the matrix observable `B`, `ḡ = E B`,
`Γ = E A + c` and `Ψ = Γ⁻¹ Q Γ⁻¹ - Γ⁻¹`,
`n (√det Gₙ / √det ḡ - 1) → (m / 4) Cov(tr (Ψ A), tr (ḡ⁻¹ B))`. -/
theorem tendsto_mul_sqrt_det_reweighted_mean_sub_one {A : Ω → Matrix e e ℝ} {B : d → d → Ω → ℝ}
    (hA : ∀ i j, MemLp (fun x => A x i j) 4 ν) (hB : ∀ i j, MemLp (B i j) 2 ν)
    (hA0 : ∀ᵐ x ∂ν, (A x).PosSemidef) (m : ℕ) (Q : Matrix e e ℝ) {c : ℝ} (hc : 0 < c)
    (hdet : 0 < (Matrix.of fun i j => ∫ x, B i j x ∂ν).det) :
    let h : Matrix e e ℝ → ℝ := fun K =>
      Real.exp (m / 2 * (-Real.log (K + c • 1).det - ((K + c • 1)⁻¹ * Q).trace))
    let a : Matrix e e ℝ := Matrix.of fun i j => ∫ x, A x i j ∂ν
    let Ψ := (a + c • 1)⁻¹ * Q * (a + c • 1)⁻¹ - (a + c • 1)⁻¹
    let gbar : Matrix d d ℝ := Matrix.of fun i j => ∫ x, B i j x ∂ν
    let G : ℕ → Matrix d d ℝ := fun n => Matrix.of fun i j =>
      (∫ y : Fin n → Ω, ((n : ℝ)⁻¹ * ∑ k, B i j (y k)) * h ((n : ℝ)⁻¹ • ∑ k, A (y k))
          ∂Measure.pi fun _ => ν)
        / ∫ y : Fin n → Ω, h ((n : ℝ)⁻¹ • ∑ k, A (y k)) ∂Measure.pi fun _ => ν
    Tendsto (fun n : ℕ => (n : ℝ) * (√(G n).det / √gbar.det - 1)) atTop
      (𝓝 (m / 4 * cov[fun x => (Ψ * A x).trace,
        fun x => (gbar⁻¹ * Matrix.of fun i j => B i j x).trace; ν])) := by
  intro h a Ψ gbar G
  have hG : ∀ i j, Tendsto (fun n : ℕ => (n : ℝ) * (G n i j - gbar i j)) atTop
      (𝓝 ((Matrix.of fun i j => m / 2 * cov[fun x => (Ψ * A x).trace, B i j; ν]) i j)) :=
    fun i j => tendsto_mul_integral_mean_mul_gaussianLikelihood_div_sub hA (hB i j) hA0 m Q hc
  refine (Matrix.tendsto_mul_sqrt_det_div_sqrt_det_sub_one hdet hG).trans_eq (congrArg 𝓝 ?_)
  have hAm : MemLp (fun x => (Ψ * A x).trace) 2 ν := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ =>
      ((hA k i).mono_exponent (by norm_num)).const_mul _
  have hcov : cov[fun x => (Ψ * A x).trace,
        fun x => (gbar⁻¹ * Matrix.of fun i j => B i j x).trace; ν]
      = ∑ i, ∑ k, gbar⁻¹ i k * cov[fun x => (Ψ * A x).trace, B k i; ν] := by
    have hrow : ∀ i, MemLp (fun x => ∑ k, gbar⁻¹ i k * B k i x) 2 ν := fun i =>
      memLp_finsetSum _ fun k _ => (hB k i).const_mul _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply] at hAm ⊢
    rw [covariance_fun_sum_right hrow hAm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [covariance_fun_sum_right (fun k => (hB k i).const_mul _) hAm]
    exact Finset.sum_congr rfl fun k _ => covariance_const_mul_right _
  have htr : (gbar⁻¹ * Matrix.of fun i j => m / 2 * cov[fun x => (Ψ * A x).trace, B i j; ν]).trace
      = m / 2 * ∑ i, ∑ k, gbar⁻¹ i k * cov[fun x => (Ψ * A x).trace, B k i; ν] := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [htr, hcov]
  ring

end ProbabilityTheory
