/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesContinuityHalfLine
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Empirical
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.StieltjesTransform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The limit of `tr (S (S + ν)⁻¹) / dim` is differentiable

For positive semidefinite `S k` of bounded norm, a pointwise limit `g ν` of the normalised traces
`tr (S k (S k + ν)⁻¹) / dim` on `ν > 0` is strictly differentiable, with `g' ≤ 0`. No
convergence of the spectra is assumed: `(1 - g ν) / ν` is the transform of a probability measure
on `[0, ∞)`.

## Main results

* `Matrix.PosSemidef.integral_inv_add_empiricalFiniteMeasure`
* `Matrix.exists_hasDerivAt_of_tendsto_trace_mul_inv`
* `Matrix.limit_trace_mul_inv_mem_Icc`, `Matrix.antitoneOn_of_tendsto_trace_mul_inv`

## References

* This is the continuity theorem for Stieltjes transforms followed by their holomorphy; see
  Z. Bai and J. Silverstein, *Spectral analysis of large dimensional random matrices*, 2010,
  Theorem B.9.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

namespace Matrix

variable {d : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Nonempty (d k)]
  {S : ∀ k, Matrix (d k) (d k) ℝ} {H : ℝ} {g : ℝ → ℝ}

/-- `∫ (x + λ)⁻¹` against the eigenvalue distribution of `M`, through `tr (M (M + λ)⁻¹)`. -/
theorem PosSemidef.integral_inv_add_empiricalFiniteMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, (x + lam)⁻¹ ∂(TauCeti.Probability.empiricalFiniteMeasure hM.isHermitian.eigenvalues
        : Measure ℝ)
      = (1 - (M * (M + lam • 1)⁻¹).trace / Fintype.card ι) / lam := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h : ∀ i, (hM.isHermitian.eigenvalues i + lam)⁻¹
      = (1 - hM.isHermitian.eigenvalues i / (hM.isHermitian.eigenvalues i + lam)) / lam :=
    fun i => by
      have := (add_pos_of_nonneg_of_pos (hM.eigenvalues_nonneg i) hlam).ne'
      field_simp
      ring
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    hM.trace_mul_inv_add_smul_one hlam, smul_eq_mul, Finset.sum_congr rfl fun i _ => h i,
    ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- An empirical measure of nonnegative numbers is carried by `[0, ∞)`. -/
theorem _root_.MeasureTheory.ae_nonneg_empiricalFiniteMeasure {ι : Type*} [Fintype ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    ∀ᵐ x ∂(TauCeti.Probability.empiricalFiniteMeasure s : Measure ℝ), 0 ≤ x := by
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, ae_iff]
  simp [hs]

omit [∀ k, Nonempty (d k)] in
/-- The limit of `tr (S (S + ν)⁻¹) / dim` lies in `[0, H / ν]`. -/
theorem limit_trace_mul_inv_mem_Icc (hS : ∀ k, (S k).PosSemidef) (hH : ∀ k, ‖S k‖ ≤ H)
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => (S k * (S k + ν • 1)⁻¹).trace / (Fintype.card (d k) : ℝ))
      atTop (𝓝 (g ν))) {ν : ℝ} (hν : 0 < ν) : g ν ∈ Set.Icc 0 (H / ν) := by
  refine isClosed_Icc.mem_of_tendsto (hg ν hν) (.of_forall fun k => ⟨?_, ?_⟩)
  · have h := (hS k).trace_mul_inv_add_smul_one_sq_bounds hν
    refine div_nonneg (le_trans h.1 h.2.1) (Nat.cast_nonneg _)
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _)
    (div_nonneg ((norm_nonneg _).trans (hH k)) hν.le) ?_
  rw [mul_comm]
  refine (le_abs_self _).trans ((abs_trace_le _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [div_eq_mul_inv]
  exact (norm_mul_le _ _).trans (mul_le_mul (hH k) ((hS k).l2_opNorm_inv_add_smul_one_le hν)
    (norm_nonneg _) ((norm_nonneg _).trans (hH k)))

/-- `(1 - g ν) / ν` is the transform of a probability measure on `[0, ∞)`. -/
private lemma exists_measure_of_tendsto_trace_mul_inv (hS : ∀ k, (S k).PosSemidef)
    (hH : ∀ k, ‖S k‖ ≤ H)
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => (S k * (S k + ν • 1)⁻¹).trace / (Fintype.card (d k) : ℝ))
      atTop (𝓝 (g ν))) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 ≤ x) ∧
      ∀ ν : ℝ, 0 < ν → ∫ x, (x + ν)⁻¹ ∂ρ = (1 - g ν) / ν := by
  have hK (k : ℕ) : (S k).IsHermitian := (hS k).isHermitian
  set μ := fun k (_ : Unit) => (TauCeti.Probability.empiricalFiniteMeasure (hK k).eigenvalues
    : Measure ℝ) with hμ
  refine exists_measure_of_tendsto_integral_inv_add (P := fun _ => Measure.dirac ()) (μ := μ)
    (l := atTop) (fun k => measurable_const)
    (fun k _ => ae_nonneg_empiricalFiniteMeasure (hS k).eigenvalues_nonneg)
    (g := fun ν => (1 - g ν) / ν) (fun ν hν => ?_) ?_
  · have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hg ν hν)).div_const ν
    have h' := tendsto_iff_norm_sub_tendsto_zero.1 h
    refine h'.congr fun k => ?_
    rw [integral_dirac, show ∫ x, (x + ν)⁻¹ ∂μ k () =
      (1 - (S k * (S k + ν • 1)⁻¹).trace / (Fintype.card (d k) : ℝ)) / ν from
        (hS k).integral_inv_add_empiricalFiniteMeasure hν]
  · have h0 : Tendsto g atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_nhds.div_atTop (a := H) tendsto_id) ?_ ?_ <;>
        filter_upwards [eventually_gt_atTop 0] with ν hν
      exacts [(limit_trace_mul_inv_mem_Icc hS hH hg hν).1,
        (limit_trace_mul_inv_mem_Icc hS hH hg hν).2]
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ν hν
    rw [mul_div_cancel₀ _ hν.ne']

omit [∀ k, Nonempty (d k)] in
/-- The limit of `tr (S (S + ν)⁻¹) / dim` is antitone in `ν > 0`. -/
theorem antitoneOn_of_tendsto_trace_mul_inv (hS : ∀ k, (S k).PosSemidef)
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => (S k * (S k + ν • 1)⁻¹).trace / (Fintype.card (d k) : ℝ))
      atTop (𝓝 (g ν))) : AntitoneOn g (Set.Ioi 0) := fun a (ha : 0 < a) b (hb : 0 < b) hab =>
  le_of_tendsto_of_tendsto' (hg b hb) (hg a ha) fun k => div_le_div_of_nonneg_right
    ((hS k).antitoneOn_trace_mul_inv_add_smul_one ha hb hab) (Nat.cast_nonneg _)

/-- **The limit of `tr (S (S + ν)⁻¹) / dim` is differentiable** on `ν > 0`, with nonpositive
derivative, for positive semidefinite `S` of bounded norm. -/
theorem exists_hasDerivAt_of_tendsto_trace_mul_inv (hS : ∀ k, (S k).PosSemidef)
    (hH : ∀ k, ‖S k‖ ≤ H)
    (hg : ∀ ν, 0 < ν → Tendsto (fun k => (S k * (S k + ν • 1)⁻¹).trace / (Fintype.card (d k) : ℝ))
      atTop (𝓝 (g ν))) {ν : ℝ} (hν : 0 < ν) :
    ∃ g', g' ≤ 0 ∧ HasStrictDerivAt g g' ν := by
  obtain ⟨ρ, hρ, h0, hρg⟩ := exists_measure_of_tendsto_trace_mul_inv hS hH hg
  have hF := (differentiableOn_integral_inv_add_slitPlane h0).analyticAt
    (Complex.isOpen_slitPlane.mem_nhds (Complex.ofReal_mem_slitPlane.2 hν))
  have hre := hF.hasStrictDerivAt.real_of_complex
  have e : g =ᶠ[𝓝 ν] fun t => 1 - t * (∫ x, ((t : ℂ) + (x : ℂ))⁻¹ ∂ρ).re := by
    filter_upwards [eventually_gt_nhds hν] with t ht
    have h : ∫ x, ((t : ℂ) + (x : ℂ))⁻¹ ∂ρ = ((1 - g t) / t : ℝ) := by
      rw [← hρg t ht, ← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun x => by push_cast; rw [add_comm])
    rw [h, Complex.ofReal_re, mul_div_cancel₀ _ ht.ne', sub_sub_cancel]
  have hd := (((hasStrictDerivAt_id ν).fun_mul hre).const_sub 1).congr_of_eventuallyEq e.symm
  have hanti := antitoneOn_of_tendsto_trace_mul_inv hS hg
  refine ⟨_, ?_, hd⟩
  have h := hanti.derivWithin_nonpos (x := ν)
  rwa [derivWithin_of_isOpen isOpen_Ioi (Set.mem_Ioi.2 hν), hd.hasDerivAt.deriv] at h

end Matrix
