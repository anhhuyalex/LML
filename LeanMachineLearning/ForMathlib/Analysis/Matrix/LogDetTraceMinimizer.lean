/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.OrthogonalDiagonalization
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.QuadraticEquation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedLaplace
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedZeroTemperature
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import TauCeti.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.PosSemidef.Basic
public import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound

/-!
# The minimizer of `b tr L + tr (C L⁻¹) - a log det L`, and concentration on it

This is the exponent of a matrix generalized inverse Gaussian density. It is coercive on the
positive definite cone, so it has a minimizer; a minimizer is stationary, which is the equation
`b L² - a L = C`; and that equation has one positive definite solution. So the Gibbs measures with
this exponent concentrate at the solution.

## Main results

* `Matrix.isCompact_setOf_posDef_and_trace_sub_log_det_le`: the sublevel sets are compact.
* `Matrix.trace_sub_log_det_lt_of_quadratic_eq`: the solution of `b L² - a L = C` is the unique
  minimizer.
* `Matrix.tendsto_integral_tilted_trace_sub_log_det`: concentration at the minimizer.
* `Matrix.integrable_exp_neg_trace_sub_log_det_smul`: integrability of observables of linear
  growth in `tr M + tr M⁻¹`.
* `Matrix.tendsto_integral_tilted_trace_sub_log_det_of_tendsto`: the same with converging
  parameters.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, Section 10.5. The thesis evaluates the averages at the
  mode by a saddle point approximation and cites Shun and McCullagh (1995).
-/

public section

open Filter Topology MeasureTheory Real
open scoped Matrix MatrixOrder

namespace Matrix

/-- `b t + c / t - a log t` is coercive on the positive half line. -/
private lemma exists_bounds_of_add_div_sub_mul_log_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : 0 < c ∨ 0 < a) (h1 : 0 < b ∨ a < 0) (M : ℝ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, 0 < t → b * t + c / t - a * log t ≤ M → lo ≤ t ∧ t ≤ hi := by
  have htop : Tendsto (fun t : ℝ => b * t + c / t - a * log t) atTop atTop := by
    have hpos : ∀ᶠ t : ℝ in atTop, 0 ≤ c / t :=
      (eventually_gt_atTop 0).mono fun t ht => div_nonneg hc ht.le
    rcases h1 with hb0 | ha
    · have hlog : Tendsto (fun t : ℝ => log t / t) atTop (𝓝 0) := by
        simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have h : Tendsto (fun t : ℝ => t * (b - a * (log t / t))) atTop atTop :=
        tendsto_id.atTop_mul_pos hb0 (by simpa using (hlog.const_mul a).const_sub b)
      refine tendsto_atTop_mono' atTop ?_ h
      filter_upwards [hpos, eventually_gt_atTop 0] with t ht ht0
      have e : t * (b - a * (log t / t)) = b * t - a * log t := by field_simp
      linarith
    · have h : Tendsto (fun t : ℝ => -a * log t) atTop atTop :=
        tendsto_log_atTop.const_mul_atTop (neg_pos.2 ha)
      refine tendsto_atTop_mono' atTop ?_ h
      filter_upwards [hpos, eventually_gt_atTop 0] with t ht ht0
      nlinarith [mul_nonneg hb ht0.le]
  have hzero : Tendsto (fun t : ℝ => b * t + c / t - a * log t) (𝓝[>] 0) atTop := by
    have hbt : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ b * t :=
      eventually_mem_nhdsWithin.mono fun t ht => mul_nonneg hb (le_of_lt ht)
    rcases hc.lt_or_eq with hc0 | hc0
    · have hlog : Tendsto (fun t : ℝ => log t * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
      have h : Tendsto (fun t : ℝ => t⁻¹ * (c - a * (log t * t))) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.atTop_mul_pos hc0 (by simpa using (hlog.const_mul a).const_sub c)
      refine tendsto_atTop_mono' _ ?_ h
      filter_upwards [hbt, self_mem_nhdsWithin] with t ht ht0
      have e : t⁻¹ * (c - a * (log t * t)) = c / t - a * log t := by
        have : t ≠ 0 := ne_of_gt ht0
        field_simp
      linarith
    · have ha : 0 < a := h0.resolve_left (by rw [← hc0]; exact lt_irrefl _)
      have h : Tendsto (fun t : ℝ => -a * log t) (𝓝[>] 0) atTop :=
        tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (neg_neg_of_pos ha)
      refine tendsto_atTop_mono' _ ?_ h
      filter_upwards [hbt] with t ht
      rw [← hc0, zero_div]
      linarith
  obtain ⟨hi, hhi⟩ := eventually_atTop.1 (htop.eventually_gt_atTop M)
  obtain ⟨u, hu, hlo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hzero.eventually_gt_atTop M)
  refine ⟨u, hi, hu, fun t ht hM => ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩⟩
  · exact absurd (hlo ⟨ht, h⟩) (not_lt.2 hM)
  · exact absurd (hhi t h.le) (not_lt.2 hM)

variable {d : Type*} [Fintype d] [DecidableEq d] {C L : Matrix d d ℝ} {a b c : ℝ}

/-- The exponent bounds the sum of the scalar exponents over the eigenvalues of `L`. -/
private lemma sum_eigenvalues_le_trace_sub_log_det (hC : (C - c • 1).PosSemidef) (hL : L.PosDef) :
    ∑ i, (b * hL.isHermitian.eigenvalues i + c / hL.isHermitian.eigenvalues i -
        a * log (hL.isHermitian.eigenvalues i)) ≤
      b * L.trace + (C * L⁻¹).trace - a * log L.det := by
  obtain ⟨U, hU1, hU2, hLU⟩ := hL.isHermitian.exists_orthogonal_mul_diagonal
  set l := hL.isHermitian.eigenvalues with hl
  have hpos (i : d) : 0 < l i := hL.eigenvalues_pos i
  have htr : L.trace = ∑ i, l i := by simpa using hL.isHermitian.trace_eq_sum_eigenvalues
  have hdet : log L.det = ∑ i, log (l i) := by
    rw [show L.det = ∏ i, l i by simpa using hL.isHermitian.det_eq_prod_eigenvalues]
    exact log_prod fun i _ => (hpos i).ne'
  have hinv : (L⁻¹).trace = ∑ i, (l i)⁻¹ := by
    conv_lhs => rw [hLU, inv_orthogonal_mul_diagonal_mul_transpose hU2 fun i => (hpos i).ne']
    rw [trace_mul_cycle, hU1, Matrix.one_mul, trace_diagonal]
  have hC' : c * (L⁻¹).trace ≤ (C * L⁻¹).trace := by
    have h := hC.trace_mul_nonneg hL.inv.posSemidef
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
    rw [trace_sub, trace_smul, smul_eq_mul] at h
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum, ← htr, ← hinv, ← hdet]
  linarith

/-- Eigenvalues of a positive definite matrix in a sublevel set stay in a compact interval. -/
private lemma exists_eigenvalue_bounds (hb : 0 ≤ b) (hc : 0 ≤ c) (h0 : 0 < c ∨ 0 < a)
    (h1 : 0 < b ∨ a < 0) (hC : (C - c • 1).PosSemidef) (M : ℝ) :
    ∃ lo hi : ℝ, 0 < lo ∧ ∀ (L : Matrix d d ℝ) (hL : L.PosDef),
      b * L.trace + (C * L⁻¹).trace - a * log L.det ≤ M →
        ∀ i, lo ≤ hL.isHermitian.eigenvalues i ∧ hL.isHermitian.eigenvalues i ≤ hi := by
  set φ : ℝ → ℝ := fun t => b * t + c / t - a * log t with hφ
  obtain ⟨m, hm⟩ : ∃ m, ∀ t : ℝ, 0 < t → m ≤ φ t := by
    obtain ⟨lo, hi, hlo, h⟩ := exists_bounds_of_add_div_sub_mul_log_le hb hc h0 h1 (φ 1)
    have hcont : ContinuousOn φ (Set.Icc lo hi) := by
      have hne : ∀ t ∈ Set.Icc lo hi, t ≠ 0 := fun t ht => (hlo.trans_le ht.1).ne'
      exact ((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.div continuousOn_id hne)).sub
          (continuousOn_const.mul (continuousOn_id.log hne))
    have h1' := h 1 one_pos le_rfl
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, h1'⟩ hcont
    refine ⟨φ t₀, fun t ht => ?_⟩
    rcases le_or_gt (φ t) (φ 1) with hle | hlt
    · exact hmin (h t ht hle)
    · exact (hmin h1').trans hlt.le
  obtain ⟨lo, hi, hlo, h⟩ :=
    exists_bounds_of_add_div_sub_mul_log_le hb hc h0 h1 (M - (Fintype.card d - 1) * m)
  refine ⟨lo, hi, hlo, fun L hL hM i => h _ (hL.eigenvalues_pos i) ?_⟩
  set l := hL.isHermitian.eigenvalues with hl
  have hsum : ∑ j, φ (l j) ≤ M := (sum_eigenvalues_le_trace_sub_log_det hC hL).trans hM
  have hrest : (Fintype.card d - 1) * m ≤ ∑ j ∈ Finset.univ.erase i, φ (l j) := by
    have h := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun j => φ (l j)) m
      fun j _ => hm _ (hL.eigenvalues_pos j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul] at h
    rw [Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one] at h
    exact h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  change φ (l i) ≤ _
  linarith

/-- The exponent is continuous at a matrix with positive determinant. -/
private lemma continuousAt_trace_sub_log_det (hL : L.PosDef) (C : Matrix d d ℝ) (a b : ℝ) :
    ContinuousAt (fun L : Matrix d d ℝ => b * L.trace + (C * L⁻¹).trace - a * log L.det) L := by
  have hinv : ContinuousAt (fun L : Matrix d d ℝ => L⁻¹) L :=
    continuousAt_matrix_inv L
      (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hL.det_pos.ne')
  have hdet : Continuous fun L : Matrix d d ℝ => L.det := continuous_id.matrix_det
  have htr : Continuous fun N : Matrix d d ℝ => (C * N).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  exact ((continuousAt_const.mul continuous_id.matrix_trace.continuousAt).add
    (htr.continuousAt.comp hinv)).sub
      (continuousAt_const.mul (hdet.continuousAt.log hL.det_pos.ne'))

/-- **The sublevel sets of the exponent are compact** in the positive definite cone. -/
theorem isCompact_setOf_posDef_and_trace_sub_log_det_le (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h0 : 0 < c ∨ 0 < a) (h1 : 0 < b ∨ a < 0) (hC : (C - c • 1).PosSemidef) (M : ℝ) :
    IsCompact {L : Matrix d d ℝ | L.PosDef ∧
      b * L.trace + (C * L⁻¹).trace - a * log L.det ≤ M} := by
  obtain ⟨lo, hi, hlo, h⟩ := exists_eigenvalue_bounds hb hc h0 h1 hC M
  set f : Matrix d d ℝ → ℝ := fun L => b * L.trace + (C * L⁻¹).trace - a * log L.det with hf
  have hP : IsClosed {L : Matrix d d ℝ | (L - lo • 1).PosSemidef} := by
    have : {L : Matrix d d ℝ | (L - lo • 1).PosSemidef} = (fun L => L - lo • 1) ⁻¹' Set.Ici 0 := by
      ext L
      exact nonneg_iff_posSemidef.symm
    rw [this]
    exact isClosed_Ici.preimage (continuous_id.sub continuous_const)
  have hPD {L : Matrix d d ℝ} (hL : (L - lo • 1).PosSemidef) : L.PosDef := by
    simpa using (PosDef.one.smul hlo).add_posSemidef hL
  have e : {L : Matrix d d ℝ | L.PosDef ∧ f L ≤ M} =
      {L | (L - lo • 1).PosSemidef} ∩ f ⁻¹' Set.Iic M := by
    ext L
    refine ⟨fun ⟨hL, hM⟩ => ⟨?_, hM⟩, fun ⟨hL, hM⟩ => ⟨hPD hL, hM⟩⟩
    have hle : algebraMap ℝ (Matrix d d ℝ) lo ≤ L := by
      refine (algebraMap_le_iff_le_spectrum (a := L) (ha := hL.isHermitian.isSelfAdjoint)).2 ?_
      rw [hL.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      exact (h L hL hM i).1
    simpa [Matrix.le_iff, Algebra.algebraMap_eq_smul_one] using hle
  have hclosed : IsClosed {L : Matrix d d ℝ | L.PosDef ∧ f L ≤ M} := by
    rw [e]
    refine ContinuousOn.preimage_isClosed_of_isClosed (fun L hL => ?_) hP isClosed_Iic
    exact (continuousAt_trace_sub_log_det (hPD hL) C a b).continuousWithinAt
  set B : ℝ := Fintype.card d * hi with hB
  have hbox : IsCompact (Set.univ.pi fun _ : d => Set.univ.pi fun _ : d => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  rintro (L : Matrix d d ℝ) ⟨hL, hM⟩ i - j -
  have htr : L.trace ≤ B := by
    rw [show L.trace = ∑ k,
      hL.isHermitian.eigenvalues k by       simpa using hL.isHermitian.trace_eq_sum_eigenvalues, hB]
    rw [← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun k _ => (h L hL hM k).2
  have hdiag (k : d) : ‖L k k‖ ≤ B := by
    rw [Real.norm_of_nonneg hL.posSemidef.diag_nonneg]
    exact (Finset.single_le_sum (f := fun k => L k k) (fun _ _ => hL.posSemidef.diag_nonneg)
      (Finset.mem_univ k)).trans htr
  exact abs_le.1 (Matrix.PosSemidef.norm_le_of_norm_apply_self_le hL.posSemidef hdiag i j)

open scoped Matrix.Norms.Operator in
/-- The derivative of `b tr L + tr (C L⁻¹) - a log det L` in the direction `H`. -/
private lemma hasDerivAt_trace_sub_log_det (hL : IsUnit L.det) (C H : Matrix d d ℝ) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => b * (L + t • H).trace + (C * (L + t • H)⁻¹).trace -
        a * log (L + t • H).det)
      (((b • 1 - L⁻¹ * C * L⁻¹ - a • L⁻¹) * H).trace) 0 := by
  have hline : HasDerivAt (fun s : ℝ => L + s • H) H 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).smul_const H).const_add L).congr_deriv (one_smul ℝ H)
  have hu0' : IsUnit (L + (0 : ℝ) • H).det := by simpa using hL
  have hinv := hline.matrix_inv hu0'
  have htr := hline.matrix_trace
  have htrC := (hinv.const_mul C).matrix_trace
  simp only [zero_smul, add_zero] at hinv htrC
  have hu0 : IsUnit (L + (0 : ℝ) • H).det := by simpa using hL
  have hlog := (hline.matrix_det hu0).log hu0.ne_zero
  rw [mul_div_cancel_left₀ _ hu0.ne_zero, zero_smul, add_zero] at hlog
  refine (((htr.const_mul b).add htrC).sub (hlog.const_mul a)).congr_deriv ?_
  have e : (C * (L⁻¹ * H * L⁻¹)).trace = (L⁻¹ * C * L⁻¹ * H).trace := by
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  simp only [Matrix.mul_neg, trace_neg, e]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul]
  ring

/-- A minimizer over the positive definite cone solves `b L² - a L = C`. -/
private lemma quadratic_eq_of_isMinOn (hC : C.IsHermitian) (hL : L.PosDef)
    (hmin : ∀ M : Matrix d d ℝ, M.PosDef →
      b * L.trace + (C * L⁻¹).trace - a * log L.det ≤
        b * M.trace + (C * M⁻¹).trace - a * log M.det) :
    b • (L * L) - a • L = C := by
  have hLu : IsUnit L.det := (isUnit_iff_isUnit_det _).1 hL.isUnit
  set G := b • 1 - L⁻¹ * C * L⁻¹ - a • L⁻¹ with hG
  have hGh : G.IsHermitian := by
    have h := isHermitian_mul_mul_conjTranspose L⁻¹ hC
    rw [hL.inv.isHermitian.eq] at h
    exact ((isHermitian_one.smul (IsSelfAdjoint.all b)).sub h).sub
      (hL.inv.isHermitian.smul (IsSelfAdjoint.all a))
  have hmin0 : IsLocalMin (fun t : ℝ => b * (L + t • G).trace + (C * (L + t • G)⁻¹).trace -
      a * log (L + t • G).det) 0 := by
    have hopen := (isOpen_setOf_posDef_add_smul L G hGh).mem_nhds (x := 0) (by simpa using hL)
    filter_upwards [hopen] with t ht
    simpa using hmin _ ht
  have h0 := hmin0.hasDerivAt_eq_zero (hasDerivAt_trace_sub_log_det hLu C G a b)
  have hG0 : G = 0 := by
    have hGT : Gᴴ = G := hGh.eq
    exact trace_conjTranspose_mul_self_eq_zero_iff.1 (by rw [hGT]; exact h0)
  have h2 : L * G * L = b • (L * L) - a • L - C := by
    simp only [hG, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, mul_nonsing_inv _ hLu, Matrix.one_mul, ← Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_right _ _ hLu]
    abel
  rw [hG0, Matrix.mul_zero, Matrix.zero_mul] at h2
  exact sub_eq_zero.1 h2.symm

omit [DecidableEq d] in
/-- The equation `b L² - a L = C` has at most one positive definite solution. -/
private lemma eq_of_quadratic_eq (hb : 0 ≤ b) (h1 : 0 < b ∨ a < 0) (hC : C.PosDef ∨ C = 0)
    {M : Matrix d d ℝ} (hL : L.PosDef) (hM : M.PosDef) (hLC : b • (L * L) - a • L = C)
    (hMC : b • (M * M) - a • M = C) : L = M := by
  classical
  rcases hb.lt_or_eq with hb0 | hb0
  · have hred {N : Matrix d d ℝ} (hN : b • (N * N) - a • N = C) :
        N * N - (a / b) • N = b⁻¹ • C := by
      rw [← hN, smul_sub, inv_smul_smul₀ hb0.ne']
      rw [smul_smul, div_eq_inv_mul]
    rcases hC with hC | hC
    · exact (hC.smul (inv_pos.2 hb0)).existsUnique_posDef_mul_self_sub_smul_eq (a / b) |>.unique
        ⟨hL, hred hLC⟩ ⟨hM, hred hMC⟩
    · have hsc {N : Matrix d d ℝ} (hN : N.PosDef) (hNC : b • (N * N) - a • N = C) :
          N = (a / b) • 1 := by
        have h := hred hNC
        rw [hC, smul_zero, sub_eq_zero] at h
        have h2 := congrArg (fun P => N⁻¹ * P) h
        have hNu : IsUnit N.det := (isUnit_iff_isUnit_det _).1 hN.isUnit
        simpa only [Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ hNu, nonsing_inv_mul _ hNu]
          using h2
      rw [hsc hL hLC, hsc hM hMC]
  · have ha : a < 0 := h1.resolve_left (by rw [← hb0]; exact lt_irrefl _)
    rw [← hb0, zero_smul, zero_sub] at hLC hMC
    exact smul_right_injective _ ha.ne (neg_injective (hLC.trans hMC.symm))

omit [Fintype d] in
/-- A positive definite `C`, or `C = 0` with `0 < a`, dominates a multiple of the identity
suited to coercivity. -/
private lemma exists_posSemidef_sub_smul_one [Finite d] (hC : C.PosDef ∨ C = 0 ∧ 0 < a) :
    ∃ c : ℝ, 0 ≤ c ∧ (0 < c ∨ 0 < a) ∧ (C - c • 1).PosSemidef := by
  have := Fintype.ofFinite d
  rcases hC with hC | ⟨hC, ha⟩
  · obtain ⟨c, hc, h⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := C)
      fun x hx => by simpa using hC.dotProduct_mulVec_pos hx
    refine ⟨c, hc.le, .inl hc, .of_dotProduct_mulVec_nonneg
      (hC.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all c))) fun x => ?_⟩
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec]
    rw [dotProduct_sub, dotProduct_smul, sub_nonneg, smul_eq_mul]
    simpa only [dotProduct, sq] using h x
  · exact ⟨0, le_rfl, .inr ha, by simpa [hC] using PosSemidef.zero⟩

/-- **The solution of `b L² - a L = C` is the unique minimizer** of
`b tr L + tr (C L⁻¹) - a log det L` on the positive definite cone. -/
theorem trace_sub_log_det_lt_of_quadratic_eq (hb : 0 ≤ b) (h1 : 0 < b ∨ a < 0)
    (hC : C.PosDef ∨ C = 0 ∧ 0 < a) (hL : L.PosDef) (hLC : b • (L * L) - a • L = C)
    {M : Matrix d d ℝ} (hM : M.PosDef) (hne : M ≠ L) :
    b * L.trace + (C * L⁻¹).trace - a * log L.det <
      b * M.trace + (C * M⁻¹).trace - a * log M.det := by
  set f : Matrix d d ℝ → ℝ := fun L => b * L.trace + (C * L⁻¹).trace - a * log L.det with hf
  obtain ⟨c, hc, h0, hCc⟩ := exists_posSemidef_sub_smul_one hC
  have hCpd : C.PosDef ∨ C = 0 := hC.imp_right And.left
  have hCh : C.IsHermitian := hCpd.elim (·.isHermitian) fun h => h ▸ isHermitian_zero
  have hK := isCompact_setOf_posDef_and_trace_sub_log_det_le hb hc h0 h1 hCc (f M)
  have hcont : ContinuousOn f {N | N.PosDef ∧ f N ≤ f M} := fun N hN =>
    (continuousAt_trace_sub_log_det hN.1 C a b).continuousWithinAt
  obtain ⟨N, hN, hmin⟩ := hK.exists_isMinOn ⟨M, hM, le_rfl⟩ hcont
  have hglob (P : Matrix d d ℝ) (hP : P.PosDef) : f N ≤ f P := by
    rcases le_or_gt (f P) (f M) with h | h
    · exact hmin ⟨hP, h⟩
    · exact hN.2.trans h.le
  have hNL : N = L := eq_of_quadratic_eq hb h1 hCpd hN.1 hL
    (quadratic_eq_of_isMinOn hCh hN.1 hglob) hLC
  refine lt_of_le_of_ne (hNL ▸ hglob M hM) fun h => hne ?_
  have hMmin (P : Matrix d d ℝ) (hP : P.PosDef) : f M ≤ f P :=
    h.symm.le.trans (hNL ▸ hglob P hP)
  exact eq_of_quadratic_eq hb h1 hCpd hM hL (quadratic_eq_of_isMinOn hCh hM hMmin) hLC

/-- **The minimizer is well separated**: outside every neighbourhood `U` of the solution of
`b L² - a L = C`, the exponent exceeds its value there by a positive amount. -/
theorem exists_pos_forall_add_le_trace_sub_log_det (hb : 0 ≤ b) (h1 : 0 < b ∨ a < 0)
    (hC : C.PosDef ∨ C = 0 ∧ 0 < a) (hL : L.PosDef) (hLC : b • (L * L) - a • L = C)
    {U : Set (Matrix d d ℝ)} (hU : U ∈ 𝓝 L) :
    ∃ δ > 0, ∀ M : Matrix d d ℝ, M.PosDef → M ∉ U →
      b * L.trace + (C * L⁻¹).trace - a * log L.det + δ ≤
        b * M.trace + (C * M⁻¹).trace - a * log M.det := by
  set f : Matrix d d ℝ → ℝ := fun L => b * L.trace + (C * L⁻¹).trace - a * log L.det with hf
  obtain ⟨c, hc, h0, hCc⟩ := exists_posSemidef_sub_smul_one hC
  have hK := (isCompact_setOf_posDef_and_trace_sub_log_det_le hb hc h0 h1 hCc (f L + 1)).diff
    (isOpen_interior (s := U))
  rcases Set.eq_empty_or_nonempty
    ({N : Matrix d d ℝ | N.PosDef ∧ f N ≤ f L + 1} \ interior U) with hE | hE
  · refine ⟨1, one_pos, fun M hM hMU => ?_⟩
    by_contra h
    have : M ∈ ({N : Matrix d d ℝ | N.PosDef ∧ f N ≤ f L + 1} \ interior U) :=
      ⟨⟨hM, (not_le.1 h).le⟩, fun hi => hMU (interior_subset hi)⟩
    rw [hE] at this
    exact this
  · obtain ⟨N, hN, hmin⟩ := hK.exists_isMinOn hE fun N hN =>
      (continuousAt_trace_sub_log_det hN.1.1 C a b).continuousWithinAt
    have hNL : N ≠ L := fun h => hN.2 (h ▸ mem_interior_iff_mem_nhds.2 hU)
    have hlt : f L < f N := trace_sub_log_det_lt_of_quadratic_eq hb h1 hC hL hLC hN.1.1 hNL
    refine ⟨min 1 (f N - f L), lt_min one_pos (sub_pos.2 hlt), fun M hM hMU => ?_⟩
    change f L + min 1 (f N - f L) ≤ f M
    rcases le_or_gt (f M) (f L + 1) with h | h
    · have : f N ≤ f M := hmin ⟨⟨hM, h⟩, fun hi => hMU (interior_subset hi)⟩
      linarith [min_le_right 1 (f N - f L)]
    · linarith [min_le_left 1 (f N - f L)]

/-- The exponent is measurable. -/
lemma measurable_trace_sub_log_det (C : Matrix d d ℝ) (a b : ℝ) :
    Measurable fun M : Matrix d d ℝ => b * M.trace + (C * M⁻¹).trace - a * log M.det := by
  have hinv : Measurable fun M : Matrix d d ℝ => M⁻¹ := measurable_inv
  have h1 : Measurable fun M : Matrix d d ℝ => M.trace := continuous_id.matrix_trace.measurable
  have h2 : Measurable fun M : Matrix d d ℝ => (C * M⁻¹).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace.measurable.comp hinv
  have h3 : Measurable fun M : Matrix d d ℝ => M.det := continuous_id.matrix_det.measurable
  exact ((measurable_const.mul h1).add h2).sub (measurable_const.mul h3.log)

/-- **Concentration at the mode** (matrix generalized inverse Gaussian exponent): for a base
measure on the positive definite cone whose support contains the solution `L` of
`b L² - a L = C`, the Gibbs averages with exponent `-β (b tr + tr (C ·⁻¹) - a log det)` tend to
the value at `L`. -/
theorem tendsto_integral_tilted_trace_sub_log_det {μ : Measure (Matrix d d ℝ)}
    (hμ : ∀ᵐ M ∂μ, M.PosDef) (hb : 0 ≤ b) (h1 : 0 < b ∨ a < 0)
    (hC : C.PosDef ∨ C = 0 ∧ 0 < a) (hL : L.PosDef) (hLC : b • (L * L) - a • L = C)
    (hsupp : L ∈ μ.support) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : Matrix d d ℝ → E} (hg : ContinuousAt g L) {β₀ : ℝ}
    (hint : Integrable (fun M => exp (β₀ * -(b * M.trace + (C * M⁻¹).trace - a * log M.det))) μ)
    (hintg : Integrable
      (fun M => exp (β₀ * -(b * M.trace + (C * M⁻¹).trace - a * log M.det)) • g M) μ) :
    Tendsto (fun β : ℝ => ∫ M, g M ∂μ.tilted fun M =>
        β * -(b * M.trace + (C * M⁻¹).trace - a * log M.det)) atTop (𝓝 (g L)) := by
  refine tendsto_integral_tilted_mul_atTop (measurable_trace_sub_log_det C a b).neg
    (continuousAt_trace_sub_log_det hL C a b).neg hg hsupp (fun U hU => ?_) hint hintg
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_le_trace_sub_log_det hb h1 hC hL hLC hU
  exact ⟨δ, hδ, hμ.mono fun M hM hMU => by linarith [h M hM hMU]⟩

/-- The log-determinant of a positive definite matrix is controlled by the traces of the matrix
and of its inverse. -/
private lemma abs_log_det_le_trace_add_trace_inv (hL : L.PosDef) :
    |log L.det| ≤ L.trace + (L⁻¹).trace := by
  have h (a : ℝ) (ha : |a| = 1) : 0 ≤ L.trace + (L⁻¹).trace - a * log L.det := by
    have h := sum_eigenvalues_le_trace_sub_log_det (C := (1 : Matrix d d ℝ)) (c := 1) (b := 1)
      (a := a) (by simpa using PosSemidef.zero) hL
    rw [one_mul, Matrix.one_mul] at h
    refine le_trans (Finset.sum_nonneg fun i _ => ?_) h
    set t := hL.isHermitian.eigenvalues i
    have ht : 0 < t := hL.eigenvalues_pos i
    have h1 := log_le_sub_one_of_pos ht
    have h2 := log_le_sub_one_of_pos (inv_pos.2 ht)
    rw [log_inv] at h2
    have h3 : a * log t ≤ |log t| := (le_abs_self _).trans (by rw [abs_mul, ha, one_mul])
    have h4 : |log t| ≤ t + t⁻¹ :=
      abs_le.2 ⟨by linarith, by linarith [(inv_pos.2 ht).le]⟩
    rw [one_mul, one_div]
    linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [h (-1) (by simp)]
  · linarith [h 1 abs_one]

/-- For `b > 0` and `C` positive definite the exponent controls the traces of `M` and `M⁻¹`. -/
private lemma exists_trace_add_trace_inv_le (hb : 0 < b) (hC : C.PosDef) (a : ℝ) :
    ∃ K m : ℝ, 0 ≤ K ∧ ∀ M : Matrix d d ℝ, M.PosDef →
      M.trace + (M⁻¹).trace ≤ K * (b * M.trace + (C * M⁻¹).trace - a * log M.det - m) := by
  obtain ⟨c, -, h0, hCc⟩ := exists_posSemidef_sub_smul_one (C := C) (a := 0) (.inl hC)
  have hc : 0 < c := h0.resolve_right (lt_irrefl 0)
  have hC2 : ((2 : ℝ)⁻¹ • C).PosDef := hC.smul (by norm_num)
  obtain ⟨L, ⟨hL, hLC⟩, -⟩ := (hC.smul (inv_pos.2 hb)).existsUnique_posDef_mul_self_sub_smul_eq
    (2 * a / b)
  have hLC' : (b / 2) • (L * L) - a • L = (2 : ℝ)⁻¹ • C := by
    have h := congrArg (fun N => (b / 2) • N) hLC
    simp only [smul_sub, smul_smul] at h
    rwa [show b / 2 * (2 * a / b) = a by field_simp,
      show b / 2 * b⁻¹ = (2 : ℝ)⁻¹ by field_simp] at h
  set m := b / 2 * L.trace + ((2 : ℝ)⁻¹ • C * L⁻¹).trace - a * log L.det
  refine ⟨2 / min b c, m, div_nonneg two_pos.le (lt_min hb hc).le, fun M hM => ?_⟩
  have hm : m ≤ b / 2 * M.trace + ((2 : ℝ)⁻¹ • C * M⁻¹).trace - a * log M.det := by
    rcases eq_or_ne M L with rfl | hne
    · exact le_rfl
    · exact (trace_sub_log_det_lt_of_quadratic_eq (half_pos hb).le (.inl (half_pos hb))
        (.inl hC2) hL hLC' hM hne).le
  have htr : c * (M⁻¹).trace ≤ (C * M⁻¹).trace := by
    have h := hCc.trace_mul_nonneg hM.inv.posSemidef
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
    rw [trace_sub, trace_smul, smul_eq_mul] at h
    linarith
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul] at hm
  rw [div_mul_eq_mul_div, le_div_iff₀ (lt_min hb hc)]
  have h1 := mul_le_mul_of_nonneg_left (min_le_left b c) hM.posSemidef.trace_nonneg
  have h2 := mul_le_mul_of_nonneg_left (min_le_right b c) hM.inv.posSemidef.trace_nonneg
  linarith

/-- Changing the parameters of the exponent changes it by at most the size of the change times
`tr M + tr M⁻¹`. -/
private lemma abs_trace_sub_log_det_sub_le {M : Matrix d d ℝ} (hM : M.PosDef)
    (C C' : Matrix d d ℝ) (a a' b b' : ℝ) :
    |(b' * M.trace + (C' * M⁻¹).trace - a' * log M.det) -
        (b * M.trace + (C * M⁻¹).trace - a * log M.det)| ≤
      (|b' - b| + ∑ i, ∑ j, |(C' - C) i j| + |a' - a|) * (M.trace + (M⁻¹).trace) := by
  have htr := hM.posSemidef.trace_nonneg
  have hinv := hM.inv.posSemidef.trace_nonneg
  have h1 : |(b' - b) * M.trace| ≤ |b' - b| * (M.trace + (M⁻¹).trace) := by
    rw [abs_mul, abs_of_nonneg htr]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hinv) (abs_nonneg _)
  have h2 : |((C' - C) * M⁻¹).trace| ≤ (∑ i, ∑ j, |(C' - C) i j|) * (M.trace + (M⁻¹).trace) :=
    (hM.inv.posSemidef.abs_trace_mul_le_sum_abs_mul_trace _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left htr)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have h3 : |(a' - a) * log M.det| ≤ |a' - a| * (M.trace + (M⁻¹).trace) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_log_det_le_trace_add_trace_inv hM) (abs_nonneg _)
  rw [show (b' * M.trace + (C' * M⁻¹).trace - a' * log M.det) -
      (b * M.trace + (C * M⁻¹).trace - a * log M.det) =
      (b' - b) * M.trace + ((C' - C) * M⁻¹).trace - (a' - a) * log M.det by
    rw [Matrix.sub_mul, trace_sub]; ring, add_mul, add_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- **Observables of linear growth in `tr M + tr M⁻¹` are integrable** against the Boltzmann
weight at twice the inverse temperature at which the weight is. -/
theorem integrable_exp_neg_trace_sub_log_det_smul {μ : Measure (Matrix d d ℝ)}
    (hμ : ∀ᵐ M ∂μ, M.PosDef) (hb : 0 < b) (hC : C.PosDef) (a : ℝ) {β : ℝ} (hβ : 0 < β)
    (h1 : Integrable (fun M => exp (-(β * (b * M.trace + (C * M⁻¹).trace - a * log M.det)))) μ)
    (h2 : Integrable
      (fun M => exp (-(2 * β * (b * M.trace + (C * M⁻¹).trace - a * log M.det)))) μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Matrix d d ℝ → E}
    (hg : AEStronglyMeasurable g μ) {B : ℝ}
    (hgB : ∀ᵐ M ∂μ, ‖g M‖ ≤ B * (1 + M.trace + (M⁻¹).trace)) :
    Integrable
      (fun M => exp (-(2 * β * (b * M.trace + (C * M⁻¹).trace - a * log M.det))) • g M) μ := by
  obtain ⟨K, m, hK, htr⟩ := exists_trace_add_trace_inv_le hb hC a
  refine ((h2.const_mul |B|).add (h1.const_mul (|B| * K / β * exp (-(β * m))))).mono'
    (h2.aestronglyMeasurable.smul hg) ?_
  filter_upwards [hμ, hgB] with M hM hgM
  set f := b * M.trace + (C * M⁻¹).trace - a * log M.det with hf
  have htr0 := add_nonneg hM.posSemidef.trace_nonneg hM.inv.posSemidef.trace_nonneg
  have hg' : ‖g M‖ ≤ |B| * (1 + K * (f - m)) := by
    refine hgM.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg B)))
    linarith [htr M hM]
  have hlin : f - m ≤ exp (β * (f - m)) / β := by
    rw [le_div_iff₀' hβ]
    linarith [add_one_le_exp (β * (f - m))]
  have he : exp (-(2 * β * f)) * exp (β * (f - m)) = exp (-(β * m)) * exp (-(β * f)) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (hg'.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hlin hK) 1) (abs_nonneg B)))
    (exp_pos _).le).trans_eq ?_
  linear_combination (|B| * K / β) * he

/-- **Concentration at the mode with converging parameters**: as
`Matrix.tendsto_integral_tilted_trace_sub_log_det`, for `b > 0` and `C` positive definite, when
the exponent has parameters `bq → b`, `Cq → C`, `aq → a` at inverse temperatures `βq → ∞`. -/
theorem tendsto_integral_tilted_trace_sub_log_det_of_tendsto {ι : Type*} {l : Filter ι}
    {μ : Measure (Matrix d d ℝ)} (hμ : ∀ᵐ M ∂μ, M.PosDef) (hb : 0 < b) (hC : C.PosDef)
    (hL : L.PosDef) (hLC : b • (L * L) - a • L = C) (hsupp : L ∈ μ.support)
    {bq aq β : ι → ℝ} {Cq : ι → Matrix d d ℝ} (hbq : Tendsto bq l (𝓝 b))
    (hCq : Tendsto Cq l (𝓝 C)) (haq : Tendsto aq l (𝓝 a)) (hβ : Tendsto β l atTop)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Matrix d d ℝ → E} (hg : ContinuousAt g L) {β₀ : ℝ}
    (hint : Integrable (fun M => exp (-(β₀ * (b * M.trace + (C * M⁻¹).trace - a * log M.det)))) μ)
    (hintg : Integrable
      (fun M => exp (-(β₀ * (b * M.trace + (C * M⁻¹).trace - a * log M.det))) • g M) μ) :
    Tendsto (fun q => ∫ M, g M ∂μ.tilted fun M =>
        -(β q * (bq q * M.trace + (Cq q * M⁻¹).trace - aq q * log M.det))) l (𝓝 (g L)) := by
  set f : Matrix d d ℝ → ℝ := fun M => b * M.trace + (C * M⁻¹).trace - a * log M.det with hf
  obtain ⟨K, m, hK, htr⟩ := exists_trace_add_trace_inv_le hb hC a
  set r : ι → ℝ := fun q => |bq q - b| + ∑ i, ∑ j, |(Cq q - C) i j| + |aq q - a| with hr
  have hr0 (q : ι) : 0 ≤ r q := add_nonneg (add_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) (abs_nonneg _)
  have hrt : Tendsto r l (𝓝 0) := by
    have h0 {x : ι → ℝ} {y : ℝ} (h : Tendsto x l (𝓝 y)) : Tendsto (fun q => |x q - y|) l (𝓝 0) := by
      simpa using (h.sub_const y).abs
    have hC' : Tendsto (fun q => ∑ i, ∑ j, |(Cq q - C) i j|) l
        (𝓝 (∑ _i : d, ∑ _j : d, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        h0 ((hCq.apply_nhds i).apply_nhds j)
    simpa [hr] using ((h0 hbq).add hC').add (h0 haq)
  set A := K * max 1 (f L - m) with hA
  have hmin : ∀ᵐ M ∂μ, f L ≤ f M := hμ.mono fun M hM => by
    rcases eq_or_ne M L with rfl | hne
    · exact le_rfl
    · exact (trace_sub_log_det_lt_of_quadratic_eq hb.le (.inl hb) (.inl hC) hL hLC hM hne).le
  refine tendsto_integral_tilted_neg_mul_of_abs_sub_le (E := f) (e₀ := f L) (η := fun q => r q * A)
    (measurable_trace_sub_log_det C a b) hmin hint (fun ε hε => ?_) hintg (fun ε hε => ?_)
    (.of_forall fun q => (measurable_trace_sub_log_det (Cq q) (aq q) (bq q)).aemeasurable)
    (.of_forall fun q => ?_)
    (.of_forall fun q => mul_nonneg (hr0 q) (mul_nonneg hK (zero_le_one.trans (le_max_left _ _))))
    hβ (by simpa using hrt.mul_const A)
  · exact (Measure.mem_support_iff_forall L).1 hsupp _ ((continuousAt_trace_sub_log_det hL C a
      b).eventually (gt_mem_nhds (lt_add_of_pos_right (f L) hε)))
  · obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_le_trace_sub_log_det hb.le (.inl hb) (.inl hC)
      hL hLC (hg.eventually (Metric.closedBall_mem_nhds (g L) hε))
    refine ⟨δ, hδ, hμ.mono fun M hM hMδ => ?_⟩
    by_contra hc
    exact (h M hM fun hm => hc (mem_closedBall_iff_norm.1 hm)).not_gt hMδ
  · filter_upwards [hμ, hmin] with M hM hMin
    refine (abs_trace_sub_log_det_sub_le hM C (Cq q) a (aq q) b (bq q)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((htr M hM).trans ?_) (hr0 q)
    rw [hA, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    change f M - m ≤ max 1 (f L - m) * (1 + (f M - f L))
    nlinarith [le_max_left 1 (f L - m), le_max_right 1 (f L - m), sub_nonneg.2 hMin]

end Matrix
