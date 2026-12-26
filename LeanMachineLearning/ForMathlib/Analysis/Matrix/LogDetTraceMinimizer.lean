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
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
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

/-- `L - lo` is positive semidefinite when all eigenvalues of `L` are at least `lo`. -/
private lemma posSemidef_sub_smul_one_of_le_eigenvalues (hL : L.IsHermitian) {lo : ℝ}
    (h : ∀ i, lo ≤ hL.eigenvalues i) : (L - lo • 1).PosSemidef := by
  obtain ⟨U, -, hU2, hLU⟩ := hL.exists_orthogonal_mul_diagonal
  have e : L - lo • 1 = U * diagonal (fun i => hL.eigenvalues i - lo) * Uᵀ := by
    have h := orthogonal_mul_diagonal_mul_transpose_add_smul_one hU2 hL.eigenvalues (-lo)
    rw [← hLU] at h
    simpa [sub_eq_add_neg] using h
  rw [e]
  simpa using (PosSemidef.diagonal fun i => sub_nonneg.2 (h i)).mul_mul_conjTranspose_same U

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
    exact posSemidef_sub_smul_one_of_le_eigenvalues hL.isHermitian fun i => (h L hL hM i).1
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

open scoped Matrix.Norms.L2Operator in
/-- The derivative of `b tr L + tr (C L⁻¹) - a log det L` in the direction `H`. -/
private lemma hasDerivAt_trace_sub_log_det (hL : IsUnit L.det) (C H : Matrix d d ℝ) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => b * (L + t • H).trace + (C * (L + t • H)⁻¹).trace -
        a * log (L + t • H).det)
      (((b • 1 - L⁻¹ * C * L⁻¹ - a • L⁻¹) * H).trace) 0 := by
  have hline : HasDerivAt (fun s : ℝ => L + s • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add L
  have hu : IsUnit L := (isUnit_iff_isUnit_det L).2 hL
  have hinv : HasDerivAt (fun t : ℝ => (L + t • H)⁻¹) (-(L⁻¹ * H * L⁻¹)) 0 := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit)
    have h2 := h.comp_hasDerivAt_of_eq 0 hline (by simp)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · exact nonsing_inv_eq_ringInverse _
    · simp [ContinuousLinearMap.mulLeftRight_apply, coe_units_inv]
  have htr := (LinearMap.toContinuousLinearMap
    (traceLinearMap d ℝ ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have htrC := (LinearMap.toContinuousLinearMap
    (traceLinearMap d ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ C)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinv
  have hu0 : IsUnit (L + (0 : ℝ) • H).det := by simpa using hL
  have hlog := (hline.matrix_det hu0).log hu0.ne_zero
  rw [mul_div_cancel_left₀ _ hu0.ne_zero, zero_smul, add_zero] at hlog
  refine (((htr.const_mul b).add htrC).sub (hlog.const_mul a)).congr_deriv ?_
  have e : (C * (L⁻¹ * H * L⁻¹)).trace = (L⁻¹ * C * L⁻¹ * H).trace := by
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, traceLinearMap_apply,
    LinearMap.mulLeft_apply, Matrix.mul_neg, trace_neg, e]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, smul_eq_mul]
  ring

omit [DecidableEq d] [Fintype d] in
/-- A positive definite matrix stays positive definite under a small symmetric perturbation. -/
private lemma eventually_posDef_add_smul [Finite d] (hL : L.PosDef) {H : Matrix d d ℝ} (hH :
      H.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (L + t • H).PosDef := by
  have := Fintype.ofFinite d
  obtain ⟨c, hc, hLc⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec (S := L)
    fun x hx => by simpa using hL.dotProduct_mulVec_pos hx
  set K : ℝ := ∑ i, ∑ j, |H i j| with hK
  have hHx (x : d → ℝ) : |x ⬝ᵥ H *ᵥ x| ≤ K * ∑ i, x i ^ 2 := by
    have hx (i j : d) : |x i * (H i j * x j)| ≤ |H i j| * ∑ k, x k ^ 2 := by
      have h1 (k : d) : x k ^ 2 ≤ ∑ k, x k ^ 2 :=
        Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have h2 : |x i| * |x j| ≤ ∑ k, x k ^ 2 := by
        nlinarith [h1 i, h1 j, sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      calc |x i * (H i j * x j)| = |H i j| * (|x i| * |x j|) := by
            simp only [abs_mul]
            ring
        _ ≤ |H i j| * ∑ k, x k ^ 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have e : K * ∑ k, x k ^ 2 = ∑ i, ∑ j, |H i j| * ∑ k, x k ^ 2 := by
      simp only [hK, Finset.sum_mul]
    rw [e]
    simp only [dotProduct, mulVec]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hx i j)
  have ht : ∀ᶠ t : ℝ in 𝓝 0, |t| * K < c := by
    have h : Tendsto (fun t : ℝ => |t| * K) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mul_const K)
    exact h.eventually (gt_mem_nhds hc)
  filter_upwards [ht] with t ht
  refine .of_dotProduct_mulVec_pos (hL.isHermitian.add (hH.smul (IsSelfAdjoint.all t)))
    fun x hx => ?_
  have hx0 : 0 < ∑ i, x i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_two_pos_of_ne_zero hi⟩
  have h1 : |t * (x ⬝ᵥ H *ᵥ x)| ≤ |t| * K * ∑ i, x i ^ 2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hHx x) (abs_nonneg _)
  rw [star_trivial, add_mulVec, smul_mulVec]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith [hLc x, neg_abs_le (t * (x ⬝ᵥ H *ᵥ x)), mul_lt_mul_of_pos_right ht hx0]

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
    filter_upwards [eventually_posDef_add_smul hL hGh] with t ht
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
  set f : Matrix d d ℝ → ℝ := fun L => b * L.trace + (C * L⁻¹).trace - a * log L.det with hf
  have hfm : Measurable fun M => -f M := by
    have hinv : Measurable fun M : Matrix d d ℝ => M⁻¹ := measurable_inv
    have h1 : Measurable fun M : Matrix d d ℝ => M.trace :=
      continuous_id.matrix_trace.measurable
    have h2 : Measurable fun M : Matrix d d ℝ => (C * M⁻¹).trace :=
      (continuous_const.matrix_mul continuous_id).matrix_trace.measurable.comp hinv
    have h3 : Measurable fun M : Matrix d d ℝ => M.det := continuous_id.matrix_det.measurable
    exact ((measurable_const.mul h1).add h2 |>.sub (measurable_const.mul h3.log)).neg
  refine tendsto_integral_tilted_mul_atTop hfm (continuousAt_trace_sub_log_det hL C a b).neg hg
    hsupp (fun U hU => ?_) hint hintg
  obtain ⟨c, hc, h0, hCc⟩ := exists_posSemidef_sub_smul_one hC
  have hK := (isCompact_setOf_posDef_and_trace_sub_log_det_le hb hc h0 h1 hCc (f L + 1)).diff
    (isOpen_interior (s := U))
  rcases Set.eq_empty_or_nonempty
    ({N : Matrix d d ℝ | N.PosDef ∧ f N ≤ f L + 1} \ interior U) with hE | hE
  · refine ⟨1, one_pos, hμ.mono fun M hM hMU => ?_⟩
    by_contra h
    have : M ∈ ({N : Matrix d d ℝ | N.PosDef ∧ f N ≤ f L + 1} \ interior U) :=
      ⟨⟨hM, by linarith [not_le.1 h]⟩, fun hi => hMU (interior_subset hi)⟩
    rw [hE] at this
    exact this
  · obtain ⟨N, hN, hmin⟩ := hK.exists_isMinOn hE fun N hN =>
      (continuousAt_trace_sub_log_det hN.1.1 C a b).continuousWithinAt
    have hNL : N ≠ L := fun h => hN.2 (h ▸ mem_interior_iff_mem_nhds.2 hU)
    have hlt : f L < f N := trace_sub_log_det_lt_of_quadratic_eq hb h1 hC hL hLC hN.1.1 hNL
    refine ⟨min 1 (f N - f L), lt_min one_pos (sub_pos.2 hlt), hμ.mono fun M hM hMU => ?_⟩
    have h2 : f L + min 1 (f N - f L) ≤ f M := by
      rcases le_or_gt (f M) (f L + 1) with h | h
      · have : f N ≤ f M := hmin ⟨⟨hM, h⟩, fun hi => hMU (interior_subset hi)⟩
        linarith [min_le_right 1 (f N - f L)]
      · linarith [min_le_left 1 (f N - f L)]
    change -f M ≤ -f L - _
    linarith

end Matrix
