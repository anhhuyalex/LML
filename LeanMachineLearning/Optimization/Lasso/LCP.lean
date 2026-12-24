/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.ConicCaratheodory
public import LeanMachineLearning.Optimization.Lasso.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidefInnerInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
/-!
# Linear Complementarity Problem (LCP) Formulations for Lasso

This file formalizes the primal-dual LCP formulations of the Lasso regularization path.
The conic Carathéodory theorem and the nonnegative-solution norm bound (Theorem 4.6 and
Lemma 4.7 of `docs/Lasso.md`) hold in any real vector or normed space and live in
`ForMathlib/Analysis/Convex/ConicCaratheodory.lean`.
-/

@[expose] public section

namespace Lasso

variable {ι : Type*} [Fintype ι]

open scoped ENNReal Matrix

/-- The affine term `q = -r + (lambda + 1 / μ) * 1` in the positive-lasso LCP. -/
noncomputable def lcpQ (r : EuclideanSpace ℝ ι) (lambda μ : ℝ) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => -r i + lambda + 1 / μ)

/-- The affine term `q(μ) = -μ r + (1 + μ lambda) * 1` in the parametric LCP. -/
noncomputable def parametricLcpQ (r : EuclideanSpace ℝ ι) (lambda μ : ℝ) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => -μ * r i + 1 + μ * lambda)

/--
The Linear Complementarity Problem (LCP) associated with the positive lasso.
For a given `x`, it requires finding `v` such that `v = q + Mx`,
`v ≥ 0`, `x ≥ 0`, and `⟨v, x⟩ = 0`.
-/
def isLCP (M : Matrix ι ι ℝ) (q x v : EuclideanSpace ℝ ι) : Prop :=
  v = q + matVec M x ∧
  Nonnegative v ∧ Nonnegative x ∧ inner ℝ v x = (0 : ℝ)

/-- Coordinatewise derivative of a vector-valued path. -/
noncomputable def coordinateDeriv (f : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => deriv (fun u => f u i) t)

/-- Local Lipschitz continuity on every compact interval `[a,b]` with `0 ≤ a`, for a curve in any
seminormed group (used for `EuclideanSpace ℝ ι`-valued and real-valued paths). -/
structure LocallyLipschitzOnCompacts {E : Type*} [SeminormedAddCommGroup E] (f : ℝ → E) :
    Prop where
  lipschitz_on_Icc :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ μ ∈ Set.Icc a b, ∀ ν ∈ Set.Icc a b,
          ‖f μ - f ν‖ ≤ K * |μ - ν|

/-- `parametricLcpQ r lambda` is affine in `μ` (`q(μ) = 𝟙 + μ • (λ𝟙 - r)`), hence Lipschitz
on every compact interval, with the (global) Lipschitz constant `‖λ𝟙 - r‖`. -/
lemma parametricLcpQ_locallyLipschitzOnCompacts (r : EuclideanSpace ℝ ι) (lambda : ℝ) :
    LocallyLipschitzOnCompacts (fun μ => parametricLcpQ r lambda μ) := by
  set v : EuclideanSpace ℝ ι := lambda • euclideanOf (fun _ => 1) - r with hv_def
  have h_diff (μ ν : ℝ) :
      parametricLcpQ r lambda μ - parametricLcpQ r lambda ν = (μ - ν) • v := by
    dsimp [parametricLcpQ, v, euclideanOf]
    ext i
    simp
    ring
  refine ⟨fun a b _ _ => ⟨‖v‖, norm_nonneg _, fun μ _ ν _ => ?_⟩⟩
  rw [h_diff μ ν, norm_smul, Real.norm_eq_abs]
  exact (mul_comm _ _).le

/-- Absolute continuity on every compact subinterval of `(0, ∞)`.

This is the regularity hypothesis used for the selected Lasso path in
Theorems 2.2 and 3.2.  It deliberately says `0 < a`: the source theorem only
assumes regularity locally away from the singular endpoint `μ = 0`.
-/
structure LocallyAbsolutelyContinuousOnPositiveCompacts {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) : Prop where
  absolutelyContinuousOn_Icc :
    ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b

/-- Absolute continuity on every compact subinterval of `[0, ∞)`.

Lemma 4.12 supplies this stronger endpoint-inclusive property for the scaled
path `z(μ) = μ x(μ)` under coordinatewise monotonicity.
-/
structure LocallyAbsolutelyContinuousOnNonnegativeCompacts {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) : Prop where
  absolutelyContinuousOn_Icc :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b

/-- A local Lipschitz estimate on `[0, ∞)` implies local absolute continuity.

Mathlib reference:
`LipschitzOnWith.absolutelyContinuousOnInterval` in
`Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean`.
-/
lemma LocallyLipschitzOnCompacts.absolutelyContinuous {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} (hf : LocallyLipschitzOnCompacts f) :
    LocallyAbsolutelyContinuousOnNonnegativeCompacts f := by
  constructor
  intro a b ha hab
  obtain ⟨K, hK, hKbound⟩ := hf.lipschitz_on_Icc a b ha hab
  have hlip : LipschitzOnWith K.toNNReal f (Set.Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul (K := K.toNNReal)
    intro μ hμ ν hν
    simpa [dist_eq_norm, Real.dist_eq, Real.toNNReal_of_nonneg hK] using
      hKbound μ hμ ν hν
  have hlip' : LipschitzOnWith K.toNNReal f (Set.uIcc a b) := by
    simpa [Set.uIcc_of_le hab] using hlip
  exact hlip'.absolutelyContinuousOnInterval

/-- The scaled dual path `w(μ) / (1 + μ lambda)` from Lemma 4.11. -/
noncomputable def scaledDualPath (lambda : ℝ) (w : ℝ → EuclideanSpace ℝ ι) :
    ℝ → EuclideanSpace ℝ ι :=
  fun μ => (1 / (1 + μ * lambda)) • w μ

omit [Fintype ι] in
/--
Algebraic identity relating `w` and its scaled dual path:
`w(t) = (1 + t * lambda) • scaledDualPath lambda w t` when the denominator is nonzero.

This is used to relate the Lipschitz constants of `w` and its scaled version.
-/
lemma scaledDualPath_smul_eq (lambda : ℝ) (w : ℝ → EuclideanSpace ℝ ι) (t : ℝ)
    (h_den_ne_zero : 1 + t * lambda ≠ 0) :
    w t = (1 + t * lambda) • scaledDualPath lambda w t := by
  dsimp [scaledDualPath]
  calc
    w t = (1 : ℝ) • w t := by simp
    _ = ((1 + t * lambda) * (1 / (1 + t * lambda))) • w t := by
      have h : (1 + t * lambda) * (1 / (1 + t * lambda)) = (1 : ℝ) := by
        field_simp [h_den_ne_zero]
      rw [h]
    _ = (1 + t * lambda) • ((1 / (1 + t * lambda)) • w t) := by rw [smul_smul]

/--
Core norm inequality linking `w` and its scaled dual path:
`‖w μ - w ν‖ ≤ |1 + μ·λ|·‖wt μ - wt ν‖ + |λ|·|μ-ν|·‖wt ν‖`
where `wt = scaledDualPath lambda w`.

This follows from the identity `w(t) = (1 + t·λ) • wt(t)` and the triangle inequality.
-/
lemma norm_sub_scaled_le (lambda : ℝ) (w : ℝ → EuclideanSpace ℝ ι) (μ ν : ℝ)
    (h_den_ne_zero_μ : 1 + μ * lambda ≠ 0) (h_den_ne_zero_ν : 1 + ν * lambda ≠ 0) :
    ‖w μ - w ν‖ ≤ |1 + μ * lambda| * ‖scaledDualPath lambda w μ - scaledDualPath lambda w ν‖
      + |lambda| * |μ - ν| * ‖scaledDualPath lambda w ν‖ := by
  have hw_eq_μ : w μ = (1 + μ * lambda) • scaledDualPath lambda w μ :=
    scaledDualPath_smul_eq lambda w μ h_den_ne_zero_μ
  have hw_eq_ν : w ν = (1 + ν * lambda) • scaledDualPath lambda w ν :=
    scaledDualPath_smul_eq lambda w ν h_den_ne_zero_ν
  calc
    ‖w μ - w ν‖ = ‖((1 + μ * lambda) • scaledDualPath lambda w μ) -
      ((1 + ν * lambda) • scaledDualPath lambda w ν)‖ := by rw [hw_eq_μ, hw_eq_ν]
    _ = ‖(((1 + μ * lambda) • scaledDualPath lambda w μ) -
          ((1 + μ * lambda) • scaledDualPath lambda w ν)) +
        (((1 + μ * lambda) • scaledDualPath lambda w ν) -
          ((1 + ν * lambda) • scaledDualPath lambda w ν))‖ := by rw [← sub_add_sub_cancel]
    _ ≤ ‖((1 + μ * lambda) • scaledDualPath lambda w μ) -
          ((1 + μ * lambda) • scaledDualPath lambda w ν)‖ +
        ‖((1 + μ * lambda) • scaledDualPath lambda w ν) -
          ((1 + ν * lambda) • scaledDualPath lambda w ν)‖ := norm_add_le _ _
    _ = ‖(1 + μ * lambda) • (scaledDualPath lambda w μ - scaledDualPath lambda w ν)‖
        + ‖((1 + μ * lambda) - (1 + ν * lambda)) • scaledDualPath lambda w ν‖ := by
      rw [smul_sub, sub_smul]
    _ = ‖(1 + μ * lambda) • (scaledDualPath lambda w μ - scaledDualPath lambda w ν)‖
        + ‖(lambda * (μ - ν)) • scaledDualPath lambda w ν‖ := by ring_nf
    _ = |1 + μ * lambda| * ‖scaledDualPath lambda w μ - scaledDualPath lambda w ν‖
        + |lambda * (μ - ν)| * ‖scaledDualPath lambda w ν‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ = |1 + μ * lambda| * ‖scaledDualPath lambda w μ - scaledDualPath lambda w ν‖
        + (|lambda| * |μ - ν|) * ‖scaledDualPath lambda w ν‖ := by rw [abs_mul]

/--
If the scaled dual path `scaledDualPath lambda w` is locally Lipschitz on compacts,
then so is `w` itself. The constant `K'` for `w` on an interval `[a,b]` is constructed
from the constant `K` for the scaled path as `K' = C1 * K + |lambda| * C2` where
`C1 = max |1 + a·λ| |1 + b·λ|` and `C2 = ‖wt a‖ + K*(b-a)`.

Requires `lambda ≥ 0` to ensure denominators `1 + t·λ` stay positive.
-/
lemma locallyLipschitzOnCompacts_of_scaledDual_lipschitz
    (lambda : ℝ) (hlambda_nonneg : 0 ≤ lambda) (w : ℝ → EuclideanSpace ℝ ι)
    (h_scaled_lip : LocallyLipschitzOnCompacts (scaledDualPath lambda w)) :
    LocallyLipschitzOnCompacts w := by
  refine ⟨fun a b ha hab => ?_⟩
  obtain ⟨K, hK, hlip⟩ := h_scaled_lip.lipschitz_on_Icc a b ha hab
  have hb : 0 ≤ b := ha.trans hab
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  refine ⟨(1 + b * lambda) * K + |lambda| * (‖scaledDualPath lambda w a‖ + K * (b - a)),
    by positivity, fun μ hμ ν hν => ?_⟩
  have hμ0 : 0 ≤ μ := ha.trans hμ.1
  have hν0 : 0 ≤ ν := ha.trans hν.1
  have hfactor : |1 + μ * lambda| ≤ 1 + b * lambda := by
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact hμ.2
  have hnorm : ‖scaledDualPath lambda w ν‖ ≤ ‖scaledDualPath lambda w a‖ + K * (b - a) := by
    have h := hlip ν hν a ⟨le_rfl, hab⟩
    rw [abs_of_nonneg (sub_nonneg.2 hν.1)] at h
    exact (norm_le_norm_add_norm_sub' _ _).trans
      (by gcongr; exact h.trans (by gcongr; exact hν.2))
  calc ‖w μ - w ν‖
      ≤ |1 + μ * lambda| * ‖scaledDualPath lambda w μ - scaledDualPath lambda w ν‖ +
          |lambda| * |μ - ν| * ‖scaledDualPath lambda w ν‖ :=
        norm_sub_scaled_le lambda w μ ν (by positivity) (by positivity)
    _ ≤ (1 + b * lambda) * (K * |μ - ν|) +
          |lambda| * |μ - ν| * (‖scaledDualPath lambda w a‖ + K * (b - a)) := by
        gcongr
        exact hlip μ hμ ν hν
    _ = _ := by ring

/--
The seminorm induced by an explicit matrix used as `M†`.

This avoids hallucinating a Mathlib Moore-Penrose pseudoinverse API.  Once the
project has a canonical pseudoinverse object for finite-dimensional matrices,
the parameter `Mdagger` should be instantiated with that matrix.
-/
noncomputable def pseudoInverseSeminorm
    (Mdagger : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (max 0 (inner ℝ x (matVec Mdagger x)))

/-- The properties of `M†` actually used by the Lasso proof.

Mathlib currently has no canonical Moore--Penrose inverse for these real
matrices. Rather than accepting an unconstrained matrix called `Mdagger`, this
predicate records positivity and the generalized-inverse identity on
`range(M)`. The Moore--Penrose inverse of a symmetric PSD matrix satisfies both
properties (via its spectral decomposition); see Barata--Hussein,
*The Moore--Penrose Pseudoinverse: A Tutorial Review of the Theory*
<https://arxiv.org/abs/1110.6882> and the four Penrose equations summarized at
<https://en.wikipedia.org/wiki/Moore%E2%80%93Penrose_inverse>.
-/
structure IsPSDRangeInverse (M Mdagger : Matrix ι ι ℝ) : Prop where
  psd : IsPositiveSemidefinite Mdagger
  range_inverse :
    ∀ v : EuclideanSpace ℝ ι,
      matVec M (matVec Mdagger (matVec M v)) = matVec M v

/-- A symmetric positive-semidefinite matrix has a pseudoinverse that is also positive-semidefinite
and acts as a generalized inverse on its range. It is obtained by inverting the nonzero eigenvalues
of `M` (`Matrix.PosSemidef.exists_posSemidef_mul_mul_eq_self`).
See https://arxiv.org/abs/1110.6882 for the spectral construction. -/
lemma exists_psd_range_inverse (M : Matrix ι ι ℝ)
    (h_psd : IsPositiveSemidefinite M) :
    ∃ Mdagger : Matrix ι ι ℝ, IsPSDRangeInverse M Mdagger := by
  have hinner (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
      inner ℝ x (matVec A x) = star x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
    simp [matVec, euclideanOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hM : M.PosSemidef := .of_dotProduct_mulVec_nonneg (by simpa using h_psd.symm) fun x =>
    (h_psd.nonneg (euclideanOf x)).trans_eq (hinner M _)
  obtain ⟨B, hB, hMB⟩ := hM.exists_posSemidef_mul_mul_eq_self
  refine ⟨B, ⟨by simpa using hB.isHermitian, fun x => ?_⟩, fun v => ?_⟩
  · exact (hB.dotProduct_mulVec_nonneg x.ofLp).trans_eq (hinner B x).symm
  · have h : M *ᵥ (B *ᵥ (M *ᵥ v.ofLp)) = M *ᵥ v.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMB]
    exact congrArg euclideanOf h

/--
Regularity package for the unique dual solution of the parametric LCP.
This abstracts the three conclusions of Lemma 4.11: absolute continuity
(represented here by local Lipschitz continuity), derivative in `Span M`, and a
uniform derivative bound in the `M†` seminorm used in `docs/Lasso.md`.
-/
structure ParametricLCPDualRegular
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (w : ℝ → EuclideanSpace ℝ ι) : Prop where
  inverse_spec : IsPSDRangeInverse M Mdagger
  is_dual_solution :
    ∃ z : ℝ → EuclideanSpace ℝ ι,
      ∀ μ, 0 ≤ μ → isLCP M (parametricLcpQ r lambda μ) (z μ) (w μ)
  locally_lipschitz : LocallyLipschitzOnCompacts w
  absolutely_continuous : LocallyAbsolutelyContinuousOnNonnegativeCompacts w
  scaled_derivative_in_span :
    ∀ μ, 0 ≤ μ → InMatrixSpan M (deriv (scaledDualPath lambda w) μ)
  scaled_derivative_bound :
    ∀ μ, 0 ≤ μ →
      pseudoInverseSeminorm Mdagger (deriv (scaledDualPath lambda w) μ) ≤
        pseudoInverseSeminorm Mdagger r

/--
The LCP with derivatives from the proof sketch in Section 4.1.  Here `z` is the
integrated primal path, `dz` is its derivative, and `w` is the dual path.
-/
def isLCPWithDerivatives
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda s : ℝ)
    (z dz w : EuclideanSpace ℝ ι) : Prop :=
  w = parametricLcpQ r lambda s + matVec M z ∧
  Nonnegative w ∧ Nonnegative dz ∧ inner ℝ w dz = (0 : ℝ)

lemma norm_one_eq_inner_ones_of_nonnegative (x : EuclideanSpace ℝ ι) (hx : Nonnegative x) :
    ‖WithLp.toLp 1 (x.ofLp)‖ = inner ℝ ones x := by
  have h1 : ‖WithLp.toLp 1 (x.ofLp)‖ = ∑ i, |x.ofLp i| := by
    rw [PiLp.norm_eq_of_nat 1 (by norm_num)]
    simp
  have h2 : ∑ i, |x.ofLp i| = ∑ i, x.ofLp i :=
    Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hx i))
  have h3 : inner ℝ ones x = ∑ i, x.ofLp i := by
    simp [PiLp.inner_apply, ones, euclideanOf]
  rw [h1, h2, h3]

omit [Fintype ι] in
lemma lcpQ_eq (r : EuclideanSpace ℝ ι) (lambda μ : ℝ) :
    lcpQ r lambda μ = -r + (lambda + 1 / μ) • ones := by
  ext i
  simp [lcpQ, ones, euclideanOf]
  ring

lemma positiveLassoObjective_eq (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) (hx : Nonnegative x) :
    positiveLassoObjective M r lambda μ x =
    (1 / 2 : ℝ) * inner ℝ x (matVec M x) + inner ℝ (lcpQ r lambda μ) x := by
  dsimp [positiveLassoObjective, lassoObjective, quadraticLoss]
  rw [norm_one_eq_inner_ones_of_nonnegative x hx]
  rw [lcpQ_eq]
  rw [inner_add_left, inner_neg_left, real_inner_smul_left]
  ring

lemma quadratic_expansion (M : Matrix ι ι ℝ) (q x y : EuclideanSpace ℝ ι)
    (hM_symm : M.IsSymm) :
    ((1 / 2 : ℝ) * inner ℝ y (matVec M y) + inner ℝ q y) -
    ((1 / 2 : ℝ) * inner ℝ x (matVec M x) + inner ℝ q x) =
    (1 / 2 : ℝ) * inner ℝ (y - x) (matVec M (y - x)) +
    inner ℝ (matVec M x + q) (y - x) := by
  rw [matVec_sub]
  rw [inner_sub_right, inner_sub_right, inner_add_left]
  rw [inner_sub_left, inner_sub_left, inner_add_left]
  rw [inner_matVec_comm_of_isSymm M hM_symm x y]
  have h_cross' : inner ℝ (matVec M x) y = inner ℝ y (matVec M x) := by
    exact real_inner_comm y (matVec M x)
  have h_self : inner ℝ (matVec M x) x = inner ℝ x (matVec M x) := by
    exact real_inner_comm x (matVec M x)
  rw [h_cross', h_self]
  ring

lemma quad_min_implies_grad_nonneg
    (C b : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t * C + b ≥ 0) : b ≥ 0 := by
  by_contra h_neg
  push Not at h_neg
  by_cases hC : C ≤ 0
  · have h1 := h 1 (by norm_num) (by norm_num)
    linarith
  · push Not at hC
    let t := min 1 (-b / (2 * C))
    have ht1 : 0 < t := by
      apply lt_min (by norm_num)
      apply div_pos (neg_pos.mpr h_neg) (mul_pos (by norm_num) hC)
    have ht2 : t ≤ 1 := min_le_left _ _
    have h_eval := h t ht1 ht2
    have ht_le : t ≤ -b / (2 * C) := min_le_right _ _
    have h_eval2 : t * C + b ≤ (-b / (2 * C)) * C + b := by
      have : t * C ≤ (-b / (2 * C)) * C := mul_le_mul_of_nonneg_right ht_le (le_of_lt hC)
      linarith
    have h_cancel : (-b / (2 * C)) * C + b = b / 2 := by
      calc
        (-b / (2 * C)) * C + b = (-b / 2) * (C / C) + b := by ring
        _ = (-b / 2) * 1 + b := by rw [div_self (ne_of_gt hC)]
        _ = b / 2 := by ring
    linarith

lemma quad_min_implies_grad_nonneg'
    (C b : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t^2 * C + t * b ≥ 0) : b ≥ 0 := by
  have h' : ∀ t : ℝ, 0 < t → t ≤ 1 → t * C + b ≥ 0 := by
    intro t ht1 ht2
    have h_eval := h t ht1 ht2
    have : t * (t * C + b) ≥ 0 := by
      calc
        t * (t * C + b) = t^2 * C + t * b := by ring
        _ ≥ 0 := h_eval
    exact nonneg_of_mul_nonneg_right this ht1
  exact quad_min_implies_grad_nonneg C b h'

lemma quad_min_implies_grad_nonpos'
    (C b : ℝ) (h : ∀ t : ℝ, -1 ≤ t → t < 0 → t^2 * C + t * b ≥ 0) : b ≤ 0 := by
  have h_nonneg : -b ≥ 0 := by
    apply quad_min_implies_grad_nonneg' C (-b)
    intro u hu1 hu2
    have h_eval := h (-u) (by linarith) (by linarith)
    have : (-u)^2 * C + (-u) * b = u^2 * C + u * (-b) := by ring
    rw [←this]
    exact h_eval
  linarith

lemma inner_single [DecidableEq ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    inner ℝ v (euclideanOf (Pi.single i 1)) = v i := by
  dsimp [PiLp.inner_apply, euclideanOf, Equiv.symm_apply_apply]
  simp only [starRingEnd_apply, star_trivial]
  have h_sum : ∑ j : ι, (Pi.single i 1 : ι → ℝ) j * v.ofLp j =
      ∑ j : ι, if j = i then v.ofLp i else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same, ite_eq_left rfl]
      ring
    · rw [Pi.single_eq_of_ne h, ite_eq_right h]
      ring
  rw [h_sum]
  simp

lemma quadratic_expansion_eval (M : Matrix ι ι ℝ) (q x d : EuclideanSpace ℝ ι) (t : ℝ)
    (hM_symm : M.IsSymm) :
    ((1 / 2 : ℝ) * inner ℝ (x + t • d) (matVec M (x + t • d)) + inner ℝ q (x + t • d)) -
    ((1 / 2 : ℝ) * inner ℝ x (matVec M x) + inner ℝ q x) =
    t^2 * ((1 / 2 : ℝ) * inner ℝ d (matVec M d)) + t * inner ℝ (matVec M x + q) d := by
  have := quadratic_expansion M q x (x + t • d) hM_symm
  rw [this]
  have h_sub : (x + t • d) - x = t • d := add_sub_cancel_left x (t • d)
  rw [h_sub]
  rw [matVec_smul_eq]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  ring

omit [Fintype ι] in
lemma nonnegative_add_t_single [DecidableEq ι] (x : EuclideanSpace ℝ ι) (hx : Nonnegative x)
    (i : ι) (t : ℝ) (ht : 0 ≤ t) :
    Nonnegative (x + t • euclideanOf (Pi.single i 1)) := by
  intro j
  dsimp [PiLp.add_apply, PiLp.smul_apply, euclideanOf, Equiv.symm_apply_apply]
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same]
    have hj := hx j
    linarith
  · rw [Pi.single_eq_of_ne h]
    have hj := hx j
    linarith

omit [Fintype ι] in
lemma nonnegative_add_t_self (x : EuclideanSpace ℝ ι) (hx : Nonnegative x) (t : ℝ) (ht : -1 ≤ t) :
    Nonnegative (x + t • x) := by
  intro j
  dsimp [PiLp.add_apply, PiLp.smul_apply]
  have : x.ofLp j + t * x.ofLp j = (1 + t) * x.ofLp j := by ring
  rw [this]
  apply mul_nonneg (by linarith) (hx j)

/-- Inner product of two nonnegative vectors is nonnegative. -/
lemma inner_nonneg_of_nonnegative
    {a b : EuclideanSpace ℝ ι} (ha : Nonnegative a) (hb : Nonnegative b) :
    0 ≤ inner ℝ a b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg (fun i _ => ?_)
  rw [Real.inner_apply]
  exact mul_nonneg (ha i) (hb i)

/-- First-order optimality of a positive-lasso minimizer: the gradient `M x + q` has a nonnegative
inner product with every direction `d` along which one can move inside the orthant. -/
private lemma inner_gradient_nonneg_of_isPositiveLassoMinimizer
    {M : Matrix ι ι ℝ} {r : EuclideanSpace ℝ ι} {lambda μ : ℝ} {x : EuclideanSpace ℝ ι}
    (hM : M.IsSymm) (hmin : IsPositiveLassoMinimizer M r lambda μ x) (d : EuclideanSpace ℝ ι)
    (hd : ∀ t : ℝ, 0 < t → t ≤ 1 → Nonnegative (x + t • d)) :
    0 ≤ inner ℝ (matVec M x + lcpQ r lambda μ) d := by
  refine quad_min_implies_grad_nonneg' ((1 / 2 : ℝ) * inner ℝ d (matVec M d)) _ fun t h0 h1 => ?_
  rw [← quadratic_expansion_eval M (lcpQ r lambda μ) x d t hM,
    ← positiveLassoObjective_eq M r lambda μ _ (hd t h0 h1),
    ← positiveLassoObjective_eq M r lambda μ x hmin.1]
  exact sub_nonneg.2 (hmin.2 (hd t h0 h1))

/--
Proposition 4.8 from `docs/Lasso.md`: the primal-dual formulation of the
positive lasso is a linear complementarity problem.
An informal proof:
The positive lasso objective is a convex quadratic function on the nonnegative orthant.
The Lagrangian is `L(x, v) = (1/2) <x, Mx> + <q, x> - <v, x>`,
where `q = -r + (\lambda + 1/\mu) \mathbb{1}`.
The KKT conditions are necessary and sufficient:
- Stationarity: `0 = \nabla_x L = q + Mx - v`
- Primal feasibility: `x \ge 0`
- Dual feasibility: `v \ge 0`
- Complementary slackness: `<v, x> = 0`
This exactly matches the LCP formulation.
-/
lemma pos_lasso_is_lcp
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι)
    (hM_psd : IsPositiveSemidefinite M) :
    IsPositiveLassoMinimizer M r lambda μ x ↔
    ∃ v : EuclideanSpace ℝ ι, isLCP M (lcpQ r lambda μ) x v := by
  constructor
  · intro hmin
    have := Classical.decEq ι
    have hx := hmin.1
    have hgrad := inner_gradient_nonneg_of_isPositiveLassoMinimizer hM_psd.symm hmin
    refine ⟨matVec M x + lcpQ r lambda μ, add_comm _ _, fun i => ?_, hx, le_antisymm ?_ ?_⟩
    · rw [← inner_single]
      exact hgrad _ fun t h0 _ => nonnegative_add_t_single x hx i t h0.le
    · have h := hgrad (-x) fun t _ h1 => by
        rw [smul_neg, ← neg_smul]
        exact nonnegative_add_t_self x hx (-t) (by linarith)
      rwa [inner_neg_right, neg_nonneg] at h
    · exact hgrad x fun t h0 _ => nonnegative_add_t_self x hx t (by linarith)
  · rintro ⟨v, rfl, hv, hx, hvx⟩
    refine ⟨hx, fun y hy => sub_nonneg.1 ?_⟩
    have hquad := hM_psd.nonneg (y - x)
    have hlin := inner_nonneg_of_nonnegative hv hy
    have hexp := quadratic_expansion M (lcpQ r lambda μ) x y hM_psd.symm
    rw [add_comm (matVec M x), inner_sub_right, hvx] at hexp
    rw [positiveLassoObjective_eq M r lambda μ y hy, positiveLassoObjective_eq M r lambda μ x hx,
      hexp]
    linarith

/-- The parametric LCP (Eq 4.11 in docs/Lasso.md).
Defined for `w(μ) = μ v(μ)` and `z(μ) = μ x(μ)`. -/
def isParametricLCP
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (z w : EuclideanSpace ℝ ι) : Prop :=
  isLCP M (parametricLcpQ r lambda μ) z w

/--
Lemma 4.10 from `docs/Lasso.md`: For small `μ`, the parametric LCP has a unique solution.
An informal proof:
For `0 ≤ μ < 1 / max (‖r - λ𝟙‖∞, 1)`, the affine term
`q = (1 + μλ)𝟙 - μr` is strictly positive.
Setting `z = 0` and `w = q` satisfies the LCP equations.
Since `q > 0` and `M` is PSD, this is the unique solution: any nonzero
`z ≥ 0` would violate complementarity.
-/
lemma parametricLcpQ_pos
    (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hμ : 0 ≤ μ)
    (hμ_small : μ * ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ < 1) (i : ι) :
    0 < parametricLcpQ r lambda μ i := by
  have h_bound : |r i - lambda| ≤ ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le ((WithLp.equiv ∞ _).symm (fun j => r j - lambda)) i
  have h_bound3 : μ * |r i - lambda| < 1 := by
    linarith [mul_le_mul_of_nonneg_left h_bound hμ, hμ_small]
  have h_strict : μ * (r i - lambda) < 1 := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (r i - lambda)) hμ, h_bound3]
  have h_q_eq : parametricLcpQ r lambda μ i = -μ * r i + 1 + μ * lambda := rfl
  rw [h_q_eq]
  linarith

-- If q has all positive entries and z has all nonnegative entries,
-- then the inner product is nonnegative.
private lemma inner_nonneg_of_pos_mul_nonneg {ι : Type*} [Fintype ι]
    (q z : EuclideanSpace ℝ ι)
    (hq_pos : ∀ i, 0 < q i) (hz_nonneg : ∀ i, 0 ≤ z i) :
    0 ≤ inner ℝ q z := by
  have h_sum : inner ℝ q z = ∑ i : ι, q.ofLp i * z.ofLp i := by
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
  rw [h_sum]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq_pos i).le (hz_nonneg i))

-- If additionally the inner product is zero, then z must be zero.
private lemma eq_zero_of_inner_eq_zero_of_pos_mul_nonneg {ι : Type*} [Fintype ι]
    (q z : EuclideanSpace ℝ ι)
    (hq_pos : ∀ i, 0 < q i) (hz_nonneg : ∀ i, 0 ≤ z i)
    (h_inner_zero : inner ℝ q z = 0) : z = 0 := by
  ext i
  have h_sum_zero : ∑ j : ι, q.ofLp j * z.ofLp j = 0 := by
    have h_sum : inner ℝ q z = ∑ j : ι, q.ofLp j * z.ofLp j := by
      rw [PiLp.inner_apply]
      simp only [Real.inner_apply]
    rw [← h_sum, h_inner_zero]
  rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hq_pos j).le (hz_nonneg j))).mp h_sum_zero i (Finset.mem_univ i)) with
    (h_q_zero | h_zi_zero)
  · linarith [hq_pos i, h_q_zero]
  · simpa using h_zi_zero

-- A pointwise-positive affine term trivially solves its own LCP at the zero primal point.
-- Shared by the backward directions of `parametric_lcp_eq_iff_of_small_mu` and
-- `lcp_eq_iff_of_small_mu` below, both of which specialize this to their own `q`.
private lemma isLCP_zero_of_forall_pos (M : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι)
    (hq_pos : ∀ i, 0 < q i) : isLCP M q 0 q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp [matVec, euclideanOf]
  · exact fun i => (hq_pos i).le
  · exact fun _ => le_refl 0
  · simp [inner_zero_right]

-- `μ < 1 / max N 1` implies `μ * N < 1`, for `N ≥ 0`. Shared by the two "small `μ`"
-- Lemma-4.10 theorems below, which each derive it from the same `max N 1` hypothesis.
private lemma mul_lt_one_of_lt_one_div_max {μ N : ℝ} (hμ : 0 ≤ μ)
    (hμ_small : μ < 1 / max N 1) : μ * N < 1 := by
  by_cases hNle : N ≤ 1
  · rw [max_eq_right hNle] at hμ_small
    have hμN_le_μ : μ * N ≤ μ := (mul_le_mul_of_nonneg_left hNle hμ).trans_eq (by ring)
    linarith
  · rw [max_eq_left (by linarith : 1 ≤ N)] at hμ_small
    exact (lt_div_iff₀ (by linarith : 0 < N)).mp hμ_small

/-- For a nonnegative vector the Euclidean norm is at most the sum of its coordinates
(`‖x‖₂ ≤ ‖x‖₁`). -/
lemma norm_le_sum_of_nonnegative
    (x : EuclideanSpace ℝ ι) (hx : Nonnegative x) : ‖x‖ ≤ ∑ i, x i := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i, x i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hterm : ∀ i, (x i)^2 ≤ (x i) * ∑ j, x j := by
      intro i
      calc
        (x i)^2 = (x i) * (x i) := sq _
        _ ≤ (x i) * ∑ j, x j := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)) (hx i)
    calc
      (∑ i, (x i)^2) ≤ ∑ i, (x i) * ∑ j, x j := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (∑ i, x i) * (∑ j, x j) := by rw [← Finset.sum_mul]
      _ = (∑ i, x i) ^ 2 := by ring
  have h_sqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (Finset.sum_nonneg (fun i _ => hx i))] at h_sqrt

-- Key lower bound for the positive lasso objective on the nonnegative orthant.
-- Uses completing the square and PSD property of M.
private lemma positive_lasso_lower_bound
    (M : Matrix ι ι ℝ) (r y : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hM_symm : M.IsSymm) (hy : matVec M y = r) (hM_nonneg : ∀ x, 0 ≤ inner ℝ x (matVec M x))
    (hlambda_nonneg : 0 ≤ lambda) (hμ_pos : 0 < μ)
    (x : EuclideanSpace ℝ ι) (hx : Nonnegative x) :
    (-(1/2) * inner ℝ y (matVec M y)) + (lambda + 1/μ) * ‖x‖ ≤
    positiveLassoObjective M r lambda μ x := by
  set α := lambda + 1/μ with hα_def
  set C := -(1/2) * inner ℝ y (matVec M y) with hC_def
  have h_alpha_nonneg : 0 ≤ α := by
    have h_inv_pos : 0 < 1/μ := div_pos (by linarith) hμ_pos
    dsimp [α, hα_def]
    linarith
  have h_quad : quadraticLoss M r x =
      (1/2) * inner ℝ (x - y) (matVec M (x - y)) - (1/2) * inner ℝ y (matVec M y) := by
    linarith [quadraticLoss_complete_square M r x y hM_symm hy]
  -- Expand the objective: positiveLassoObjective = quadraticLoss + α * ‖x‖₁
  have h_obj : positiveLassoObjective M r lambda μ x =
      quadraticLoss M r x + α * ‖(WithLp.equiv 1 (ι → ℝ)).symm x‖ := by
    dsimp [positiveLassoObjective, lassoObjective, α, hα_def]
  rw [h_obj, h_quad]
  -- Replace the L1 norm with inner ℝ ones x
  have h_norm1 : ‖(WithLp.equiv 1 (ι → ℝ)).symm x‖ = inner ℝ ones x :=
    norm_one_eq_inner_ones_of_nonnegative x hx
  rw [h_norm1]
  -- For nonnegative x, ‖x‖ ≤ inner ones x
  have h_inner_nonneg : ‖x‖ ≤ inner ℝ ones x := by
    simpa [ones, euclideanOf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using
      norm_le_sum_of_nonnegative x hx
  -- Goal: C + α*‖x‖ ≤ (1/2)*P - (1/2)*inner_y + α*inner
  -- i.e., C + α*‖x‖ ≤ (1/2)*P + C + α*inner
  -- Cancel C: α*‖x‖ ≤ (1/2)*P + α*inner
  -- Since α ≥ 0, P ≥ 0, and ‖x‖ ≤ inner, the inequality holds.
  nlinarith [h_alpha_nonneg, h_inner_nonneg, hM_nonneg (x - y)]

lemma pos_lasso_achieves_minimum
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hdata : ProblemData M r lambda) (hμ : 0 < μ) :
    ∃ x : EuclideanSpace ℝ ι, IsPositiveLassoMinimizer M r lambda μ x := by
  obtain ⟨hpsd, ⟨y, hy⟩, hlambda⟩ := hdata
  have hα : 0 < lambda + 1 / μ := by positivity
  have hbound (x : EuclideanSpace ℝ ι) (hx : Nonnegative x) :=
    positive_lasso_lower_bound M r y lambda μ hpsd.symm hy hpsd.nonneg hlambda hμ x hx
  have hzero : positiveLassoObjective M r lambda μ 0 = 0 := by
    simp [positiveLassoObjective, lassoObjective, quadraticLoss]
  have hclosed : IsClosed {x : EuclideanSpace ℝ ι | Nonnegative x} := by
    simp only [Nonnegative, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_euclidean_apply i)
  have hcont : Continuous (positiveLassoObjective M r lambda μ) := by
    have hquad : Continuous (quadraticLoss M r) :=
      (((continuous_id.inner (continuous_matVec M)).const_mul _).sub
        (continuous_const.inner continuous_id))
    refine hquad.add (continuous_const.mul (continuous_norm.comp ?_))
    continuity
  -- Outside a large ball the lower bound is nonnegative.
  have hfar : ∀ᶠ x in Filter.cocompact (EuclideanSpace ℝ ι) ⊓ Filter.principal {x | Nonnegative x},
      positiveLassoObjective M r lambda μ 0 ≤ positiveLassoObjective M r lambda μ x := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ ι)).eventually_ge_atTop
      (1 / 2 * inner ℝ y (matVec M y) / (lambda + 1 / μ))] with x hfar hx
    rw [div_le_iff₀' hα] at hfar
    linarith [hbound x hx]
  obtain ⟨x, hx, hmin⟩ := hcont.continuousOn.exists_isMinOn' hclosed
    (show Nonnegative (0 : EuclideanSpace ℝ ι) from fun _ => le_rfl) hfar
  exact ⟨x, hx, hmin⟩

/-- If M is PSD and ⟨d, M d⟩ = 0, then M d = 0.
Proof: For any z, PSD implies 0 ≤ ⟨d + t·z, M(d + t·z)⟩ = 2t·⟨d, M z⟩ + t²·⟨z, M z⟩
(since ⟨d, M d⟩ = 0). This quadratic in t is ≥ 0 for all t, forcing the linear term
coefficient ⟨d, M z⟩ = 0. Taking z = M d and using symmetry gives ‖M d‖² = 0. -/
lemma psd_zero_quadratic_imp_zero
    (M : Matrix ι ι ℝ) (hM_psd : IsPositiveSemidefinite M) (d : EuclideanSpace ℝ ι)
    (h_zero : inner ℝ d (matVec M d) = 0) : matVec M d = 0 := by
  -- Expansion of the quadratic form
  have h_expand (z : EuclideanSpace ℝ ι) (t : ℝ) :
      inner ℝ (d + t • z) (matVec M (d + t • z)) =
      inner ℝ d (matVec M d) + 2 * t * inner ℝ d (matVec M z) + t ^ 2 * inner ℝ z (matVec M z) := by
    rw [matVec_add, matVec_smul_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      add_assoc, mul_assoc,
      inner_matVec_comm_of_isSymm M hM_psd.symm d z]
    rw [real_inner_comm z (matVec M d)]
    ring
  -- From PSD, the quadratic form is nonnegative for all choices of z and t
  have h_psd_quad (z : EuclideanSpace ℝ ι) (t : ℝ) : 0 ≤
      inner ℝ d (matVec M d) + 2 * t * inner ℝ d (matVec M z) + t ^ 2 * inner ℝ z (matVec M z) := by
    rw [← h_expand z t]
    exact hM_psd.nonneg (d + t • z)
  -- Simplify using h_zero
  have h_quad_simp (z : EuclideanSpace ℝ ι) (t : ℝ) :
      0 ≤ 2 * t * inner ℝ d (matVec M z) + t ^ 2 * inner ℝ z (matVec M z) := by
    have h := h_psd_quad z t
    rw [h_zero] at h
    simpa [add_zero] using h
  -- Lemma: for any z, inner ℝ d (matVec M z) ≥ 0
  have h_inner_nonneg (z : EuclideanSpace ℝ ι) : 0 ≤ inner ℝ d (matVec M z) := by
    have h_cond : ∀ t : ℝ, 0 < t → t ≤ 1 →
        t ^ 2 * (inner ℝ z (matVec M z)) + t * (2 * inner ℝ d (matVec M z)) ≥ 0 := by
      intro t ht_pos ht_le
      have h := h_quad_simp z t
      simpa [add_comm, mul_comm, mul_left_comm, mul_assoc] using h
    have hb : 2 * inner ℝ d (matVec M z) ≥ 0 :=
      quad_min_implies_grad_nonneg' (inner ℝ z (matVec M z)) (2 * inner ℝ d (matVec M z)) h_cond
    linarith
  -- Lemma: for any z, inner ℝ d (matVec M z) = 0 (apply nonneg to both z and -z)
  have h_zero_inner (z : EuclideanSpace ℝ ι) : inner ℝ d (matVec M z) = 0 := by
    have h_nonneg := h_inner_nonneg z
    have h_nonpos : inner ℝ d (matVec M z) ≤ 0 := by
      have h_neg := h_inner_nonneg (-z)
      have h_matvec_neg : matVec M (-z) = -(matVec M z) := by
        simpa using (matVec_smul_eq M (-1) z)
      rw [h_matvec_neg] at h_neg
      rw [inner_neg_right] at h_neg
      linarith
    linarith
  -- Take z = matVec M d, use symmetry to get ‖matVec M d‖² = 0
  have h_norm_zero : inner ℝ (matVec M d) (matVec M d) = 0 := by
    rw [← h_zero_inner (matVec M d), inner_matVec_comm_of_isSymm M hM_psd.symm d (matVec M d)]
  rw [inner_self_eq_zero] at h_norm_zero
  exact h_norm_zero

-- For two LCP solutions, complementarity and nonnegativity force
-- ⟨v' - v, x' - x⟩ ≤ 0. This is the key inequality used in uniqueness proofs.
private lemma lcp_inner_diff_nonpos
    (v v' x x' : EuclideanSpace ℝ ι)
    (hv_nonneg : Nonnegative v) (hv'_nonneg : Nonnegative v')
    (hx_nonneg : Nonnegative x) (hx'_nonneg : Nonnegative x')
    (h_comp1 : inner ℝ v x = 0) (h_comp2 : inner ℝ v' x' = 0) :
    inner ℝ (v' - v) (x' - x) ≤ 0 := by
  simp [inner_sub_left, inner_sub_right, h_comp1, h_comp2]
  linarith [inner_nonneg_of_nonnegative hv'_nonneg hx_nonneg,
    inner_nonneg_of_nonnegative hv_nonneg hx'_nonneg]

lemma psd_lcp_unique_dual
    (M : Matrix ι ι ℝ) (hM_psd : IsPositiveSemidefinite M) (q : EuclideanSpace ℝ ι)
    (x x' v v' : EuclideanSpace ℝ ι)
    (h1 : isLCP M q x v) (h2 : isLCP M q x' v') :
    v = v' := by
  rcases h1 with ⟨hv_eq, hv_nonneg, hx_nonneg, h_comp1⟩
  rcases h2 with ⟨hv'_eq, hv'_nonneg, hx'_nonneg, h_comp2⟩
  set d := x' - x
  have h_diff_eq : v' - v = matVec M d := by
    rw [hv_eq, hv'_eq, matVec_sub]; abel_nf
  have h_quad_zero : inner ℝ d (matVec M d) = 0 := by
    have h_nonneg : 0 ≤ inner ℝ d (matVec M d) := hM_psd.nonneg d
    have h_nonpos : inner ℝ d (matVec M d) ≤ 0 := by
      have h := lcp_inner_diff_nonpos v v' x x'
        hv_nonneg hv'_nonneg hx_nonneg hx'_nonneg h_comp1 h_comp2
      simpa [h_diff_eq, real_inner_comm] using h
    linarith
  have h_matvec_zero : matVec M d = 0 :=
    psd_zero_quadratic_imp_zero M hM_psd d h_quad_zero
  have h_zero_diff : v' - v = 0 := by rw [h_diff_eq, h_matvec_zero]
  exact (sub_eq_zero.1 h_zero_diff).symm

/--
Proposition 4.9 from `docs/Lasso.md`: for positive lasso data, the LCP has a
solution and the dual variable is unique.

Informal proof reference: `docs/Lasso.md`, Section 4.4, Proposition 4.9.
Existence follows because the positive-lasso objective is bounded below on the
nonnegative orthant (`ell` is bounded below from `r ∈ Span M`, and the penalty is
nonnegative). The uniqueness of the dual variable is the standard uniqueness
part for positive-semidefinite LCPs, cited there as Cottle--Pang--Stone,
Theorem 3.1.7(d).
-/
theorem lcp_exists_unique_dual
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hdata : ProblemData M r lambda) (hμ : 0 < μ) :
    (∃ x v : EuclideanSpace ℝ ι, isLCP M (lcpQ r lambda μ) x v) ∧
      ∀ ⦃x x' v v' : EuclideanSpace ℝ ι⦄,
        isLCP M (lcpQ r lambda μ) x v →
        isLCP M (lcpQ r lambda μ) x' v' →
        v = v' := by
  have hM_symm : M.IsSymm := hdata.psd.symm
  -- Existence: get a positive lasso minimizer, then convert to LCP solution
  rcases pos_lasso_achieves_minimum M r lambda μ hdata hμ with ⟨x, hx_min⟩
  rcases (pos_lasso_is_lcp M r lambda μ x hdata.psd).mp hx_min with ⟨v, hv⟩
  -- Uniqueness: use the PSD LCP uniqueness lemma
  refine ⟨⟨x, v, hv⟩, ?_⟩
  exact psd_lcp_unique_dual M hdata.psd (lcpQ r lambda μ)


/-- Helper lemma: PSD matrix norm squared is bounded by its quadratic form.

This is a direct corollary of `matVec_norm_sq_le_trace_mul` (`Basic.lean`), which already
gives `‖M v‖² ≤ (∑ i, M i i) * ⟨v, M v⟩` via Mathlib's Cauchy-Schwarz inequality for PSD
bilinear forms (`LinearMap.BilinForm.apply_sq_le_of_symm`). We only need to bump the
constant to `(∑ i, M i i) + 1` to get strict positivity, using that `⟨v, M v⟩ ≥ 0`.
-/
lemma psd_matrix_norm_sq_bound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hM_psd : IsPositiveSemidefinite M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : EuclideanSpace ℝ ι),
      ‖matVec M v‖ * ‖matVec M v‖ ≤ C * inner ℝ v (matVec M v) := by
  refine ⟨(∑ i, M i i) + 1, by linarith [hM_psd.trace_nonnegative], fun v => ?_⟩
  calc
    ‖matVec M v‖ * ‖matVec M v‖ = ‖matVec M v‖ ^ 2 := by ring
    _ ≤ (∑ i, M i i) * inner ℝ v (matVec M v) := matVec_norm_sq_le_trace_mul M hM_psd v
    _ ≤ ((∑ i, M i i) + 1) * inner ℝ v (matVec M v) :=
      mul_le_mul_of_nonneg_right (by linarith) (hM_psd.nonneg v)

/-- Helper lemma: Scaled dual path satisfies a parametric LCP. -/
lemma scaled_dual_lcp_eq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z w : ℝ → EuclideanSpace ℝ ι)
    (hlambda_nonneg : 0 ≤ lambda)
    (hsol : ∀ μ : ℝ, 0 ≤ μ → isParametricLCP M r lambda μ (z μ) (w μ))
    (μ : ℝ) (hμ : 0 ≤ μ) :
    let wt := scaledDualPath lambda w μ
    let zt := (1 / (1 + μ * lambda)) • z μ
    let s := μ / (1 + μ * lambda)
    wt = -s • r + ones + matVec M zt ∧
    Nonnegative wt ∧ Nonnegative zt ∧ inner ℝ wt zt = 0 := by
  have h_scale : 0 ≤ 1 / (1 + μ * lambda) := div_nonneg (by norm_num) (by nlinarith)
  rcases hsol μ hμ with ⟨hw_eq, hw_nonneg, hz_nonneg, h_comp⟩
  rw [show parametricLcpQ r lambda μ = (-μ) • r + (1 + μ * lambda) • ones from by
    ext i; simp [parametricLcpQ, ones, euclideanOf]; ring] at hw_eq
  have h_wt_eq : scaledDualPath lambda w μ =
      -(μ / (1 + μ * lambda)) • r + ones + matVec M ((1 / (1 + μ * lambda)) • z μ) := by
    dsimp [scaledDualPath]
    rw [hw_eq]
    simp [smul_add, add_assoc, matVec_smul_eq, smul_smul, show 1 + μ * lambda ≠ 0 by nlinarith]
    ring_nf
  have h_wt_nonneg : Nonnegative (scaledDualPath lambda w μ) := by
    intro i
    dsimp [scaledDualPath]
    exact mul_nonneg h_scale (hw_nonneg i)
  have h_zt_nonneg : Nonnegative ((1 / (1 + μ * lambda)) • z μ) := by
    intro i
    exact mul_nonneg h_scale (hz_nonneg i)
  have h_comp_scaled : inner ℝ (scaledDualPath lambda w μ) ((1 / (1 + μ * lambda)) • z μ) = 0 := by
    dsimp [scaledDualPath]
    simp [inner_smul_right, inner_smul_left, h_comp]
  exact ⟨h_wt_eq, h_wt_nonneg, h_zt_nonneg, h_comp_scaled⟩

/-- The difference of two solutions of the scaled dual equation. -/
private lemma sub_eq_of_scaled_eq {M : Matrix ι ι ℝ} {r v₁ v₂ x₁ x₂ : EuclideanSpace ℝ ι}
    {s₁ s₂ : ℝ} (h₁ : v₁ = -s₁ • r + ones + matVec M x₁)
    (h₂ : v₂ = -s₂ • r + ones + matVec M x₂) :
    v₁ - v₂ = -(s₁ - s₂) • r + matVec M (x₁ - x₂) := by
  rw [h₁, h₂, matVec_sub]
  module

/-- Complementarity for two solutions of the scaled dual LCP bounds the quadratic form of the
primal difference. -/
private lemma inner_matVec_sub_le_of_scaled_lcp {M : Matrix ι ι ℝ}
    {r v₁ v₂ x₁ x₂ : EuclideanSpace ℝ ι} {s₁ s₂ : ℝ}
    (h₁ : v₁ = -s₁ • r + ones + matVec M x₁ ∧ Nonnegative v₁ ∧ Nonnegative x₁ ∧ inner ℝ v₁ x₁ = 0)
    (h₂ : v₂ = -s₂ • r + ones + matVec M x₂ ∧ Nonnegative v₂ ∧ Nonnegative x₂ ∧
      inner ℝ v₂ x₂ = 0) :
    inner ℝ (x₁ - x₂) (matVec M (x₁ - x₂)) ≤ (s₁ - s₂) * inner ℝ r (x₁ - x₂) := by
  have h := lcp_inner_diff_nonpos v₂ v₁ x₂ x₁ h₂.2.1 h₁.2.1 h₂.2.2.1 h₁.2.2.1 h₂.2.2.2 h₁.2.2.2
  rw [sub_eq_of_scaled_eq h₁.1 h₂.1, inner_add_left, real_inner_smul_left,
    real_inner_comm (x₁ - x₂) (matVec M _)] at h
  linarith

/-- Helper lemma: The inner product bound for the difference of scaled variables. -/
lemma scaled_dual_lcp_key_ineq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι)
    (wt zt : ℝ → EuclideanSpace ℝ ι) (s : ℝ → ℝ)
    (h_scaled_lcp : ∀ μ : ℝ, 0 ≤ μ →
      wt μ = -(s μ) • r + ones + matVec M (zt μ) ∧
      Nonnegative (wt μ) ∧ Nonnegative (zt μ) ∧ inner ℝ (wt μ) (zt μ) = 0)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) :
    inner ℝ (zt μ₁ - zt μ₂) (matVec M (zt μ₁ - zt μ₂)) ≤
      |s μ₁ - s μ₂| * |inner ℝ r (zt μ₁ - zt μ₂)| :=
  (inner_matVec_sub_le_of_scaled_lcp (h_scaled_lcp μ₁ hμ₁) (h_scaled_lcp μ₂ hμ₂)).trans
    ((le_abs_self _).trans_eq (abs_mul _ _))

/-- Faithful exact-solution form of Lemma 4.10 for the parametric LCP.

The threshold is stated with the finite-dimensional `ℓ∞` norm, exactly as in
`docs/Lasso.md`.  The Lean argument is the paper argument: the threshold makes
every coordinate of `q(μ)` strictly positive; `(z,w)=(0,q(μ))` is feasible;
and PSD plus complementarity forces `z=0`, after which the affine equation
forces `w=q(μ)`.  See Lemma 4.10 of the source paper
<https://arxiv.org/abs/2509.18766> and the standard LCP definition in Cottle,
Pang, and Stone, *The Linear Complementarity Problem*, Chapter 1
<https://epubs.siam.org/doi/book/10.1137/1.9780898719000>.
-/
theorem parametric_lcp_eq_iff_of_small_mu
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hM_psd : IsPositiveSemidefinite M) (hμ : 0 ≤ μ)
    (hμ_small :
      μ < 1 / max ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ 1) :
    ∀ z w : EuclideanSpace ℝ ι,
      isParametricLCP M r lambda μ z w ↔
        z = 0 ∧ w = parametricLcpQ r lambda μ := by
  -- Introduce notation N for the ℓ∞ norm of r - λ·𝟙, and derive μ·N < 1 from hμ_small
  set N := ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖
  have hμN_lt_one : μ * N < 1 := mul_lt_one_of_lt_one_div_max hμ hμ_small
  let q := parametricLcpQ r lambda μ
  have hq_pos : ∀ i, 0 < q i := parametricLcpQ_pos r lambda μ hμ hμN_lt_one
  intro z w
  constructor
  · -- Forward direction: any LCP solution must be (z=0, w=q)
    intro h
    dsimp [isParametricLCP, isLCP] at h
    rcases h with ⟨h_w, h_w_pos, h_z_pos, h_ortho⟩
    have h_inner_add : inner ℝ q z + inner ℝ (matVec M z) z = 0 := by
      dsimp [q]
      rw [← inner_add_left, ← h_w, h_ortho]
    rw [real_inner_comm z (matVec M z)] at h_inner_add
    have h_qz_nonpos : inner ℝ q z ≤ 0 := by
      linarith [h_inner_add, hM_psd.nonneg z]
    have h_qz_nonneg : 0 ≤ inner ℝ q z :=
      inner_nonneg_of_pos_mul_nonneg q z hq_pos h_z_pos
    have h_qz_zero : inner ℝ q z = 0 := le_antisymm h_qz_nonpos h_qz_nonneg
    have h_z_zero : z = 0 :=
      eq_zero_of_inner_eq_zero_of_pos_mul_nonneg q z hq_pos h_z_pos h_qz_zero
    have h_w_eq_q : w = q := by
      rw [h_z_zero] at h_w
      simpa [matVec, euclideanOf] using h_w
    exact ⟨h_z_zero, h_w_eq_q⟩
  · -- Backward direction: (z=0, w=q) is a solution
    intro ⟨hz, hw⟩
    subst hz; subst hw
    exact isLCP_zero_of_forall_pos M q hq_pos

/-- Existential-uniqueness packaging of the faithful Lemma 4.10 threshold.

The more informative theorem `parametric_lcp_eq_iff_of_small_mu` identifies
the solution explicitly; this declaration is retained for clients that only
need `∃!`.
-/
theorem parametric_lcp_unique_small_mu
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hM_psd : IsPositiveSemidefinite M) (hμ : 0 ≤ μ)
    (hμ_small :
      μ < 1 / max ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ 1) :
    ∃! p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      isParametricLCP M r lambda μ p.1 p.2 := by
  set q := parametricLcpQ r lambda μ
  have h_iff := parametric_lcp_eq_iff_of_small_mu M r lambda μ hM_psd hμ hμ_small
  refine ⟨(0, q), (h_iff 0 q).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨z, w⟩ h
  have h' := (h_iff z w).mp h
  exact Prod.ext h'.1 h'.2

-- Scaling identity: μ • lcpQ = parametricLcpQ (componentwise algebra in ℝ)
omit [Fintype ι] in
lemma lcpQ_smul_eq_parametricLcpQ
    (r : EuclideanSpace ℝ ι) (lambda μ : ℝ) (hμ_ne : μ ≠ 0) :
    μ • lcpQ r lambda μ = parametricLcpQ r lambda μ := by
  ext i
  dsimp [lcpQ, parametricLcpQ, euclideanOf]
  field_simp [hμ_ne]
  ring

/-- If `(x, v)` solves the LCP of the positive lasso at `μ`, then `(μ x, μ v)` solves the
parametric LCP. -/
lemma isLCP_smul_isParametricLCP
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hμ_ne : μ ≠ 0) (hμ_nonneg : 0 ≤ μ)
    (x v : EuclideanSpace ℝ ι) (h_lcp : isLCP M (lcpQ r lambda μ) x v) :
    isParametricLCP M r lambda μ (μ • x) (μ • v) := by
  rcases h_lcp with ⟨h_v, h_v_nonneg, h_x_nonneg, h_ortho⟩
  dsimp [isParametricLCP, isLCP]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (μ • v) = parametricLcpQ + matVec M (μ • x)
    calc
      μ • v = μ • (lcpQ r lambda μ + matVec M x) := by rw [h_v]
      _ = μ • lcpQ r lambda μ + μ • matVec M x := by simp [smul_add]
      _ = parametricLcpQ r lambda μ + matVec M (μ • x) := by
        rw [lcpQ_smul_eq_parametricLcpQ r lambda μ hμ_ne, ← matVec_smul_eq M μ x]
  · -- Nonnegative (μ • v)
    intro i; simpa using mul_nonneg hμ_nonneg (h_v_nonneg i)
  · -- Nonnegative (μ • x)
    intro i; simpa using mul_nonneg hμ_nonneg (h_x_nonneg i)
  · -- inner ℝ (μ • v) (μ • x) = 0
    simp [inner_smul_left, inner_smul_right, h_ortho]

-- Positivity of lcpQ for small μ, via the scaling identity and parametricLcpQ_pos
private lemma lcpQ_pos
    (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hμ_ne : μ ≠ 0) (hμ_nonneg : 0 ≤ μ)
    (hμN_lt_one : μ * ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ < 1)
    (i : ι) : 0 < lcpQ r lambda μ i :=
  pos_of_mul_pos_right
    (by
      simpa [← lcpQ_smul_eq_parametricLcpQ r lambda μ hμ_ne]
        using parametricLcpQ_pos r lambda μ hμ_nonneg hμN_lt_one i)
    hμ_nonneg

/-- The unscaled positive-Lasso LCP conclusion in the second sentence of
Lemma 4.10.

For `μ > 0`, divide the parametric variables and equations by `μ`.  The exact
parametric solution above becomes `x=0` and
`v=-r+(λ+1/μ)𝟙`.  This is the same scaling calculation as in Lemma 4.10 of
<https://arxiv.org/abs/2509.18766>; the LCP conventions are cross-checked
against Cottle--Pang--Stone
<https://epubs.siam.org/doi/book/10.1137/1.9780898719000>.
-/
theorem lcp_eq_iff_of_small_mu
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hM_psd : IsPositiveSemidefinite M) (hμ : 0 < μ)
    (hμ_small :
      μ < 1 / max ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖ 1) :
    ∀ x v : EuclideanSpace ℝ ι,
      isLCP M (lcpQ r lambda μ) x v ↔ x = 0 ∧ v = lcpQ r lambda μ := by
  set N := ‖(WithLp.equiv ∞ _).symm (fun i => r i - lambda)‖
  have hμ_nonneg : 0 ≤ μ := hμ.le
  -- derive μ·N < 1 from hμ_small (same proof as parametric version)
  have hμN_lt_one : μ * N < 1 :=
    mul_lt_one_of_lt_one_div_max hμ_nonneg hμ_small
  -- the parametric version, already proven
  have h_parametric := parametric_lcp_eq_iff_of_small_mu M r lambda μ hM_psd hμ_nonneg hμ_small
  intro x v
  constructor
  · -- Forward direction: LCP solution ⇒ (x = 0, v = lcpQ)
    intro h
    -- Scale by μ and use the parametric theorem
    rcases (h_parametric (μ • x) (μ • v)).mp
      (isLCP_smul_isParametricLCP M r lambda μ hμ.ne.symm hμ_nonneg x v h) with ⟨hz_zero, hw_eq_q⟩
    -- From μ·x = 0 and μ > 0, deduce x = 0
    have hx_zero : x = 0 := (smul_eq_zero.mp hz_zero).resolve_left hμ.ne.symm
    -- From μ·v = parametricLcpQ = μ·lcpQ, deduce v = lcpQ
    have hv_eq_q : v = lcpQ r lambda μ :=
      sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [smul_sub, hw_eq_q, lcpQ_smul_eq_parametricLcpQ r lambda μ hμ.ne.symm, sub_self]
      )).resolve_left hμ.ne.symm)
    exact ⟨hx_zero, hv_eq_q⟩
  · -- Backward direction: (x = 0, v = lcpQ) ⇒ LCP solution
    intro ⟨hx_zero, hv_eq_q⟩
    subst hx_zero; subst hv_eq_q
    exact isLCP_zero_of_forall_pos M (lcpQ r lambda μ)
      (fun i => lcpQ_pos r lambda μ hμ.ne.symm hμ_nonneg hμN_lt_one i)

/-- Helper lemma: Bound for |s(μ) - s(ν)| -/
lemma scaled_dual_lcp_s_diff_bound (lambda : ℝ) (hlambda_nonneg : 0 ≤ lambda)
    {μ ν : ℝ} (hμ_nonneg : 0 ≤ μ) (hν_nonneg : 0 ≤ ν) :
    let s := fun μ => μ / (1 + μ * lambda)
    |s μ - s ν| ≤ |μ - ν| := by
  intro s
  dsimp [s]
  have h_denom_ge_one : 1 ≤ (1 + μ * lambda) * (1 + ν * lambda) := by
    have h1 : 1 ≤ 1 + μ * lambda := by nlinarith
    have h2 : 1 ≤ 1 + ν * lambda := by nlinarith
    nlinarith
  have h_denom_pos' : 0 < (1 + μ * lambda) * (1 + ν * lambda) := by nlinarith
  rw [show μ / (1 + μ * lambda) - ν / (1 + ν * lambda) =
      (μ - ν) / ((1 + μ * lambda) * (1 + ν * lambda)) by
    rw [div_sub_div _ _ (by nlinarith) (by nlinarith)]
    ring]
  rw [abs_div, abs_of_pos h_denom_pos']
  exact div_le_self (abs_nonneg _) h_denom_ge_one

/--
The difference of scaled dual variables is bounded by the parameter difference.
Informal proof: Using the LCP equations for scaled variables at $\mu_1, \mu_2$, the difference
$  ilde{w}_1 -   ilde{w}_2$ is in the span of $M$ plus a term proportional to $r (\mu_1 - \mu_2)$.
By taking the inner product with $  ilde{z}_1 -   ilde{z}_2$ and using complementarity slackness,
the cross terms are non-positive. Applying Cauchy-Schwarz with the PSD matrix $M$ yields a bound
proportional to $|\mu_1 - \mu_2|$.
Source: docs/Lasso.md Section 4.5, Lemma 4.11.
-/
lemma scaled_dual_lipschitz
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z w : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hsol : ∀ μ : ℝ, 0 ≤ μ → isParametricLCP M r lambda μ (z μ) (w μ)) :
    LocallyLipschitzOnCompacts (scaledDualPath lambda w) := by
  obtain ⟨hM_psd, ⟨y, hy⟩, hlambda⟩ := hdata
  obtain ⟨C, hC, hC_bound⟩ := psd_matrix_norm_sq_bound M hM_psd
  have hlcp := scaled_dual_lcp_eq M r lambda z w hlambda hsol
  refine ⟨fun a b ha _ => ⟨‖r‖ + C * ‖y‖, by positivity, fun μ hμ ν hν => ?_⟩⟩
  have hμ0 : 0 ≤ μ := ha.trans hμ.1
  have hν0 : 0 ≤ ν := ha.trans hν.1
  set d := (1 / (1 + μ * lambda)) • z μ - (1 / (1 + ν * lambda)) • z ν with hd
  set ds := μ / (1 + μ * lambda) - ν / (1 + ν * lambda) with hds
  have hds_le : |ds| ≤ |μ - ν| := scaled_dual_lcp_s_diff_bound lambda hlambda hμ0 hν0
  have hquad : inner ℝ d (matVec M d) ≤ |ds| * (‖y‖ * ‖matVec M d‖) :=
    calc inner ℝ d (matVec M d) ≤ ds * inner ℝ r d :=
          inner_matVec_sub_le_of_scaled_lcp (hlcp μ hμ0) (hlcp ν hν0)
      _ ≤ |ds| * |inner ℝ r d| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |ds| * (‖y‖ * ‖matVec M d‖) := by
          rw [← hy, ← inner_matVec_comm_of_isSymm M hM_psd.symm y d]
          gcongr
          exact abs_real_inner_le_norm _ _
  have hMd : ‖matVec M d‖ ≤ C * ‖y‖ * |ds| := by
    rcases (norm_nonneg (matVec M d)).eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · refine le_of_mul_le_mul_right ((hC_bound d).trans ?_) hpos
      linarith [mul_le_mul_of_nonneg_left hquad hC.le]
  rw [sub_eq_of_scaled_eq (hlcp μ hμ0).1 (hlcp ν hν0).1]
  calc ‖-ds • r + matVec M d‖ ≤ |ds| * ‖r‖ + ‖matVec M d‖ := by
        simpa [norm_smul] using norm_add_le (-ds • r) (matVec M d)
    _ ≤ (‖r‖ + C * ‖y‖) * |ds| := by linarith
    _ ≤ (‖r‖ + C * ‖y‖) * |μ - ν| := by gcongr

/--
Algebraic identity for the scaled difference quotient:
`h⁻¹ • (wt(μ+h) - wt(μ)) = M ((-Δs/h) • y + h⁻¹ • Δzt)`
where `wt(ν) = -(s ν) • r + 1 + M (zt ν)` and `r = M y`.
-/
lemma scaled_diff_quot_eq_matVec
    (M : Matrix ι ι ℝ) (r y : EuclideanSpace ℝ ι) (hy : matVec M y = r)
    (wt zt : ℝ → EuclideanSpace ℝ ι) (s : ℝ → ℝ)
    (h_scaled_eq : ∀ ν, 0 ≤ ν → wt ν = -(s ν) • r + ones + matVec M (zt ν))
    (μ h : ℝ) (hμ_nonneg : 0 ≤ μ) (hpos : 0 < h) :
    h⁻¹ • (wt (μ + h) - wt μ) =
      matVec M ((-((s (μ + h) - s μ) / h)) • y + h⁻¹ • (zt (μ + h) - zt μ)) := by
  have hdiff := sub_eq_of_scaled_eq (h_scaled_eq (μ + h) (by linarith)) (h_scaled_eq μ hμ_nonneg)
  have hmat := map_add (matVecLM M) ((-((s (μ + h) - s μ) / h)) • y) (h⁻¹ • (zt (μ + h) - zt μ))
  simp only [map_smul] at hmat
  refine Eq.trans ?_ hmat.symm
  rw [hdiff, show matVecLM M y = r from hy,
    show matVecLM M (zt (μ + h) - zt μ) = matVec M (zt (μ + h) - zt μ) from rfl]
  module

/--
If a path `wt` satisfies `wt(μ) = -(s μ) • r + 1 + M (zt μ)` for all μ ≥ 0,
and `r = M y` for some `y`, then the derivative of `wt` at any μ ≥ 0 lies in
the column space of `M`.
-/
lemma deriv_in_matrix_span_of_scaled_eq
    (M : Matrix ι ι ℝ) (r y : EuclideanSpace ℝ ι) (hy : matVec M y = r)
    (wt zt : ℝ → EuclideanSpace ℝ ι) (s : ℝ → ℝ)
    (h_scaled_eq : ∀ μ, 0 ≤ μ → wt μ = -(s μ) • r + ones + matVec M (zt μ)) :
    ∀ μ, 0 ≤ μ → InMatrixSpan M (deriv wt μ) := by
  intro μ hμ
  -- The difference quotients lie in `Span M`, which is closed.
  by_cases hdiff : DifferentiableAt ℝ wt μ
  · refine (LinearMap.range (matVecLM M)).isClosed_of_finiteDimensional.mem_of_tendsto
      hdiff.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨_, (scaled_diff_quot_eq_matVec M r y hy wt zt s h_scaled_eq μ t hμ ht).symm⟩
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    exact ⟨0, map_zero (matVecLM M)⟩

/--
Pseudoinverse inner-product identity: `⟨M v, M† (M v)⟩ = ⟨v, M v⟩`.
Follows from symmetry of `M` and the first Penrose condition `M M† M = M`.
-/
lemma pseudoInverse_inner_prop
    (M Mdagger : Matrix ι ι ℝ) (hM_symm : M.IsSymm)
    (h_mp : ∀ v : EuclideanSpace ℝ ι, matVec M (matVec Mdagger (matVec M v)) = matVec M v)
    (v : EuclideanSpace ℝ ι) :
    inner ℝ (matVec M v) (matVec Mdagger (matVec M v)) = inner ℝ v (matVec M v) := by
  rw [← inner_matVec_comm_of_isSymm M hM_symm v (matVec Mdagger (matVec M v)), h_mp v]

/-- Expansion of `⟨(-α)y + u, M((-α)y + u)⟩` for a symmetric matrix `M`.
This identity is used in the proof of the seminorm bound for the derivative
of the scaled dual path (Lemma 4.11). -/
lemma inner_matVec_add_smul_sq_eq
    (M : Matrix ι ι ℝ) (hM_symm : M.IsSymm) (y u : EuclideanSpace ℝ ι) (α : ℝ) :
    inner ℝ ((-α) • y + u) (matVec M ((-α) • y + u)) =
    α ^ 2 * inner ℝ y (matVec M y) + inner ℝ u (matVec M u) -
    2 * α * inner ℝ y (matVec M u) := by
  rw [matVec_add, matVec_smul_eq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_matVec_comm_of_isSymm M hM_symm u y]
  rw [real_inner_comm (matVec M u) y]
  ring

/-- Quadratic inequality: `α²B + A - 2αC ≤ B` given `A ≤ αC`, `0 ≤ α ≤ 1`, `B, C ≥ 0`.
This algebraic inequality is used in the core estimate of Lemma 4.11. -/
lemma quad_ineq (α A B C : ℝ) (hA_le_αC : A ≤ α * C) (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hB_nonneg : 0 ≤ B) (hC_nonneg : 0 ≤ C) :
    α ^ 2 * B + A - 2 * α * C ≤ B := by
  by_cases h_cases : α * B - C ≤ 0
  · -- then α²B + A - 2αC ≤ α²B + αC - 2αC = α(αB - C) ≤ 0 ≤ B
    nlinarith
  · -- then αB - C > 0, so α(αB - C) ≤ αB - C ≤ αB ≤ B
    nlinarith

/-- Continuity of `pseudoInverseSeminorm Mdagger` on a finite-dimensional `EuclideanSpace`.
Follows from linearity of `matVec Mdagger` and continuity of inner product and `Real.sqrt`. -/
lemma continuous_pseudoInverseSeminorm (Mdagger : Matrix ι ι ℝ) :
    Continuous (pseudoInverseSeminorm Mdagger) := by
  have h_cont_matVec : Continuous (matVec Mdagger) := continuous_matVec Mdagger
  exact ((Continuous.max continuous_const
    (Continuous.inner continuous_id h_cont_matVec)).sqrt : _)

/-- Core estimate for Lemma 4.11: for the scaled dual path, given `h > 0` and the
LCP solution `(z, w)`, there exists `ξ` such that the difference quotient
of `scaledDualPath lambda w` equals `M ξ` and `⟨ξ, M ξ⟩ ≤ ⟨y, M y⟩` (where `r = M y`).

The proof uses the LCP complementarity to get `⟨Δz, M Δz⟩ ≤ Δs · ⟨r, Δz⟩`,
the bound `|Δs|/h ≤ 1`, and an algebraic inequality for PSD matrices. -/
lemma exists_xi_diff_quot_bound
    (M : Matrix ι ι ℝ) (hM_psd : IsPositiveSemidefinite M)
    (r y : EuclideanSpace ℝ ι) (hy : matVec M y = r)
    (lambda : ℝ) (hlambda_nonneg : 0 ≤ lambda)
    (z w : ℝ → EuclideanSpace ℝ ι)
    (hsol : ∀ μ : ℝ, 0 ≤ μ → isParametricLCP M r lambda μ (z μ) (w μ))
    (μ h : ℝ) (hμ_nonneg : 0 ≤ μ) (hpos : 0 < h) :
    ∃ ξ : EuclideanSpace ℝ ι,
      h⁻¹ • ((scaledDualPath lambda w) (μ + h) - (scaledDualPath lambda w) μ) = matVec M ξ ∧
      inner ℝ ξ (matVec M ξ) ≤ inner ℝ y (matVec M y) := by
  have hlcp := scaled_dual_lcp_eq M r lambda z w hlambda_nonneg hsol
  have hμh : 0 ≤ μ + h := by linarith
  set s : ℝ → ℝ := fun ν => ν / (1 + ν * lambda) with hs
  set zt : ℝ → EuclideanSpace ℝ ι := fun ν => (1 / (1 + ν * lambda)) • z ν with hzt
  set d := zt (μ + h) - zt μ
  set u := h⁻¹ • d with hu
  set α := (s (μ + h) - s μ) / h with hα
  refine ⟨(-α) • y + u, scaled_diff_quot_eq_matVec M r y hy (scaledDualPath lambda w) zt s
    (fun ν hν => (hlcp ν hν).1) μ h hμ_nonneg hpos, ?_⟩
  have hds : 0 < s (μ + h) - s μ := by
    simp only [hs]
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    exact div_pos (by linarith) (by positivity)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    have h1 := scaled_dual_lcp_s_diff_bound lambda hlambda_nonneg hμh hμ_nonneg
    rw [add_sub_cancel_left, abs_of_pos hpos] at h1
    exact (div_le_one hpos).2 ((le_abs_self _).trans h1)
  -- Complementarity bounds the quadratic form of `u = Δz / h`.
  have hquad : inner ℝ d (matVec M d) ≤ (s (μ + h) - s μ) * inner ℝ r d :=
    inner_matVec_sub_le_of_scaled_lcp (hlcp _ hμh) (hlcp μ hμ_nonneg)
  have hrd : 0 ≤ inner ℝ r d :=
    nonneg_of_mul_nonneg_right ((hM_psd.nonneg d).trans hquad) hds
  have hyu : inner ℝ y (matVec M u) = h⁻¹ * inner ℝ r d := by
    rw [inner_matVec_comm_of_isSymm M hM_psd.symm y u, hy, hu, real_inner_smul_right]
  have huu : inner ℝ u (matVec M u) ≤ α * inner ℝ y (matVec M u) := by
    calc inner ℝ u (matVec M u) = h⁻¹ * (h⁻¹ * inner ℝ d (matVec M d)) := by
          rw [hu, matVec_smul_eq, real_inner_smul_left, real_inner_smul_right]
      _ ≤ h⁻¹ * (h⁻¹ * ((s (μ + h) - s μ) * inner ℝ r d)) := by gcongr
      _ = α * inner ℝ y (matVec M u) := by rw [hyu, hα]; ring
  rw [inner_matVec_add_smul_sq_eq M hM_psd.symm y u α]
  exact quad_ineq α _ _ _ huu hα0 hα1 (hM_psd.nonneg y) (by rw [hyu]; positivity)

/--
Derivative properties of the scaled dual path derived from the LCP structure.

The scaled dual path `wt(μ) := w(μ)/(1 + μ λ)` satisfies the equation
  `wt(μ) = -s(μ) • r + 1 + M (zt(μ))`   (for μ ≥ 0)
where `s(μ) = μ/(1+μλ)` and `zt(μ) = z(μ)/(1+μλ)`.
Differentiating this equation coordinatewise shows that the derivative lies in `Span M`,
and the seminorm bound follows from the key inequality for difference quotients.

Note: This lemma **requires** the LCP structure (`hdata`, `hsol`) because the
Lipschitz condition alone does not link the path to `M` or `r`.
Source: docs/Lasso.md Section 4.5, Lemma 4.11.
-/
lemma derivative_properties_of_lipschitz
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z w : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hsol : ∀ μ : ℝ, 0 ≤ μ → isParametricLCP M r lambda μ (z μ) (w μ))
    (h_mp : ∀ v : EuclideanSpace ℝ ι, matVec M (matVec Mdagger (matVec M v)) = matVec M v) :
    (∀ μ, 0 ≤ μ → InMatrixSpan M (deriv (scaledDualPath lambda w) μ)) ∧
    (∀ μ, 0 ≤ μ → pseudoInverseSeminorm Mdagger (deriv (scaledDualPath lambda w) μ) ≤
        pseudoInverseSeminorm Mdagger r) := by
  rcases hdata with ⟨hM_psd, hr_mem_span, hlambda_nonneg⟩
  rcases hr_mem_span with ⟨y, hy⟩
  set wt := scaledDualPath lambda w
  set zt : ℝ → EuclideanSpace ℝ ι := fun μ => (1 / (1 + μ * lambda)) • z μ
  set s : ℝ → ℝ := fun μ => μ / (1 + μ * lambda)
  have h_span : ∀ μ, 0 ≤ μ → InMatrixSpan M (deriv wt μ) :=
    deriv_in_matrix_span_of_scaled_eq M r y hy wt zt s
      (fun μ hμ => (scaled_dual_lcp_eq M r lambda z w hlambda_nonneg hsol μ hμ).1)
  -- Part 2: seminorm bound
  have h_bound : ∀ μ, 0 ≤ μ → pseudoInverseSeminorm Mdagger (deriv wt μ) ≤
      pseudoInverseSeminorm Mdagger r := by
    intro μ hμ_nonneg
    -- We split into cases: wt differentiable at μ vs not.
    by_cases h_diff : DifferentiableAt ℝ wt μ
    · -- wt is differentiable at μ.
      refine le_of_tendsto
        ((continuous_pseudoInverseSeminorm Mdagger).continuousAt.tendsto.comp
          (by simpa using h_diff.hasDerivAt.tendsto_slope_zero_right)) ?_
      refine Filter.eventually_of_mem self_mem_nhdsWithin (fun h hpos => ?_)
      rcases exists_xi_diff_quot_bound M hM_psd r y hy lambda hlambda_nonneg z w hsol
        μ h hμ_nonneg hpos with ⟨ξ, hξ_eq, hξ_bound⟩
      dsimp [pseudoInverseSeminorm]
      exact Real.sqrt_le_sqrt (max_le_max (le_refl 0) (by
        rw [hξ_eq, ← hy]
        simpa [pseudoInverse_inner_prop M Mdagger hM_psd.symm h_mp ξ,
          pseudoInverse_inner_prop M Mdagger hM_psd.symm h_mp y] using hξ_bound))
    · -- When not differentiable, the derivative is 0, and the bound holds trivially.
      rw [deriv_zero_of_not_differentiableAt h_diff]
      simp [pseudoInverseSeminorm, Real.sqrt_nonneg]
  exact ⟨h_span, h_bound⟩

/--
Lemma 4.11 from `docs/Lasso.md`: regularity of the dual solution of the parametric LCP.
Uniqueness of the dual is not needed: every selection `μ ↦ (z μ, w μ)` of solutions works.

Informal proof reference: `docs/Lasso.md`, Section 4.5, Lemma 4.11.
Compare the LCP equations at two parameters `μ` and `μ'` after scaling by
`1 + μ λ`. The difference lies in `Span M`; pairing it with the corresponding
primal difference and using complementarity makes the cross terms nonpositive.
Cauchy--Schwarz gives a Lipschitz estimate, hence absolute continuity, and the
derivative conclusions follow by differentiating the Lipschitz path.
-/
theorem parametric_lcp_dual_regular
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z w : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hsol : ∀ μ : ℝ, 0 ≤ μ → isParametricLCP M r lambda μ (z μ) (w μ))
    (hinverse : IsPSDRangeInverse M Mdagger) :
    ParametricLCPDualRegular M Mdagger r lambda w := by
  rcases hdata with ⟨hM_psd, hr_mem_span, hlambda_nonneg⟩
  rcases derivative_properties_of_lipschitz M Mdagger r lambda z w
    ⟨hM_psd, hr_mem_span, hlambda_nonneg⟩ hsol hinverse.range_inverse with
      ⟨h_span, h_bound⟩
  have hw_lipschitz : LocallyLipschitzOnCompacts w :=
    locallyLipschitzOnCompacts_of_scaledDual_lipschitz lambda hlambda_nonneg w
      (scaled_dual_lipschitz M r lambda z w ⟨hM_psd, hr_mem_span, hlambda_nonneg⟩ hsol)
  exact
    { inverse_spec := hinverse
      is_dual_solution := ⟨z, hsol⟩
      locally_lipschitz := hw_lipschitz
      absolutely_continuous := hw_lipschitz.absolutelyContinuous
      scaled_derivative_in_span := h_span
      scaled_derivative_bound := h_bound }

end Lasso

end
