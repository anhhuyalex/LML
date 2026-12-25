/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivPointwise
public import Mathlib.Analysis.Calculus.MeanValue
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidefInnerInverse

/-!
# Lipschitz paths of the parametric linear complementarity problem

This file contains the algebra of paths that are Lipschitz on compact subintervals of `[0, ∞)`
(`LocallyLipschitzOnCompacts`), and Lemma 4.12 of `docs/Lasso.md`.

## Main results

* `LocallyLipschitzOnCompacts.exists_deriv_bound_on_Icc`: the derivative of such a path is
  bounded on every compact interval.
* `locallyLipschitzOnCompacts_of_matVec_lipschitz`: a coordinatewise nondecreasing primal solution
  `z` is Lipschitz if `M z` and the dual path are.
* `parametric_lcp_lipschitz`: every coordinatewise nondecreasing path of solutions is Lipschitz.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]

/-- A path that is locally Lipschitz on nonnegative compact intervals has a
strictly positive uniform bound on the norm of its `deriv` on each nondegenerate
such interval.

The extra `+ 1` in the witness makes the constant strictly positive even when
the path is constant. At differentiability points the bound is the usual bound
of the derivative by the Lipschitz constant; at all other points Mathlib's
`deriv` is zero.
-/
lemma LocallyLipschitzOnCompacts.exists_deriv_bound_on_Icc
    {f : ℝ → EuclideanSpace ℝ ι} (hf : LocallyLipschitzOnCompacts f)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ C > 0, ∀ x ∈ Set.Icc a b, ‖deriv f x‖ ≤ C := by
  obtain ⟨K, hK_nonneg, hK_bound⟩ := hf.lipschitz_on_Icc a b ha hab.le
  have hlip : LipschitzOnWith K.toNNReal f (Set.Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul (K := K.toNNReal)
    intro x hx y hy
    simpa [dist_eq_norm, Real.dist_eq, Real.toNNReal_of_nonneg hK_nonneg] using
      hK_bound x hx y hy
  refine ⟨K + 1, by linarith, fun x hx ↦ ?_⟩
  have hderiv := deriv_bound_of_lipschitz hK_nonneg hab hlip x hx
  linarith

/--
A locally-Lipschitz-on-compacts function is bounded on every compact subinterval of
`[0, ∞)`, via the standard "endpoint value plus Lipschitz slack" estimate
`‖f μ‖ ≤ ‖f a‖ + K * (b - a)`.
-/
private lemma LocallyLipschitzOnCompacts.bounded_on_Icc
    {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E} (hf : LocallyLipschitzOnCompacts f)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ μ ∈ Set.Icc a b, ‖f μ‖ ≤ Mb := by
  obtain ⟨K, hK, hKbound⟩ := hf.lipschitz_on_Icc a b ha hab
  refine ⟨‖f a‖ + K * (b - a), by positivity, fun μ hμ => ?_⟩
  have h1 : ‖f μ‖ ≤ ‖f a‖ + ‖f μ - f a‖ := by
    calc ‖f μ‖ = ‖(f μ - f a) + f a‖ := by simp
    _ ≤ ‖f μ - f a‖ + ‖f a‖ := norm_add_le _ _
    _ = ‖f a‖ + ‖f μ - f a‖ := add_comm _ _
  have h2 : ‖f μ - f a‖ ≤ K * (b - a) := by
    have hb := hKbound μ hμ a ⟨le_refl a, hab⟩
    have habs : |μ - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hμ.1)]; linarith [hμ.2]
    calc ‖f μ - f a‖ ≤ K * |μ - a| := hb
    _ ≤ K * (b - a) := mul_le_mul_of_nonneg_left habs hK
  linarith

/--
The (real-valued) inner product `μ ↦ ⟨f μ, g μ⟩` of two locally-Lipschitz-on-compacts
`EuclideanSpace`-valued paths is itself locally Lipschitz on compacts.

Informal proof: `⟨f μ, g μ⟩ - ⟨f ν, g ν⟩ = ⟨f μ - f ν, g μ⟩ + ⟨f ν, g μ - g ν⟩`, and
Cauchy-Schwarz bounds each term by `‖f μ - f ν‖ * ‖g μ‖` and `‖f ν‖ * ‖g μ - g ν‖`
respectively; both `f`, `g` are bounded on the compact interval (`.bounded_on_Icc`), so
these combine into a single Lipschitz estimate.
-/
private lemma inner_locallyLipschitzOnCompacts_real
    {ι : Type*} [Fintype ι] {f g : ℝ → EuclideanSpace ℝ ι}
    (hf : LocallyLipschitzOnCompacts f) (hg : LocallyLipschitzOnCompacts g) :
    LocallyLipschitzOnCompacts (fun μ => inner ℝ (f μ) (g μ)) := by
  constructor
  intro a b ha hab
  obtain ⟨Kf, hKf, hKf_bound⟩ := hf.lipschitz_on_Icc a b ha hab
  obtain ⟨Kg, hKg, hKg_bound⟩ := hg.lipschitz_on_Icc a b ha hab
  obtain ⟨Mf, _, hMf_bound⟩ := hf.bounded_on_Icc a b ha hab
  obtain ⟨Mg, hMg, hMg_bound⟩ := hg.bounded_on_Icc a b ha hab
  refine ⟨Kf * Mg + Mf * Kg, by positivity, fun μ hμ ν hν => ?_⟩
  have h_split : inner ℝ (f μ) (g μ) - inner ℝ (f ν) (g ν) =
      inner ℝ (f μ - f ν) (g μ) + inner ℝ (f ν) (g μ - g ν) := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [h_split]
  have h1 : ‖f μ - f ν‖ * ‖g μ‖ ≤ (Kf * |μ - ν|) * Mg :=
    mul_le_mul (hKf_bound μ hμ ν hν) (hMg_bound μ hμ) (norm_nonneg _)
      (mul_nonneg hKf (abs_nonneg _))
  have h2 : ‖f ν‖ * ‖g μ - g ν‖ ≤ Mf * (Kg * |μ - ν|) :=
    mul_le_mul (hMf_bound ν hν) (hKg_bound μ hμ ν hν) (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs]
  calc |inner ℝ (f μ - f ν) (g μ) + inner ℝ (f ν) (g μ - g ν)|
      ≤ |inner ℝ (f μ - f ν) (g μ)| + |inner ℝ (f ν) (g μ - g ν)| := abs_add_le _ _
    _ ≤ ‖f μ - f ν‖ * ‖g μ‖ + ‖f ν‖ * ‖g μ - g ν‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (Kf * |μ - ν|) * Mg + Mf * (Kg * |μ - ν|) := add_le_add h1 h2
    _ = (Kf * Mg + Mf * Kg) * |μ - ν| := by ring

/--
Dividing a locally-Lipschitz-on-compacts real function by the affine, `≥ 1`-valued
denominator `1 + μ * lambda` (with `lambda ≥ 0`) preserves local Lipschitz-on-compacts
regularity.

Informal proof: write `Bμ = 1 + μλ`. For `μ, ν ∈ [a,b] ⊆ [0,∞)`, `Bμ, Bν ≥ 1`, so
`f μ / Bμ - f ν / Bν = (f μ · Bν - Bμ · f ν) / (Bμ Bν)` has numerator
`(f μ - f ν) Bν + f ν (Bν - Bμ)`, bounded by `Kf |μ-ν| Bν + Mf λ |μ-ν|` (`Kf` the
Lipschitz constant of `f`, `Mf` a bound on `|f|`, using `|Bν - Bμ| = λ|μ-ν|`). Dividing
by `Bμ Bν ≥ 1` and using `Bν ≤ Bμ Bν` gives the estimate `(Kf + Mf λ) |μ - ν|`.
-/
private lemma LocallyLipschitzOnCompacts.div_affine_denom
    {f : ℝ → ℝ} (hf : LocallyLipschitzOnCompacts f)
    (lambda : ℝ) (hlambda_nonneg : 0 ≤ lambda) :
    LocallyLipschitzOnCompacts (fun μ => f μ / (1 + μ * lambda)) := by
  constructor
  intro a b ha hab
  obtain ⟨Kf, hKf, hKf_bound⟩ := hf.lipschitz_on_Icc a b ha hab
  obtain ⟨Mf, hMf, hMf_bound⟩ := hf.bounded_on_Icc a b ha hab
  refine ⟨Kf + Mf * lambda, by positivity, fun μ hμ ν hν => ?_⟩
  have hBμ_ge : (1 : ℝ) ≤ 1 + μ * lambda := by nlinarith [hμ.1]
  have hBν_ge : (1 : ℝ) ≤ 1 + ν * lambda := by nlinarith [hν.1]
  have hBμ_pos : (0 : ℝ) < 1 + μ * lambda := by linarith
  have hBν_pos : (0 : ℝ) < 1 + ν * lambda := by linarith
  have hnum : f μ * (1 + ν * lambda) - (1 + μ * lambda) * f ν =
      (f μ - f ν) * (1 + ν * lambda) + f ν * ((1 + ν * lambda) - (1 + μ * lambda)) := by ring
  have hdiv_eq : f μ / (1 + μ * lambda) - f ν / (1 + ν * lambda) =
      (f μ * (1 + ν * lambda) - (1 + μ * lambda) * f ν) / ((1 + μ * lambda) * (1 + ν * lambda)) :=
    div_sub_div (f μ) (f ν) hBμ_pos.ne' hBν_pos.ne'
  have hnum_bound : |f μ * (1 + ν * lambda) - (1 + μ * lambda) * f ν| ≤
      Kf * |μ - ν| * (1 + ν * lambda) + Mf * (lambda * |μ - ν|) := by
    rw [hnum]
    calc |(f μ - f ν) * (1 + ν * lambda) + f ν * ((1 + ν * lambda) - (1 + μ * lambda))|
        ≤ |(f μ - f ν) * (1 + ν * lambda)| + |f ν * ((1 + ν * lambda) - (1 + μ * lambda))| :=
          abs_add_le _ _
      _ = |f μ - f ν| * (1 + ν * lambda) + |f ν| * |(1 + ν * lambda) - (1 + μ * lambda)| := by
          rw [abs_mul, abs_mul, abs_of_pos hBν_pos]
      _ ≤ (Kf * |μ - ν|) * (1 + ν * lambda) + Mf * (lambda * |μ - ν|) := by
          have h1 : |f μ - f ν| * (1 + ν * lambda) ≤ (Kf * |μ - ν|) * (1 + ν * lambda) :=
            mul_le_mul_of_nonneg_right (hKf_bound μ hμ ν hν) hBν_pos.le
          have h2 : |f ν| * |(1 + ν * lambda) - (1 + μ * lambda)| ≤ Mf * (lambda * |μ - ν|) := by
            have heq : |(1 + ν * lambda) - (1 + μ * lambda)| = lambda * |μ - ν| := by
              rw [show (1 + ν * lambda) - (1 + μ * lambda) = lambda * (ν - μ) by ring, abs_mul,
                abs_of_nonneg hlambda_nonneg, abs_sub_comm]
            rw [heq]
            exact mul_le_mul_of_nonneg_right (hMf_bound ν hν)
              (mul_nonneg hlambda_nonneg (abs_nonneg _))
          linarith
  rw [Real.norm_eq_abs, hdiv_eq, abs_div, abs_of_pos (mul_pos hBμ_pos hBν_pos),
    div_le_iff₀ (mul_pos hBμ_pos hBν_pos)]
  have hle1 : Kf * |μ - ν| * (1 + ν * lambda) ≤
      Kf * |μ - ν| * ((1 + μ * lambda) * (1 + ν * lambda)) := by
    have : (1 + ν * lambda) * 1 ≤ (1 + ν * lambda) * (1 + μ * lambda) :=
      mul_le_mul_of_nonneg_left hBμ_ge (by linarith)
    nlinarith [mul_nonneg hKf (abs_nonneg (μ - ν))]
  have hle2 : Mf * (lambda * |μ - ν|) ≤
      (Mf * lambda) * |μ - ν| * ((1 + μ * lambda) * (1 + ν * lambda)) := by
    have hprod_ge : (1 : ℝ) ≤ (1 + μ * lambda) * (1 + ν * lambda) := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hMf hlambda_nonneg) (abs_nonneg (μ - ν))]
  nlinarith [hnum_bound, hle1, hle2]

/-- The constant path is trivially `LocallyLipschitzOnCompacts`, with Lipschitz constant `0`. -/
private lemma locallyLipschitzOnCompacts_const {E : Type*} [SeminormedAddCommGroup E] (c : E) :
    LocallyLipschitzOnCompacts (fun _ : ℝ => c) :=
  ⟨fun _ _ _ _ => ⟨0, le_refl 0, fun _ _ _ _ => by simp⟩⟩

/-- The difference of two `LocallyLipschitzOnCompacts` functions is `LocallyLipschitzOnCompacts`. -/
private lemma LocallyLipschitzOnCompacts.sub
    {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E} (hf : LocallyLipschitzOnCompacts f)
    (hg : LocallyLipschitzOnCompacts g) :
    LocallyLipschitzOnCompacts (fun μ => f μ - g μ) := by
  constructor
  intro a b ha hab
  obtain ⟨Kf, hKf, hKf_bound⟩ := hf.lipschitz_on_Icc a b ha hab
  obtain ⟨Kg, hKg, hKg_bound⟩ := hg.lipschitz_on_Icc a b ha hab
  refine ⟨Kf + Kg, add_nonneg hKf hKg, fun μ hμ ν hν => ?_⟩
  calc ‖(f μ - g μ) - (f ν - g ν)‖ = ‖(f μ - f ν) - (g μ - g ν)‖ := by rw [sub_sub_sub_comm]
    _ ≤ ‖f μ - f ν‖ + ‖g μ - g ν‖ := norm_sub_le _ _
    _ ≤ Kf * |μ - ν| + Kg * |μ - ν| := add_le_add (hKf_bound μ hμ ν hν) (hKg_bound μ hμ ν hν)
    _ = (Kf + Kg) * |μ - ν| := by ring

/-- Transport `LocallyLipschitzOnCompacts` along a pointwise equality valid on `[0, ∞)`. -/
private lemma LocallyLipschitzOnCompacts.congr
    {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E} (hf : LocallyLipschitzOnCompacts f)
    (h : ∀ μ, 0 ≤ μ → f μ = g μ) :
    LocallyLipschitzOnCompacts g := by
  constructor
  intro a b ha hab
  obtain ⟨K, hK, hKbound⟩ := hf.lipschitz_on_Icc a b ha hab
  refine ⟨K, hK, fun μ hμ ν hν => ?_⟩
  rw [← h μ (le_trans ha hμ.1), ← h ν (le_trans ha hν.1)]
  exact hKbound μ hμ ν hν

/-- Sum of two `LocallyLipschitzOnCompacts` functions is `LocallyLipschitzOnCompacts`. -/
private lemma LocallyLipschitzOnCompacts.add
    {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E} (hf : LocallyLipschitzOnCompacts f)
    (hg : LocallyLipschitzOnCompacts g) :
    LocallyLipschitzOnCompacts (fun μ => f μ + g μ) :=
  (hf.sub ((locallyLipschitzOnCompacts_const 0).sub hg)).congr fun μ _ => by simp

/--
If `X(μ) = -⟨w(μ), y(μ)⟩ / (1+μλ)` for `EuclideanSpace`-valued `LocallyLipschitzOnCompacts`
paths `w, y` and `λ ≥ 0`, then `X` is `LocallyLipschitzOnCompacts`. Combines
`inner_locallyLipschitzOnCompacts_real` (Lipschitz numerator) with `.div_affine_denom`
(division by `1 + μλ` preserves Lipschitz-on-compacts).
-/
private lemma inner_ones_kernel_locallyLipschitzOnCompacts_real
    {ι : Type*} [Fintype ι] {w y : ℝ → EuclideanSpace ℝ ι} {X : ℝ → ℝ} {lambda : ℝ}
    (hw_lip : LocallyLipschitzOnCompacts w) (hy_lip : LocallyLipschitzOnCompacts y)
    (hlambda_nonneg : 0 ≤ lambda)
    (h_eq : ∀ μ, 0 ≤ μ → X μ = (-inner ℝ (w μ) (y μ)) / (1 + μ * lambda)) :
    LocallyLipschitzOnCompacts X := by
  have hA_lip : LocallyLipschitzOnCompacts (fun μ => -inner ℝ (w μ) (y μ)) :=
    ((locallyLipschitzOnCompacts_const 0).sub
      (inner_locallyLipschitzOnCompacts_real hw_lip hy_lip)).congr fun μ _ => zero_sub _
  exact (hA_lip.div_affine_denom lambda hlambda_nonneg).congr fun μ hμ => (h_eq μ hμ).symm

/--
The LCP-orthogonality identity behind Lemma 4.12: for `zkerv ∈ ker(M)`, the dual value
`wv = M·zv + q(μ)` pairs with `zkerv` as `⟨wv, zkerv⟩ = (1+μλ)⟨𝟙, zkerv⟩`. Isolates the pure
LCP/inner-product algebra used to control the kernel component of a primal path, independent
of which path `zv` it comes from (in particular, independent of any range/kernel splitting
of `zv` itself).

Informal proof: `⟨wv,zkerv⟩ = ⟨Mzv,zkerv⟩ + ⟨q(μ),zkerv⟩ = ⟨zv,Mzkerv⟩ + ⟨q(μ),zkerv⟩
= 0 + ⟨q(μ),zkerv⟩` (`M` symmetric, `Mzkerv=0`), and `q(μ) = -μr + (1+μλ)𝟙` with `⟨r,zkerv⟩=0`
(since `r ∈ range(M) ⊥ ker(M)`, using `r = My` and `Mzkerv=0` again).
-/
private lemma inner_dual_kernel_eq
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hM_symm : M.IsSymm) (hr_mem_span : InMatrixSpan M r)
    (zv zkerv wv : EuclideanSpace ℝ ι)
    (hw_eq : wv = matVec M zv + parametricLcpQ r lambda μ)
    (hMzker : matVec M zkerv = 0) :
    inner ℝ wv zkerv = (1 + μ * lambda) * inner ℝ (euclideanOf fun _ => 1) zkerv := by
  rcases hr_mem_span with ⟨y, hy⟩
  rw [hw_eq]
  calc
    inner ℝ (matVec M zv + parametricLcpQ r lambda μ) zkerv
        = inner ℝ (matVec M zv) zkerv + inner ℝ (parametricLcpQ r lambda μ) zkerv := by
      rw [inner_add_left]
    _ = inner ℝ zv (matVec M zkerv) + inner ℝ (parametricLcpQ r lambda μ) zkerv := by
      rw [inner_matVec_comm_of_isSymm M hM_symm]
    _ = inner ℝ zv 0 + inner ℝ (parametricLcpQ r lambda μ) zkerv := by rw [hMzker]
    _ = inner ℝ (parametricLcpQ r lambda μ) zkerv := by simp
    _ = inner ℝ (-μ • r + (1 + μ * lambda) • euclideanOf (fun _ => 1)) zkerv := by
      have hq_eq : parametricLcpQ r lambda μ =
          -μ • r + (1 + μ * lambda) • euclideanOf (fun _ => (1 : ℝ)) := by
        ext i
        simp [parametricLcpQ, euclideanOf, smul_eq_mul]
        ring
      rw [hq_eq]
    _ = (-μ) * inner ℝ r zkerv + (1 + μ * lambda) * inner ℝ (euclideanOf (fun _ => 1)) zkerv := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    _ = (-μ) * 0 + (1 + μ * lambda) * inner ℝ (euclideanOf (fun _ => 1)) zkerv := by
      rw [← hy, ← inner_matVec_comm_of_isSymm M hM_symm y zkerv, hMzker, inner_zero_right]
    _ = (1 + μ * lambda) * inner ℝ (euclideanOf (fun _ => 1)) zkerv := by ring

/--
The range component `z_range(μ) = M†(M z(μ))` of a decomposed path is locally Lipschitz on
compacts whenever `M z` is, being the composition of a fixed continuous linear map
(`matVec Mdagger`) with a Lipschitz path.
-/
private lemma range_part_locallyLipschitz
    {ι : Type*} [Fintype ι]
    (M Mdagger : Matrix ι ι ℝ) (z : ℝ → EuclideanSpace ℝ ι)
    (hMz_lip : LocallyLipschitzOnCompacts (fun μ => matVec M (z μ))) :
    LocallyLipschitzOnCompacts (fun μ => matVec Mdagger (matVec M (z μ))) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap (matVecLM Mdagger)
  constructor
  intro a b ha hab
  rcases hMz_lip.lipschitz_on_Icc a b ha hab with ⟨K, hK_nonneg, hK_bound⟩
  refine ⟨‖L‖₊ * K, mul_nonneg (norm_nonneg _) hK_nonneg, fun μ hμ ν hν => ?_⟩
  calc
    ‖matVec Mdagger (matVec M (z μ)) - matVec Mdagger (matVec M (z ν))‖
        = ‖L (matVec M (z μ) - matVec M (z ν))‖ := by
      dsimp [L]; rw [← matVec_sub]; exact rfl
    _ ≤ ‖L‖ * ‖matVec M (z μ) - matVec M (z ν)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (K * |μ - ν|) := mul_le_mul_of_nonneg_left (hK_bound μ hμ ν hν) (norm_nonneg _)
    _ = (‖L‖ * K) * |μ - ν| := by ring

/-- For a coordinatewise-nonnegative vector, its Euclidean norm is bounded by its
`𝟙`-inner-product (i.e. the sum of its coordinates): `‖x‖ ≤ ⟨𝟙, x⟩` when `x ≥ 0`.
Follows from `∑ x_i² ≤ (∑ x_i)²` (`Finset.sum_sq_le_sq_sum_of_nonneg`) and monotonicity of `√`. -/
private lemma norm_le_inner_ones_of_nonneg {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι)
    (hx : Nonnegative x) : ‖x‖ ≤ inner ℝ (euclideanOf fun _ => 1) x := by
  have hx' : ∀ i, 0 ≤ x i := hx
  have h_inner_eq : inner ℝ (euclideanOf fun _ => (1 : ℝ)) x = ∑ i, x i := by
    simp [PiLp.inner_apply, euclideanOf]
  rw [h_inner_eq]
  have h_sum_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg (fun i _ => hx' i)
  rw [EuclideanSpace.norm_eq,
    show (∑ i, x i) = |∑ i, x i| from (abs_of_nonneg h_sum_nonneg).symm,
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, ‖x i‖ ^ 2 = ∑ i, (x i) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Real.norm_eq_abs, sq_abs]
    _ ≤ (∑ i, x i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hx' i)

/--
A coordinatewise-monotone path `z` whose `𝟙`-inner-product `μ ↦ ⟨𝟙, z μ⟩` is
`LocallyLipschitzOnCompacts` is itself `LocallyLipschitzOnCompacts`.

Informal proof: on `[a,b]`, monotonicity makes either `z ν - z μ ≥ 0` or `z μ - z ν ≥ 0`
(coordinatewise), so `norm_le_inner_ones_of_nonneg` bounds `‖z μ - z ν‖` by
`|⟨𝟙,z μ⟩ - ⟨𝟙,z ν⟩|`, which the scalar Lipschitz bound on `⟨𝟙,z·⟩` controls.
-/
private lemma locallyLipschitz_of_inner_ones_lipschitz_and_mono
    {ι : Type*} [Fintype ι] {z : ℝ → EuclideanSpace ℝ ι}
    (h_ones_lip : LocallyLipschitzOnCompacts (fun μ => inner ℝ (euclideanOf fun _ => 1) (z μ)))
    (h_mono : ∀ μ ν, 0 ≤ μ → μ ≤ ν → ∀ i, z μ i ≤ z ν i) :
    LocallyLipschitzOnCompacts z := by
  constructor
  intro a b ha hab
  obtain ⟨K, hK_nonneg, hK_bound⟩ := h_ones_lip.lipschitz_on_Icc a b ha hab
  refine ⟨K, hK_nonneg, fun μ hμ ν hν => ?_⟩
  by_cases hμν : μ ≤ ν
  · have hz_mono : ∀ i, z μ i ≤ z ν i := h_mono μ ν (le_trans ha hμ.1) hμν
    have hz_diff_nonneg : Nonnegative (z ν - z μ) := fun i => by
      have h := hz_mono i
      simp only [PiLp.sub_apply]
      linarith
    calc
      ‖z μ - z ν‖ = ‖z ν - z μ‖ := by rw [norm_sub_rev]
      _ ≤ inner ℝ (euclideanOf fun _ => 1) (z ν - z μ) :=
          norm_le_inner_ones_of_nonneg (z ν - z μ) hz_diff_nonneg
      _ = inner ℝ (euclideanOf fun _ => 1) (z ν) - inner ℝ (euclideanOf fun _ => 1) (z μ) := by
          rw [inner_sub_right]
      _ ≤ |inner ℝ (euclideanOf fun _ => 1) (z ν) - inner ℝ (euclideanOf fun _ => 1) (z μ)| :=
          le_abs_self _
      _ ≤ K * |ν - μ| := hK_bound ν hν μ hμ
      _ = K * |μ - ν| := by rw [abs_sub_comm]
  · have hνμ : ν ≤ μ := by linarith
    have hz_mono : ∀ i, z ν i ≤ z μ i := h_mono ν μ (le_trans ha hν.1) hνμ
    have hz_diff_nonneg : Nonnegative (z μ - z ν) := fun i => by
      have h := hz_mono i
      simp only [PiLp.sub_apply]
      linarith
    calc
      ‖z μ - z ν‖ ≤ inner ℝ (euclideanOf fun _ => 1) (z μ - z ν) :=
          norm_le_inner_ones_of_nonneg (z μ - z ν) hz_diff_nonneg
      _ = inner ℝ (euclideanOf fun _ => 1) (z μ) - inner ℝ (euclideanOf fun _ => 1) (z ν) := by
          rw [inner_sub_right]
      _ ≤ |inner ℝ (euclideanOf fun _ => 1) (z μ) - inner ℝ (euclideanOf fun _ => 1) (z ν)| :=
          le_abs_self _
      _ ≤ K * |μ - ν| := hK_bound μ hμ ν hν

/--
Lemma 4.12 of the Lasso blueprint. Orchestrates the reusable pieces above: decompose
`z = z_range + z_ker` via the Moore-Penrose pseudoinverse of `M` (`range_part_locallyLipschitz`
gives `z_range` is Lipschitz); use LCP-orthogonality (`inner_dual_kernel_eq`) together with
complementary slackness (`h_lcp`) to express `⟨𝟙,z_ker⟩` as a ratio of Lipschitz quantities
(`inner_ones_kernel_locallyLipschitzOnCompacts_real`); sum with `⟨𝟙,z_range⟩` (trivially
Lipschitz, via `locallyLipschitzOnCompacts_const` and `inner_locallyLipschitzOnCompacts_real`)
to get `⟨𝟙,z⟩` Lipschitz; then monotonicity turns that into `z` itself being Lipschitz
(`locallyLipschitz_of_inner_ones_lipschitz_and_mono`).

(Source: standard results on Moore-Penrose inverses and symmetric matrices, e.g.,
Meyer, "Matrix Analysis and Applied Linear Algebra" (2000), https://doi.org/10.1137/1.9780898717331)
-/
lemma locallyLipschitzOnCompacts_of_matVec_lipschitz
    {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z : ℝ → EuclideanSpace ℝ ι)
    (hM_psd : M.PosSemidef)
    (hr_mem_span : InMatrixSpan M r)
    (hlambda_nonneg : 0 ≤ lambda)
    (h_lcp : ∀ μ ≥ 0, isLCP M (parametricLcpQ r lambda μ) (z μ)
      (matVec M (z μ) + parametricLcpQ r lambda μ))
    -- Unlike the classical uniqueness-based argument (Cottle-Pang-Stone), this proof pins
    -- down `z` via monotonicity (`h_mono`) and complementary slackness instead: no LCP
    -- solution-uniqueness hypothesis is needed at all (contrast `parametric_lcp_lipschitz`,
    -- which takes one but only to satisfy the shape of the classical theorem it documents).
    (hMz_lip : LocallyLipschitzOnCompacts (fun μ => matVec M (z μ)))
    (hw_lip : LocallyLipschitzOnCompacts (fun μ => matVec M (z μ) + parametricLcpQ r lambda μ))
    (h_mono : ∀ μ ν, 0 ≤ μ → μ ≤ ν → ∀ i, z μ i ≤ z ν i) :
    LocallyLipschitzOnCompacts z := by
  -- Decompose z = z_range + z_ker via the Moore-Penrose pseudoinverse of M.
  obtain ⟨Mdagger, -, hInv⟩ := hM_psd.exists_posSemidef_mul_mul_eq_self
  set z_range : ℝ → EuclideanSpace ℝ ι := fun μ => matVec Mdagger (matVec M (z μ))
    with hz_range_def
  set z_ker : ℝ → EuclideanSpace ℝ ι := fun μ => z μ - z_range μ with hz_ker_def
  have hMz_ker : ∀ μ, matVec M (z_ker μ) = 0 := fun μ => by
    dsimp [z_ker, z_range]
    rw [matVec_sub, matVec_matVec_matVec_eq hInv (z μ), sub_self]
  have hz_range_lip : LocallyLipschitzOnCompacts z_range :=
    range_part_locallyLipschitz M Mdagger z hMz_lip
  set w : ℝ → EuclideanSpace ℝ ι := fun μ => matVec M (z μ) + parametricLcpQ r lambda μ
    with hw_def
  -- Lemma 4.12: the kernel component's `𝟙`-inner-product is Lipschitz on compacts, via the
  -- LCP-orthogonality identity `⟨w, z_ker⟩ = (1+μλ)⟨𝟙,z_ker⟩` and complementary slackness.
  have h_inner_ones_ker_eq (μ : ℝ) (hμ : 0 ≤ μ) :
      inner ℝ (euclideanOf fun _ => 1) (z_ker μ) =
        (-inner ℝ (w μ) (z_range μ)) / (1 + μ * lambda) := by
    have h_split : z μ = z_range μ + z_ker μ := by dsimp only [z_ker]; abel
    have h_ker := inner_dual_kernel_eq M r lambda μ hM_psd.isHermitian.isSymm hr_mem_span
      (z μ) (z_ker μ) (w μ) rfl (hMz_ker μ)
    have h_comp : inner ℝ (w μ) (z μ) = 0 := by
      rcases h_lcp μ hμ with ⟨-, -, -, h_comp⟩
      exact h_comp
    have h_sum : inner ℝ (w μ) (z μ) = inner ℝ (w μ) (z_range μ) + inner ℝ (w μ) (z_ker μ) := by
      rw [h_split]; exact inner_add_right _ _ _
    rw [h_sum, h_ker] at h_comp
    have hpos : (0 : ℝ) < 1 + μ * lambda := by nlinarith
    rw [eq_div_iff hpos.ne']
    linarith
  have h_inner_ones_ker_lip :
      LocallyLipschitzOnCompacts (fun μ => inner ℝ (euclideanOf fun _ => 1) (z_ker μ)) :=
    inner_ones_kernel_locallyLipschitzOnCompacts_real hw_lip hz_range_lip hlambda_nonneg
      h_inner_ones_ker_eq
  -- ⟨𝟙, z_range⟩ is Lipschitz since `z_range` is and the constant path `𝟙` trivially is.
  have h_inner_ones_range_lip :
      LocallyLipschitzOnCompacts (fun μ => inner ℝ (euclideanOf fun _ => 1) (z_range μ)) :=
    inner_locallyLipschitzOnCompacts_real (locallyLipschitzOnCompacts_const _) hz_range_lip
  -- ⟨𝟙, z⟩ = ⟨𝟙, z_range⟩ + ⟨𝟙, z_ker⟩ is Lipschitz as the sum of two Lipschitz functions.
  have h_inner_ones_lip :
      LocallyLipschitzOnCompacts (fun μ => inner ℝ (euclideanOf fun _ => 1) (z μ)) :=
    (h_inner_ones_range_lip.add h_inner_ones_ker_lip).congr fun μ _ => by
      simp only [hz_ker_def, inner_sub_right]; ring
  -- Monotonicity + Lipschitz `𝟙`-inner-product ⟹ `z` itself is Lipschitz on compacts.
  exact locallyLipschitz_of_inner_ones_lipschitz_and_mono h_inner_ones_lip h_mono

/--
The solution to a parametric LCP with linear parameter dependence is locally Lipschitz continuous,
under the standing assumptions `ProblemData` (PSD, `r` in the column span of `M`, `λ ≥ 0`) and
coordinatewise monotonicity of the selected solution path.

Informal Proof:
The solution map of an LCP with a P-matrix (positive definite) is single-valued and Lipschitz
continuous with respect to the right-hand side vector `q` (Cottle, Pang, & Stone, "The Linear
Complementarity Problem", Academic Press, 1992, Theorem 7.3.10), but `M` here is only PSD, so
that classical uniqueness-based route does not apply directly. Instead this proof pins down `z`
via monotonicity and complementary slackness: the range component `M†(Mz)` is Lipschitz via the
scaled-dual argument of `scaled_dual_lipschitz`, and the `𝟙`-inner-product of the kernel
component is controlled algebraically by the LCP-orthogonality identity (`inner_dual_kernel_eq`)
together with complementarity, without ever needing a second solution `z'` to coincide with `z`.
Monotonicity then converts the resulting Lipschitz bound on `⟨𝟙, z⟩` into one on `z` itself
(`locallyLipschitz_of_inner_ones_lipschitz_and_mono`).
See `locallyLipschitzOnCompacts_of_matVec_lipschitz` for the full argument.
-/
lemma parametric_lcp_lipschitz
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (z : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (h_lcp : ∀ μ ≥ 0, isLCP M (parametricLcpQ r lambda μ) (z μ)
      (matVec M (z μ) + parametricLcpQ r lambda μ))
    (h_mono : ∀ μ ν, 0 ≤ μ → μ ≤ ν → ∀ i, z μ i ≤ z ν i) :
    LocallyLipschitzOnCompacts z := by
  set w : ℝ → EuclideanSpace ℝ ι := fun μ => matVec M (z μ) + parametricLcpQ r lambda μ
  have hsol : ∀ μ : ℝ, 0 ≤ μ → isParametricLCP M r lambda μ (z μ) (w μ) := fun μ hμ =>
    ⟨add_comm _ _, (h_lcp μ hμ).2⟩
  -- The scaled dual is Lipschitz, hence so is `w`, and then `M z = w - q` with `q` affine.
  have hw_lip : LocallyLipschitzOnCompacts w :=
    locallyLipschitzOnCompacts_of_scaledDual_lipschitz lambda hdata.lambda_nonneg w
      (scaled_dual_lipschitz M r lambda z w hdata hsol)
  have hMz_lip : LocallyLipschitzOnCompacts (fun μ => matVec M (z μ)) :=
    (hw_lip.sub (parametricLcpQ_locallyLipschitzOnCompacts r lambda)).congr fun μ _ =>
      add_sub_cancel_right _ _
  exact locallyLipschitzOnCompacts_of_matVec_lipschitz M r lambda z hdata.psd hdata.r_mem_span
    hdata.lambda_nonneg h_lcp hMz_lip hw_lip h_mono

/--
Helper for Section 4.6, Eq. (4.14), Term 4, Part 2 (Derivative bound).

INFORMAL PROOF:
By `h_lipschitz`, the scaled primal path $z(\tau)=\tau x(\tau)$ has some
Lipschitz constant $K\geq 0$ on the compact interval $[0,s]$. At every point
where $z$ is differentiable, the norm of its derivative is at most $K$, by
passing the Lipschitz bound on difference quotients to the limit. At every
other point Mathlib defines `deriv z` to be zero. Thus $C=K+1$ is a strictly
positive bound at every point of $[0,s]$.

The local-Lipschitz hypothesis is essential: absolute continuity alone gives
an integrable derivative almost everywhere, but does not give a uniform bound
(for example, `t ↦ t^(3/4)` on `[0, 1]` is absolutely continuous and has an
unbounded derivative near zero).

This is the stronger regularity route needed by the current pointwise API for
Term 4, Part 2.  In the general absolutely-continuous setting of Theorem 3.2,
the source instead retains the positive/negative variation densities and only
integrates them in Eq. (4.15); that route does not require this lemma.

CITATION:
- `docs/Lasso.md`, Section 4.7, Lemma 4.12 (the monotone case supplies local
  Lipschitz regularity of the scaled primal path).
- `Mathlib/MeasureTheory/Function/AbsolutelyContinuous.lean` (Lipschitz implies
  absolute continuity, but not conversely).
- Federer, *Geometric Measure Theory*, Theorem 3.1.6 (derivatives of Lipschitz
  maps are bounded by the Lipschitz constant wherever they exist).
-/
lemma scaledPrimalPath_deriv_bound
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (s : ℝ) (hs : 0 < s) :
    ∃ C > 0, ∀ τ ∈ Set.Icc (0 : ℝ) s, ‖deriv (scaledPrimalPath x_lasso) τ‖ ≤ C := by
  exact h_lipschitz.exists_deriv_bound_on_Icc 0 s (le_refl _) hs

end Lasso
