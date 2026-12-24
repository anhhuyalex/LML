/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.WithLp

public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivPointwise
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivZeroOfEventuallyZero
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalIntegralDeriv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Positive-path estimate for the integrated trajectory (Section 4.6 of `docs/Lasso.md`)

For the positive diagonal linear network, this file compares the rescaled integrated trajectory
`zε(s)` with the scaled lasso path `z(s) = s x(s)` through the energy
`Δε(s) = ½ ⟨zε(s) - z(s), M (zε(s) - z(s))⟩` (`pathDelta`).

## Main results

* `positive_integrated_mirror_equation`: the mirror-flow identity for `zε` in rescaled time.
* `pos_delta_bound_1` … `pos_delta_bound_4`: the four terms of the derivative of `Δε`
  (Eq. (4.14)).
* `positive_delta_differential_inequality`: the differential inequality for `Δε`.
* `positive_path_delta_bound_full`, `positive_path_delta_bound`: Eq. (4.15) and its coarse form
  `Δε(s) ≤ C (z↓(s) + δ)` for small `ε`.

Model-free calculus and absolute-continuity helpers used here live in
`ForMathlib/Analysis/Calculus/DerivPointwise.lean` and
`ForMathlib/MeasureTheory/Function/AbsolutelyContinuousOnInterval.lean`.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]
set_option linter.unusedFintypeInType false

/--
Chain rule for `pathDelta`: differentiating the `M`-seminorm quadratic form
`Δ(σ) = (1/2) ‖zε(σ) - z(σ)‖_M^2` gives `⟨zε'(τ) - z'(τ), M(zε(τ) - z(τ))⟩`, using that
`M` is symmetric so the two cross terms of the product rule combine into a factor of `2`.

Informal proof: write `Δ = (1/2) * Q ∘ v` where `v = zε - z` and `Q(x) = ⟨x, Mx⟩`. The
product rule for the (bilinear) inner product gives
`(Q ∘ v)'(τ) = ⟨v(τ), M v'(τ)⟩ + ⟨v'(τ), M v(τ)⟩`. Since `M` is symmetric,
`⟨v(τ), M v'(τ)⟩ = ⟨M v(τ), v'(τ)⟩ = ⟨v'(τ), M v(τ)⟩` (using `inner_matVec_comm_of_isSymm`
and symmetry of the real inner product), so `(Q ∘ v)'(τ) = 2 ⟨v'(τ), M v(τ)⟩` and
`Δ'(τ) = ⟨v'(τ), M v(τ)⟩ = ⟨zε'(τ) - z'(τ), M(zε(τ) - z(τ))⟩`.
(Source: standard product rule for the symmetric bilinear form associated to a quadratic
form, e.g. https://en.wikipedia.org/wiki/Quadratic_form#Associated_symmetric_bilinear_form)
-/
lemma pathDelta_hasDerivAt
    (M : Matrix ι ι ℝ) (hM : M.IsSymm) (zε z : ℝ → EuclideanSpace ℝ ι)
    (Dε Dz : EuclideanSpace ℝ ι) (τ : ℝ)
    (hzε : HasDerivAt zε Dε τ) (hz : HasDerivAt z Dz τ) :
    HasDerivAt (fun σ => pathDelta M zε z σ)
      (inner ℝ (Dε - Dz) (matVec M (zε τ - z τ))) τ := by
  have hv : HasDerivAt (fun σ => zε σ - z σ) (Dε - Dz) τ := hzε.sub hz
  have hMv : HasDerivAt (fun σ => matVec M (zε σ - z σ)) (matVec M (Dε - Dz)) τ :=
    matVec_hasDerivAt M (fun σ => zε σ - z σ) (Dε - Dz) τ hv
  have h_symm : inner ℝ (zε τ - z τ) (matVec M (Dε - Dz)) =
      inner ℝ (Dε - Dz) (matVec M (zε τ - z τ)) := by
    rw [inner_matVec_comm_of_isSymm M hM (zε τ - z τ) (Dε - Dz), real_inner_comm]
  have hQ : HasDerivAt (fun σ => inner ℝ (zε σ - z σ) (matVec M (zε σ - z σ)))
      (2 * inner ℝ (Dε - Dz) (matVec M (zε τ - z τ))) τ := by
    have h := hv.inner ℝ hMv
    rw [h_symm] at h
    rwa [show (2 : ℝ) * inner ℝ (Dε - Dz) (matVec M (zε τ - z τ)) =
        inner ℝ (Dε - Dz) (matVec M (zε τ - z τ)) +
          inner ℝ (Dε - Dz) (matVec M (zε τ - z τ)) from by ring]
  have h_eq : (fun σ => pathDelta M zε z σ) =
      fun σ => (1 / 2 : ℝ) * inner ℝ (zε σ - z σ) (matVec M (zε σ - z σ)) := by
    funext σ; rfl
  rw [h_eq]
  have h_final := hQ.const_mul (1 / 2 : ℝ)
  rwa [show (1 / 2 : ℝ) * (2 * inner ℝ (Dε - Dz) (matVec M (zε τ - z τ))) =
      inner ℝ (Dε - Dz) (matVec M (zε τ - z τ)) by ring] at h_final

/--
By the Fundamental Theorem of Calculus (FTC), the entropy mirror map's gradient
integrates to the negated tilted loss gradient over time.

Informal proof reference: `docs/Lasso.md`, Section 4.2.
By `dln_is_mirror_flow`, `d/dt (1/4 log(x_i)) = - (M x - r + λ 1)_i`.
Integrating from `0` to `t` and applying coordinate-wise rescaling by `4 / log(1/ε)`
gives the integrated mirror equation. We provide this as a reusable API.
-/
lemma posRescaledMirrorVariable_sub_eq_integral
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (β : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε β u)
    (hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0) (hM : M.IsSymm) (s : ℝ)
    (hlog : Real.log (1 / ε) ≠ 0) :
    posRescaledMirrorVariable ε u s - posRescaledMirrorVariable ε u 0 =
      matVec M (posIntegratedTrajectoryRescaled ε u s) - s • r + (s * lambda) • ones := by
  -- Abbreviations for readability
  set t_s := posTimeFromRescaled ε s
  set x := posEffectiveParameter u
  set c := (4 : ℝ) / Real.log (1 / ε)
  -- Generalized FTC identity from the extracted lemma
  -- Relationship between posRescaledMirrorVariable and entropyMirrorGradient
  have h_mirror (τ : ℝ) : posRescaledMirrorVariable ε u τ =
      -c • entropyMirrorGradient (x (posTimeFromRescaled ε τ)) := by
    ext i
    simp [posRescaledMirrorVariable, entropyMirrorGradient, c, x, euclideanOf]
    ring
  -- Now compute the main equality
  calc
    posRescaledMirrorVariable ε u s - posRescaledMirrorVariable ε u 0
        = (-c • entropyMirrorGradient (x t_s)) -
          (-c • entropyMirrorGradient (x (posTimeFromRescaled ε 0))) := by
      rw [h_mirror s, h_mirror 0]
    _ = (-c • entropyMirrorGradient (x t_s)) - (-c • entropyMirrorGradient (x 0)) := by
      rw [show posTimeFromRescaled ε 0 = 0 by dsimp [posTimeFromRescaled]; ring]
    _ = -c • (entropyMirrorGradient (x t_s) - entropyMirrorGradient (x 0)) := by
      rw [← smul_sub]
    _ = -c • (t_s • r - (t_s * lambda) • ones - matVec M ((posIntegratedTrajectory u) t_s)) := by
      rw [entropyMirrorGradient_sub_eq M r lambda ε β u hu hu_pos hM t_s]
    _ = (-c • (t_s • r)) + (-c • (-((t_s * lambda) • ones))) +
        (-c • (-matVec M ((posIntegratedTrajectory u) t_s))) := by
      simp [smul_sub, add_assoc]
    _ = (-(c * t_s)) • r + (c * (t_s * lambda)) • ones +
        c • matVec M ((posIntegratedTrajectory u) t_s) := by
      simp [smul_smul, neg_smul]
    _ = -(c * t_s) • r + (c * t_s * lambda) • ones +
        c • matVec M ((posIntegratedTrajectory u) t_s) := by ring_nf
    _ = -s • r + (s * lambda) • ones + c • matVec M ((posIntegratedTrajectory u) t_s) := by
      rw [show c * t_s = s by
        dsimp [c, t_s, posTimeFromRescaled]; field_simp [hlog]]
    _ = -s • r + (s * lambda) • ones +
        matVec M (c • (posIntegratedTrajectory u) t_s) := by rw [matVec_smul_eq]
    _ = matVec M (posIntegratedTrajectoryRescaled ε u s) - s • r + (s * lambda) • ones := by
      rw [show posIntegratedTrajectoryRescaled ε u s = c • (posIntegratedTrajectory u) t_s from by
        dsimp [posIntegratedTrajectoryRescaled, c, t_s]]
      simp [sub_eq_add_neg]; abel

/--
Section 4.6, integrated mirror-flow identity in rescaled time.

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (4.13).  Integrate
`d wᵋ / ds = M xᵋ - r + λ 𝟙` from `0` to `s`, using the corrected rescaled
integrated trajectory API.
-/
theorem positive_integrated_mirror_equation
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda ε : ℝ)
    (β : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hu : posDlnGradientFlow M r lambda ε β u)
    (hu_pos : ∀ t i, posEffectiveParameter u t i ≠ 0) (hM : M.IsSymm) (s : ℝ)
    (hlog : Real.log (1 / ε) ≠ 0) :
    posRescaledMirrorVariable ε u s =
      posRescaledMirrorVariable ε u 0 - s • r +
        matVec M (posIntegratedTrajectoryRescaled ε u s) + (s * lambda) • ones := by
  rw [show posRescaledMirrorVariable ε u s = posRescaledMirrorVariable ε u 0 +
    (posRescaledMirrorVariable ε u s - posRescaledMirrorVariable ε u 0) by abel,
    posRescaledMirrorVariable_sub_eq_integral M r lambda ε β u hu hu_pos hM s hlog]
  abel

/--
Section 4.6, Eq. (4.14), Term 1.
Informal proof reference: `docs/Lasso.md`, Section 4.6.
Bounds the inner product of `x^\varepsilon` and `w^\varepsilon`.

**Proof Sketch**:
1. By the definition of the primal path, $\dot{z}^\varepsilon(s) = x^\varepsilon(s)$.
2. By the mirror mapping, the dual variable is
   $w^\varepsilon_i(s) = - \frac{1}{\log(1/\varepsilon)} \log(x^\varepsilon_i(s))$.
3. Therefore, $\langle \dot{z}^\varepsilon(s), w^\varepsilon(s) \rangle =$
   $\frac{1}{\log(1/\varepsilon)} \sum_{i} -x^\varepsilon_i(s) \log(x^\varepsilon_i(s))$.
4. The function $x \mapsto -x \log x$ is bounded on bounded intervals (and extends continuously to
   $0$ with value $0$).
5. Since $x^\varepsilon(s)$ is uniformly bounded on $s \in [0, s_{max}]$, the sum is bounded by a
   uniform constant $C > 0$.
6. Thus the term is $\leq C / \log(1/\varepsilon)$.
-/
-- Bounds the function f(t) = -t * log(t) for t ≥ 0.
-- For t = 0, f(0) = 0 ≤ 1. For t > 0, use log(1/t) ≤ 1/t - 1 to get -t log t ≤ 1 - t ≤ 1.
private lemma neg_mul_log_le_one (t : ℝ) (ht : 0 ≤ t) : -t * Real.log t ≤ 1 := by
  by_cases ht0 : t = 0
  · rw [ht0]; simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)
    rw [one_div, Real.log_inv] at hlog
    -- hlog : -Real.log t ≤ t⁻¹ - 1
    have h_mul : -t * Real.log t ≤ 1 - t := by
      calc
        -t * Real.log t = t * (-Real.log t) := by ring
        _ ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog (by linarith)
        _ = t * t⁻¹ - t := by ring
        _ = 1 - t := by field_simp [ht0]
    nlinarith

-- Helper: derivative of `posIntegratedTrajectoryRescaled` cancels the scaling factors,
-- yielding `posEffectiveParameter` as the derivative.
-- Uses the chain rule: derivative of `posIntegratedTrajectory` is `posEffectiveParameter`,
-- and `posTimeFromRescaled` scales time by `log(1/ε)/4` which cancels the outer factor `c`.
lemma posIntegratedTrajectoryRescaled_hasDerivAt
    (ε : ℝ) (u_eps : ℝ → EuclideanSpace ℝ ι) (τ : ℝ)
    (h_cont_u : Continuous u_eps)
    (h_log_ne_zero : Real.log (1 / ε) ≠ 0) :
    HasDerivAt (fun ρ => posIntegratedTrajectoryRescaled ε u_eps ρ)
      (posEffectiveParameter u_eps (posTimeFromRescaled ε τ)) τ := by
  set c := (4 : ℝ) / Real.log (1 / ε)
  set t_ετ := posTimeFromRescaled ε τ
  -- Projection `x ↦ x i` is continuous on `EuclideanSpace`
  have h_proj_cont (i : ι) : Continuous (fun (x : EuclideanSpace ℝ ι) => x i) :=
    (continuous_apply i).comp
      ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv.continuous)
  -- `coordinateSquare` is continuous
  have h_cont_coordSquare :
      Continuous (coordinateSquare : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    continuous_coordinateSquare
  -- FTC: derivative of `posIntegratedTrajectory` is `posEffectiveParameter`
  have h_z_deriv : HasDerivAt (posIntegratedTrajectory u_eps)
      (posEffectiveParameter u_eps t_ετ) t_ετ := by
    -- Work on `ι → ℝ` first using `hasDerivAt_pi`, then lift back to `EuclideanSpace`
    let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
    have h_pi : HasDerivAt
        (fun σ : ℝ => (fun i : ι =>
          ∫ v in (0:ℝ)..σ, posEffectiveParameter u_eps v i))
        (fun i : ι => posEffectiveParameter u_eps t_ετ i) t_ετ := by
      refine hasDerivAt_pi.mpr fun i => ?_
      have hcont_i : Continuous (fun v : ℝ => posEffectiveParameter u_eps v i) :=
        (h_proj_cont i).comp (h_cont_coordSquare.comp h_cont_u)
      exact intervalIntegral.integral_hasDerivAt_right
        (hcont_i.intervalIntegrable 0 t_ετ)
        (hcont_i.stronglyMeasurableAtFilter _ _)
        hcont_i.continuousAt
    exact e.symm.hasFDerivAt.comp_hasDerivAt t_ετ h_pi
  -- Derivative of `posTimeFromRescaled ε ρ = (ρ/4) * log(1/ε)`
  have h_time_deriv : HasDerivAt (fun ρ => posTimeFromRescaled ε ρ)
      (Real.log (1 / ε) / 4) τ := by
    dsimp [posTimeFromRescaled]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id τ).div_const 4).mul_const (Real.log (1 / ε))
  have h_smul : HasDerivAt
      (fun ρ => c • ((posIntegratedTrajectory u_eps) (posTimeFromRescaled ε ρ)))
      (c • ((Real.log (1 / ε) / 4) •
        posEffectiveParameter u_eps t_ετ)) τ :=
    (h_z_deriv.scomp τ h_time_deriv).const_smul c
  -- The scaling factors cancel: c * (log(1/ε)/4) = 1
  rw [show c • ((Real.log (1 / ε) / 4) • posEffectiveParameter u_eps t_ετ) =
      posEffectiveParameter u_eps t_ετ by
    rw [smul_smul]; dsimp [c]; field_simp [h_log_ne_zero]; simp] at h_smul
  simpa [posIntegratedTrajectoryRescaled, c, t_ετ] using h_smul

lemma pos_delta_bound_1
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        inner ℝ (deriv (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ) τ)
          (posRescaledMirrorVariable ε (u ε) τ)
        ≤ C / Real.log (1 / ε) := by
  set C := max 1 (Fintype.card ι : ℝ)
  refine ⟨C, lt_max_of_lt_left (by norm_num), fun s _hs => ?_⟩
  -- Restrict to ε ∈ (0, 1/2), where log(1/ε) > 0
  filter_upwards [by
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    exact ⟨1/2, by norm_num, fun _ hx => hx⟩] with ε hε
  rcases hε with ⟨hε_pos, hε_lt_half⟩
  have h_log_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos (one_lt_one_div hε_pos (by linarith : ε < 1))
  intro τ hτ
  rw [(posIntegratedTrajectoryRescaled_hasDerivAt ε (u ε) τ
    (hu ε hε_pos).cont_diff.continuous (ne_of_gt h_log_pos)).deriv]
  set x := posEffectiveParameter (u ε) (posTimeFromRescaled ε τ)
  have hx_nonneg : ∀ i, 0 ≤ x i :=
    posEffectiveParameter_nonnegative (u ε) (posTimeFromRescaled ε τ)
  -- Expand the inner product: ⟨x, w⟩ where w_i = -log(x_i)/log(1/ε)
  have h_inner_eq : inner ℝ x (posRescaledMirrorVariable ε (u ε) τ) =
      (1 / Real.log (1 / ε)) * (∑ i : ι, (-(x i) * Real.log (x i))) := by
    rw [PiLp.inner_apply]
    simp_rw [Real.inner_apply]
    calc
      ∑ i : ι, x i * (-Real.log (x i) / Real.log (1 / ε)) =
          ∑ i : ι, (-(x i) * Real.log (x i)) / Real.log (1 / ε) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ = (∑ i : ι, (-(x i) * Real.log (x i))) / Real.log (1 / ε) := by rw [Finset.sum_div]
      _ = (1 / Real.log (1 / ε)) * (∑ i : ι, (-(x i) * Real.log (x i))) := by ring
  rw [h_inner_eq]
  have h_sum_bound : (∑ i : ι, (-(x i) * Real.log (x i))) ≤ C := by
    calc
      (∑ i : ι, (-(x i) * Real.log (x i))) ≤ (∑ i : ι, (1 : ℝ)) :=
        Finset.sum_le_sum (fun i _ => neg_mul_log_le_one (x i) (hx_nonneg i))
      _ = (Fintype.card ι : ℝ) := by simp
      _ ≤ C := le_max_right _ _
  -- Final: divide by log(1/ε) > 0
  field_simp [h_log_pos.ne.symm]
  simpa [neg_mul] using h_sum_bound

/-- The scaled lasso path `z(μ) = μ x(μ)` solves the parametric LCP for every `μ ≥ 0`, with the
dual variable `M z(μ) - μ r + (1 + μ λ) 𝟙`. -/
private lemma isParametricLCP_scaledPrimalPath {M : Matrix ι ι ℝ} {r : EuclideanSpace ℝ ι}
    {lambda : ℝ} (hM : IsPositiveSemidefinite M) {x_lasso : ℝ → EuclideanSpace ℝ ι}
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) {μ : ℝ} (hμ : 0 ≤ μ) :
    isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ)
      (matVec M (scaledPrimalPath x_lasso μ) - μ • r + (1 + μ * lambda) • ones) := by
  have hq : matVec M (scaledPrimalPath x_lasso μ) - μ • r + (1 + μ * lambda) • ones =
      parametricLcpQ r lambda μ + matVec M (scaledPrimalPath x_lasso μ) := by
    ext i
    simp [parametricLcpQ, ones, euclideanOf]
    ring
  rcases hμ.eq_or_lt with rfl | hμ0
  · have hz : scaledPrimalPath x_lasso 0 = 0 := by simp [scaledPrimalPath]
    refine ⟨hq, fun i => ?_, fun i => ?_, ?_⟩ <;> simp [hz, ones, euclideanOf, matVec]
  · obtain ⟨v, hv⟩ := (pos_lasso_is_lcp M r lambda μ (x_lasso μ) hM).1 (hx_lasso μ hμ0)
    obtain ⟨h1, h2, h3, h4⟩ := isLCP_smul_isParametricLCP M r lambda μ hμ0.ne' hμ _ v hv
    have h1' : parametricLcpQ r lambda μ + matVec M (scaledPrimalPath x_lasso μ) = μ • v := h1.symm
    rw [hq, h1']
    exact ⟨h1, h2, h3, h4⟩

/--
Section 4.6, Eq. (4.14), Term 2.
Informal proof reference: `docs/Lasso.md`, Section 4.6.
Bounds the cross term $-<x^\varepsilon, w>$ by 0.

**Proof Sketch**:
1. We have $\dot{z}^\varepsilon(s) = x^\varepsilon(s)$. The primal flow $x^\varepsilon(s)$
   is defined as the square of the parameter $u(s)$, so $x^\varepsilon(s) \ge 0$ component-wise.
2. The dual variable $w(s) = M z(s) - s r + (1 + s \lambda) \mathbf{1}$ represents the dual slack
   of the target positive lasso path. By LCP conditions, $w(s) \ge 0$.
3. The inner product of two nonnegative vectors is nonnegative:
   $\langle x^\varepsilon(s), w(s) \rangle \ge 0$.
4. Taking the negative gives $-\langle \dot{z}^\varepsilon(s), w(s) \rangle \le 0$.
-/
lemma pos_delta_bound_2
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (s : ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hM_psd : IsPositiveSemidefinite M)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) :
    ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        - inner ℝ (deriv (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ) τ)
          (matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones)
        ≤ 0 := by
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε τ hτ
  rw [(posIntegratedTrajectoryRescaled_hasDerivAt ε (u ε) τ (hu ε hε.1).cont_diff.continuous
    (Real.log_pos (one_lt_one_div hε.1 hε.2)).ne').deriv, neg_nonpos]
  exact inner_nonneg_of_nonnegative (posEffectiveParameter_nonnegative _ _)
    (isParametricLCP_scaledPrimalPath hM_psd hx_lasso hτ.1).2.1

/--
Section 4.6, Eq. (4.14), Term 3.
Informal proof reference: `docs/Lasso.md`, Section 4.6.
Bounds the cross term $-<\dot{z}, w^\varepsilon>$ using trajectory variations.

**Proof Sketch**:
1. We analyze $-\langle \dot{z}(s), w^\varepsilon(s) \rangle$ by decomposing the target velocity
   $\dot{z}(s) = \dot{z}_+ - \dot{z}_-$.
2. For the positive part, we bound $w^\varepsilon_i(s)$ from below. Since $x^\varepsilon(s)$
   is uniformly bounded above by some $X$,
   $w^\varepsilon_i(s) \ge -\frac{\log X}{\log(1/\varepsilon)}$.
3. Thus, $-\langle \dot{z}_+(s), w^\varepsilon(s) \rangle \le
   \frac{C_1}{\log(1/\varepsilon)} \sum (\dot{z}_+)_i$,
   which contributes to the $\dot{z}^\uparrow$ bound.
4. For the negative part, we have $+\langle \dot{z}_-(s), w^\varepsilon(s) \rangle$. Although
   $w^\varepsilon_i(s)$ can be large positive when $x^\varepsilon_i \to 0$, we use the uniform
   trajectory bound to control this term, giving $C_2 \sum (\dot{z}_-)_i$.
5. Combining these bounds yields a uniform bound weighted by the absolute variations
   $\dot{z}^\uparrow$ and $\dot{z}^\downarrow$.
-/
-- Decompose -⟨x, y⟩ into positive and negative parts of x:
--   -⟨x, y⟩ = -(Σ_i max(0, x_i)·y_i) + (Σ_i max(0, -x_i)·y_i)
-- This uses the identity a = max(0,a) - max(0,-a) for each coordinate.
private lemma inner_decomp_pos_neg {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    -inner ℝ x y = -(∑ i, max 0 (x i) * y i) + (∑ i, max 0 (-(x i)) * y i) := by
  rw [PiLp.inner_apply]
  simp_rw [Real.inner_apply]
  have h_sum_eq : (∑ i : ι, x i * y i) =
      (∑ i : ι, max 0 (x i) * y i) - (∑ i : ι, max 0 (-(x i)) * y i) := by
    calc
      (∑ i : ι, x i * y i) = (∑ i : ι, (max 0 (x i) - max 0 (-(x i))) * y i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hpos : 0 ≤ x i
        · simp [max_eq_right hpos, max_eq_left (show -(x i) ≤ 0 by linarith)]
        · simp [max_eq_left (show x i ≤ 0 by linarith), max_eq_right (show 0 ≤ -(x i) by linarith)]
      _ = (∑ i : ι, (max 0 (x i) * y i - max 0 (-(x i)) * y i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      _ = (∑ i : ι, max 0 (x i) * y i) - (∑ i : ι, max 0 (-(x i)) * y i) := by
        rw [Finset.sum_sub_distrib]
  rw [h_sum_eq]
  ring

-- Extract uniform coordinate bound from `pos_trajectory_uniform_bound`:
-- for all sufficiently small ε, every coordinate of xᵋ(τ) is bounded above by some X > 0,
-- uniformly in τ ∈ [0, s].
private lemma uniform_trajectory_coordinate_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε)) :
    ∃ X > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0, ∀ τ ∈ Set.Icc (0 : ℝ) s,
      ∀ i, posEffectiveParameter (u ε) (posTimeFromRescaled ε τ) i ≤ X := by
  obtain ⟨C, ε₀, hCpos, hε₀pos, hbound⟩ :=
    pos_trajectory_uniform_bound M r lambda β u hdata hβ hu
  -- Shrink ε₀ to also be ≤ 1, so that log(1/ε) ≥ 0 for the rescaled time.
  set ε₁ := min ε₀ 1
  have hε₁pos : 0 < ε₁ := lt_min hε₀pos one_pos
  refine ⟨C, hCpos, fun s _hs => ?_⟩
  filter_upwards [show Set.Ioo (0 : ℝ) ε₁ ∈ 𝓝[>] (0 : ℝ) from by
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    exact ⟨ε₁, hε₁pos, fun _ hx => hx⟩] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_lt₁ : ε < ε₁ := hε.2
  have hε_le₀ : ε ≤ ε₀ := hε_lt₁.le.trans (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := hε_lt₁.le.trans (min_le_right _ _)
  intro τ hτ i
  set t := posTimeFromRescaled ε τ with ht_def
  have ht_nonneg : 0 ≤ t := by
    rw [ht_def, posTimeFromRescaled]
    exact mul_nonneg (div_nonneg hτ.1 (by norm_num))
      (Real.log_nonneg ((one_le_div hε_pos).mpr hε_le_one))
  have h_norm_bound : ‖posEffectiveParameter (u ε) t‖ ≤ C :=
    hbound ε hε_pos hε_le₀ t ht_nonneg
  have hx_nonneg : 0 ≤ posEffectiveParameter (u ε) t i :=
    posEffectiveParameter_nonnegative (u ε) t i
  have h_coord : posEffectiveParameter (u ε) t i ≤ C := by
    have h := (PiLp.norm_apply_le (posEffectiveParameter (u ε) t) i).trans h_norm_bound
    simpa [Real.norm_eq_abs, abs_of_nonneg hx_nonneg] using h
  simpa [ht_def]

omit [Fintype ι] in
-- Lower bound for the rescaled mirror variable wᵋ_i(τ) ≥ -C_low / log(1/ε).
-- Uses the uniform upper bound X on the effective parameter xᵋ_i ≤ X,
-- from which log(xᵋ_i) ≤ max(1, log X), so -log(xᵋ_i) ≥ -C_low.
private lemma rescaled_mirror_lower_bound
    (X : ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hX_ev : ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0, ∀ τ ∈ Set.Icc (0 : ℝ) s,
      ∀ i, posEffectiveParameter (u ε) (posTimeFromRescaled ε τ) i ≤ X)
    (hu_pos : ∀ ε > 0, ∀ t i, posEffectiveParameter (u ε) t i ≠ 0) :
    ∃ C_low > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0, ∀ τ ∈ Set.Icc (0 : ℝ) s,
      ∀ i, -C_low / Real.log (1 / ε) ≤ posRescaledMirrorVariable ε (u ε) τ i := by
  set C_low := max 1 (Real.log X)
  refine ⟨C_low, lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1), fun s hs => ?_⟩
  -- Intersect the uniform upper bound with ε ∈ (0,1) so that log(1/ε) > 0
  filter_upwards [hX_ev s hs, show Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) from by
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    exact ⟨1, by norm_num, fun _ hx => hx⟩] with ε hX hε_mem
  rcases hε_mem with ⟨hε_pos, hε_lt_one⟩
  intro τ hτ i
  set x_i := posEffectiveParameter (u ε) (posTimeFromRescaled ε τ) i
  have hx_pos : 0 < x_i := by
    have h_nonneg : 0 ≤ x_i := posEffectiveParameter_nonnegative (u ε) (posTimeFromRescaled ε τ) i
    have h_ne_zero : x_i ≠ 0 := hu_pos ε hε_pos (posTimeFromRescaled ε τ) i
    exact lt_of_le_of_ne h_nonneg h_ne_zero.symm
  have hx_le_X : x_i ≤ X := hX τ hτ i
  have h_neg_log : -C_low ≤ -Real.log x_i :=
    neg_le_neg ((Real.log_le_log hx_pos hx_le_X).trans (le_max_right _ _))
  dsimp [posRescaledMirrorVariable, euclideanOf, x_i]
  exact div_le_div_of_nonneg_right h_neg_log
    (le_of_lt (Real.log_pos (one_lt_one_div hε_pos hε_lt_one)))

-- Bundle the positive and negative parts of the inner-product bound.
-- Uses the lower bound w_i ≥ -C_low / log(1/ε) for the positive part
-- and the absolute bound |w_i| ≤ C_w*(1+τ) for the negative part.
private lemma mirror_pos_neg_bounds
    (zDot w : EuclideanSpace ℝ ι) (C_low C_w τ ε : ℝ)
    (hw_low : ∀ i, -C_low / Real.log (1 / ε) ≤ w i)
    (hw_abs : ∀ i, |w i| ≤ C_w * (1 + τ)) :
    (-(∑ i, max 0 (zDot i) * w i) ≤ (C_low / Real.log (1 / ε)) * (∑ i, max 0 (zDot i))) ∧
    ((∑ i, max 0 (-zDot i) * w i) ≤ C_w * (∑ i, (1 + τ) * max 0 (-zDot i))) := by
  constructor
  · calc
      -(∑ i, max 0 (zDot i) * w i) = ∑ i, (-(max 0 (zDot i)) * w i) := by
        simp
      _ ≤ ∑ i, (max 0 (zDot i) * (C_low / Real.log (1 / ε))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        by_cases hzDot : 0 ≤ zDot i
        · rw [max_eq_right hzDot]
          calc
            -(zDot i) * w i = zDot i * (-w i) := by ring
            _ ≤ zDot i * (C_low / Real.log (1 / ε)) :=
              mul_le_mul_of_nonneg_left
                (by simpa [neg_div] using neg_le_neg (hw_low i)) hzDot
        · simp [show zDot i ≤ 0 from by linarith]
      _ = (C_low / Real.log (1 / ε)) * (∑ i, max 0 (zDot i)) := by
        simp [Finset.mul_sum, mul_comm]
  · calc
      (∑ i, max 0 (-zDot i) * w i) ≤ (∑ i, max 0 (-zDot i) * (C_w * (1 + τ))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact mul_le_mul_of_nonneg_left ((abs_le.mp (hw_abs i)).2) (le_max_left _ _)
      _ = C_w * (∑ i, (1 + τ) * max 0 (-zDot i)) := by
        simp [Finset.mul_sum, mul_comm, mul_assoc]

private lemma le_log_one_div_of_le_exp_neg {ε M : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ Real.exp (-M)) :
    M ≤ Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]
  linarith [(Real.log_le_iff_le_exp hε_pos).2 hε_le]

/-- The rescaled mirror variable at time `0`: `𝟙 - wᵋ(0) = log β² / log (1 / ε)`. -/
private lemma posRescaledMirrorVariable_zero_eq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (ε : ℝ)
    (β : EuclideanSpace ℝ ι) (u : ℝ → EuclideanSpace ℝ ι)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (hβ : NonzeroCoordinates β)
    (hu : posDlnGradientFlow M r lambda ε β u) :
    ones - posRescaledMirrorVariable ε u 0 =
      ((Real.log (1 / ε))⁻¹ : ℝ) • euclideanOf (fun i => Real.log ((β i)^2)) := by
  have hlog : Real.log ε ≠ 0 := (Real.log_neg hε_pos hε_lt_one).ne
  ext i
  have hprod : Real.log (ε * (β i * β i)) = Real.log ε + Real.log (β i ^ 2) := by
    rw [← sq, Real.log_mul hε_pos.ne' (pow_ne_zero 2 (hβ i))]
  have h0 : posTimeFromRescaled ε 0 = 0 := by simp [posTimeFromRescaled]
  have hw : posRescaledMirrorVariable ε u 0 i =
      -Real.log (ε * (β i * β i)) / Real.log (1 / ε) := by
    simp only [posRescaledMirrorVariable, h0,
      posEffectiveParameter_zero_eq_smul_coordinateSquare M r lambda ε β u hu hε_pos.le]
    rfl
  simp only [PiLp.sub_apply, hw, hprod, one_div, Real.log_inv]
  simp only [ones, euclideanOf, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [Fintype ι] in
/-- The rescaled integrated trajectory starts at `0`. -/
private lemma posIntegratedTrajectoryRescaled_zero (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι) :
    posIntegratedTrajectoryRescaled ε u 0 = 0 := by
  ext i
  simp [posIntegratedTrajectoryRescaled, posIntegratedTrajectory, posTimeFromRescaled, euclideanOf]

/-- If the coordinates of `xᵋ` are at most `X` on `[0, τ]`, then the integrated trajectory
satisfies `‖zᵋ(τ)‖ ≤ d X τ`, where `d` is the dimension. -/
private lemma norm_posIntegratedTrajectoryRescaled_le {ε X τ : ℝ} {u : ℝ → EuclideanSpace ℝ ι}
    (hcont : Continuous u) (hlog : Real.log (1 / ε) ≠ 0) (hτ : 0 ≤ τ)
    (hX : ∀ σ ∈ Set.Icc 0 τ, ∀ i, posEffectiveParameter u (posTimeFromRescaled ε σ) i ≤ X) :
    ‖posIntegratedTrajectoryRescaled ε u τ‖ ≤ Fintype.card ι * X * τ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := Fintype.card ι * X)
    (fun σ _ => (posIntegratedTrajectoryRescaled_hasDerivAt ε u σ hcont hlog).hasDerivWithinAt)
    (fun σ hσ => ?_) τ ⟨hτ, le_rfl⟩
  · simpa [posIntegratedTrajectoryRescaled_zero] using h
  · refine (norm_le_sum_of_nonnegative _ (posEffectiveParameter_nonnegative _ _)).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ X fun i _ => hX σ ⟨hσ.1, hσ.2.le⟩ i

/-- Upper bound `|wᵋ_i(τ)| ≤ C (1 + τ)` for the rescaled mirror variable (Section 4.3 of
`docs/Lasso.md`). The integrated mirror equation `wᵋ(τ) = wᵋ(0) - τ r + M zᵋ(τ) + τ λ 𝟙` bounds
the norm of `wᵋ(τ)` by the norms of its terms: `wᵋ(0)` is bounded because
`𝟙 - wᵋ(0) = log β² / log (1 / ε)`, and `zᵋ(τ)` grows at most linearly. -/
private lemma rescaled_mirror_upper_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hM_symm : M.IsSymm) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (hu_pos : ∀ ε > 0, ∀ t i, posEffectiveParameter (u ε) t i ≠ 0)
    (X : ℝ) (hX_pos : 0 < X)
    (hX_ev : ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0, ∀ τ ∈ Set.Icc (0 : ℝ) s,
      ∀ i, posEffectiveParameter (u ε) (posTimeFromRescaled ε τ) i ≤ X) :
    ∃ C_w > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0, ∀ τ ∈ Set.Icc (0 : ℝ) s,
      ∀ i, |posRescaledMirrorVariable ε (u ε) τ i| ≤ C_w * (1 + τ) := by
  set v : EuclideanSpace ℝ ι := euclideanOf fun i => Real.log (β i ^ 2)
  set A := (matVecLM M).toContinuousLinearMap
  set a : ℝ := ‖(ones : EuclideanSpace ℝ ι)‖ + ‖v‖
  set b : ℝ := ‖r‖ + ‖A‖ * (Fintype.card ι * X) + |lambda| * ‖(ones : EuclideanSpace ℝ ι)‖
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  refine ⟨a + b + 1, by positivity, fun s hs => ?_⟩
  filter_upwards [hX_ev s hs, Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hX hε τ hτ i
  have hlog : 1 ≤ Real.log (1 / ε) := le_log_one_div_of_le_exp_neg hε.1 hε.2.le
  have hε1 : ε < 1 := hε.2.trans (by simp)
  have hw0 : ‖posRescaledMirrorVariable ε (u ε) 0‖ ≤ a := by
    have h := norm_sub_le ones (ones - posRescaledMirrorVariable ε (u ε) 0)
    rw [sub_sub_cancel, posRescaledMirrorVariable_zero_eq M r lambda ε β (u ε) hε.1 hε1 hβ
      (hu ε hε.1)] at h
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)] at h
    exact h.trans (add_le_add_right
      (mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hlog)) _)
  have hz : ‖matVec M (posIntegratedTrajectoryRescaled ε (u ε) τ)‖ ≤
      ‖A‖ * (Fintype.card ι * X * τ) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_posIntegratedTrajectoryRescaled_le (hu ε hε.1).cont_diff.continuous (by linarith) hτ.1
        fun σ hσ => hX σ ⟨hσ.1, hσ.2.trans hτ.2⟩) (norm_nonneg A))
  have h1 := norm_sub_le (posRescaledMirrorVariable ε (u ε) 0) (τ • r)
  have h2 := norm_add_le (posRescaledMirrorVariable ε (u ε) 0 - τ • r)
    (matVec M (posIntegratedTrajectoryRescaled ε (u ε) τ))
  have h3 := norm_add_le (posRescaledMirrorVariable ε (u ε) 0 - τ • r +
    matVec M (posIntegratedTrajectoryRescaled ε (u ε) τ)) ((τ * lambda) • ones)
  rw [← positive_integrated_mirror_equation M r lambda ε β (u ε) (hu ε hε.1) (hu_pos ε hε.1)
    hM_symm τ (by linarith)] at h3
  rw [norm_smul, Real.norm_of_nonneg hτ.1] at h1
  rw [norm_smul, norm_mul, Real.norm_of_nonneg hτ.1, Real.norm_eq_abs] at h3
  have hbτ : ‖A‖ * (Fintype.card ι * X * τ) + τ * ‖r‖ +
      τ * |lambda| * ‖(ones : EuclideanSpace ℝ ι)‖ = b * τ := by ring
  refine (PiLp.norm_apply_le (posRescaledMirrorVariable ε (u ε) τ) i).trans ?_
  linarith [mul_nonneg ha hτ.1, hτ.1]

-- For a ≤ c, b ≤ c, nonnegative x,y, and positive d:
-- (a/d)*x + b*y ≤ c * ((1/d)*x + y)
private lemma max_bound_algebra {a b c x y d : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd_pos : 0 < d) :
    (a / d) * x + b * y ≤ c * ((1 / d) * x + y) := by
  calc
    (a / d) * x + b * y ≤ (c / d) * x + c * y :=
      add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hd_pos.le) hx)
        (mul_le_mul_of_nonneg_right hb hy)
    _ = c * ((1 / d) * x + y) := by ring

-- Assemble the final inequality from the pos/neg bounds, monotonicity, and log positivity.
-- This is the purely algebraic final step of pos_delta_bound_3.
private lemma assemble_pos_delta_bound_3
    (zDot w : EuclideanSpace ℝ ι) (C_low C_w C τ ε : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hC_low : C_low ≤ C) (hC_w : C_w ≤ C)
    (h_bound_pos : -(∑ i, max 0 (zDot i) * w i) ≤
      (C_low / Real.log (1 / ε)) * (deriv (positiveZUpward x_lasso) τ))
    (h_bound_neg : (∑ i, max 0 (-zDot i) * w i) ≤ C_w * (deriv (positiveZDownward x_lasso) τ))
    (h_up_nonneg : 0 ≤ deriv (positiveZUpward x_lasso) τ)
    (h_down_nonneg : 0 ≤ deriv (positiveZDownward x_lasso) τ)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) :
    -inner ℝ zDot w ≤ C * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
      deriv (positiveZDownward x_lasso) τ) := by
  calc
    -inner ℝ zDot w = -(∑ i, max 0 (zDot i) * w i) + (∑ i, max 0 (-zDot i) * w i) :=
      inner_decomp_pos_neg zDot w
    _ ≤ (C_low / Real.log (1 / ε)) * (deriv (positiveZUpward x_lasso) τ) +
        C_w * (deriv (positiveZDownward x_lasso) τ) := by
      linarith [h_bound_pos, h_bound_neg]
    _ ≤ C * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
        deriv (positiveZDownward x_lasso) τ) :=
      max_bound_algebra hC_low hC_w
        h_up_nonneg
        h_down_nonneg
        (Real.log_pos (one_lt_one_div hε_pos hε_lt_one))

/-- The coordinates of the scaled lasso path are absolutely continuous. -/
private lemma absolutelyContinuousOnInterval_scaledPrimalPath_apply
    {x_lasso : ℝ → EuclideanSpace ℝ ι} {τ : ℝ} (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (i : ι) : AbsolutelyContinuousOnInterval (fun u => u * (x_lasso u).ofLp i) 0 τ :=
  absolutelyContinuousOnInterval_apply (h_regular.absolutelyContinuousOn_Icc 0 τ le_rfl hτ) i

private lemma max_zero_deriv_intervalIntegrable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (i : ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    IntervalIntegrable (fun u => max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      volume 0 τ :=
  intervalIntegrable_max_zero_deriv_of_ac
    (absolutelyContinuousOnInterval_scaledPrimalPath_apply hτ h_regular i)

private lemma max_zero_neg_deriv_intervalIntegrable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (i : ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    IntervalIntegrable (fun u => max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      volume 0 τ :=
  intervalIntegrable_max_zero_neg_deriv_of_ac
    (absolutelyContinuousOnInterval_scaledPrimalPath_apply hτ h_regular i)

/--
Derivative of a single `positiveZUpward` summand at a point where the underlying coordinate
derivative is locally constant near `τ`.  Factored out of the FTC step of `deriv_pos_z_identities`
so that it also gives plain a.e. differentiability of `positiveZUpward`
(`positiveZ_ae_differentiable`).
-/
private lemma positiveZUpward_summand_hasDerivAt
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ) (i : ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_const : ∃ ε > 0, ∀ t, |t - τ| < ε →
        deriv (fun u' => u' * (x_lasso u').ofLp i) t =
        deriv (fun u' => u' * (x_lasso u').ofLp i) τ) :
    HasDerivAt (fun μ => ∫ u in (0 : ℝ)..μ,
      max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      (max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) τ)) τ := by
  obtain ⟨ε, hε_pos, h_const⟩ := h_const
  refine hasDerivAt_intervalIntegral_of_eventuallyEq
    (h := fun _ => max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) τ))
    (max_zero_deriv_intervalIntegrable x_lasso i τ hτ h_regular) ?_ continuous_const
  filter_upwards [Metric.ball_mem_nhds τ hε_pos] with t ht
  rw [h_const t (Metric.mem_ball.mp ht)]

/-- Downward counterpart of `positiveZUpward_summand_hasDerivAt`. -/
private lemma positiveZDownward_summand_hasDerivAt
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ) (i : ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_const : ∃ ε > 0, ∀ t, |t - τ| < ε →
        deriv (fun u' => u' * (x_lasso u').ofLp i) t =
        deriv (fun u' => u' * (x_lasso u').ofLp i) τ) :
    HasDerivAt (fun μ => ∫ u in (0 : ℝ)..μ,
      (1 + u) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      ((1 + τ) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) τ)) τ := by
  obtain ⟨ε, hε_pos, h_const⟩ := h_const
  refine hasDerivAt_intervalIntegral_of_eventuallyEq
    (h := fun t => (1 + t) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) τ))
    ((max_zero_neg_deriv_intervalIntegrable x_lasso i τ hτ h_regular).continuousOn_mul
      (by fun_prop)) ?_ (by fun_prop)
  filter_upwards [Metric.ball_mem_nhds τ hε_pos] with t ht
  rw [h_const t (Metric.mem_ball.mp ht)]

-- Extract the FTC/monotonicity block: relates derivatives of positiveZUpward/positiveZDownward
-- to sums over coordinate derivatives, and establishes monotonicity of both functions.
-- Uses piecewise linearity of the Lasso path (Efron et al. 2004) and the Fundamental Theorem
-- of Calculus.
private lemma deriv_pos_z_identities
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_piecewise_deriv : ∀ (τ' : ℝ) (i' : ι), 0 ≤ τ' →
        DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ' →
        ∃ ε > 0, ∀ t, |t - τ'| < ε →
          deriv (fun u' => u' * (x_lasso u').ofLp i') t =
          deriv (fun u' => u' * (x_lasso u').ofLp i') τ')
    (h_path_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ) :
    deriv (positiveZUpward x_lasso) τ = ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) ∧
    deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
  -- Step 1 (componentwise identification):
  --   (deriv (scaledPrimalPath x_lasso) τ) i = deriv (fun u' => u' * x_lasso u' i) τ
  have h_component : ∀ i, (deriv (scaledPrimalPath x_lasso) τ) i =
      deriv (fun u' => u' * x_lasso u' i) τ := by
    intro i
    let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
    simpa [scaledPrimalPath, e, PiLp.smul_apply, smul_eq_mul] using
      ((hasDerivAt_pi.1 (e.hasFDerivAt.comp_hasDerivAt τ h_path_diff.hasDerivAt)) i).deriv.symm
  have h_ftc_up : ∀ i, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
      max 0 (deriv (fun u' => u' * x_lasso u' i) u)) τ =
      max 0 (deriv (fun u' => u' * x_lasso u' i) τ) := fun i =>
    (positiveZUpward_summand_hasDerivAt x_lasso τ hτ i h_regular
      (h_piecewise_deriv τ i hτ h_path_diff)).deriv
  have h_ftc_down : ∀ i, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
      (1 + u) * max 0 (-deriv (fun u' => u' * x_lasso u' i) u)) τ =
      (1 + τ) * max 0 (-deriv (fun u' => u' * x_lasso u' i) τ) := fun i =>
    (positiveZDownward_summand_hasDerivAt x_lasso τ hτ i h_regular
      (h_piecewise_deriv τ i hτ h_path_diff)).deriv
  -- Distribute `deriv` over the finite sums: each summand is differentiable at the regular
  -- point `τ`, so `deriv_fun_sum` applies.
  have h_deriv_sum : deriv (fun (μ : ℝ) => ∑ i : ι,
      ∫ u in (0 : ℝ)..μ, max 0 (deriv (fun u' => u' * x_lasso u' i) u)) τ =
      ∑ i : ι, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
        max 0 (deriv (fun u' => u' * x_lasso u' i) u)) τ :=
    deriv_fun_sum fun i _ =>
      (positiveZUpward_summand_hasDerivAt x_lasso τ hτ i h_regular
        (h_piecewise_deriv τ i hτ h_path_diff)).differentiableAt
  have h_deriv_sum_down : deriv (fun (μ : ℝ) => ∑ i : ι,
      ∫ u in (0 : ℝ)..μ, (1 + u) * max 0 (-deriv (fun u' => u' * x_lasso u' i) u)) τ =
      ∑ i : ι, deriv (fun (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
        (1 + u) * max 0 (-deriv (fun u' => u' * x_lasso u' i) u)) τ :=
    deriv_fun_sum fun i _ =>
      (positiveZDownward_summand_hasDerivAt x_lasso τ hτ i h_regular
        (h_piecewise_deriv τ i hτ h_path_diff)).differentiableAt
  -- Assemble the derivative identities
  have h_upward_eq : deriv (positiveZUpward x_lasso) τ =
      ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) := by
    simp only [funext (positiveZUpward_def x_lasso)]
    rw [h_deriv_sum]
    simp_rw [h_ftc_up, h_component]
  have h_downward_eq : deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
    simp only [funext (positiveZDownward_def x_lasso)]
    rw [h_deriv_sum_down]
    simp_rw [h_ftc_down, h_component]
  exact ⟨h_upward_eq, h_downward_eq⟩

/-! ### Monotone-case closed forms for `positiveZUpward`/`positiveZDownward`

Under the monotonicity hypothesis of Theorem 3.1 (`docs/Lasso.md`, Sec. 3.1), the scaled path
`z(μ) = μ x(μ)` is coordinatewise nondecreasing on `[0,∞)`. Combined with `z` being locally
Lipschitz (Lemma 4.12, `locallyLipschitzOnCompacts_of_matVec_lipschitz`), Lebesgue's monotone
differentiation theorem gives `deriv z_i ≥ 0` a.e., from which `positiveZDownward` vanishes
identically and `positiveZUpward` equals `⟨𝟙, z⟩` exactly. These closed forms give
a.e.-differentiability of `positiveZUpward`/`positiveZDownward` (and the derivative identities
`deriv_pos_z_identities` provides in general) *without* the
`ScaledPrimalPathLocallyAffineAtDifferentiable` structural hypothesis, which `docs/Lasso.md`'s
Theorem 3.1 never assumes (its only extra hypothesis over Theorem 3.2 is monotonicity). -/

omit [Fintype ι] in
/-- If a coordinate of the scaled primal path is monotone nondecreasing on `[0,∞)` and
differentiable at `τ > 0`, its derivative there is nonnegative.

Informal proof: extend the coordinate to a function on all of `ℝ` that is monotone globally
(constant below `0`); it agrees with the original on the neighborhood `(0,∞)` of `τ`, so the
derivative is unchanged, and `HasDerivAt.nonneg_of_monotone` applies. -/
private lemma deriv_scaledPrimalPath_coord_nonneg_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (i : ι) (τ : ℝ) (hτ : 0 < τ)
    (h_mono : ∀ μ ν, 0 ≤ μ → μ ≤ ν →
      (μ * (x_lasso μ).ofLp i) ≤ (ν * (x_lasso ν).ofLp i))
    (h_diff : DifferentiableAt ℝ (fun t => t * (x_lasso t).ofLp i) τ) :
    0 ≤ deriv (fun t => t * (x_lasso t).ofLp i) τ := by
  set g : ℝ → ℝ := fun t => t * (x_lasso t).ofLp i with hg_def
  set g_ext : ℝ → ℝ := fun t => if 0 ≤ t then g t else g 0 with hg_ext_def
  have hg_ext_mono : Monotone g_ext := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab
      simp only [hg_ext_def, ite_eq_left ha, ite_eq_left hb]
      exact h_mono a b ha hab
    · by_cases hb : 0 ≤ b
      · simp only [hg_ext_def, ite_eq_right ha, ite_eq_left hb]
        exact h_mono 0 b le_rfl hb
      · simp only [hg_ext_def, ite_eq_right ha, ite_eq_right hb]
        exact le_refl _
  have heq : g_ext =ᶠ[𝓝 τ] g := by
    filter_upwards [eventually_gt_nhds hτ] with t ht
    simp only [hg_ext_def, ite_eq_left ht.le]
  exact ((h_diff.hasDerivAt).congr_of_eventuallyEq heq).nonneg_of_monotone hg_ext_mono

/-- `positiveZDownward` vanishes identically on `[0, ∞)` when `z = scaledPrimalPath x_lasso`
is coordinatewise monotone nondecreasing there: the integrand `(1+u)·max 0 (-z_i'(u))`
vanishes a.e., since Lebesgue's monotone differentiation theorem gives `z_i' ≥ 0` a.e. -/
lemma positiveZDownward_eq_zero_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    positiveZDownward x_lasso μ = 0 := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [positiveZDownward]
  simp only [positiveZDownward_def]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have h_ac : AbsolutelyContinuousOnInterval (fun t => t * (x_lasso t).ofLp i) 0 μ := by
    rw [show (fun t : ℝ => t * (x_lasso t).ofLp i) =
        (fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘ scaledPrimalPath x_lasso from by
      funext t; simp [scaledPrimalPath, smul_eq_mul]]
    exact (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i)).comp_absolutelyContinuousOnInterval
      (h_regular.absolutelyContinuousOn_Icc 0 μ le_rfl hμ_pos.le)
  have h_ae_zero : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) μ →
      (1 + u) * max 0 (-deriv (fun t => t * (x_lasso t).ofLp i) u) = (0 : ℝ) := by
    rw [Set.uIoc_of_le hμ_pos.le]
    filter_upwards [h_ac.ae_differentiableAt] with u hdiff hu_mem
    rw [Set.uIcc_of_le hμ_pos.le] at hdiff
    have hu_deriv : 0 ≤ deriv (fun t => t * (x_lasso t).ofLp i) u :=
      deriv_scaledPrimalPath_coord_nonneg_of_monotone x_lasso i u hu_mem.1
        (fun a b ha hab => h_mono a b ha hab i) (hdiff ⟨hu_mem.1.le, hu_mem.2⟩)
    simp [max_eq_left (neg_nonpos.mpr hu_deriv)]
  rw [intervalIntegral.integral_congr_ae h_ae_zero, intervalIntegral.integral_zero]

/-- `positiveZUpward` equals `⟨𝟙, z⟩` on `[0, ∞)` when `z = scaledPrimalPath x_lasso` is
coordinatewise monotone nondecreasing there: the integrand `max 0 (z_i'(u))` equals `z_i'(u)`
a.e. (Lebesgue's monotone differentiation theorem), and FTC for the locally Lipschitz (hence
absolutely continuous) `z_i` gives `∫₀^μ z_i' = z_i(μ) - z_i(0) = z_i(μ)`. -/
lemma positiveZUpward_eq_sum_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    positiveZUpward x_lasso μ = ∑ i, (scaledPrimalPath x_lasso μ) i := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simp [positiveZUpward, scaledPrimalPath]
  simp only [positiveZUpward_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h_ac : AbsolutelyContinuousOnInterval (fun t => t * (x_lasso t).ofLp i) 0 μ := by
    rw [show (fun t : ℝ => t * (x_lasso t).ofLp i) =
        (fun x : EuclideanSpace ℝ ι => x.ofLp i) ∘ scaledPrimalPath x_lasso from by
      funext t; simp [scaledPrimalPath, smul_eq_mul]]
    exact (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i)).comp_absolutelyContinuousOnInterval
      (h_regular.absolutelyContinuousOn_Icc 0 μ le_rfl hμ_pos.le)
  have h_eq_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) μ →
      max 0 (deriv (fun t => t * (x_lasso t).ofLp i) u) =
        deriv (fun t => t * (x_lasso t).ofLp i) u := by
    rw [Set.uIoc_of_le hμ_pos.le]
    filter_upwards [h_ac.ae_differentiableAt] with u hdiff hu_mem
    rw [Set.uIcc_of_le hμ_pos.le] at hdiff
    have hu_deriv : 0 ≤ deriv (fun t => t * (x_lasso t).ofLp i) u :=
      deriv_scaledPrimalPath_coord_nonneg_of_monotone x_lasso i u hu_mem.1
        (fun a b ha hab => h_mono a b ha hab i) (hdiff ⟨hu_mem.1.le, hu_mem.2⟩)
    exact max_eq_right hu_deriv
  rw [intervalIntegral.integral_congr_ae h_eq_ae, h_ac.integral_deriv_eq_sub]
  simp [scaledPrimalPath, smul_eq_mul]

/--
Monotone-case analogue of `deriv_pos_z_identities`: the same derivative identities for
`positiveZUpward`/`positiveZDownward`, but derived from coordinatewise monotonicity of
`z = scaledPrimalPath x_lasso` on `[0,∞)` instead of the structural
`ScaledPrimalPathLocallyAffineAtDifferentiable` hypothesis (which `docs/Lasso.md`'s Theorem 3.1
never assumes — its only extra hypothesis over Theorem 3.2 is monotonicity, `docs/Lasso.md`
Sec. 3.1).

Informal proof: `positiveZDownward_eq_zero_of_monotone` and `positiveZUpward_eq_sum_of_monotone`
give the *closed forms* `positiveZDownward x_lasso ≡ 0` and `positiveZUpward x_lasso μ = ∑ i,
z_i μ` for all `μ ≥ 0`, i.e. as an equality of functions on `[0,∞)`, not merely a.e. Since `τ >
0`, both sides agree with these closed forms on the open neighbourhood `(0,∞)` of `τ`
(`Filter.EventuallyEq` on `𝓝 τ`), so `deriv (positiveZDownward x_lasso) τ = deriv (fun _ => 0)
τ = 0` and `deriv (positiveZUpward x_lasso) τ = deriv (fun μ => ∑ i, z_i μ) τ = ∑ i, deriv z_i
τ` (linearity of `deriv` over the finite sum, using `h_path_diff` to justify termwise
differentiation). Finally, `deriv_scaledPrimalPath_coord_nonneg_of_monotone` gives `deriv z_i τ
≥ 0` for each `i` (Lebesgue's monotone differentiation theorem via the two-sided extension
trick), so `max 0 (deriv z_i τ) = deriv z_i τ` and `max 0 (-deriv z_i τ) = 0`, matching the
target identities exactly. Citation: `docs/Lasso.md`, Sec. 3.1/4.7 (Lemma 4.12) and the
standard monotone differentiation theorem (Mathlib: `Monotone.ae_hasDerivAt`,
`Mathlib/Analysis/Calculus/Monotone.lean`).
-/
private lemma deriv_pos_z_identities_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 < τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_path_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ) :
    deriv (positiveZUpward x_lasso) τ = ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) ∧
    deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
  -- Chain rule: derivative of each coordinate of the scaled primal path.
  -- Use the continuous linear equivalence `e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ)`
  -- (which strips the `PiLp` wrapper) and `hasDerivAt_pi` to extract coordinates.
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
  have h_coord_hasDerivAt (i : ι) : HasDerivAt (fun t => (scaledPrimalPath x_lasso t) i)
      ((deriv (scaledPrimalPath x_lasso) τ) i) τ := by
    simpa [e] using (hasDerivAt_pi.1
      (e.hasFDerivAt.comp_hasDerivAt τ h_path_diff.hasDerivAt)) i
  have h_deriv_coord_eq (i : ι) : deriv (fun t => (scaledPrimalPath x_lasso t) i) τ =
      (deriv (scaledPrimalPath x_lasso) τ) i :=
    (h_coord_hasDerivAt i).deriv
  -- Relate the coordinate function `t * (x_lasso t).ofLp i` to `scaledPrimalPath t` at i
  have h_fn_eq (i : ι) : (fun t => t * (x_lasso t).ofLp i) =
      (fun t => (scaledPrimalPath x_lasso t) i) := by
    ext t; simp [scaledPrimalPath, smul_eq_mul]
  -- Nonnegativity of coordinate derivatives from coordinatewise monotonicity.
  -- Uses `deriv_scaledPrimalPath_coord_nonneg_of_monotone` and rewrites the result
  -- from `deriv (fun t => t * (x_lasso t).ofLp i) τ` to `(deriv (scaledPrimalPath x_lasso) τ) i`.
  have h_nonneg (i : ι) : 0 ≤ (deriv (scaledPrimalPath x_lasso) τ) i := by
    simpa [h_fn_eq i, h_deriv_coord_eq i] using
      deriv_scaledPrimalPath_coord_nonneg_of_monotone x_lasso i τ hτ
        (fun a b ha hab => h_mono a b ha hab i)
        (by rw [h_fn_eq i]; exact (h_coord_hasDerivAt i).differentiableAt)
  -- Closed forms on a neighborhood of τ (using that τ > 0, so (0,∞) is an open nhd of τ)
  -- These follow from `positiveZDownward_eq_zero_of_monotone` and
  -- `positiveZUpward_eq_sum_of_monotone` which are defined above.
  have h_down_closed_on_nhds : positiveZDownward x_lasso =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with μ hμ
    exact positiveZDownward_eq_zero_of_monotone x_lasso μ hμ.le h_regular h_mono
  have h_up_closed_on_nhds : positiveZUpward x_lasso =ᶠ[𝓝 τ]
      fun μ => ∑ i, (scaledPrimalPath x_lasso μ) i := by
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with μ hμ
    exact positiveZUpward_eq_sum_of_monotone x_lasso μ hμ.le h_regular h_mono
  -- Combine with nonnegativity to match the max expressions in the goal
  have h_up_final : deriv (positiveZUpward x_lasso) τ =
      ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) := by
    calc
      deriv (positiveZUpward x_lasso) τ = deriv (fun μ => ∑ i, (scaledPrimalPath x_lasso μ) i) τ :=
        h_up_closed_on_nhds.deriv_eq
      _ = ∑ i, (deriv (scaledPrimalPath x_lasso) τ) i := by
        simpa [Finset.sum_fn, h_deriv_coord_eq] using
          deriv_sum (fun i _ => (h_coord_hasDerivAt i).differentiableAt)
      _ = ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) := by
        simp [max_eq_right (h_nonneg _)]
  have h_down_final : deriv (positiveZDownward x_lasso) τ =
      ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)) := by
    simpa [max_eq_left (neg_nonpos.mpr (h_nonneg _)), deriv_const] using
      h_down_closed_on_nhds.deriv_eq
  exact ⟨h_up_final, h_down_final⟩

/--
Nonnegativity of the derivatives of `positiveZUpward` and `positiveZDownward`.
Exposed publicly (unlike `deriv_pos_z_identities`) so that clients bounding a
weighted combination `C1 / log(1/ε) + C3 * (1 / log(1/ε) * z_up' + z_down')` by a
single constant `max C1 C3` can discharge the nonnegativity side conditions of
`max_bound_algebra`-style arguments outside `Delta.lean` (e.g. in `Energy.lean`,
Section 4.6, Eq. (789)/(806)).

The proof does not distribute `deriv` over a sum at breakpoints. Instead it shows
that both integral functions are monotone on nonnegative time, then uses
`MonotoneOn.derivWithin_nonneg` at differentiability points and Mathlib's zero
convention at nondifferentiability points.
-/
lemma positiveZUpward_monotoneOn
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    MonotoneOn (positiveZUpward x_lasso) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [positiveZUpward_def]
  apply Finset.sum_le_sum
  intro i _
  let g := fun u : ℝ => max 0 (deriv (fun u' => u' * x_lasso u' i) u)
  have h0a : IntervalIntegrable g volume 0 a :=
    max_zero_deriv_intervalIntegrable x_lasso i a ha h_regular
  have h0b : IntervalIntegrable g volume 0 b :=
    max_zero_deriv_intervalIntegrable x_lasso i b hb h_regular
  have hab_int : IntervalIntegrable g volume a b := h0b.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
    exact Set.Icc_subset_Icc ha le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
  have hnonneg : 0 ≤ ∫ u in a..b, g u :=
    intervalIntegral.integral_nonneg_of_forall hab (fun u => le_max_left _ _)
  linarith

lemma positiveZDownward_monotoneOn
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    MonotoneOn (positiveZDownward x_lasso) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [positiveZDownward_def]
  apply Finset.sum_le_sum
  intro i _
  let g := fun u : ℝ => (1 + u) *
    max 0 (-deriv (fun u' => u' * x_lasso u' i) u)
  have h0a_neg := max_zero_neg_deriv_intervalIntegrable x_lasso i a ha h_regular
  have h0b_neg := max_zero_neg_deriv_intervalIntegrable x_lasso i b hb h_regular
  have h0a : IntervalIntegrable g volume 0 a := by
    dsimp [g]
    exact h0a_neg.continuousOn_mul (by fun_prop)
  have h0b : IntervalIntegrable g volume 0 b := by
    dsimp [g]
    exact h0b_neg.continuousOn_mul (by fun_prop)
  have hab_int : IntervalIntegrable g volume a b := h0b.mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le hb]
    exact Set.Icc_subset_Icc ha le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a hab_int
  have hnonneg : 0 ≤ ∫ u in a..b, g u := by
    apply intervalIntegral.integral_nonneg hab
    intro u hu
    have ha' : 0 ≤ a := ha
    exact mul_nonneg (by linarith [ha', hu.1]) (le_max_left _ _)
  linarith

lemma positiveZ_deriv_nonneg
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (τ : ℝ) (hτ : 0 ≤ τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    0 ≤ deriv (positiveZUpward x_lasso) τ ∧ 0 ≤ deriv (positiveZDownward x_lasso) τ := by
  have h_up_mono := positiveZUpward_monotoneOn x_lasso h_regular
  have h_down_mono := positiveZDownward_monotoneOn x_lasso h_regular
  constructor
  · by_cases hd : DifferentiableAt ℝ (positiveZUpward x_lasso) τ
    · have h := h_up_mono.derivWithin_nonneg (x := τ)
      rwa [hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ)] at h
    · simp [deriv_zero_of_not_differentiableAt hd]
  · by_cases hd : DifferentiableAt ℝ (positiveZDownward x_lasso) τ
    · have h := h_down_mono.derivWithin_nonneg (x := τ)
      rwa [hd.derivWithin (uniqueDiffOn_Ici 0 τ hτ)] at h
    · simp [deriv_zero_of_not_differentiableAt hd]

/-- The scaled primal path of the Lasso family vanishes near `μ = 0` (for `μ < 1 / max ‖r - λ𝟙‖∞ 1`
the LCP has the zero solution, by `lcp_eq_iff_of_small_mu`), so its derivative at `0` is `0`. -/
lemma deriv_scaledPrimalPath_zero_eq_zero
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (hM_psd : IsPositiveSemidefinite M)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ)) :
    deriv (scaledPrimalPath x_lasso) 0 = 0 := by
  let N : ℝ := ⨆ i, |r i - lambda|
  let denom : ℝ := max N (1 : ℝ)
  have h_denom_pos : 0 < denom := by
    dsimp [denom, N]
    exact lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1)
  have h_path_zero_near_zero : ∃ μ₀ > 0,
      ∀ μ ∈ Set.Icc (0 : ℝ) μ₀, scaledPrimalPath x_lasso μ = 0 := by
    refine ⟨(1 / denom) / 2, half_pos (div_pos (by norm_num) h_denom_pos), ?_⟩
    intro μ hμ
    rcases hμ with ⟨hμ_low, hμ_high⟩
    by_cases hμ_zero : μ = 0
    · subst hμ_zero; simp [scaledPrimalPath]
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_low (Ne.symm hμ_zero)
      have hx_min : IsPositiveLassoMinimizer M r lambda μ (x_lasso μ) := hx_lasso μ hμ_pos
      have hpos : 0 < 1 / denom := div_pos (by norm_num) h_denom_pos
      have hμ_small : μ < 1 / denom := by linarith
      have hx_zero : x_lasso μ = 0 := by
        rcases (pos_lasso_is_lcp M r lambda μ (x_lasso μ) hM_psd).mp hx_min with
          ⟨v, hv⟩
        exact ((lcp_eq_iff_of_small_mu M r lambda μ hM_psd
          hμ_pos hμ_small (x_lasso μ) v).mp hv).1
      dsimp [scaledPrimalPath]
      rw [hx_zero, smul_zero]
  rcases h_path_zero_near_zero with ⟨μ₀, hμ₀_pos, h_zero⟩
  -- Now prove deriv = 0 at 0
  have h_deriv_zero : deriv (scaledPrimalPath x_lasso) 0 = 0 := by
    by_cases hd : DifferentiableAt ℝ (scaledPrimalPath x_lasso) 0
    · have h_zero_right : ∀ᶠ t in 𝓝[>] 0, scaledPrimalPath x_lasso t = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hμ₀_pos] with t ht
        exact h_zero t ⟨ht.1.le, ht.2.le⟩
      have h_f0 : scaledPrimalPath x_lasso 0 = 0 := by
        simpa using h_zero 0 ⟨le_refl 0, hμ₀_pos.le⟩
      have h_slope_eq : (fun _ => (0 : EuclideanSpace ℝ ι)) =ᶠ[𝓝[>] 0]
          (fun t : ℝ => t⁻¹ • (scaledPrimalPath x_lasso (0 + t) -
            scaledPrimalPath x_lasso 0)) := by
        filter_upwards [h_zero_right] with t ht
        simp [ht, h_f0]
      have h_tendsto_zero : Tendsto
          (fun t : ℝ => t⁻¹ • (scaledPrimalPath x_lasso (0 + t) - scaledPrimalPath x_lasso 0))
          (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ ι)) :=
        Filter.Tendsto.congr' h_slope_eq
          (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ ι)))
      have h_tendsto_deriv := hd.hasDerivAt.tendsto_slope_zero_right
      exact tendsto_nhds_unique h_tendsto_deriv h_tendsto_zero
    · exact deriv_zero_of_not_differentiableAt hd
  exact h_deriv_zero

/-- **"Term 3" bound from the derivative alternative.** The bound behind `pos_delta_bound_3` and
`pos_delta_bound_3_of_monotone` holds as soon as, at every `τ ≥ 0`, either the derivative of the
scaled primal path vanishes or the derivative identities for the positive-part trajectories
`positiveZUpward`, `positiveZDownward` hold. The two public lemmas differ only in how they supply
this alternative. -/
private lemma pos_delta_bound_3_of_deriv_eq_zero_or_identities
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_cases : ∀ τ : ℝ, 0 ≤ τ → deriv (scaledPrimalPath x_lasso) τ = 0 ∨
      (deriv (positiveZUpward x_lasso) τ =
          ∑ i, max 0 ((deriv (scaledPrimalPath x_lasso) τ) i) ∧
        deriv (positiveZDownward x_lasso) τ =
          ∑ i, (1 + τ) * max 0 (-((deriv (scaledPrimalPath x_lasso) τ) i)))) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        - inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
            (posRescaledMirrorVariable ε (u ε) τ)
        ≤ C * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
          deriv (positiveZDownward x_lasso) τ) := by
  -- Coordinates of `xᵋ` are bounded, which bounds `wᵋ` from below by `-C_low / log (1 / ε)` and,
  -- through the integrated mirror equation, in absolute value by `C_w (1 + τ)`.
  have hu_pos : ∀ ε > 0, ∀ t i, posEffectiveParameter (u ε) t i ≠ 0 := fun ε hε =>
    posEffectiveParameter_ne_zero M r lambda ε β (u ε) (hu ε hε) hε hβ hdata.psd.symm
  obtain ⟨X, hX_pos, hX_ev⟩ := uniform_trajectory_coordinate_bound M r lambda β u hdata hβ hu
  obtain ⟨C_low, hC_low_pos, hW_low_ev⟩ := rescaled_mirror_lower_bound X u hX_ev hu_pos
  obtain ⟨C_w, _, hW_ev⟩ :=
    rescaled_mirror_upper_bound M r lambda β u hdata.psd.symm hβ hu hu_pos X hX_pos hX_ev
  have hC : 0 < max C_low C_w := lt_max_of_lt_left hC_low_pos
  refine ⟨max C_low C_w, hC, fun s hs => ?_⟩
  filter_upwards [hW_low_ev s hs, hW_ev s hs, Ioo_mem_nhdsGT one_pos] with ε hW_low hW hε τ hτ
  obtain ⟨h_up, h_down⟩ := positiveZ_deriv_nonneg x_lasso τ hτ.left h_regular
  rcases h_cases τ hτ.left with h_zero | ⟨h_upward_eq, h_downward_eq⟩
  · have hlog := Real.log_pos (one_lt_one_div hε.1 hε.2)
    rw [h_zero, inner_zero_left, neg_zero]
    positivity
  · obtain ⟨h_pos, h_neg⟩ := mirror_pos_neg_bounds _ _ C_low C_w τ ε (hW_low τ hτ) (hW τ hτ)
    rw [← h_upward_eq] at h_pos
    rw [← h_downward_eq] at h_neg
    exact assemble_pos_delta_bound_3 _ _ C_low C_w _ τ ε x_lasso (le_max_left _ _)
      (le_max_right _ _) h_pos h_neg h_up h_down hε.1 hε.2

lemma pos_delta_bound_3
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_piecewise_deriv : ∀ (τ' : ℝ) (i' : ι), 0 ≤ τ' →
        DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ' →
        ∃ ε > 0, ∀ t, |t - τ'| < ε →
          deriv (fun u' => u' * (x_lasso u').ofLp i') t =
          deriv (fun u' => u' * (x_lasso u').ofLp i') τ') :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        - inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
            (posRescaledMirrorVariable ε (u ε) τ)
        ≤ C * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
          deriv (positiveZDownward x_lasso) τ) :=
  pos_delta_bound_3_of_deriv_eq_zero_or_identities M r lambda β u hdata hβ hu x_lasso h_regular
    fun τ hτ => by
      by_cases h_path_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ
      · exact Or.inr (deriv_pos_z_identities x_lasso τ hτ h_regular h_piecewise_deriv h_path_diff)
      · exact Or.inl (deriv_zero_of_not_differentiableAt h_path_diff)

/--
Monotone-case analogue of `pos_delta_bound_3`: the same bound on
`-⟨deriv z τ, posRescaledMirrorVariable ε (u ε) τ⟩`, but with the piecewise-linearity
hypothesis `h_piecewise_deriv` (constructed from `ScaledPrimalPathLocallyAffineAtDifferentiable`
in the general case) replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso` on `[0,∞)`.

Informal proof: identical to `pos_delta_bound_3`'s proof (the uniform trajectory bound
(`uniform_trajectory_coordinate_bound`) and the lower/upper bounds on the rescaled mirror
variable (`rescaled_mirror_lower_bound`/`rescaled_mirror_upper_bound`) are unaffected by
monotonicity), except that the single internal step invoking `deriv_pos_z_identities` with
`h_piecewise_deriv` is replaced by `deriv_pos_z_identities_of_monotone` with `h_mono`. Citation:
`docs/Lasso.md`, Sec. 4.6, Eq. (789)/(806) (the "Term 3" bound of Eq. (4.14)) and Sec. 3.1/4.7
for the monotone specialization.
-/
lemma pos_delta_bound_3_of_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        - inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
            (posRescaledMirrorVariable ε (u ε) τ)
        ≤ C * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
          deriv (positiveZDownward x_lasso) τ) :=
  pos_delta_bound_3_of_deriv_eq_zero_or_identities M r lambda β u hdata hβ hu x_lasso h_regular
    fun τ hτ => by
      rcases hτ.eq_or_lt with rfl | hτ_pos
      · exact Or.inl (deriv_scaledPrimalPath_zero_eq_zero M r lambda hdata.psd x_lasso hx_lasso)
      · by_cases h_path_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ
        · exact Or.inr (deriv_pos_z_identities_of_monotone x_lasso τ hτ_pos h_regular h_mono
            h_path_diff)
        · exact Or.inl (deriv_zero_of_not_differentiableAt h_path_diff)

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
    (hM_psd : IsPositiveSemidefinite M)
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
  rcases exists_psd_range_inverse M hM_psd with ⟨Mdagger, hInv⟩
  set z_range : ℝ → EuclideanSpace ℝ ι := fun μ => matVec Mdagger (matVec M (z μ))
    with hz_range_def
  set z_ker : ℝ → EuclideanSpace ℝ ι := fun μ => z μ - z_range μ with hz_ker_def
  have hMz_ker : ∀ μ, matVec M (z_ker μ) = 0 := fun μ => by
    dsimp [z_ker, z_range]
    rw [matVec_sub, hInv.range_inverse (z μ), sub_self]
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
    have h_ker := inner_dual_kernel_eq M r lambda μ hM_psd.symm hr_mem_span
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

/-- Complementary slackness of the parametric LCP survives differentiation of the primal path:
`⟨z'(τ), w(τ)⟩ = 0` for every `τ ≥ 0`. In each coordinate `z_i w_i = 0` on `[0, ∞)`, and `w_i` is
continuous wherever `z` is differentiable, so `deriv_mul_zero_of_nonneg` applies. -/
lemma complementary_slackness_derivative
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (w : ℝ → EuclideanSpace ℝ ι)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ)) :
    ∀ τ : ℝ, 0 ≤ τ → inner ℝ (deriv (scaledPrimalPath x_lasso) τ) (w τ) = 0 := by
  intro τ hτ
  by_cases h_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ
  swap
  · rw [deriv_zero_of_not_differentiableAt h_diff, inner_zero_left]
  have h_coord : ∀ i, ∀ μ ≥ 0, scaledPrimalPath x_lasso μ i * w μ i = 0 := by
    intro i μ hμ
    obtain ⟨-, hw, hz, h0⟩ := hdual_selected μ hμ
    simp only [PiLp.inner_apply, Real.inner_apply] at h0
    rw [mul_comm]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j) (hz j)).1 h0 i
      (Finset.mem_univ i)
  have h_cont : ∀ i, ContinuousWithinAt (fun μ => w μ i) (Set.Ici 0) τ := by
    intro i
    have hq : Continuous fun μ => parametricLcpQ r lambda μ i := by
      simp only [parametricLcpQ, euclideanOf, WithLp.equiv_symm_apply]
      fun_prop
    have hMz : ContinuousAt (fun μ => matVec M (scaledPrimalPath x_lasso μ) i) τ :=
      ((continuous_euclidean_apply i).comp (continuous_matVec M)).continuousAt.comp
        h_diff.continuousAt
    exact (hq.continuousAt.add hMz).continuousWithinAt.congr
      (fun μ hμ => congrArg (· i) (hdual_selected μ hμ).1)
      (congrArg (· i) (hdual_selected τ hτ).1)
  simp only [PiLp.inner_apply, Real.inner_apply, deriv_piLp_apply h_diff]
  exact Finset.sum_eq_zero fun i _ => deriv_mul_zero_of_nonneg (h_cont i) (h_coord i) hτ

lemma pos_delta_bound_4_term1
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (hdata : ProblemData M r lambda) :
    ∀ τ ∈ Set.Ici (0 : ℝ),
      inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
        (matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones) ≤ 0 := by
  exact fun τ hτ => (complementary_slackness_derivative M r lambda x_lasso _
    (fun μ hμ => isParametricLCP_scaledPrimalPath hdata.psd hx_lasso hμ) τ hτ).le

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

private lemma posIntegratedTrajectoryRescaled_deriv_bound {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (ε : ℝ)
    (β : EuclideanSpace ℝ ι) (u_eps : ℝ → EuclideanSpace ℝ ι)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (h_log_pos : 0 < Real.log (1 / ε))
    (hu : posDlnGradientFlow M r lambda ε β u_eps)
    (C₁ : ℝ)
    (hbound : ∀ t, 0 ≤ t → ‖posEffectiveParameter u_eps t‖ ≤ C₁)
    (τ : ℝ) (hτ_low : 0 ≤ τ) :
    ‖(deriv (fun (ρ : ℝ) => posIntegratedTrajectoryRescaled ε u_eps ρ) τ :
      EuclideanSpace ℝ ι)‖ ≤ C₁ := by
  have h_cont_u : Continuous u_eps := hu.cont_diff.continuous
  rw [(posIntegratedTrajectoryRescaled_hasDerivAt ε u_eps τ h_cont_u (ne_of_gt h_log_pos)).deriv]
  have ht_nonneg : 0 ≤ posTimeFromRescaled ε τ := by
    rw [posTimeFromRescaled]
    have h_one_le_div : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_lt_one.le
    exact mul_nonneg (div_nonneg hτ_low (by norm_num)) (Real.log_nonneg h_one_le_div)
  exact hbound (posTimeFromRescaled ε τ) ht_nonneg

/--
Helper for Section 4.6, Eq. (4.14), Term 4, Part 3.

INFORMAL PROOF:
We must bound the inner product
$\langle \dot{z}^\varepsilon(\tau) - \dot{z}(\tau), \mathbf{1} - w^\varepsilon(0) \rangle$.
From the gradient flow initialization,
$w^\varepsilon_i(0) = -\frac{\log(\varepsilon \beta_i^2)}{\log(1/\varepsilon)}$
which is equal to $1 - \frac{\log \beta_i^2}{\log(1/\varepsilon)}$.
Thus, $\mathbf{1} - w^\varepsilon(0) = \frac{\log \beta^2}{\log(1/\varepsilon)}$,
which tends to $0$ uniformly as $\varepsilon \to 0$ with rate $O(1/\log(1/\varepsilon))$.
Since the derivatives $\dot{z}^\varepsilon(\tau)$ and $\dot{z}(\tau)$ are bounded uniformly
on $[0, s]$ (the latter by `scaledPrimalPath_deriv_bound`), their inner product with this
vanishing term is bounded by $O(1/\log(1/\varepsilon))$, which is eventually $\le \delta$
for sufficiently small $\varepsilon$.

CITATION:
`docs/Lasso.md`, Section 4.6 (Proof of Theorem 3.2).
-/
lemma pos_delta_bound_4_term2
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (s : ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_bounded : ∃ C > 0, ∀ τ ∈ Set.Icc (0 : ℝ) s, ‖deriv (scaledPrimalPath x_lasso) τ‖ ≤ C) :
    ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        ⟪(deriv (fun (ρ : ℝ) => posIntegratedTrajectoryRescaled ε (u ε) ρ) τ : EuclideanSpace ℝ ι) -
          (deriv (scaledPrimalPath x_lasso) τ : EuclideanSpace ℝ ι),
          ((ones : EuclideanSpace ℝ ι) - posRescaledMirrorVariable ε (u ε) 0)⟫_ℝ
        ≤ δ := by
  intro δ hδ
  obtain ⟨C₂, hC₂pos, hC₂⟩ := h_bounded
  obtain ⟨C₁, ε₀, hC₁pos, hε₀pos, hbound⟩ :=
    pos_trajectory_uniform_bound M r lambda β u hdata hβ hu
  set v : EuclideanSpace ℝ ι := euclideanOf fun i => Real.log (β i ^ 2)
  -- `ε` is so small that the trajectory bound holds and `(C₁ + C₂) ‖v‖ / δ ≤ log (1 / ε)`.
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hε₀pos one_pos)
    (Real.exp_pos (-((C₁ + C₂) * ‖v‖ / δ))))] with ε ⟨hε, hlt⟩ τ hτ
  obtain ⟨⟨hε₀, hε1⟩, hexp⟩ := (lt_min_iff.1 hlt).imp_left lt_min_iff.1
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
  have h1 := posIntegratedTrajectoryRescaled_deriv_bound M r lambda ε β (u ε) hε hε1 hlog
    (hu ε hε) C₁ (hbound ε hε hε₀.le) τ hτ.1
  have h2 := (div_le_iff₀ hδ).1 (le_log_one_div_of_le_exp_neg hε hexp.le)
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add h1 (hC₂ τ hτ))) (norm_nonneg _)).trans ?_)
  rw [posRescaledMirrorVariable_zero_eq M r lambda ε β (u ε) hε hε1 hβ (hu ε hε), norm_smul,
    norm_inv, Real.norm_of_nonneg hlog.le]
  calc (C₁ + C₂) * ((Real.log (1 / ε))⁻¹ * ‖v‖) = (C₁ + C₂) * ‖v‖ / Real.log (1 / ε) := by ring
    _ ≤ δ := (div_le_iff₀ hlog).2 (h2.trans_eq (mul_comm _ _))

/--
Section 4.6, Eq. (4.14), Term 4.
Informal proof reference: `docs/Lasso.md`, Section 4.6.
Bounds the remaining terms involving `w` and `1 - w^\varepsilon(0)`.

**Proof Sketch**:
1. The first term is $\langle \dot{z}(s), w(s) \rangle$. Since $\langle z(s), w(s) \rangle = 0$
   (complementarity of positive lasso) and paths are piecewise analytic, its derivative is almost
   everywhere 0, so $\langle \dot{z}(s), w(s) \rangle \le 0$ (or exactly 0).
2. The second term involves $\mathbf{1} - w^\varepsilon(0)$. By the initial condition of the
   gradient flow, $x^\varepsilon_i(0) = \varepsilon \beta_i^2$.
3. Thus, $w^\varepsilon_i(0) = -\frac{\log(\varepsilon \beta_i^2)}{\log(1/\varepsilon)}$
   $= 1 - \frac{\log \beta_i^2}{\log(1/\varepsilon)}$.
4. This means $\mathbf{1} - w^\varepsilon(0) = \frac{\log \beta^2}{\log(1/\varepsilon)}$,
   which tends to $0$ uniformly as $\varepsilon \to 0$.
5. Because the velocities $\dot{z}^\varepsilon$ and $\dot{z}$ are bounded on $[0, s_{max}]$, their
   inner product with this vanishing quantity is bounded by $O(1/\log(1/\varepsilon))$.
6. For any fixed $\delta > 0$, this $O(1/\log(1/\varepsilon))$ error is eventually
   smaller than $\delta$ for sufficiently small $\varepsilon$.
-/
lemma pos_delta_bound_4
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
          (matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones) +
        inner ℝ (deriv (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ) τ -
          deriv (scaledPrimalPath x_lasso) τ)
          (ones - posRescaledMirrorVariable ε (u ε) 0)
        ≤ δ := by
  intro δ hδ
  have h_bound := scaledPrimalPath_deriv_bound x_lasso h_lipschitz s hs
  have h2 := pos_delta_bound_4_term2 M r lambda β s u hdata hβ hu x_lasso h_bound δ hδ
  filter_upwards [h2] with ε hε
  intro τ hτ
  have h1 := pos_delta_bound_4_term1 M r lambda x_lasso hx_lasso hdata τ hτ.1
  have h2_eval := hε τ hτ
  linarith

/-- Explicit regularity of a selected positive-Lasso path: each coordinate of
the scaled path is locally affine at every nonnegative parameter where that
coordinate is differentiable.

This property holds for a particular piecewise-affine path produced by an
active-set/LARS selection. It does not follow merely from pointwise optimality
when the primal minimizer is nonunique: an arbitrary selection may move
nonlinearly inside the kernel of the positive-semidefinite matrix while keeping
the same dual certificate.

The domain includes `μ = 0`: by Lemma 4.10 of `docs/Lasso.md` (Sec. 4.5), the
parametric LCP solution is the trivial one, `z(μ) = 0`, for all `μ` in some
interval `[0, μ₀)`, so the scaled path is (constantly, hence affinely) regular
all the way down to the boundary parameter `0`, not just on the open ray.
-/
structure ScaledPrimalPathLocallyAffineAtDifferentiable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) : Prop where
  eventually_affine :
    ∀ i μ, 0 ≤ μ →
      DifferentiableAt ℝ (fun t => t * (x_lasso t).ofLp i) μ →
      ∃ a b, ∀ᶠ t in 𝓝 μ, t * (x_lasso t).ofLp i = a * t + b

omit [Fintype ι] in
/--
Local-affinity projection for a selected positive-Lasso regularization path.

INFORMAL PROOF:
The hypothesis `h_local_affine` says exactly that every differentiable coordinate
of the selected scaled path agrees with an affine function on a neighborhood of
each positive parameter. Applying its `eventually_affine` field proves the
conclusion directly.

This hypothesis is essential. For a singular PSD matrix, the primal solution of
the parametric LCP can be nonunique even though its dual solution is unique. For
example, with the two-by-two all-ones matrix, `r = (2,2)`, and `λ = 0`, every
nonnegative split of total mass `2μ - 1` solves the scaled LCP when `μ > 1/2`.
Choosing that split by a smooth non-affine weight gives a differentiable minimizer
selection which is not locally affine, while the dual path is identically zero.

References:
• Efron, Hastie, Johnstone & Tibshirani, "Least Angle Regression",
  Ann. Statist. 32 (2004), Thm. 1, https://doi.org/10.1214/009053604000000067
  (constructs a particular piecewise-linear LARS solution path).
• Tibshirani, "The Lasso Problem and Uniqueness" (2013),
  https://arxiv.org/abs/1206.0313 (distinguishes nonunique lasso minimizers from
  the particular continuous piecewise-linear path selected by the extended LARS
  algorithm).
• `docs/Lasso.md`, Sections 4.5--4.6, assumes an absolutely continuous selected
  primal path and proves piecewise regularity only for the unique dual path.
-/
lemma scaledPrimalPath_coord_affine_at_differentiable
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (i : ι) (μ : ℝ) (hμ : 0 ≤ μ)
    (h_diff : DifferentiableAt ℝ (fun u' => u' * (x_lasso u').ofLp i) μ) :
    ∃ a b, ∀ᶠ t in 𝓝 μ, t * (x_lasso t).ofLp i = a * t + b := by
  exact h_local_affine.eventually_affine i μ hμ h_diff

/--
INFORMAL PROOF:
Differentiability of the vector-valued scaled path `z(μ) = μx(μ)` implies
differentiability of each coordinate `z_i`.  By
`scaledPrimalPath_coord_affine_at_differentiable` the coordinate is locally
affine at that point, and `deriv_locally_constant_of_eventually_affine` turns
local affinity into local constancy of the derivative.

The `0 ≤ τ'` hypothesis matches the domain on which
`ScaledPrimalPathLocallyAffineAtDifferentiable` records regularity: the
nonnegative parameter domain used by the Lasso path (see the structure's
docstring for why `μ = 0` is included).
-/
lemma scaledPrimalPath_deriv_locally_constant
    {ι : Type*} [Fintype ι]
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (τ' : ℝ) (i' : ι) (hτ' : 0 ≤ τ')
    (h_diff : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ') :
    ∃ ε > 0, ∀ t, |t - τ'| < ε →
      deriv (fun u' => (scaledPrimalPath x_lasso u') i') t =
      deriv (fun u' => (scaledPrimalPath x_lasso u') i') τ' := by
  let e : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearEquiv
  have h_coord_diff : DifferentiableAt ℝ (fun u' => (scaledPrimalPath x_lasso u') i') τ' := by
    have h_hasDeriv : HasDerivAt (fun u' => e (scaledPrimalPath x_lasso u'))
        (e (deriv (scaledPrimalPath x_lasso) τ')) τ' :=
      e.hasFDerivAt.comp_hasDerivAt τ' h_diff.hasDerivAt
    exact ((hasDerivAt_pi.1 h_hasDeriv) i').differentiableAt
  have h_aff := scaledPrimalPath_coord_affine_at_differentiable
    x_lasso h_local_affine i' τ' hτ' h_coord_diff
  exact deriv_locally_constant_of_eventually_affine h_aff

lemma pos_delta_alg_ineq {C1 C3 δ : ℝ} {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {A B : ℝ} (hA_nonneg : 0 ≤ A) (hB_nonneg : 0 ≤ B) :
    C1 / Real.log (1 / ε) + 0 + C3 * (1 / Real.log (1 / ε) * A + B) + δ
    ≤ max C1 C3 * (1 / Real.log (1 / ε) * (1 + A) + B) + δ := by
  have h_log_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε_pos hε_lt)
  have hL_nonneg : 0 ≤ 1 / Real.log (1 / ε) := div_nonneg (by norm_num) h_log_pos.le
  set L := 1 / Real.log (1 / ε)
  set M := max C1 C3
  have hC1M : C1 ≤ M := le_max_left _ _
  have hC3M : C3 ≤ M := le_max_right _ _
  have hLA_nonneg : 0 ≤ L * A := mul_nonneg hL_nonneg hA_nonneg
  have h_sum : C1 * L + C3 * (L * A + B) ≤ M * (L * (1 + A) + B) := by
    have h1 : C1 * L ≤ M * L := mul_le_mul_of_nonneg_right hC1M hL_nonneg
    have h2 : C3 * (L * A) ≤ M * (L * A) := mul_le_mul_of_nonneg_right hC3M hLA_nonneg
    have h3 : C3 * B ≤ M * B := mul_le_mul_of_nonneg_right hC3M hB_nonneg
    nlinarith
  -- `h_sum` above is stated in the `set`-folded `L`/`M` notation.  `linarith` needs its atoms
  -- to match the goal syntactically: the goal's `C1 / Real.log (1/ε)` was never folded into
  -- `L` (it isn't syntactically `1 / Real.log (1/ε)`, so `set` could not rewrite it), so we
  -- unfold `L`/`M` in `h_sum` and separately turn the goal's division into `C1 * (1/Real.log
  -- (1/ε))` via `div_eq_mul_one_div` to line the two representations up before `linarith`.
  dsimp only [L, M] at h_sum ⊢
  rw [div_eq_mul_one_div C1]
  linarith

/--
Almost every point of `[0, s]` is a differentiability point of the scaled primal path,
obtained coordinate-by-coordinate from the scalar Mathlib fact
`AbsolutelyContinuousOnInterval.ae_differentiableAt` (which does not generalize to
vector-valued curves) via `LipschitzWith.comp_absolutelyContinuousOnInterval` and the
finite-coordinate characterization `differentiableAt_piLp` of differentiability on
`EuclideanSpace ℝ ι = PiLp 2 (fun _ => ℝ)`.
-/
lemma scaledPrimalPath_ae_differentiable
    {x_lasso : ℝ → EuclideanSpace ℝ ι} {s : ℝ} (hs : 0 < s)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 s → DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ := by
  have hs_nonneg : 0 ≤ s := le_of_lt hs
  have h_ac : AbsolutelyContinuousOnInterval (scaledPrimalPath x_lasso) 0 s :=
    h_regular.absolutelyContinuousOn_Icc 0 s le_rfl hs_nonneg
  have h_coord : ∀ i : ι, ∀ᵐ τ ∂volume, τ ∈ Set.Icc 0 s →
      DifferentiableAt ℝ (fun t => (scaledPrimalPath x_lasso t) i) τ := by
    intro i
    have h_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ ι => x i) :=
      LipschitzWith.of_dist_le_mul (fun x y => by
        simpa [dist_eq_norm] using PiLp.norm_apply_le (x - y) i)
    have h_ac_i : AbsolutelyContinuousOnInterval
        ((fun x : EuclideanSpace ℝ ι => x i) ∘ scaledPrimalPath x_lasso) 0 s :=
      h_lip.comp_absolutelyContinuousOnInterval h_ac
    have h := h_ac_i.ae_differentiableAt
    rwa [Set.uIcc_of_le hs_nonneg] at h
  have h_all : ∀ᵐ τ ∂volume, ∀ i : ι, τ ∈ Set.Icc 0 s →
      DifferentiableAt ℝ (fun t => (scaledPrimalPath x_lasso t) i) τ :=
    ae_all_iff.2 h_coord
  filter_upwards [h_all] with τ hτ hτ_mem
  exact (differentiableAt_piLp 2).2 (fun i => hτ i hτ_mem)

/--
Almost every point of `[0, s]` is a differentiability point of both
`positiveZUpward` and `positiveZDownward`.

Informal proof: combine a.e. differentiability of the scaled primal path
(`scaledPrimalPath_ae_differentiable`) with local affinity of its coordinates
(`scaledPrimalPath_deriv_locally_constant`) to get, for a.e. `τ`, that every
coordinate derivative of `x_lasso` is locally constant near `τ`; this makes each
summand of `positiveZUpward`/`positiveZDownward` an integral of a function that is
continuous (indeed locally constant) at `τ`, hence differentiable there by the
Fundamental Theorem of Calculus (`intervalIntegral.integral_hasDerivAt_right`,
via `positiveZUpward_summand_hasDerivAt` / `positiveZDownward_summand_hasDerivAt`),
and a finite sum of differentiable functions is differentiable
(`DifferentiableAt.fun_sum`). The single exceptional point `τ = 0`, where local
affinity is not assumed, is discarded for free since `{0}` is Lebesgue-null.
-/
lemma positiveZ_ae_differentiable
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ := by
  have h_path_diff_ae := scaledPrimalPath_ae_differentiable hs h_regular
  have h_ne_zero : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := by
    rw [ae_iff]
    have heq : {a : ℝ | ¬ a ≠ 0} = {0} := by ext a; simp
    rw [heq]
    exact Real.volume_singleton
  filter_upwards [h_path_diff_ae, h_ne_zero] with τ h_path_diff hτ_ne
  intro hτ_mem
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.left (Ne.symm hτ_ne)
  have h_path_diff_at : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ := h_path_diff hτ_mem
  have h_const : ∀ i, ∃ ε > 0, ∀ t, |t - τ| < ε →
      deriv (fun u' => u' * (x_lasso u').ofLp i) t =
      deriv (fun u' => u' * (x_lasso u').ofLp i) τ := fun i =>
    scaledPrimalPath_deriv_locally_constant x_lasso h_local_affine τ i hτ_pos.le h_path_diff_at
  refine ⟨?_, ?_⟩
  · simp only [funext (positiveZUpward_def _)]
    exact DifferentiableAt.fun_sum (fun i _ =>
      (positiveZUpward_summand_hasDerivAt x_lasso τ hτ_mem.left i h_regular
        (h_const i)).differentiableAt)
  · simp only [funext (positiveZDownward_def _)]
    exact DifferentiableAt.fun_sum (fun i _ =>
      (positiveZDownward_summand_hasDerivAt x_lasso τ hτ_mem.left i h_regular
        (h_const i)).differentiableAt)

/--
Monotone-case analogue of `positiveZ_ae_differentiable`: a.e. differentiability of
`positiveZUpward`/`positiveZDownward` on `[0,s]`, derived from coordinatewise monotonicity of
`z = scaledPrimalPath x_lasso` instead of `ScaledPrimalPathLocallyAffineAtDifferentiable`.

Informal proof: by the closed forms `positiveZDownward_eq_zero_of_monotone`
(`positiveZDownward x_lasso ≡ 0` on `[0,∞)`) and `positiveZUpward_eq_sum_of_monotone`
(`positiveZUpward x_lasso μ = ∑ i, z_i μ` on `[0,∞)`), both functions agree *everywhere* on
`(0,∞)` with, respectively, the constant `0` and the finite sum `∑ i, z_i`. Both of these are
differentiable at every `τ` where `z` itself is (the constant trivially; the finite sum by
linearity), and `z` is differentiable a.e. on `[0,s]` purely from `h_regular`
(`scaledPrimalPath_ae_differentiable`, needing no structural hypothesis at all). Excluding the
single point `τ = 0` (Lebesgue-null, as in `positiveZ_ae_differentiable`) so that the closed
forms' `(0,∞)`-agreement gives a genuine two-sided `EventuallyEq` at `τ`, transporting
differentiability along it gives the claim. Citation: `docs/Lasso.md`, Sec. 3.1/4.7 (Lemma
4.12); Mathlib's `Monotone.ae_hasDerivAt` for the underlying Lebesgue monotone-differentiation
fact used by the closed forms.
-/
lemma positiveZ_ae_differentiable_of_monotone
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ := by
  have h_path_diff_ae := scaledPrimalPath_ae_differentiable hs h_regular
  have h_ne_zero : ∀ᵐ τ ∂volume, τ ≠ (0 : ℝ) := by
    rw [ae_iff]
    have heq : {a : ℝ | ¬ a ≠ 0} = {0} := by ext a; simp
    rw [heq]
    exact Real.volume_singleton
  filter_upwards [h_path_diff_ae, h_ne_zero] with τ h_path_diff hτ_ne
  intro hτ_mem
  have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.left (Ne.symm hτ_ne)
  have h_path_diff_at : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ := h_path_diff hτ_mem
  have h_pos_mem : Set.Ioi (0 : ℝ) ∈ 𝓝 τ :=
    isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hτ_pos)
  have h_down_eq : positiveZDownward x_lasso =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
    filter_upwards [h_pos_mem] with μ hμ
    exact positiveZDownward_eq_zero_of_monotone x_lasso μ hμ.le h_regular h_mono
  have h_up_eq : positiveZUpward x_lasso =ᶠ[𝓝 τ]
      fun μ => ∑ i, (scaledPrimalPath x_lasso μ) i := by
    filter_upwards [h_pos_mem] with μ hμ
    exact positiveZUpward_eq_sum_of_monotone x_lasso μ hμ.le h_regular h_mono
  have h_down_diff : DifferentiableAt ℝ (positiveZDownward x_lasso) τ :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq h_down_eq
  have h_coord_diff (i : ι) : DifferentiableAt ℝ
      (fun μ => (scaledPrimalPath x_lasso μ) i) τ :=
    (differentiableAt_piLp 2).1 h_path_diff_at i
  have h_sum_diff : DifferentiableAt ℝ
      (fun μ => ∑ i ∈ Finset.univ, (scaledPrimalPath x_lasso μ) i) τ :=
    DifferentiableAt.fun_sum (fun i hi => h_coord_diff i)
  have h_up_diff : DifferentiableAt ℝ (positiveZUpward x_lasso) τ :=
    h_sum_diff.congr_of_eventuallyEq h_up_eq
  exact ⟨h_up_diff, h_down_diff⟩

/-- The derivative of `Δᵋ` as the sum of the four terms of Eq. (4.14). -/
private lemma deriv_pathDelta_eq {M : Matrix ι ι ℝ} {r β : EuclideanSpace ℝ ι} {lambda ε τ : ℝ}
    {u : ℝ → EuclideanSpace ℝ ι} {x_lasso : ℝ → EuclideanSpace ℝ ι} (hM : M.IsSymm)
    (hβ : NonzeroCoordinates β) (hu : posDlnGradientFlow M r lambda ε β u) (hε : ε ∈ Set.Ioo 0 1)
    (hz : DifferentiableAt ℝ (scaledPrimalPath x_lasso) τ) :
    deriv (fun σ => pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε u ρ)
        (scaledPrimalPath x_lasso) σ) τ =
      inner ℝ (deriv (fun ρ => posIntegratedTrajectoryRescaled ε u ρ) τ)
        (posRescaledMirrorVariable ε u τ) +
      -inner ℝ (deriv (fun ρ => posIntegratedTrajectoryRescaled ε u ρ) τ)
        (matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones) +
      -inner ℝ (deriv (scaledPrimalPath x_lasso) τ) (posRescaledMirrorVariable ε u τ) +
      (inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
        (matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones) +
       inner ℝ (deriv (fun ρ => posIntegratedTrajectoryRescaled ε u ρ) τ -
         deriv (scaledPrimalPath x_lasso) τ) (ones - posRescaledMirrorVariable ε u 0)) := by
  have hlog : Real.log (1 / ε) ≠ 0 := (Real.log_pos (one_lt_one_div hε.1 hε.2)).ne'
  have hzε := (posIntegratedTrajectoryRescaled_hasDerivAt ε u τ hu.cont_diff.continuous
    hlog).differentiableAt.hasDerivAt
  have hmirror := positive_integrated_mirror_equation M r lambda ε β u hu
    (posEffectiveParameter_ne_zero M r lambda ε β u hu hε.1 hβ hM) hM τ hlog
  have hM_diff : matVec M (posIntegratedTrajectoryRescaled ε u τ - scaledPrimalPath x_lasso τ) =
      (posRescaledMirrorVariable ε u τ -
        (matVec M (scaledPrimalPath x_lasso τ) - τ • r + (1 + τ * lambda) • ones)) +
      (ones - posRescaledMirrorVariable ε u 0) := by
    rw [matVec_sub, hmirror]
    module
  rw [(pathDelta_hasDerivAt M hM _ _ _ _ τ hzε hz.hasDerivAt).deriv, hM_diff]
  simp only [inner_add_right, inner_sub_right, inner_sub_left]
  ring

/--
**Derivative bound on `Δᵋ` from an upper bound on `-⟪z'(τ), mirror variable⟫`.** The a.e. bound
on `deriv Δᵋ` behind `positive_delta_complementarity_bound` and
`positive_delta_complementarity_bound_of_monotone`, with the
"Term 3" estimate `h3_bound` (the conclusion of `pos_delta_bound_3` or
`pos_delta_bound_3_of_monotone`) taken as a hypothesis.
-/
private lemma positive_delta_complementarity_bound_of_neg_inner_mirror_le
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h3_bound : ∃ C3 > 0, ∀ s : ℝ, 0 < s → ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        - inner ℝ (deriv (scaledPrimalPath x_lasso) τ)
            (posRescaledMirrorVariable ε (u ε) τ)
        ≤ C3 * (1 / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
          deriv (positiveZDownward x_lasso) τ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            pathDelta M
              (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ) τ
        ≤ C *
          (1 / Real.log (1 / ε) *
              (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  obtain ⟨C1, hC1, h1⟩ := pos_delta_bound_1 M r lambda β u hu
  obtain ⟨C3, hC3, h3⟩ := h3_bound
  refine ⟨max C1 C3, lt_max_of_lt_left hC1, fun s hs δ hδ => ?_⟩
  have h2 := pos_delta_bound_2 M r lambda β s u hdata.psd hu x_lasso hx_lasso
  have h4 := pos_delta_bound_4 M r lambda β s hs u hdata hβ hu x_lasso hx_lasso
    h_lipschitz δ hδ
  filter_upwards [h1 s hs, h2, h3 s hs, h4, Ioo_mem_nhdsGT one_pos] with ε h1ε h2ε h3ε h4ε hε
  filter_upwards [scaledPrimalPath_ae_differentiable hs h_regular] with τ h_diff hτ
  obtain ⟨hA, hB⟩ := positiveZ_deriv_nonneg x_lasso τ hτ.left h_regular
  rw [deriv_pathDelta_eq hdata.psd.symm hβ (hu ε hε.1) hε (h_diff hτ)]
  linarith [h1ε τ hτ, h2ε τ hτ, h3ε τ hτ, h4ε τ hτ,
    pos_delta_alg_ineq (C1 := C1) (C3 := C3) (δ := δ) hε.1 hε.2 hA hB]

/--
Section 4.6, Eq. (4.14): Bounding the derivative of `Δᵋ(s)`.

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (4.14).
By differentiating `Δᵋ` (using the chain rule for the `M`-seminorm), substituting
the parametric LCP equation and the integrated mirror equation, and bounding the
four complementarity-defect terms using the uniform trajectory bound, we establish
the core differential inequality for the error. We provide this as a reusable API
to encapsulate the almost-everywhere differentiability of the Lipschitz paths.
-/
lemma positive_delta_complementarity_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            pathDelta M
              (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ) τ
        ≤ C *
          (1 / Real.log (1 / ε) *
              (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  exact positive_delta_complementarity_bound_of_neg_inner_mirror_le M r lambda β u hdata hβ hu
    x_lasso hx_lasso
    (pos_delta_bound_3 M r lambda β u hdata hβ hu x_lasso h_regular
      fun τ' i' hτ' h_diff =>
        scaledPrimalPath_deriv_locally_constant x_lasso h_local_affine τ' i' hτ' h_diff)
    h_regular h_lipschitz

/--
Monotone-case analogue of `positive_delta_complementarity_bound`: the same a.e. bound on
`deriv Δᵋ`, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: identical to `positive_delta_complementarity_bound`'s proof, except that the
internal call to `pos_delta_bound_3` (needing `h_piecewise_deriv`, built from
`h_local_affine` via `scaledPrimalPath_deriv_locally_constant`) is replaced by
`pos_delta_bound_3_of_monotone` (needing only `h_mono` directly) — every other ingredient
(`pos_delta_bound_1`, `pos_delta_bound_4`, the algebraic assembly) is unaffected by
monotonicity. Citation: `docs/Lasso.md`, Sec. 4.6, Eq. (4.14), and Sec. 3.1/4.7 for the
monotone specialization.
-/
lemma positive_delta_complementarity_bound_of_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            pathDelta M
              (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ) τ
        ≤ C *
          (1 / Real.log (1 / ε) *
              (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  exact positive_delta_complementarity_bound_of_neg_inner_mirror_le M r lambda β u hdata hβ hu
    x_lasso hx_lasso
    (pos_delta_bound_3_of_monotone M r lambda β u hdata hβ hu x_lasso hx_lasso h_regular h_mono)
    h_regular h_lipschitz

/--
Section 4.6, differential inequality behind Eq. (4.15).

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (4.14).  Differentiate
`Δᵋ`, substitute the parametric LCP equation and the integrated mirror equation,
then bound the complementarity-defect terms using the uniform trajectory bound.
-/
theorem positive_delta_differential_inequality
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            pathDelta M
              (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ) τ
        ≤ C *
          (1 / Real.log (1 / ε) *
              (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ := by
  obtain ⟨C, hC, h⟩ := positive_delta_complementarity_bound M r lambda β u hdata hβ hu x_lasso
    hx_lasso h_local_affine h_regular h_lipschitz
  exact ⟨C, hC, h s hs⟩

/--
The path delta at `τ = 0` is `0`.
Informal proof: `pathDelta` is a semi-norm of the difference `zε(0) - z(0)`.
Both integrated trajectories evaluate to `0` at `0`.
-/
lemma pathDelta_zero (M : Matrix ι ι ℝ) (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι)
    (x_lasso : ℝ → EuclideanSpace ℝ ι) :
    pathDelta M
      (fun τ => posIntegratedTrajectoryRescaled ε u τ)
      (scaledPrimalPath x_lasso) 0 = 0 := by
  simp [pathDelta, matrixSeminormSq, posIntegratedTrajectoryRescaled_zero, scaledPrimalPath,
    matVec, euclideanOf]

/--
The bounding function quantities at `τ = 0` are `0`.
Informal proof: `positiveZUpward` and `positiveZDownward` are integrated quantities
starting from `0`, so they evaluate to `0` at `τ = 0`.
-/
lemma z_upward_downward_zero (x_lasso : ℝ → EuclideanSpace ℝ ι) :
    positiveZUpward x_lasso 0 = 0 ∧ positiveZDownward x_lasso 0 = 0 := by
  simp [positiveZUpward, positiveZDownward]

/--
Helper lemma: The path delta composition is absolutely continuous.

INFORMAL PROOF:
`pathDelta` is defined using inner products and norms of $z^\varepsilon(\tau)$ and $z(\tau)$.
Both $z^\varepsilon$ and $z$ are absolutely continuous on the compact interval $[0, s]$
(the former by properties of gradient flow, the latter by LCP regularity).
Since products and linear combinations of absolutely continuous functions on a compact
interval are absolutely continuous, the composition `pathDelta` is absolutely continuous.

More precisely: `zε = posIntegratedTrajectoryRescaled ε u_ε` is in fact `C¹` everywhere —
its derivative exists at every real `τ` (`posIntegratedTrajectoryRescaled_hasDerivAt`) and is
continuous in `τ` (a composition of the continuous `u_ε`, the continuous affine
reparametrization `posTimeFromRescaled ε`, and the continuous `coordinateSquare`) — so it is
absolutely continuous on `[0, s]` by `ContDiffOn.absolutelyContinuousOnInterval`. `z =
scaledPrimalPath x_lasso` is absolutely continuous on `[0, s]` by `h_regular`. The map `matVec M`
is linear, hence Lipschitz, and the inner product of two absolutely continuous curves is absolutely
continuous (`absolutelyContinuousOnInterval_inner`).

CITATION:
`docs/Lasso.md`, Section 4.6 (differential inequality integration).
-/
lemma pathDelta_ac {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (ε : ℝ)
    (u_ε : ℝ → EuclideanSpace ℝ ι) (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 ≤ s)
    (h_cont_u : Continuous u_ε) (h_log_ne : Real.log (1 / ε) ≠ 0)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    AbsolutelyContinuousOnInterval
      (fun τ ↦ pathDelta M (fun ρ ↦ posIntegratedTrajectoryRescaled ε u_ε ρ)
        (scaledPrimalPath x_lasso) τ) 0 s := by
  have h_deriv : ∀ τ, HasDerivAt (fun ρ => posIntegratedTrajectoryRescaled ε u_ε ρ)
      (posEffectiveParameter u_ε (posTimeFromRescaled ε τ)) τ :=
    fun τ => posIntegratedTrajectoryRescaled_hasDerivAt ε u_ε τ h_cont_u h_log_ne
  have h_cont_time : Continuous (posTimeFromRescaled ε) := by
    simp only [funext (posTimeFromRescaled_def _)]
    fun_prop
  have h_C1 : ContDiff ℝ 1 (fun ρ => posIntegratedTrajectoryRescaled ε u_ε ρ) := by
    refine contDiff_one_iff_deriv.2 ⟨fun τ => (h_deriv τ).differentiableAt, ?_⟩
    rw [funext fun τ => (h_deriv τ).deriv]
    exact continuous_coordinateSquare.comp (h_cont_u.comp h_cont_time)
  have h_diff : AbsolutelyContinuousOnInterval
      (fun τ => posIntegratedTrajectoryRescaled ε u_ε τ - scaledPrimalPath x_lasso τ) 0 s :=
    h_C1.contDiffOn.absolutelyContinuousOnInterval.sub
      (h_regular.absolutelyContinuousOn_Icc 0 s le_rfl hs)
  have h_lip : LipschitzWith ‖(matVecLM M).toContinuousLinearMap‖₊ (matVec M) :=
    (matVecLM M).toContinuousLinearMap.lipschitzWith
  exact (absolutelyContinuousOnInterval_inner h_diff
    (h_lip.comp_absolutelyContinuousOnInterval h_diff)).const_mul (1 / 2)

/--
`positiveZUpward x_lasso` is absolutely continuous on `[0, s]`.

Informal proof: `positiveZUpward x_lasso μ = ∑ i, ∫ u in 0..μ, max 0 (deriv f_i u)`, where
`f_i u = u * x_lasso(u) i`. Each summand is the interval integral (from a fixed lower endpoint)
of the `L¹` function `max 0 (deriv f_i)` (integrable by `max_zero_deriv_intervalIntegrable`,
itself a consequence of the 1-Lipschitz coordinate projection applied to `h_regular`), hence
absolutely continuous by the FTC-type lemma
`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`. Summing finitely many
absolutely continuous functions (`absolutelyContinuousOnInterval_sum`) gives the claim.

CITATION: `docs/Lasso.md`, Section 4.6.
-/
lemma positiveZUpward_ac {ι : Type*} [Fintype ι]
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 ≤ s)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    AbsolutelyContinuousOnInterval (positiveZUpward x_lasso) 0 s := by
  simp only [funext (positiveZUpward_def _)]
  apply absolutelyContinuousOnInterval_sum Finset.univ
    (fun i (μ : ℝ) => ∫ u in (0 : ℝ)..μ, max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u))
  intro i _
  have h_int : IntervalIntegrable
      (fun u => max 0 (deriv (fun u' => u' * (x_lasso u').ofLp i) u)) volume 0 s :=
    max_zero_deriv_intervalIntegrable x_lasso i s hs h_regular
  exact h_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc

/--
`positiveZDownward x_lasso` is absolutely continuous on `[0, s]`.

Informal proof: same shape as `positiveZUpward_ac`, using
`max_zero_neg_deriv_intervalIntegrable` for the integrability of the summand
`(1+u) * max 0 (-deriv f_i u)`.

CITATION: `docs/Lasso.md`, Section 4.6.
-/
lemma positiveZDownward_ac {ι : Type*} [Fintype ι]
    (x_lasso : ℝ → EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 ≤ s)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    AbsolutelyContinuousOnInterval (positiveZDownward x_lasso) 0 s := by
  simp only [funext (positiveZDownward_def _)]
  apply absolutelyContinuousOnInterval_sum Finset.univ
    (fun i (μ : ℝ) => ∫ u in (0 : ℝ)..μ,
      (1 + u) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
  intro i _
  have h_int : IntervalIntegrable
      (fun u => (1 + u) * max 0 (-deriv (fun u' => u' * (x_lasso u').ofLp i) u))
      volume 0 s :=
    (max_zero_neg_deriv_intervalIntegrable x_lasso i s hs h_regular).continuousOn_mul
      (by fun_prop)
  exact h_int.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc

/--
Helper lemma: The G bound is absolutely continuous.

INFORMAL PROOF:
The upper bound function $G(\tau)$ is a linear combination of $\tau$, `positiveZUpward`,
and `positiveZDownward`. The latter two are defined as Lebesgue integrals of the non-negative
and non-positive parts of the derivative of $z(\tau)$, respectively. By the Fundamental
Theorem of Calculus for Lebesgue integration, the integral of an $L^1$ function is
absolutely continuous (`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`).
Summing these coordinatewise AC facts (`absolutelyContinuousOnInterval_sum`) gives AC of
`positiveZUpward`/`positiveZDownward` on `[0, s]`; `G` is then a fixed affine combination of
these two AC functions and the (Lipschitz, hence AC) identity `τ`, so it is AC by the
algebra-closure lemmas `.add`/`.const_mul`.

CITATION:
`docs/Lasso.md`, Section 4.6.
-/
lemma G_ac {ι : Type*} [Fintype ι] (C ε s δ : ℝ) (hs : 0 < s)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    AbsolutelyContinuousOnInterval
      (fun τ ↦
        C * (1 / Real.log (1 / ε) * (τ + positiveZUpward x_lasso τ) +
          positiveZDownward x_lasso τ) + C * δ / s * τ) 0 s := by
  have h_id_ac : AbsolutelyContinuousOnInterval (fun τ : ℝ => τ) 0 s := by
    have hK : LipschitzOnWith 1 (fun τ : ℝ => τ) (Set.uIcc 0 s) := fun x _ y _ => by simp
    exact hK.absolutelyContinuousOnInterval
  have h_up_ac : AbsolutelyContinuousOnInterval (positiveZUpward x_lasso) 0 s :=
    positiveZUpward_ac x_lasso s hs.le h_regular
  have h_down_ac : AbsolutelyContinuousOnInterval (positiveZDownward x_lasso) 0 s :=
    positiveZDownward_ac x_lasso s hs.le h_regular
  have h1 : AbsolutelyContinuousOnInterval (fun τ : ℝ => τ + positiveZUpward x_lasso τ) 0 s :=
    h_id_ac.add h_up_ac
  have h2 : AbsolutelyContinuousOnInterval
      (fun τ : ℝ => 1 / Real.log (1 / ε) * (τ + positiveZUpward x_lasso τ)) 0 s :=
    h1.const_mul _
  have h3 : AbsolutelyContinuousOnInterval
      (fun τ : ℝ => 1 / Real.log (1 / ε) * (τ + positiveZUpward x_lasso τ) +
        positiveZDownward x_lasso τ) 0 s :=
    h2.add h_down_ac
  have h4 : AbsolutelyContinuousOnInterval
      (fun τ : ℝ => C * (1 / Real.log (1 / ε) * (τ + positiveZUpward x_lasso τ) +
        positiveZDownward x_lasso τ)) 0 s :=
    h3.const_mul C
  have h5 : AbsolutelyContinuousOnInterval (fun τ : ℝ => (C * δ / s) * τ) 0 s :=
    h_id_ac.const_mul _
  exact h4.add h5

/--
Section 4.6, Eq. (4.15), with the full finite-`ε` dependence.

Informal proof reference: `docs/Lasso.md`, Section 4.6, Eq. (4.15).

Informal Proof:
We integrate the differential inequality from `positive_delta_differential_inequality`
from `0` to `s`. By the fundamental theorem of calculus, the integral of the
derivative of `Δᵋ(τ)` gives `Δᵋ(s) - Δᵋ(0)`. Since `Δᵋ(0) = 0`, we have `Δᵋ(s)`.
On the right-hand side, integrating
  `C * (1 / log(1/ε) * (1 + (z_up)'(τ)) + (z_down)'(τ)) + δ`
gives
  `C * (1 / log(1/ε) * (s + z_up(s) - z_up(0)) + z_down(s) - z_down(0)) + δ * s`.
Since `z_up(0) = 0` and `z_down(0) = 0`, this simplifies to:
  `C * (1 / log(1/ε) * (s + z_up(s)) + z_down(s)) + δ * s`.
Recognizing that the term in the parenthesis is `deltaFullError ε s z_up(s) z_down(s)`,
we obtain `C * deltaFullError + δ * s`. Since `δ` is an arbitrary positive constant,
and `s` is a fixed positive constant, we can absorb the `s` into `δ` to write
the upper bound as `C * (deltaFullError + δ)`.
-/
theorem positive_path_delta_bound_full
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      pathDelta M
        (fun τ => posIntegratedTrajectoryRescaled ε (u ε) τ)
        (scaledPrimalPath x_lasso) s
      ≤ C *
          (deltaFullError ε s
            (positiveZUpward x_lasso s) (positiveZDownward x_lasso s) + δ) := by
  obtain ⟨C, hC_pos, h_bound⟩ := positive_delta_differential_inequality M r lambda β s hs
    u hdata hβ hu x_lasso hx_lasso h_local_affine h_regular h_lipschitz
  refine ⟨C, hC_pos, fun δ hδ => ?_⟩
  filter_upwards [h_bound (C * δ / s) (by positivity), Ioo_mem_nhdsGT one_pos] with ε h_deriv hε
  obtain ⟨hz_up, hz_down⟩ := z_upward_downward_zero x_lasso
  -- Compare `Δᵋ` with the integrated right-hand side by `bound_of_deriv_bound`.
  refine (bound_of_deriv_bound hs.le ?_ (pathDelta_zero M ε (u ε) x_lasso) ?_
    (pathDelta_ac M ε (u ε) x_lasso s hs.le (hu ε hε.1).cont_diff.continuous
      (Real.log_pos (one_lt_one_div hε.1 hε.2)).ne' h_regular)
    (G_ac C ε s δ hs x_lasso h_regular)).trans_eq ?_
  · filter_upwards [h_deriv, positiveZ_ae_differentiable x_lasso s hs h_local_affine h_regular]
      with τ hτ hdiff hτ_mem
    obtain ⟨hup, hdown⟩ := hdiff hτ_mem
    have hG := (((((hasDerivAt_id' τ).add hup.hasDerivAt).const_mul
      (1 / Real.log (1 / ε))).add hdown.hasDerivAt).const_mul C).add
        ((hasDerivAt_id' τ).const_mul (C * δ / s))
    rw [mul_one] at hG
    exact (hτ hτ_mem).trans_eq hG.deriv.symm
  · simp [hz_up, hz_down]
  · dsimp only [deltaFullError, deltaVanishingTerm]
    rw [div_mul_cancel₀ _ hs.ne']
    ring

/--
Coarser version of Eq. (4.15) after absorbing the vanishing finite-`ε` term into
an arbitrary eventual `δ`.

Informal proof reference: `docs/Lasso.md`, Section 4.6.

Informal Proof:
From `positive_path_delta_bound_full`, we have:
  `Δᵋ(s) ≤ C * (deltaFullError ε s z_up(s) z_down(s) + δ)`.
By definition, `deltaFullError = (s + z_up(s)) / log(1/ε) + z_down(s)`.
Since `s + z_up(s)` is constant with respect to `ε`, the fraction goes to `0`
as `ε → 0` (because `log(1/ε) → ∞`).
Therefore, eventually for sufficiently small `ε`, the vanishing term
` (s + z_up(s)) / log(1/ε)` is smaller than an arbitrary positive constant `δ'`.
We can then bound `deltaFullError` by `z_down(s) + δ'`.
By redefining our arbitrary `δ` appropriately, we arrive at the coarse bound:
  `Δᵋ(s) ≤ C * (z_down(s) + δ)`.
-/
theorem positive_path_delta_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι) (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      pathDelta M
        (fun τ => posIntegratedTrajectoryRescaled ε (u ε) τ)
        (scaledPrimalPath x_lasso) s
      ≤ C * (positiveZDownward x_lasso s + δ) := by
  obtain ⟨C, hC_pos, h_full⟩ := positive_path_delta_bound_full M r lambda β s hs
    u hdata hβ hu x_lasso hx_lasso h_local_affine h_regular h_lipschitz
  use C, hC_pos
  intro δ hδ
  have h_half_δ : 0 < δ / 2 := half_pos hδ
  -- Tendsto of 1 / log(1/ε) to 0 as ε → 0⁺
  have h_tendsto_log_inv : Tendsto (fun (ε : ℝ) => (Real.log (1 / ε))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h_inv_atTop : Tendsto (fun (ε : ℝ) => 1 / ε) (𝓝[>] 0) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
    exact (Real.tendsto_log_atTop.comp h_inv_atTop).inv_tendsto_atTop
  have h_tendsto_vanishing : Tendsto (fun ε => deltaVanishingTerm ε s (positiveZUpward x_lasso s))
      (𝓝[>] 0) (𝓝 0) := by
    dsimp [deltaVanishingTerm]
    simpa [div_eq_mul_inv, mul_comm] using
      (h_tendsto_log_inv.const_mul (s + positiveZUpward x_lasso s))
  have h_eventually_vanish : ∀ᶠ ε in 𝓝[>] 0,
      deltaVanishingTerm ε s (positiveZUpward x_lasso s) ≤ δ / 2 := by
    -- From the limit, eventually |deltaVanishingTerm| < δ/2, so deltaVanishingTerm ≤ δ/2
    refine ((h_tendsto_vanishing.eventually
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr h_half_δ, h_half_δ⟩)).mono fun ε hε => ?_)
    rcases hε with ⟨_, hε_high⟩
    exact le_of_lt hε_high
  filter_upwards [h_full (δ / 2) h_half_δ, h_eventually_vanish] with ε h_full_ε h_vanish_ε
  have h_delta_full : deltaFullError ε s (positiveZUpward x_lasso s)
      (positiveZDownward x_lasso s) = deltaVanishingTerm ε s (positiveZUpward x_lasso s) +
      positiveZDownward x_lasso s := rfl
  calc
    pathDelta M (fun τ => posIntegratedTrajectoryRescaled ε (u ε) τ) (scaledPrimalPath x_lasso) s
      ≤ C * (deltaFullError ε s (positiveZUpward x_lasso s)
          (positiveZDownward x_lasso s) + δ / 2) := h_full_ε
    _ = C * (deltaVanishingTerm ε s (positiveZUpward x_lasso s) +
          positiveZDownward x_lasso s + δ / 2) := by rw [h_delta_full]
    _ ≤ C * (δ / 2 + positiveZDownward x_lasso s + δ / 2) := by
      apply mul_le_mul_of_nonneg_left
      · linarith [h_vanish_ε]
      · exact le_of_lt hC_pos
    _ = C * (positiveZDownward x_lasso s + δ) := by ring

end Lasso
