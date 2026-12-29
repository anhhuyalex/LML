/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import LeanMachineLearning.Optimization.Lasso.Bounds.ParametricPathLipschitz
public import LeanMachineLearning.Optimization.Lasso.Bounds.PathVariation
import LeanMachineLearning.Optimization.Lasso.Bounds.RescaledMirrorFlow
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivPointwise
public import LeanMachineLearning.Optimization.Lasso.Dynamic
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval
import LeanMachineLearning.Optimization.Lasso.MirrorFlow

/-!
# Positive-path estimate for the integrated trajectory (Section 4.6 of `docs/Lasso.md`)

For the positive diagonal linear network, this file compares the rescaled integrated trajectory
`zε(s)` with the scaled lasso path `z(s) = s x(s)` through the energy
`Δε(s) = ½ ⟨zε(s) - z(s), M (zε(s) - z(s))⟩` (`pathDelta`).

## Main results

* `pos_delta_bound_1` … `pos_delta_bound_4`: the four terms of the derivative of `Δε`
  (Eq. (4.14)).
* `positive_delta_differential_inequality`: the differential inequality for `Δε`.
* `positive_path_delta_bound_full`, `positive_path_delta_bound`: Eq. (4.15) and its coarse form
  `Δε(s) ≤ C (z↓(s) + δ)` for small `ε`.

The bounds on `zε` and on the mirror variable are in `RescaledMirrorFlow.lean`, the variation of
`z` is in `PathVariation.lean`, and the Lipschitz estimates for the lasso path are in
`ParametricPathLipschitz.lean`.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]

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
    {lambda : ℝ} (hM : M.PosSemidef) {x_lasso : ℝ → EuclideanSpace ℝ ι}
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
    (hM_psd : M.PosSemidef)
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
    posEffectiveParameter_ne_zero M r lambda ε β (u ε) (hu ε hε) hε hβ hdata.psd.isHermitian.isSymm
  obtain ⟨X, hX_pos, hX_ev⟩ := uniform_trajectory_coordinate_bound M r lambda β u hdata hβ hu
  obtain ⟨C_low, hC_low_pos, hW_low_ev⟩ := rescaled_mirror_lower_bound X u hX_ev hu_pos
  obtain ⟨C_w, _, hW_ev⟩ :=
    rescaled_mirror_upper_bound M r lambda β u hdata.psd.isHermitian.isSymm hβ hu
      X hX_pos hX_ev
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
  have h1 := posIntegratedTrajectoryRescaled_deriv_bound ε (u ε) hlog
    (hu ε hε).cont_diff.continuous C₁ (hbound ε hε hε₀.le) τ hτ.1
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
  rw [deriv_pathDelta_eq hdata.psd.isHermitian.isSymm hβ (hu ε hε.1) hε (h_diff hτ)]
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
