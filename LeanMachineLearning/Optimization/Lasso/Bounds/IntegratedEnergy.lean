/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Bounds.Energy
public import LeanMachineLearning.Optimization.Lasso.PositivePathRegularity
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# The integrated energy bound and the suboptimality of the positive trajectory

This file integrates the differential inequality for the energy `Eᵋ` (`Bounds/Energy.lean`) and
turns the result into a bound on the positive lasso objective of the averaged trajectory; see the
end of Section 4.6 of `docs/Lasso.md`.

## Main results

* `positive_energy_integrated_bound`, `positive_energy_integrated_bound_of_monotone`: for small `ε`,
  `Eᵋ(s) ≤ s² (C gap(s) + δ)`, where `gap` is `suboptimalityGap`.
* `positive_path_energy_bound`, `positive_path_energy_bound_of_monotone`: the objective of the
  averaged trajectory is at most the minimum plus `C gap(s) + δ`.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

/-- The rescaled integrated trajectory `τ ↦ z^ε(τ)` is continuously differentiable.
This extracts the `C¹` argument that is reused in several absolute-continuity proofs
(`pathDelta_ac`, `inner_diff_absolutelyContinuous`, etc.).

Informal proof: `posIntegratedTrajectoryRescaled_hasDerivAt` gives a derivative at every point,
and the derivative is a composition of continuous functions (`coordinateSquare`, the flow `u`,
and the affine time change), hence continuous.

CITATION: `docs/Lasso.md`, Section 4.6. -/
private lemma posIntegratedTrajectoryRescaled_contDiff_one
    (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι)
    (h_cont_u : Continuous u) (h_log_ne : Real.log (1 / ε) ≠ 0) :
    ContDiff ℝ 1 (fun (τ : ℝ) => posIntegratedTrajectoryRescaled ε u τ) := by
  have h_zε_deriv : ∀ (τ : ℝ), HasDerivAt (fun (ρ : ℝ) => posIntegratedTrajectoryRescaled ε u ρ)
      (posEffectiveParameter u (posTimeFromRescaled ε τ)) τ :=
    fun τ => posIntegratedTrajectoryRescaled_hasDerivAt ε u τ h_cont_u h_log_ne
  have h_deriv_eq : deriv (fun (ρ : ℝ) => posIntegratedTrajectoryRescaled ε u ρ) =
      (fun (τ : ℝ) => posEffectiveParameter u (posTimeFromRescaled ε τ)) :=
    funext (fun τ => (h_zε_deriv τ).deriv)
  have h_cont_time : Continuous (posTimeFromRescaled ε) := by
    simp only [funext (posTimeFromRescaled_def _)]; fun_prop
  have h_cont_coordSquare :
      Continuous (coordinateSquare : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
    continuous_coordinateSquare
  have h_cont_deriv :
      Continuous (fun (τ : ℝ) => posEffectiveParameter u (posTimeFromRescaled ε τ)) :=
    by
    dsimp [posEffectiveParameter]
    exact h_cont_coordSquare.comp (h_cont_u.comp h_cont_time)
  exact contDiff_one_iff_deriv.mpr ⟨fun τ => (h_zε_deriv τ).differentiableAt,
    h_deriv_eq ▸ h_cont_deriv⟩

/-- The inner product of an absolutely continuous vector path with the difference of a
`C¹` rescaled integrated trajectory and an absolutely continuous path is absolutely continuous.

This is used to show the energy term `E^ε(τ) = ⟨w(τ), z^ε(τ) - z(τ)⟩ + Δ^ε(τ)` is absolutely
continuous on `[0, s]` in `positive_energy_integrated_bound`.

Informal proof: `z^ε` is `C¹` (its derivative exists everywhere and is continuous), and `z` is
absolutely continuous by hypothesis. Hence their difference is absolutely continuous. The inner
product of two absolutely continuous paths is absolutely continuous
(`absolutelyContinuousOnInterval_inner`).

CITATION: `docs/Lasso.md`, Section 4.6 (energy differential inequality integration). -/
private lemma inner_diff_absolutelyContinuous
    (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι) (z : ℝ → EuclideanSpace ℝ ι) (w : ℝ → EuclideanSpace ℝ ι)
    (s : ℝ) (hs : 0 ≤ s)
    (h_cont_u : Continuous u) (h_log_ne : Real.log (1 / ε) ≠ 0)
    (hz_ac : LocallyAbsolutelyContinuousOnNonnegativeCompacts z)
    (hw_ac : LocallyAbsolutelyContinuousOnNonnegativeCompacts w) :
    AbsolutelyContinuousOnInterval
      (fun (τ : ℝ) => inner ℝ (w τ) (posIntegratedTrajectoryRescaled ε u τ - z τ)) 0 s := by
  exact absolutelyContinuousOnInterval_inner (hw_ac.absolutelyContinuousOn_Icc 0 s le_rfl hs)
    (((posIntegratedTrajectoryRescaled_contDiff_one ε u h_cont_u
      h_log_ne).contDiffOn.absolutelyContinuousOnInterval).sub
      (hz_ac.absolutelyContinuousOn_Icc 0 s le_rfl hs))

/-- **Comparison with a combination of `z↑` and `z↓`.** If `F` is absolutely continuous on `[0, s]`
with `F 0 = 0` and `F' ≤ a + b z↑' + c z↓'` almost everywhere, where `a, b, c ≥ 0`, then
`F ≤ a s + b z↑(s) + c z↓(s)` on `[0, s]`: integrate the inequality from `0` to `τ` and use that
`z↑` and `z↓` are nondecreasing. -/
private lemma le_add_positiveZ_of_ae_deriv_le {x_lasso : ℝ → EuclideanSpace ℝ ι} {F : ℝ → ℝ}
    {s a b c : ℝ}
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_diff : ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ)
    (hF : AbsolutelyContinuousOnInterval F 0 s) (hF0 : F 0 = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h_deriv : ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s → deriv F τ ≤
      a + b * deriv (positiveZUpward x_lasso) τ + c * deriv (positiveZDownward x_lasso) τ) :
    ∀ τ ∈ Set.Icc (0 : ℝ) s,
      F τ ≤ a * s + b * positiveZUpward x_lasso s + c * positiveZDownward x_lasso s := by
  intro τ hτ
  have hs : 0 ≤ s := hτ.1.trans hτ.2
  have hsub : Set.uIcc 0 τ ⊆ Set.uIcc 0 s := by
    rw [Set.uIcc_of_le hτ.1, Set.uIcc_of_le hs]
    exact Set.Icc_subset_Icc_right hτ.2
  set G : ℝ → ℝ := fun σ => a * σ + b * positiveZUpward x_lasso σ + c * positiveZDownward x_lasso σ
  have hid : AbsolutelyContinuousOnInterval (fun σ : ℝ => σ) 0 s :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval G 0 s :=
    ((hid.const_mul a).add ((positiveZUpward_ac x_lasso s hs h_regular).const_mul b)).add
      ((positiveZDownward_ac x_lasso s hs h_regular).const_mul c)
  have hG0 : G 0 = 0 := by
    simp [G, (z_upward_downward_zero x_lasso).1, (z_upward_downward_zero x_lasso).2]
  refine (bound_of_deriv_bound hτ.1 ?_ hF0 hG0 (hF.mono hsub) (hG.mono hsub)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hτ.2 ha) (mul_le_mul_of_nonneg_left
      (positiveZUpward_monotoneOn x_lasso h_regular hτ.1 hs hτ.2) hb))
      (mul_le_mul_of_nonneg_left (positiveZDownward_monotoneOn x_lasso h_regular hτ.1 hs hτ.2) hc))
  filter_upwards [h_deriv, h_diff] with σ h1 h2 hσ
  have hσs : σ ∈ Set.Icc 0 s := ⟨hσ.1, hσ.2.trans hτ.2⟩
  have h : HasDerivAt G (a * 1 + b * deriv (positiveZUpward x_lasso) σ +
      c * deriv (positiveZDownward x_lasso) σ) σ :=
    (((hasDerivAt_id' σ).const_mul a).add ((h2 hσs).1.hasDerivAt.const_mul b)).add
      ((h2 hσs).2.hasDerivAt.const_mul c)
  rw [h.deriv, mul_one]
  exact h1 hσs

/--
**Uniform bound on `Δᵋ` from an a.e. derivative bound.** The uniform bound on `Δᵋ(τ)` over
`[0,s]` behind `pathDelta_uniform_bound` and `pathDelta_uniform_bound_of_monotone`, with the a.e.
derivative bound `h_delta` (the conclusion of `positive_delta_complementarity_bound` or its
monotone version) and the a.e. differentiability `h_pos_z` of `positiveZUpward`/`positiveZDownward`
(`positiveZ_ae_differentiable` or its monotone version) taken as hypotheses.
-/
private lemma pathDelta_uniform_bound_of_deriv_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
        (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_delta : ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            pathDelta M
              (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) σ) τ
        ≤ C *
          (1 / Real.log (1 / ε) *
              (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ)
    (h_pos_z : ∀ s : ℝ, 0 < s → ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ := by
  obtain ⟨C, hC, h_deriv⟩ := h_delta
  refine ⟨C, hC, fun s hs δ hδ => ?_⟩
  filter_upwards [h_deriv s hs (C * δ / s) (by positivity), Ioo_mem_nhdsGT one_pos]
    with ε hε hε1 τ hτ
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε1.1 hε1.2)
  refine (le_add_positiveZ_of_ae_deriv_le (a := C / Real.log (1 / ε) + C * δ / s)
    (b := C / Real.log (1 / ε)) (c := C) h_regular (h_pos_z s hs)
    (pathDelta_ac M ε (u ε) x_lasso s hs.le (hu ε hε1.1).cont_diff.continuous hlog.ne' h_regular)
    (pathDelta_zero M ε (u ε) x_lasso) (by positivity) (by positivity) hC.le ?_ τ hτ).trans_eq ?_
  · filter_upwards [hε] with σ hσ hmem
    exact (hσ hmem).trans_eq (by ring)
  · rw [add_mul, div_mul_cancel₀ _ hs.ne']
    ring

/--
Section 4.6, Eq. (4.15) restated as a bound holding **uniformly over `[0, s]`**, not just at the
endpoint `τ = s`. This is the key extra ingredient needed for `positive_energy_integrated_bound`:
integrating the energy differential inequality requires controlling `Δᵋ(τ)` at *every* `τ ≤ s`
(it appears under a square root inside the integrand), not merely its value at `s`.

Informal proof: Apply `positive_delta_complementarity_bound`'s a.e. derivative bound for `Δᵋ` on
`[0, s]`, together with the absolute continuity of `Δᵋ` (`pathDelta_ac`) and of the majorant
`G(τ) = C(1/L·(τ + z↑(τ)) + z↓(τ)) + Cδ/s·τ` (`G_ac`), to conclude via `bound_of_deriv_bound`
that `Δᵋ(τ') ≤ G(τ')` for *every* `τ' ∈ [0, s]` (not just `τ' = s`), by applying that FTC-comparison
lemma with upper endpoint `τ'` instead of `s` (restricting the `[0,s]`-facts to `[0,τ']` via
`AbsolutelyContinuousOnInterval.mono` and the trivial set inclusion `Icc 0 τ' ⊆ Icc 0 s`). Since
`G` is monotone nondecreasing on `[0, s]` (a sum of the identity, `positiveZUpward_monotoneOn`,
and `positiveZDownward_monotoneOn`, each with a nonnegative coefficient), `G(τ') ≤ G(s)` for
`τ' ≤ s`, giving the uniform bound `Δᵋ(τ') ≤ G(s)` for all `τ' ∈ [0, s]`.
-/
private lemma pathDelta_uniform_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ := by
  exact pathDelta_uniform_bound_of_deriv_bound M r lambda β u hu x_lasso
    (positive_delta_complementarity_bound M r lambda β u hdata hβ hu x_lasso hx_lasso
      h_local_affine h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable x_lasso s hs h_local_affine h_regular)
    h_regular

/--
Monotone-case analogue of `pathDelta_uniform_bound`: the same uniform bound on `Δᵋ(τ)` over
`[0,s]`, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: identical to `pathDelta_uniform_bound`'s proof, with the single change that
`positive_delta_complementarity_bound` is replaced by
`positive_delta_complementarity_bound_of_monotone` (`Bounds/Delta.lean`) to obtain the a.e.
derivative bound for `Δᵋ`; the FTC-comparison argument via `bound_of_deriv_bound` and the
monotonicity of `G` (`positiveZUpward_monotoneOn`/`positiveZDownward_monotoneOn`, which hold
unconditionally, not just under `h_mono`) are unchanged. Citation: `docs/Lasso.md`, Sec. 4.6,
Eq. (4.15), and Sec. 3.1/4.7 for the monotone specialization.
-/
private lemma pathDelta_uniform_bound_of_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso)) :
    ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ := by
  exact pathDelta_uniform_bound_of_deriv_bound M r lambda β u hu x_lasso
    (positive_delta_complementarity_bound_of_monotone M r lambda β u hdata hβ hu x_lasso
      hx_lasso h_mono h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable_of_monotone x_lasso s hs h_mono h_regular)
    h_regular

-- The function τ ↦ 1/(1+τ*λ) is absolutely continuous on [0,s] when λ ≥ 0, s ≥ 0.
-- This uses Lipschitz continuity: denominator ≥ 1 implies the function is λ-Lipschitz.
private lemma one_div_one_plus_tau_mul_lambda_ac (lambda s : ℝ)
    (hlambda_nonneg : 0 ≤ lambda) (hs_nonneg : 0 ≤ s) :
    AbsolutelyContinuousOnInterval (fun (τ : ℝ) => 1 / (1 + τ * lambda)) 0 s := by
  set lam_nn : NNReal := ⟨lambda, hlambda_nonneg⟩ with h_lam_nn_def
  have h_lip :
      LipschitzOnWith lam_nn (fun (τ : ℝ) => 1 / (1 + τ * lambda)) (Set.uIcc (0 : ℝ) s) := by
    refine LipschitzOnWith.of_dist_le_mul (fun τ₁ hτ₁ τ₂ hτ₂ => ?_)
    have hτ₁_nonneg : 0 ≤ τ₁ := by
      rcases Set.mem_uIcc.1 hτ₁ with (⟨h, _⟩ | ⟨h₁, h₂⟩)
      · exact h
      · nlinarith
    have hτ₂_nonneg : 0 ≤ τ₂ := by
      rcases Set.mem_uIcc.1 hτ₂ with (⟨h, _⟩ | ⟨h₁, h₂⟩)
      · exact h
      · nlinarith
    have h_denom1_ne : 1 + τ₁ * lambda ≠ 0 := by nlinarith
    have h_denom2_ne : 1 + τ₂ * lambda ≠ 0 := by nlinarith
    have h_denom_nonneg : 0 ≤ (1 + τ₁ * lambda) * (1 + τ₂ * lambda) :=
      mul_nonneg (by nlinarith) (by nlinarith)
    have h_denom_ge_one : 1 ≤ (1 + τ₁ * lambda) * (1 + τ₂ * lambda) := by
      have h1 : 1 ≤ 1 + τ₁ * lambda := by nlinarith
      have h2 : 1 ≤ 1 + τ₂ * lambda := by nlinarith
      nlinarith
    have h_num_nonneg : 0 ≤ lambda * |τ₁ - τ₂| :=
      mul_nonneg hlambda_nonneg (abs_nonneg _)
    -- Rewrite the LHS difference as a single fraction
    have h_left : 1 / (1 + τ₁ * lambda) - 1 / (1 + τ₂ * lambda) =
        (lambda * (τ₂ - τ₁)) / ((1 + τ₁ * lambda) * (1 + τ₂ * lambda)) := by
      field_simp [h_denom1_ne, h_denom2_ne]
      ring
    -- Using |a·b| = |a|·|b|, |λ|=λ, |τ₂-τ₁|=|τ₁-τ₂|, and |D| = D ≥ 0.
    -- Then a/D ≤ a when D ≥ 1 (div_le_self).
    rw [Real.dist_eq, Real.dist_eq, h_left]
    have h_goal : |lambda * (τ₂ - τ₁) / ((1 + τ₁ * lambda) * (1 + τ₂ * lambda))| ≤
        lambda * |τ₁ - τ₂| := by
      rw [abs_div, abs_of_nonneg h_denom_nonneg, abs_mul,
        abs_of_nonneg hlambda_nonneg, ← abs_neg, neg_sub]
      exact div_le_self h_num_nonneg h_denom_ge_one
    have h_lam_eq : (lam_nn : ℝ) = lambda := rfl
    simpa [h_lam_eq] using h_goal
  exact h_lip.absolutelyContinuousOnInterval

/--
Helper lemma: proves that the scaled energy function F(τ) is absolutely continuous.
Informal proof: Derived from the inner product differential continuity and path delta continuity.
(Source: docs/Lasso.md, Section 4.6)
-/
private lemma positive_energy_F_ac
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {r : EuclideanSpace ℝ ι} {lambda : ℝ}
    {s ε : ℝ} (u_eps : ℝ → EuclideanSpace ℝ ι) (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (w : ℝ → EuclideanSpace ℝ ι) (hdata : ProblemData M r lambda) (hs : 0 < s)
    (hlog_ne : Real.log (1 / ε) ≠ 0)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (hdual_ac : LocallyAbsolutelyContinuousOnNonnegativeCompacts w)
    (hu_cont_diff : ContDiff ℝ 1 u_eps) :
    AbsolutelyContinuousOnInterval
      (fun (τ : ℝ) => (1 / (1 + τ * lambda)) *
        (inner ℝ (w τ) (posIntegratedTrajectoryRescaled ε u_eps τ - scaledPrimalPath x_lasso τ) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε u_eps ρ)
          (scaledPrimalPath x_lasso) τ))
      0 s := by
  have hs_nonneg : 0 ≤ s := hs.le
  -- The inner product term ⟨w(τ), zε(τ) - z(τ)⟩ is absolutely continuous on [0,s]
  have h_inner_ac :=
    inner_diff_absolutelyContinuous ε u_eps (scaledPrimalPath x_lasso) w s hs_nonneg
      hu_cont_diff.continuous hlog_ne h_regular hdual_ac
  -- The path-delta term Δε(τ) = ½‖zε(τ) - z(τ)‖_M² is absolutely continuous on [0,s]
  have h_delta_ac :=
    pathDelta_ac M ε u_eps x_lasso s hs_nonneg hu_cont_diff.continuous hlog_ne h_regular
  -- Sum of the two AC functions is AC
  have h_sum_ac := h_inner_ac.add h_delta_ac
  -- Product of two ℝ→ℝ AC functions is AC; the factor 1/(1+τλ) is AC (λ≥0 ensures denominator ≥1>0)
  exact (one_div_one_plus_tau_mul_lambda_ac lambda s hdata.lambda_nonneg hs_nonneg).mul h_sum_ac

/--
Helper lemma: algebraic bound on the integrated energy function G(s).
Informal proof: Expands (1+sλ)G(s) and uses asymptotic bounds.
(Source: docs/Lasso.md, Section 4.6)
-/
-- Core inequality for the leading term in positive_energy_G_bound.
-- For z ≥ 0, C_E > 0, C_D > 0, λ ≥ 0, s > 0:
-- (1+sλ)·C_E·(s·√(2C_D)·√z + z) ≤ s²·C·suboptimalityGap(λ,s,z)
-- where C = max(C_E·√(2C_D), C_E).
private lemma leading_term_bound
    (s lambda C_E C_D z : ℝ)
    (hs : 0 < s) (h_lambda_nonneg : 0 ≤ lambda)
    (hz_nonneg : 0 ≤ z) :
    (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D) * Real.sqrt z +
    (1 + s * lambda) * C_E * z ≤
    s^2 * (max (C_E * Real.sqrt (2 * C_D)) C_E * suboptimalityGap lambda s z) := by
  set C := max (C_E * Real.sqrt (2 * C_D)) C_E
  have hC1 : C_E * Real.sqrt (2 * C_D) ≤ C := le_max_left _ _
  have hC2 : C_E ≤ C := le_max_right _ _
  -- core inequality without the (1+sλ) factor:
  -- C_E·(s·√(2C_D)·√z + z) ≤ C·(s·√z + z)
  -- which follows from C_E·√(2C_D) ≤ C (hC1) and C_E ≤ C (hC2)
  have h_core : C_E * (s * Real.sqrt (2 * C_D) * Real.sqrt z + z) ≤
      C * (s * Real.sqrt z + z) := by
    have h_termA : C_E * s * Real.sqrt (2 * C_D) * Real.sqrt z ≤ C * s * Real.sqrt z := by
      calc
        C_E * s * Real.sqrt (2 * C_D) * Real.sqrt z
        = (C_E * Real.sqrt (2 * C_D)) * (s * Real.sqrt z) := by ring
        _ ≤ C * (s * Real.sqrt z) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = C * s * Real.sqrt z := by ring
    nlinarith [h_termA, hC2, hz_nonneg]
  -- rewrite both sides to factor (1+sλ), apply h_core, then rewrite RHS
  have h_lhs_eq : (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D) * Real.sqrt z +
      (1 + s * lambda) * C_E * z =
      (1 + s * lambda) * (C_E * (s * Real.sqrt (2 * C_D) * Real.sqrt z + z)) := by ring
  have h_rhs_eq : s^2 * (C * suboptimalityGap lambda s z) =
      (1 + s * lambda) * (C * (s * Real.sqrt z + z)) := by
    dsimp [suboptimalityGap]
    calc
      s^2 * (C * ((1 + lambda * s) * (Real.sqrt z / s + z / s ^ 2)))
          = C * (1 + lambda * s) * (s^2 * (Real.sqrt z / s + z / s ^ 2)) := by ring
      _ = C * (1 + lambda * s) * (s * Real.sqrt z + z) := by
        field_simp [hs.ne.symm]
      _ = (1 + s * lambda) * (C * (s * Real.sqrt z + z)) := by ring
  rw [h_lhs_eq, h_rhs_eq]
  exact mul_le_mul_of_nonneg_left h_core (by nlinarith)

-- Bounds the δ_D term using the formula for δ_D.
-- The key is that 2*C_D*δ_D is a perfect square, so √(2*C_D*δ_D) simplifies
-- and the remaining expression is an exact equality with s^2*δ/4.
private lemma delta_D_bound
    (s lambda C_E C_D δ δ_D : ℝ)
    (hs : 0 < s) (h_lambda_nonneg : 0 ≤ lambda)
    (hC_E_pos : 0 < C_E) (hC_D_pos : 0 < C_D)
    (hδ_nonneg : 0 ≤ δ)
    (hδ_D : δ_D = (s * δ / (4 * (1 + s * lambda) * C_E)) ^ 2 / (2 * C_D)) :
    (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D * δ_D) ≤ s^2 * δ / 4 := by
  -- From hδ_D, compute 2*C_D*δ_D as a perfect square
  have h_radicand_sq : 2 * C_D * δ_D = ((s * δ) / (4 * (1 + s * lambda) * C_E)) ^ 2 := by
    rw [hδ_D]; field_simp [hC_D_pos.ne.symm]
  rw [h_radicand_sq]
  -- Now we have Real.sqrt (A^2) where A = (s*δ)/(4*(1+s*λ)*C_E) ≥ 0
  rw [Real.sqrt_sq (by positivity : 0 ≤ (s * δ) / (4 * (1 + s * lambda) * C_E))]
  -- Goal: (1+s*λ)*s*C_E * (s*δ/(4*(1+s*λ)*C_E)) ≤ s^2*δ/4
  -- This is an equality, so we prove equality and note it implies ≤
  have h_eq : (1 + s * lambda) * s * C_E * ((s * δ) / (4 * (1 + s * lambda) * C_E)) =
      s^2 * δ / 4 := by
    field_simp [show 1 + s * lambda ≠ 0 by nlinarith, hC_E_pos.ne.symm]
  rw [h_eq]

private lemma positive_energy_G_bound
    {ι : Type*} [Fintype ι] (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (s lambda C_E C_D L K δ δ_E δ_D : ℝ) (h_lambda_nonneg : 0 ≤ lambda)
    (hs : 0 < s) (hC_E_pos : 0 < C_E) (hC_D_pos : 0 < C_D) (hδ_nonneg : 0 ≤ δ)
    (hK : K = C_E * Real.sqrt (2 * C_D / L * (s + positiveZUpward x_lasso s)) +
      C_E * Real.sqrt (2 * C_D) * Real.sqrt (positiveZDownward x_lasso s) +
      C_E * Real.sqrt (2 * C_D * δ_D) + C_E / L + δ_E)
    (hR : (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D / L * (s + positiveZUpward x_lasso s)) +
      (1 + s * lambda) * s * C_E / L +
      (1 + s * lambda) * C_E / L * positiveZUpward x_lasso s ≤ s ^ 2 * δ / 2)
    (hδ_E : δ_E = s * δ / (4 * (1 + s * lambda)))
    (hδ_D : δ_D = (s * δ / (4 * (1 + s * lambda) * C_E)) ^ 2 / (2 * C_D)) :
    (1 + s * lambda) *
        (K * s + C_E / L * positiveZUpward x_lasso s + C_E * positiveZDownward x_lasso s) ≤
      s ^ 2 * (max (C_E * Real.sqrt (2 * C_D)) C_E *
        suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  have h_expand : (1 + s * lambda) *
      (K * s + C_E / L * positiveZUpward x_lasso s + C_E * positiveZDownward x_lasso s) =
      (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D / L * (s + positiveZUpward x_lasso s)) +
      (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D) * Real.sqrt (positiveZDownward x_lasso s) +
      (1 + s * lambda) * s * C_E * Real.sqrt (2 * C_D * δ_D) +
      (1 + s * lambda) * s * C_E / L +
      (1 + s * lambda) * s * δ_E +
      (1 + s * lambda) * C_E / L * positiveZUpward x_lasso s +
      (1 + s * lambda) * C_E * positiveZDownward x_lasso s := by
    rw [hK]
    ring
  rw [h_expand]
  -- z ≥ 0 because the integrand (1+u)·max(0,…) is nonnegative on [0,s]
  have hz_nonneg : 0 ≤ positiveZDownward x_lasso s := by
    simp only [positiveZDownward_def]
    exact Finset.sum_nonneg fun i _ =>
      intervalIntegral.integral_nonneg hs.le fun u hu =>
        mul_nonneg (by linarith [hu.1]) (le_max_left 0 _)
  have h_leading := leading_term_bound s lambda C_E C_D (positiveZDownward x_lasso s)
    hs h_lambda_nonneg hz_nonneg
  have h_delta_D := delta_D_bound s lambda C_E C_D δ δ_D
    hs h_lambda_nonneg hC_E_pos hC_D_pos hδ_nonneg hδ_D
  have h_delta_E : (1 + s * lambda) * s * δ_E ≤ s^2 * δ / 4 := by
    rw [hδ_E]
    have h_eq : (1 + s * lambda) * s * (s * δ / (4 * (1 + s * lambda))) = s^2 * δ / 4 := by
      field_simp [show 1 + s * lambda ≠ 0 by nlinarith]
    rw [h_eq]
  linarith [h_leading, h_delta_D, h_delta_E, hR]

/-- Terms that are multiples of `1 / log (1 / ε)` or of its square root are eventually below any
positive bound as `ε → 0⁺`. -/
private lemma eventually_log_remainder_le (a b c x y z : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a * Real.sqrt (x / Real.log (1 / ε) * y) + b / Real.log (1 / ε) +
      c / Real.log (1 / ε) * z ≤ η := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simpa only [one_div, Function.comp_def] using
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have h := ((((hlog.const_div_atTop x).mul_const y).sqrt.const_mul a).add
    (hlog.const_div_atTop b)).add ((hlog.const_div_atTop c).mul_const z)
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at h
  exact h.eventually_le_const hη

/-- The square root of the uniform bound on `Δᵋ`, split into its three terms. -/
private lemma sqrt_two_mul_delta_bound_le {C : ℝ} (hC : 0 ≤ C) (L X Z δ : ℝ) :
    Real.sqrt (2 * (C * (1 / L * X + Z) + C * δ)) ≤
      Real.sqrt (2 * C / L * X) + Real.sqrt (2 * C) * Real.sqrt Z + Real.sqrt (2 * C * δ) := by
  rw [show 2 * (C * (1 / L * X + Z) + C * δ) = 2 * C / L * X + 2 * C * Z + 2 * C * δ by ring,
    ← Real.sqrt_mul (by positivity) Z]
  exact (Real.sqrt_add_le_add_sqrt _ _).trans
    (add_le_add (Real.sqrt_add_le_add_sqrt _ _) le_rfl)

/--
**Integrated energy bound from the energy differential inequality.** The bound behind
`positive_energy_integrated_bound` and `positive_energy_integrated_bound_of_monotone`, with the
three analytic inputs taken as hypotheses: the a.e. energy differential inequality `h_energy` (the
conclusion of `positive_energy_differential_inequality` or its monotone version), the uniform
bound `h_delta` on `Δᵋ` (`pathDelta_uniform_bound` or its monotone version), and the a.e.
differentiability `h_pos_z` of `positiveZUpward`/`positiveZDownward`
(`positiveZ_ae_differentiable` or its monotone version).
-/
private lemma positive_energy_integrated_bound_of_differential_inequality
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_energy : ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
        deriv
          (fun σ =>
            (1 / (1 + σ * lambda)) *
              (inner ℝ (w σ)
                  (posIntegratedTrajectoryRescaled ε (u ε) σ - scaledPrimalPath x_lasso σ) +
                pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
                  (scaledPrimalPath x_lasso) σ)) τ
        ≤ C *
          (Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
              (scaledPrimalPath x_lasso) τ) +
            1 / Real.log (1 / ε) * (1 + deriv (positiveZUpward x_lasso) τ) +
            deriv (positiveZDownward x_lasso) τ) + δ)
    (h_delta : ∃ C > 0, ∀ s : ℝ, 0 < s → ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      ∀ τ ∈ Set.Icc (0 : ℝ) s,
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
            (scaledPrimalPath x_lasso) τ
          ≤ C * (1 / Real.log (1 / ε) * (s + positiveZUpward x_lasso s) +
              positiveZDownward x_lasso s) + C * δ)
    (h_pos_z : ∀ s : ℝ, 0 < s → ∀ᵐ τ ∂volume, τ ∈ Set.Icc (0 : ℝ) s →
      DifferentiableAt ℝ (positiveZUpward x_lasso) τ ∧
      DifferentiableAt ℝ (positiveZDownward x_lasso) τ) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s^2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  obtain ⟨C_E, hC_E, hE⟩ := h_energy
  obtain ⟨C_D, hC_D, hD⟩ := h_delta
  have hlambda : 0 ≤ lambda := hdata.lambda_nonneg
  refine ⟨max (C_E * Real.sqrt (2 * C_D)) C_E, lt_max_of_lt_right hC_E, fun s hs δ hδ => ?_⟩
  -- The two slack parameters are proportional to the target `δ`.
  obtain ⟨δ_E, hδ_E⟩ : ∃ x, x = s * δ / (4 * (1 + s * lambda)) := ⟨_, rfl⟩
  obtain ⟨δ_D, hδ_D⟩ : ∃ x, x = (s * δ / (4 * (1 + s * lambda) * C_E)) ^ 2 / (2 * C_D) := ⟨_, rfl⟩
  have hδ_E0 : 0 < δ_E := by rw [hδ_E]; positivity
  have hδ_D0 : 0 < δ_D := by rw [hδ_D]; positivity
  filter_upwards [hE s hs δ_E hδ_E0, hD s hs δ_D hδ_D0, Ioo_mem_nhdsGT one_pos,
    eventually_log_remainder_le ((1 + s * lambda) * s * C_E) ((1 + s * lambda) * s * C_E)
      ((1 + s * lambda) * C_E) (2 * C_D) (s + positiveZUpward x_lasso s)
      (positiveZUpward x_lasso s) (show 0 < s ^ 2 * δ / 2 by positivity)] with ε hEε hDε hε hR
  have hL : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε.1 hε.2)
  have hden : 0 < 1 + s * lambda := by positivity
  obtain ⟨K, hK⟩ : ∃ x, x = C_E * Real.sqrt (2 * C_D / Real.log (1 / ε) *
      (s + positiveZUpward x_lasso s)) +
      C_E * Real.sqrt (2 * C_D) * Real.sqrt (positiveZDownward x_lasso s) +
      C_E * Real.sqrt (2 * C_D * δ_D) + C_E / Real.log (1 / ε) + δ_E := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine le_trans ?_ (positive_energy_G_bound x_lasso s lambda C_E C_D _ K δ δ_E δ_D hlambda hs
    hC_E hC_D hδ.le hK hR hδ_E hδ_D)
  rw [← div_le_iff₀' hden, ← one_div_mul_eq_div]
  -- Integrate `F' ≤ K + (C_E / L) z↑' + C_E z↓'` for `F(τ) = Eᵋ(τ) / (1 + τ λ)`.
  refine le_add_positiveZ_of_ae_deriv_le h_regular (h_pos_z s hs)
    (positive_energy_F_ac (u ε) x_lasso w hdata hs hL.ne' h_regular hdual.absolutely_continuous
      (hu ε hε.1).cont_diff) (by simp only [initial_positive_energy_zero, mul_zero]) hK0
    (by positivity) hC_E.le ?_ s ⟨hs.le, le_rfl⟩
  filter_upwards [hEε] with τ hτ hmem
  have h := mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (hDε τ hmem) zero_le_two)).trans (sqrt_two_mul_delta_bound_le hC_D.le _ _ _ _)) hC_E.le
  refine (hτ hmem).trans ?_
  calc
    _ = C_E * Real.sqrt (2 * pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) τ) + C_E / Real.log (1 / ε) + δ_E +
        C_E / Real.log (1 / ε) * deriv (positiveZUpward x_lasso) τ +
        C_E * deriv (positiveZDownward x_lasso) τ := by ring
    _ ≤ _ := by
      rw [hK]
      linarith only [h]

/--
Helper lemma: integration of `positive_energy_differential_inequality`.
This uses the FTC and the boundary condition `initial_positive_energy_zero` to conclude
an upper bound on the energy $E^\varepsilon(s)$.

Informal proof reference: `docs/Lasso.md`, Section 4.6.

Strategy (Eq. (806)–(816) of `docs/Lasso.md`, formalized without assuming a specific relation
between `C_E` and `C_D`): write `F(τ) = (1/(1+τλ))·Eᵋ(τ)`. `positive_energy_differential_inequality`
gives `deriv F τ ≤ C_E·(√(2Δᵋ(τ)) + 1/L·(1 + z↑'(τ)) + z↓'(τ)) + δ_E` a.e. on `[0,s]`, with a
constant `C_E` uniform in `s` (`Bounds/Energy.lean`'s `energy_complementarity_bound`, redesigned
to hold a.e. rather than pointwise-everywhere — see that file's docstring for why the "kink"
case is discarded for free). `pathDelta_uniform_bound` gives `Δᵋ(τ) ≤ D` uniformly on `[0,s]`,
where `D = C_D·(1/L·(s+z↑(s)) + z↓(s)) + C_D·δ_D`. Bounding `√(2Δᵋ(τ)) ≤ √(2D)` and splitting
`√(2D)` via `Real.sqrt_add_le_add_sqrt` isolates a term `C_E·√(2C_D)·√(z↓(s))` (matching
`suboptimalityGap`'s leading term) from an `ε`-vanishing remainder (→ 0 as `ε → 0` since
`1/log(1/ε) → 0`) and a `δ_E, δ_D`-controllable remainder. Choosing `C := max(C_E·√(2C_D), C_E)`
and `δ_E, δ_D` proportional to the target `δ`/4 absorbs the controllable remainder into `δ`;
the `ε`-vanishing remainder is handled by the `∀ᶠ ε in 𝓝[>] 0` filter.
-/
lemma positive_energy_integrated_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s^2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  exact positive_energy_integrated_bound_of_differential_inequality M Mdagger r lambda β u hdata hu
    x_lasso w hdual h_regular
    (positive_energy_differential_inequality M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w
      hdual hdual_selected h_regular h_lipschitz h_local_affine)
    (pathDelta_uniform_bound M r lambda β u hdata hβ hu x_lasso hx_lasso
      h_local_affine h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable x_lasso s hs h_local_affine h_regular)

/--
Monotone-case analogue of `positive_energy_integrated_bound`: the same integrated energy
bound, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: identical to `positive_energy_integrated_bound`'s proof (write `F(τ) =
(1/(1+τλ))·Eᵋ(τ)`, integrate the a.e. derivative bound via FTC, bound `Δᵋ` uniformly, split the
square root, and absorb the controllable remainder), with every ingredient sourced from the
monotone-case chain: `energy_complementarity_bound_of_monotone` (`Bounds/Energy.lean`) for the
derivative bound and `pathDelta_uniform_bound_of_monotone` for the uniform `Δᵋ` bound; the
algebraic assembly (`positive_energy_G_bound`) is the same.
Citation: `docs/Lasso.md`, Section 4.6, Eq. (806)–(816), and Sec. 3.1/4.7 for the
monotone specialization.
-/
lemma positive_energy_integrated_bound_of_monotone
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s^2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ) := by
  exact positive_energy_integrated_bound_of_differential_inequality M Mdagger r lambda β u hdata hu
    x_lasso w hdual h_regular
    (positive_energy_differential_inequality_of_monotone M Mdagger r lambda β u hdata hβ hu
      x_lasso hx_lasso w hdual hdual_selected h_regular h_lipschitz h_mono)
    (pathDelta_uniform_bound_of_monotone M r lambda β u hdata hβ hu x_lasso hx_lasso
      h_mono h_regular h_lipschitz)
    (fun s hs => positiveZ_ae_differentiable_of_monotone x_lasso s hs h_mono h_regular)

omit [Fintype ι] in
/-- The time average of the positive flow is coordinatewise nonnegative, for every real `t`: for
`t < 0` both `1 / t` and `∫₀ᵗ` are nonpositive. -/
lemma posAverageTrajectory_nonneg (u : ℝ → EuclideanSpace ℝ ι) (t : ℝ) :
    Nonnegative (posAverageTrajectory u t) := by
  intro i
  simp only [posAverageTrajectory, euclideanOf, WithLp.equiv_symm_apply]
  rcases le_total 0 t with ht | ht
  · exact mul_nonneg (one_div_nonneg.2 ht) (intervalIntegral.integral_nonneg ht
      fun v _ => posEffectiveParameter_nonnegative u v i)
  · rw [intervalIntegral.integral_symm]
    exact mul_nonneg_of_nonpos_of_nonpos (one_div_nonpos.2 ht)
      (neg_nonpos.2 (intervalIntegral.integral_nonneg ht
        fun v _ => posEffectiveParameter_nonnegative u v i))

omit [Fintype ι] in
/-- The averaged positive trajectory is the rescaled integrated trajectory divided by `s`. -/
private lemma inv_smul_posIntegratedTrajectoryRescaled (ε s : ℝ) (u : ℝ → EuclideanSpace ℝ ι) :
    s⁻¹ • posIntegratedTrajectoryRescaled ε u s =
      posAverageTrajectory u (posTimeFromRescaled ε s) := by
  ext i
  simp only [posIntegratedTrajectoryRescaled, posAverageTrajectory, posIntegratedTrajectory,
    euclideanOf, WithLp.equiv_symm_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  rw [posTimeFromRescaled_def, one_div (s / 4 * _), mul_inv, inv_div]
  ring

/--
**Positive-lasso suboptimality from the integrated energy bound.** The bound on the positive-lasso
objective behind `positive_path_energy_bound` and `positive_path_energy_bound_of_monotone`, with
the integrated energy bound `h_int` (the conclusion of `positive_energy_integrated_bound` or its
monotone version) taken as a hypothesis.
-/
private theorem positive_path_energy_bound_of_integrated_bound
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_int : ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      inner ℝ (w s) (posIntegratedTrajectoryRescaled ε (u ε) s - scaledPrimalPath x_lasso s) +
        pathDelta M (fun ρ => posIntegratedTrajectoryRescaled ε (u ε) ρ)
          (scaledPrimalPath x_lasso) s
      ≤ s ^ 2 * (C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ)) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  obtain ⟨C, hC, h_energy⟩ := h_int
  refine ⟨C, hC, fun s hs δ hδ => ?_⟩
  filter_upwards [h_energy s hs δ hδ] with ε hε
  have hx : s⁻¹ • scaledPrimalPath x_lasso s = x_lasso s := inv_smul_smul₀ hs.ne' _
  have hw : matVec M (s⁻¹ • scaledPrimalPath x_lasso s) + lcpQ r lambda s = s⁻¹ • w s := by
    rw [(hdual_selected s hs.le).1, ← lcpQ_smul_eq_parametricLcpQ r lambda s hs.ne', smul_add,
      inv_smul_smul₀ hs.ne']
    exact (add_comm _ _).trans (congrArg _ (matVec_smul_eq M _ _))
  have hgap := positiveLassoObjective_eq_energy M r lambda s (scaledPrimalPath x_lasso s)
    (posIntegratedTrajectoryRescaled ε (u ε) s) (w s) (hx.symm ▸ (hx_lasso s hs).1)
    (inv_smul_posIntegratedTrajectoryRescaled ε s (u ε) ▸ posAverageTrajectory_nonneg _ _) hw
    hdata.psd.isHermitian.isSymm
  rw [hx, inv_smul_posIntegratedTrajectoryRescaled, inv_pow] at hgap
  rw [posLassoMin_eq_of_isPositiveLassoMinimizer M r lambda s (x_lasso s) (hx_lasso s hs)]
  linarith only [hgap.trans_le ((inv_mul_le_iff₀ (pow_pos hs 2)).2 hε)]

/--
Section 4.6 final estimate: the `Δε` control implies the positive-lasso
objective suboptimality bound of Theorem 3.2.

Informal proof reference: `docs/Lasso.md`, Section 4.6.

Informal Proof Outline:
1. Use `positiveLassoObjective_eq_energy` to rewrite the objective gap
   `Lasso(xε) - Lasso(x)` as `1/s^2 * E^\varepsilon(s)`.
2. Apply `positive_energy_differential_inequality` to bound the derivative of `E^\varepsilon(\tau)`.
3. Integrate this bound from `τ = 0` to `τ = s`.
4. Use `initial_positive_energy_zero` to show that the integral evaluates
   exactly to `E^\varepsilon(s)`.
5. Substitute the integrated `Δ^\varepsilon(τ)` bound from `positive_path_delta_bound`.
6. Conclude the limit bound for `E^\varepsilon(s) / s^2`, which matches
   `suboptimalityGap` as `ε → 0`.
-/
theorem positive_path_energy_bound
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular :
      LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  exact positive_path_energy_bound_of_integrated_bound M r lambda u hdata x_lasso hx_lasso w
    hdual_selected
    (positive_energy_integrated_bound M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w
      hdual hdual_selected h_regular h_lipschitz h_local_affine)

/--
Monotone-case analogue of `positive_path_energy_bound`: the same positive-lasso suboptimality
bound, with `h_local_affine` replaced by coordinatewise monotonicity `h_mono` of
`z = scaledPrimalPath x_lasso`.

Informal proof: purely mechanical — identical to `positive_path_energy_bound`'s proof
verbatim (the algebraic identification of the objective gap with `s⁻² · Eᵋ(s)` via
`positiveLassoObjective_eq_energy`, `posLassoMin_eq_of_isPositiveLassoMinimizer`, etc. does not
touch `h_local_affine`/`h_mono` at all), with the single substitution of
`positive_energy_integrated_bound_of_monotone` for `positive_energy_integrated_bound` to obtain
`⟨C, hC_pos, h_energy_bound⟩`. Citation: `docs/Lasso.md`, Section 4.6 (concluding calculation
of Theorem 3.2), and Sec. 3.1/4.7 for the monotone specialization.
-/
theorem positive_path_energy_bound_of_monotone
    (M Mdagger : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (w : ℝ → EuclideanSpace ℝ ι)
    (hdual : ParametricLCPDualRegular M Mdagger r lambda w)
    (hdual_selected : ∀ μ, 0 ≤ μ →
      isParametricLCP M r lambda μ (scaledPrimalPath x_lasso μ) (w μ))
    (h_regular :
      LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso))
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_mono : ∀ ν ν', 0 ≤ ν → ν ≤ ν' → ∀ i, ν * (x_lasso ν).ofLp i ≤ ν' * (x_lasso ν').ofLp i) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      positiveLassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  exact positive_path_energy_bound_of_integrated_bound M r lambda u hdata x_lasso hx_lasso w
    hdual_selected
    (positive_energy_integrated_bound_of_monotone M Mdagger r lambda β u hdata hβ hu x_lasso
      hx_lasso w hdual hdual_selected h_regular h_lipschitz h_mono)

end Lasso
