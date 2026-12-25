/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Definitions
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnInterval

/-!
# The mirror flow of the positive network in rescaled time

For the positive diagonal linear network, this file studies the integrated trajectory
`zᵋ = posIntegratedTrajectoryRescaled` and the mirror variable `wᵋ = posRescaledMirrorVariable` in
rescaled time (Section 4.3 of `docs/Lasso.md`).

## Main results

* `positive_integrated_mirror_equation`: `wᵋ(τ) = wᵋ(0) - τ r + M zᵋ(τ) + τ λ 𝟙`.
* `posIntegratedTrajectoryRescaled_hasDerivAt`: the derivative of `zᵋ` is the effective parameter.
* `rescaled_mirror_lower_bound`, `rescaled_mirror_upper_bound`: bounds on the coordinates of `wᵋ`,
  uniform in small `ε`.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]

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

/-- The derivative of the rescaled integrated trajectory is the effective parameter: the factor
`log (1 / ε) / 4` from the time change `posTimeFromRescaled` cancels the outer factor. -/
lemma posIntegratedTrajectoryRescaled_hasDerivAt {ι : Type*} [Finite ι]
    (ε : ℝ) (u_eps : ℝ → EuclideanSpace ℝ ι) (τ : ℝ)
    (h_cont_u : Continuous u_eps)
    (h_log_ne_zero : Real.log (1 / ε) ≠ 0) :
    HasDerivAt (fun ρ => posIntegratedTrajectoryRescaled ε u_eps ρ)
      (posEffectiveParameter u_eps (posTimeFromRescaled ε τ)) τ := by
  have := Fintype.ofFinite ι
  set c := (4 : ℝ) / Real.log (1 / ε)
  set t_ετ := posTimeFromRescaled ε τ
  have h_z_deriv : HasDerivAt (posIntegratedTrajectory u_eps)
      (posEffectiveParameter u_eps t_ετ) t_ετ :=
    hasDerivAt_posIntegratedTrajectory u_eps (continuous_coordinateSquare.comp h_cont_u) t_ετ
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

/-- For all sufficiently small `ε`, every coordinate of `xᵋ(τ)` is at most some `X > 0`, uniformly
in `τ ∈ [0, s]`; a consequence of `pos_trajectory_uniform_bound`. -/
lemma uniform_trajectory_coordinate_bound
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
/-- Lower bound `wᵋ_i(τ) ≥ -C_low / log (1 / ε)` for the rescaled mirror variable. The uniform upper
bound `xᵋ_i ≤ X` gives `log xᵋ_i ≤ max 1 (log X) = C_low`. -/
lemma rescaled_mirror_lower_bound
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

/-- If `ε ≤ exp (-M)`, then `M ≤ log (1 / ε)`. -/
lemma le_log_one_div_of_le_exp_neg {ε M : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ Real.exp (-M)) :
    M ≤ Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]
  linarith [(Real.log_le_iff_le_exp hε_pos).2 hε_le]

/-- The rescaled mirror variable at time `0`: `𝟙 - wᵋ(0) = log β² / log (1 / ε)`. -/
lemma posRescaledMirrorVariable_zero_eq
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
lemma posIntegratedTrajectoryRescaled_zero (ε : ℝ) (u : ℝ → EuclideanSpace ℝ ι) :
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
lemma rescaled_mirror_upper_bound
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

/-- A bound on the norm of the effective parameter at nonnegative times bounds the derivative of the
rescaled integrated trajectory. -/
lemma posIntegratedTrajectoryRescaled_deriv_bound {ι : Type*} [Fintype ι]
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

end Lasso
