/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.Optimization.Lasso.Bounds.IntegratedEnergy
public import LeanMachineLearning.Optimization.Lasso.SignedReduction
public import LeanMachineLearning.Optimization.Lasso.Bounds.PathVariation
import LeanMachineLearning.Optimization.Lasso.PositivePathRegularity

/-!
# Theorems on the Lasso Regularization Path

The averaged trajectory of a diagonal linear network with small initialization connects to the
lasso regularization path.

## Main results

* `pos_lasso_connection_approx`, `pos_lasso_connection_monotone`: Theorems 3.2 and 3.1, for the
  positive network and the positive lasso.
* `lasso_connection_approx`, `lasso_connection_monotone`: Theorems 2.2 and 2.1, for the signed
  network and the lasso.

The signed theorems follow from the positive ones by the reductions of
`Optimization/Lasso/SignedReduction.lean`.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

/-! ## Positive-lasso main theorems -/

/--
Theorem 3.2: an approximate connection to the positive lasso minimum in the
general case.

Informal proof reference: `docs/Lasso.md`, Section 4.6.  This theorem is now
placed after the delta and energy estimates that prove it.

**Hypotheses beyond `docs/Lasso.md`:** the paper's Theorem 3.2 states only that
`μ ↦ x(μ)` is absolutely continuous on compact subsets of `(0, ∞)` (`h_regular` here). The two
additional hypotheses `h_lipschitz`/`h_local_affine` on the *selected* scaled path are a
deliberate, documented departure needed to make the differentiate-then-integrate argument of
Section 4.6 rigorous (the paper's own proof writes `d z_i(s)/ds` freely without addressing
differentiability); they match what this codebase's Delta-bound half
(`Bounds/Delta.lean`'s `positive_path_delta_bound`) already independently required. See
`docs/Lasso_formalization_report.md` for the full discussion.
-/
theorem pos_lasso_connection_approx
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_regular : LocallyAbsolutelyContinuousOnPositiveCompacts x_lasso)
    (h_lipschitz : LocallyLipschitzOnCompacts (scaledPrimalPath x_lasso))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable x_lasso) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      lassoObjective M r lambda s
        (posAverageTrajectory (u ε) (posTimeFromRescaled ε s))
      ≤ posLassoMin M r lambda s +
        C * suboptimalityGap lambda s (positiveZDownward x_lasso s) + δ := by
  obtain ⟨Mdagger, w, hdual, hdual_selected⟩ :=
    exists_dual_certificate_for_positive_path M r lambda x_lasso hdata hx_lasso
  have h_reg_nonneg :
      LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso) :=
    scaledPrimalPath_regular_of_path_regular
      M r lambda x_lasso hdata hx_lasso h_regular
  exact positive_path_energy_bound
    M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso w hdual hdual_selected h_reg_nonneg
    h_lipschitz h_local_affine

/--
Theorem 3.1: under monotonicity, the positive average trajectory exactly
connects to the positive lasso minimum.

Informal proof reference: `docs/Lasso.md`, Section 4.7.  Unlike the earlier
skeleton, this statement no longer assumes compact-interval regularity as an
extra hypothesis; that regularity is supplied by `monotone_positive_path_regular`.
-/
theorem pos_lasso_connection_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β : EuclideanSpace ℝ ι)
    (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda) (hβ : NonzeroCoordinates β)
    (hu : ∀ ε > 0, posDlnGradientFlow M r lambda ε β (u ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsPositiveLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i, MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    Tendsto
      (fun ε =>
        lassoObjective M r lambda s
          (posAverageTrajectory (u ε) (posTimeFromRescaled ε s)))
      (𝓝[>] 0) (𝓝 (posLassoMin M r lambda s)) := by
  /-
  Informal proof. Lemma 4.12 supplies the regularity needed by Theorem 3.2. A coordinatewise
  nondecreasing Lipschitz path `z` has nonnegative derivative wherever it is differentiable, so
  `positiveZDownward x_lasso s = 0` and the upper bound of
  `positive_path_energy_bound_of_monotone` has no error term. The averaged positive trajectory is
  feasible, which gives the matching lower bound. See Sections 4.6--4.7 of
  <https://arxiv.org/abs/2509.18766>.
  -/
  have h_mono := scaledPrimalPath_mono_of_monotoneOn M r lambda x_lasso hx_lasso h_monotone
  have h_lipschitz := monotone_positive_path_lipschitz M r lambda x_lasso hdata hx_lasso h_monotone
  have h_regular := h_lipschitz.absolutelyContinuous
  obtain ⟨Mdagger, w, hdual, hdual_selected⟩ :=
    exists_dual_certificate_for_positive_path M r lambda x_lasso hdata hx_lasso
  obtain ⟨C, -, h_bound⟩ :=
    positive_path_energy_bound_of_monotone M Mdagger r lambda β u hdata hβ hu x_lasso hx_lasso
      w hdual hdual_selected h_regular h_lipschitz h_mono
  have hgap : suboptimalityGap lambda s (positiveZDownward x_lasso s) = 0 := by
    rw [positiveZDownward_eq_zero_of_monotone x_lasso s hs.le h_regular h_mono]
    simp [suboptimalityGap]
  have hlb : ∀ ε, posLassoMin M r lambda s ≤ lassoObjective M r lambda s
      (posAverageTrajectory (u ε) (posTimeFromRescaled ε s)) := fun ε => by
    rw [posLassoMin_eq_of_isPositiveLassoMinimizer M r lambda s (x_lasso s) (hx_lasso s hs)]
    exact isMinOn_iff.mp (hx_lasso s hs).2 _ (posAverageTrajectory_nonneg _ _)
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun ε => ha.trans_le (hlb ε), fun a ha => ?_⟩
  filter_upwards [h_bound s hs ((a - posLassoMin M r lambda s) / 2) (by linarith only [ha])]
    with ε hε
  rw [hgap, mul_zero, add_zero] at hε
  linarith only [ha, hε]

/-! ## Signed-lasso main theorems -/

/-- Sections 5.1--5.2 of `docs/Lasso.md`: the averaged signed trajectory is the difference of the
two halves of the averaged augmented positive trajectory, so its lasso objective is at most the
augmented positive objective (Lemma 5.1(1)). -/
private lemma lassoObjective_averageTrajectory_le
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) {lambda s : ℝ} (hpenalty : 0 ≤ lambda + 1 / s)
    {w : ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} (hw : Continuous w) (ε : ℝ) :
    lassoObjective M r lambda s (averageTrajectory w (timeFromRescaled ε s)) ≤
      lassoObjective (augmentedMatrix M) (augmentedVector r) lambda s
        (posAverageTrajectory (fun τ => signedToPositiveWeights (w (2 * τ)))
          (posTimeFromRescaled ε s)) := by
  rw [signed_average_eq_split_positive_average w (timeFromRescaled ε s) hw,
    ← posTimeFromRescaled_eq_half_timeFromRescaled]
  exact lasso_split_objective_le M r lambda s _ hpenalty

/--
Theorem 2.2: an approximate connection to the lasso minimum in the general case.

Informal proof reference: `docs/Lasso.md`, Section 5.2.2.  This declaration now
appears after both `dln_dynamics_reduction` and `lasso_objective_reduction`,
matching the proof sketch.

Informal proof (Section 5.2.2): let `y(μ) = signedCanonicalSplit (x_lasso μ)`. By Lemma
5.1(2) (`lasso_minimizer_to_augmented_positive_minimizer`), `y` minimizes the augmented
positive lasso; by `signedCanonicalSplit_path_regular`, `y` inherits local absolute
continuity from `x_lasso`. The signed-to-positive dynamics reduction
(`dln_dynamics_reduction`) exhibits `u_pos ε τ = signedToPositiveWeights (w ε (2τ))` as a
positive DLN flow for the augmented data from `signedToPositiveInitialization β γ`
(nondegenerate via `signed_initialization_nondegenerate_iff` since `hβγ` holds). Applying
Theorem 3.2 (`pos_lasso_connection_approx`) to this augmented system bounds
`lassoObjective_aug(posAverageTrajectory u_pos ...)` above by
`posLassoMin_aug + C·suboptimalityGap(positiveZDownward y s) + δ`, eventually as `ε → 0`.
`posLassoMin_aug = lassoMin` (Lemma 5.1(3), `lasso_min_eq_augmented_pos_lasso_min`) and
`positiveZDownward y s = signedZDownward x_lasso s`
(`positiveZDownward_signedCanonicalSplit_eq`). Finally,
`averageTrajectory (w ε) = splitDifference (posAverageTrajectory u_pos ...)`
(`signed_average_eq_split_positive_average`, with time scalings matched via
`posTimeFromRescaled_eq_half_timeFromRescaled`), and Lemma 5.1(1)
(`lasso_split_objective_le`) bounds the signed objective above by the augmented positive
objective, giving the chain of inequalities in Sec. 5.2.2 of
<https://arxiv.org/abs/2509.18766>.
-/
theorem lasso_connection_approx
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β γ : EuclideanSpace ℝ ι)
    (w : ℝ → ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (hdata : ProblemData M r lambda)
    (hβγ : ∀ i, β i ≠ γ i ∧ β i ≠ -γ i)
    (hw : ∀ ε > 0, dlnGradientFlow M r lambda ε β γ (w ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsLassoMinimizer M r lambda μ (x_lasso μ))
    (h_regular : LocallyAbsolutelyContinuousOnPositiveCompacts x_lasso)
    (h_lipschitz : LocallyLipschitzOnCompacts
      (scaledPrimalPath (fun μ => signedCanonicalSplit (x_lasso μ))))
    (h_local_affine : ScaledPrimalPathLocallyAffineAtDifferentiable
      (fun μ => signedCanonicalSplit (x_lasso μ))) :
    ∃ C > 0, ∀ s > 0, ∀ δ > 0, ∀ᶠ ε in 𝓝[>] 0,
      lassoObjective M r lambda s (averageTrajectory (w ε) (timeFromRescaled ε s))
      ≤ lassoMin M r lambda s +
        C * suboptimalityGap lambda s (signedZDownward x_lasso s) + δ := by
  set y : ℝ → EuclideanSpace ℝ (ι ⊕ ι) := fun μ => signedCanonicalSplit (x_lasso μ) with hy_def
  set u_pos : ℝ → ℝ → EuclideanSpace ℝ (ι ⊕ ι) :=
    fun ε τ => signedToPositiveWeights ((w ε) (2 * τ)) with hu_pos_def
  have hpenalty : ∀ μ : ℝ, 0 < μ → 0 ≤ lambda + 1 / μ := fun μ hμ =>
    add_nonneg hdata.lambda_nonneg (one_div_pos.2 hμ).le
  have hdata_aug : ProblemData (augmentedMatrix M) (augmentedVector r) lambda :=
    augmented_problem_data M r lambda hdata
  have hβ_aug : NonzeroCoordinates (signedToPositiveInitialization β γ) :=
    (signed_initialization_nondegenerate_iff β γ).mpr hβγ
  have hu_aug : ∀ ε > 0, posDlnGradientFlow (augmentedMatrix M) (augmentedVector r) lambda ε
      (signedToPositiveInitialization β γ) (u_pos ε) :=
    fun ε hε => dln_dynamics_reduction M r lambda hdata.psd.isHermitian.isSymm β γ w ε (hw ε hε)
  have hy_pos : ∀ μ > 0,
      IsPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ (y μ) :=
    fun μ hμ => lasso_minimizer_to_augmented_positive_minimizer M r lambda μ (x_lasso μ)
      (hpenalty μ hμ) (hx_lasso μ hμ)
  have h_regular_aug : LocallyAbsolutelyContinuousOnPositiveCompacts y :=
    signedCanonicalSplit_path_regular x_lasso h_regular
  obtain ⟨C, hC_pos, h_pos_bound⟩ :=
    pos_lasso_connection_approx (augmentedMatrix M) (augmentedVector r) lambda
      (signedToPositiveInitialization β γ) u_pos hdata_aug hβ_aug hu_aug y hy_pos h_regular_aug
      h_lipschitz h_local_affine
  refine ⟨C, hC_pos, fun s hs δ hδ => ?_⟩
  have h_reg_scaled_y : LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath y) :=
    scaledPrimalPath_regular_of_path_regular (augmentedMatrix M) (augmentedVector r) lambda y
      hdata_aug hy_pos h_regular_aug
  have hZeq : positiveZDownward y s = signedZDownward x_lasso s :=
    positiveZDownward_signedCanonicalSplit_eq x_lasso h_reg_scaled_y s hs.le
  have h_min_eq :
      posLassoMin (augmentedMatrix M) (augmentedVector r) lambda s = lassoMin M r lambda s :=
    (lasso_min_eq_augmented_pos_lasso_min M r lambda s (hpenalty s hs) (x_lasso s)
      (hx_lasso s hs)).symm
  have h_bound := h_pos_bound s hs δ hδ
  rw [hZeq, h_min_eq] at h_bound
  filter_upwards [h_bound, self_mem_nhdsWithin] with ε hεb hε
  exact (lassoObjective_averageTrajectory_le M r (hpenalty s hs)
    (hw ε hε).cont_diff.continuous ε).trans hεb

/--
Theorem 2.1: under monotonicity, the signed average trajectory exactly connects
to the lasso minimum.

Informal proof reference: `docs/Lasso.md`, Section 5.2.1.  The earlier skeleton
required an extra `h_regular`; this version follows the paper-level theorem
statement and leaves regularity to the positive monotone theorem plus reductions.

Informal proof (Section 5.2.1): write `x = x_lasso`, `y(μ) = signedCanonicalSplit (x μ)
= (x(μ)₊, x(μ)₋)`.  By Lemma 5.1(2) (`lasso_minimizer_to_augmented_positive_minimizer`),
`y(μ)` minimizes the augmented positive lasso; by the vanishing-near-zero argument for
`z(μ) = μ x(μ)` (`signedCanonicalSplit_scaled_monotonicity`), `μ ↦ μ y(μ)` is
coordinatewise nondecreasing on `(0,∞)`.  The signed-to-positive dynamics reduction
(`dln_dynamics_reduction`) shows `u_pos ε τ = signedToPositiveWeights (w ε (2τ))` is a
positive DLN flow for the augmented data from the augmented initialization
(`signedToPositiveInitialization β γ`, nondegenerate by
`signed_initialization_nondegenerate_iff` since `hβγ` holds).  Applying
`pos_lasso_connection_monotone` to this augmented system gives
`lassoObjective_aug(posAverageTrajectory u_pos ...) → posLassoMin_aug`, and
`posLassoMin_aug = lassoMin` by Lemma 5.1(3) (`lasso_min_eq_augmented_pos_lasso_min`).
Since `averageTrajectory (w ε) = splitDifference (posAverageTrajectory u_pos ...)`
(`signed_average_eq_split_positive_average`, matching the time scalings via
`posTimeFromRescaled_eq_half_timeFromRescaled`), Lemma 5.1(1)
(`lasso_split_objective_le`) bounds the signed objective above by the augmented
positive objective, while `lassoMin ≤` any signed objective value trivially (it is an
infimum).  The signed objective is thus squeezed between the constant `lassoMin` and a
sequence converging to `lassoMin`, giving the result. See Sec. 5.2.1 of
<https://arxiv.org/abs/2509.18766>.
-/
theorem lasso_connection_monotone
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (β γ : EuclideanSpace ℝ ι)
    (s : ℝ) (hs : 0 < s)
    (w : ℝ → ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (hdata : ProblemData M r lambda)
    (hβγ : ∀ i, β i ≠ γ i ∧ β i ≠ -γ i)
    (hw : ∀ ε > 0, dlnGradientFlow M r lambda ε β γ (w ε))
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (hx_lasso : ∀ μ > 0, IsLassoMinimizer M r lambda μ (x_lasso μ))
    (h_monotone : ∀ i,
      MonotoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0) ∨
        AntitoneOn (fun μ => μ * x_lasso μ i) (Set.Ioi 0)) :
    Tendsto
      (fun ε =>
        lassoObjective M r lambda s (averageTrajectory (w ε) (timeFromRescaled ε s)))
      (𝓝[>] 0) (𝓝 (lassoMin M r lambda s)) := by
  set y : ℝ → EuclideanSpace ℝ (ι ⊕ ι) := fun μ => signedCanonicalSplit (x_lasso μ) with hy_def
  set u_pos : ℝ → ℝ → EuclideanSpace ℝ (ι ⊕ ι) :=
    fun ε τ => signedToPositiveWeights ((w ε) (2 * τ)) with hu_pos_def
  have hpenalty : ∀ μ : ℝ, 0 < μ → 0 ≤ lambda + 1 / μ := fun μ hμ =>
    add_nonneg hdata.lambda_nonneg (one_div_pos.2 hμ).le
  have hdata_aug : ProblemData (augmentedMatrix M) (augmentedVector r) lambda :=
    augmented_problem_data M r lambda hdata
  have hβ_aug : NonzeroCoordinates (signedToPositiveInitialization β γ) :=
    (signed_initialization_nondegenerate_iff β γ).mpr hβγ
  have hu_aug : ∀ ε > 0, posDlnGradientFlow (augmentedMatrix M) (augmentedVector r) lambda ε
      (signedToPositiveInitialization β γ) (u_pos ε) :=
    fun ε hε => dln_dynamics_reduction M r lambda hdata.psd.isHermitian.isSymm β γ w ε (hw ε hε)
  have hy_pos : ∀ μ > 0,
      IsPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ (y μ) :=
    fun μ hμ => lasso_minimizer_to_augmented_positive_minimizer M r lambda μ (x_lasso μ)
      (hpenalty μ hμ) (hx_lasso μ hμ)
  have h_monotone_aug : ∀ j : ι ⊕ ι, MonotoneOn (fun μ => μ * y μ j) (Set.Ioi 0) :=
    signedCanonicalSplit_scaled_monotonicity M r lambda x_lasso hdata hx_lasso h_monotone
  have h_pos_tendsto :=
    pos_lasso_connection_monotone (augmentedMatrix M) (augmentedVector r) lambda
      (signedToPositiveInitialization β γ) s hs u_pos hdata_aug hβ_aug hu_aug y hy_pos
      h_monotone_aug
  have h_min_eq :
      posLassoMin (augmentedMatrix M) (augmentedVector r) lambda s = lassoMin M r lambda s :=
    (lasso_min_eq_augmented_pos_lasso_min M r lambda s (hpenalty s hs) (x_lasso s)
      (hx_lasso s hs)).symm
  rw [h_min_eq] at h_pos_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_pos_tendsto ?_ ?_
  · -- `lassoMin M r lambda s` lower-bounds every value of the signed objective, since
    -- `lassoMin` is the infimum of `lassoObjective` and `x_lasso s` witnesses the
    -- boundedness needed to apply `ciInf_le`.
    refine .of_forall fun ε => ciInf_le ⟨lassoObjective M r lambda s (x_lasso s), ?_⟩ _
    rintro _ ⟨z, rfl⟩
    exact isMinOn_iff.mp (hx_lasso s hs) z (Set.mem_univ z)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lassoObjective_averageTrajectory_le M r (hpenalty s hs)
      (hw ε hε).cont_diff.continuous ε

end Lasso
