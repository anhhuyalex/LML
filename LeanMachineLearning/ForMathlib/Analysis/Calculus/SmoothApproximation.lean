/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Smooth approximation of Lipschitz functions and of locally bounded functions

Convolution with smooth bump functions gives two approximation results in which the approximating
functions keep the bounds of the given function.

## Main declarations

* `LipschitzWith.convolution_lsmul`: the Lipschitz constant of a convolution.
* `LipschitzWith.exists_contDiff_abs_sub_le`: a `K`-Lipschitz function on the line is within `ε` of
  a `C^∞` function that is `K`-Lipschitz and has a Lipschitz derivative.
* `ConvexOn.convolution_lsmul`: convolution with a nonnegative function preserves convexity.
* `LipschitzWith.exists_contDiff_convexOn_abs_sub_le`: the approximation of a convex Lipschitz
  function by convex functions.
* `LipschitzWith.exists_seq_contDiff_tendsto`: smooth approximation of a Lipschitz map together with
  its derivative.
* `MeasureTheory.LocallyIntegrable.exists_seq_contDiff_tendsto_ae`: a locally integrable function is
  the limit almost everywhere of `C^∞` functions with compact support, each of which is bounded at a
  point by every bound of the function on the unit ball around the point. Mathlib has the density of
  these functions in `L^p`; here the pointwise bound is added, which is what dominated convergence
  with an exponential weight needs.
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap
open scoped NNReal ContDiff Convolution

section Lipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Convolution with an integrable function of compact support preserves Lipschitz functions:**
if `f` has the Lipschitz constant `K`, then `φ ⋆ f` has the constant `K * ∫ |φ|`. -/
theorem LipschitzWith.convolution_lsmul {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    LipschitzWith (K * (∫ y, |φ y| ∂μ).toNNReal) (φ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hi : ∀ x, Integrable (fun y => φ y • f (x - y)) μ := fun x =>
    hc.convolutionExists_left (lsmul ℝ ℝ) hφ hf.continuous.locallyIntegrable x
  refine .of_dist_le_mul fun x x' => ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (integral_nonneg fun _ => abs_nonneg _), dist_eq_norm]
  simp only [convolution_def, lsmul_apply]
  rw [← integral_sub (hi x) (hi x')]
  calc ‖∫ y, φ y • f (x - y) - φ y • f (x' - y) ∂μ‖
      ≤ ∫ y, |φ y| * (K * dist x x') ∂μ :=
        norm_integral_le_of_norm_le ((hφ.abs.integrable_of_hasCompactSupport
          hc.norm).mul_const _) (ae_of_all _ fun y => by
            rw [← smul_sub, norm_smul, ← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (by simpa using hf.dist_le_mul (x - y) (x' - y))
              (norm_nonneg _))
    _ = K * (∫ y, |φ y| ∂μ) * dist x x' := by rw [integral_mul_const]; ring

end Lipschitz

/-- **Convolution with a nonnegative function of compact support preserves convexity.** -/
theorem ConvexOn.convolution_lsmul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    [IsOrderedModule ℝ F] [OrderClosedTopology F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → F} (h : ConvexOn ℝ univ f) {φ : E → ℝ} (h0 : ∀ y, 0 ≤ φ y) (hc : HasCompactSupport φ)
    (hφ : Continuous φ) (hf : Continuous f) : ConvexOn ℝ univ (φ ⋆[lsmul ℝ ℝ, μ] f) :=
  integral_convexOn_of_integrand_ae convex_univ
    (ae_of_all _ fun y => ((h.translate_left (-y)).smul (h0 y)).congr fun x _ => by
      simp [sub_eq_add_neg])
    fun x _ => hc.convolutionExists_left (lsmul ℝ ℝ) hφ hf.locallyIntegrable x

/-- The smoothing of a Lipschitz function on the line, with the statement about convexity. -/
private theorem LipschitzWith.exists_contDiff_abs_sub_le_and_convexOn {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧ (∀ x, |g x - f x| ≤ ε) ∧
      (∃ K' : ℝ≥0, LipschitzWith K' (deriv g)) ∧ (ConvexOn ℝ univ f → ConvexOn ℝ univ g) := by
  have hδ : 0 < ε / (K + 1) := by positivity
  let φ : ContDiffBump (0 : ℝ) := ⟨ε / (K + 1) / 2, ε / (K + 1), half_pos hδ, half_lt_self hδ⟩
  have hfl := hf.continuous.locallyIntegrable (μ := volume)
  have hc := φ.hasCompactSupport_normed (μ := volume)
  have hd := fun x => hc.hasDerivAt_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed hfl x
  refine ⟨φ.normed volume ⋆[lsmul ℝ ℝ, volume] f, hc.contDiff_convolution_left _ φ.contDiff_normed
    hfl, ?_, fun x => ?_, ⟨_, (funext fun x => (hd x).deriv) ▸ hf.convolution_lsmul hc.deriv
      (φ.contDiff_normed.continuous_deriv (n := 1) le_rfl)⟩, fun h =>
        h.convolution_lsmul (φ.nonneg_normed) hc φ.continuous_normed hf.continuous⟩
  · convert hf.convolution_lsmul (μ := volume) hc φ.continuous_normed
    simp_rw [abs_of_nonneg (φ.nonneg_normed _), φ.integral_normed]
    simp
  · refine φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy => ?_
    have hy : dist y x < ε / (K + 1) := hy
    calc dist (f y) (f x) ≤ K * dist y x := hf.dist_le_mul y x
      _ ≤ (K + 1) * (ε / (K + 1)) := by gcongr; linarith
      _ = ε := by field_simp

/-- **Smoothing of a Lipschitz function on the line.** For every `ε > 0` there is a `C^∞` function
with the same Lipschitz constant, within `ε` of `f`, whose derivative is also Lipschitz. -/
theorem LipschitzWith.exists_contDiff_abs_sub_le {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧ (∀ x, |g x - f x| ≤ ε) ∧
      ∃ K' : ℝ≥0, LipschitzWith K' (deriv g) := by
  obtain ⟨g, h1, h2, h3, h4, -⟩ := hf.exists_contDiff_abs_sub_le_and_convexOn hε
  exact ⟨g, h1, h2, h3, h4⟩

/-- **Smoothing of a convex Lipschitz function on the line.** For every `ε > 0` there is a convex
`C^∞` function with the same Lipschitz constant, within `ε` of `f`, whose derivative is also
Lipschitz. -/
theorem LipschitzWith.exists_contDiff_convexOn_abs_sub_le {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (hc : ConvexOn ℝ univ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith K g ∧ (∀ x, |g x - f x| ≤ ε) ∧
      (∃ K' : ℝ≥0, LipschitzWith K' (deriv g)) ∧ ConvexOn ℝ univ g := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := hf.exists_contDiff_abs_sub_le_and_convexOn hε
  exact ⟨g, h1, h2, h3, h4, h5 hc⟩

/-- **Smooth functions with compact support that approximate a locally bounded function almost
everywhere.** Let `f` be locally integrable on a finite-dimensional space. There are `C^∞`
functions `g n` with compact support that converge to `f` almost everywhere, and at every point
every `g n` is bounded by each bound of `f` on the ball with the radius `1`. -/
theorem MeasureTheory.LocallyIntegrable.exists_seq_contDiff_tendsto_ae {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure E}
    [μ.IsAddHaarMeasure] {f : E → F} (hf : LocallyIntegrable f μ) :
    ∃ g : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x C, (∀ y ∈ ball x 1, ‖f y‖ ≤ C) → ‖g n x‖ ≤ C) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => Nat.one_div_pos_of_nat
  let φ : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨1 / (n + 1) / 2, 1 / (n + 1), half_pos (hpos n), half_lt_self (hpos n)⟩
  have hr : ∀ n, (φ n).rOut ≤ 1 := fun n => Nat.one_div_le_one_div (n := 0) n.zero_le |>.trans
    (by simp)
  let F' : ℕ → E → F := fun n => (closedBall 0 n).indicator f
  have hF : ∀ n, Integrable (F' n) μ := fun n =>
    (hf.integrableOn_isCompact (isCompact_closedBall 0 (n : ℝ))).integrable_indicator
      measurableSet_closedBall
  have hFc : ∀ n, HasCompactSupport (F' n) := fun n =>
    .intro (isCompact_closedBall 0 (n : ℝ)) fun x hx => indicator_of_notMem hx f
  refine ⟨fun n => (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] F' n, fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      (hF n).locallyIntegrable, fun n => (φ n).hasCompactSupport_normed.convolution _ (hFc n),
      fun n x C hC => ?_, ?_⟩
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (mem_ball_self one_pos))
    rw [← dist_zero_right]
    refine dist_convolution_le hC0 (φ n).support_normed_eq.subset (φ n).nonneg_normed
      (φ n).integral_normed (hF n).aestronglyMeasurable fun y hy => ?_
    rw [dist_zero_right]
    simp only [F']
    by_cases hyn : y ∈ closedBall (0 : E) n
    · rw [indicator_of_mem hyn]
      exact hC y (ball_subset_ball (hr n) hy)
    · rwa [indicator_of_notMem hyn, norm_zero]
  · filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := φ)
      (l := atTop) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
      (.of_forall fun n => by change (1 : ℝ) / (n + 1) ≤ 2 * (1 / (n + 1) / 2); linarith) hf]
      with x hx
    refine hx.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖ + 1⌉₊] with n hn
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ ball (0 : E) 1
    · have hxy : x - y ∈ closedBall (0 : E) n := mem_closedBall_zero_iff.2 (by
        linarith [norm_sub_le x y, mem_ball_zero_iff.1 hy, Nat.ceil_le.1 hn])
      simp only [F', indicator_of_mem hxy]
    · have h0 : (φ n).normed μ y = 0 := Function.notMem_support.1 fun h =>
        hy (ball_subset_ball (hr n) ((φ n).support_normed_eq (μ := μ) ▸ h))
      simp only [h0, map_zero, zero_apply]

/-- **Smooth functions that approximate a Lipschitz function together with its derivative.** Let
`f` be a `K`-Lipschitz map between finite-dimensional spaces. There are `C^∞` maps `g n` that are
`K`-Lipschitz, have their values in every closed convex set that contains the values of `f`, and
converge to `f` at every point, while their derivatives converge to the derivative of `f` almost
everywhere. -/
theorem LipschitzWith.exists_seq_contDiff_tendsto {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {K : ℝ≥0}
    (hf : LipschitzWith K f) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ g : ℕ → E → F, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, LipschitzWith K (g n)) ∧
      (∀ s : Set F, Convex ℝ s → IsClosed s → (∀ x, f x ∈ s) → ∀ n x, g n x ∈ s) ∧
      (∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => fderiv ℝ (g n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  let ρ (n : ℕ) : ContDiffBump (0 : E) := .shrinking one_pos n
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking one_pos
  have hl : LocallyIntegrable (fderiv ℝ f) μ := by
    borelize (E →L[ℝ] F)
    exact (locallyIntegrable_const (K : ℝ)).mono (measurable_fderiv ℝ f).aestronglyMeasurable
      (.of_forall fun x => (norm_fderiv_le_of_lipschitz ℝ hf).trans_eq (by simp))
  refine ⟨fun n => (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] f, fun n =>
    (ρ n).contDiff_normed_convolution hf.continuous.locallyIntegrable, fun n => ?_,
    fun s hs hsc hfs n x => (ρ n).normed_convolution_mem_of_convex hs hsc
      hf.continuous.locallyIntegrable (.of_forall hfs) x, fun x => ?_, ?_⟩
  · exact .of_dist_le_mul fun x y => (ρ n).dist_normed_convolution_le_of_dist_sub_le hf.continuous
      fun t _ => (hf.dist_le_mul _ _).trans_eq (by rw [dist_sub_right])
  · exact (ContDiffBump.tendstoUniformly_normed_convolution hρ hf.uniformContinuous).tendsto_at x
  · filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hρ
      (.of_forall fun n => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le) hl] with x hx
    exact hx.congr fun n => (hf.fderiv_normed_convolution (ρ n) x).symm

/-- A `C³` function with compact support has three bounded derivatives. -/
theorem HasCompactSupport.exists_forall_hasDerivAt_abs_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hfc : HasCompactSupport f) : ∃ D, ∀ t,
      (HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
        HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) t) t) ∧
      |deriv f t| ≤ D ∧ |deriv (deriv f) t| ≤ D ∧ |deriv (deriv (deriv f)) t| ≤ D := by
  have h1 : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2).1 hf).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := (contDiff_succ_iff_deriv (n := 1).1 h1).2.2
  obtain ⟨A, hA⟩ := hfc.deriv.exists_bound_of_continuous h1.continuous
  obtain ⟨B, hB⟩ := hfc.deriv.deriv.exists_bound_of_continuous h2.continuous
  obtain ⟨C, hC⟩ := hfc.deriv.deriv.deriv.exists_bound_of_continuous (h2.continuous_deriv le_rfl)
  refine ⟨max A (max B C), fun t => ⟨⟨(hf.differentiable (by norm_num) t).hasDerivAt,
    (h1.differentiable (by norm_num) t).hasDerivAt, (h2.differentiable (by norm_num) t).hasDerivAt⟩,
    (hA t).trans (le_max_left _ _), (hB t).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC t).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
