/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingStability
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensing
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedContinuousComp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRectangular
import LeanMachineLearning.ForMathlib.Probability.Moments.PseudoLipschitzAverage

/-!
# State evolution in compressed sensing for Lipschitz denoisers

State evolution for approximate message passing in compressed sensing
(`tendsto_measureReal_csAmp`) asks for denoisers with a Lipschitz derivative.  Here the denoisers
are only limits of such: they are Lipschitz, and their derivatives jump only near a set of measure
zero.  Soft thresholding is of this kind (`AMPCompressedSensingSoftThreshold`).

The proof compares the iteration with the one for smoothed denoisers on the event that the operator
norm of the matrix is bounded.  The two Onsager coefficients are close because only a small
proportion of the coordinates of the effective observation lies near a jump, which is read from
state evolution for the smoothed iteration.

## Main definitions

* `ProbabilityTheory.IsAmpApproximation`: smooth denoisers approximating Lipschitz ones.

## Main results

* `ProbabilityTheory.tendsto_measureReal_csAmp_joint_of_approximation`: state evolution at several
  times.
* `ProbabilityTheory.tendsto_measureReal_csAmp_of_approximation`: state evolution at one time.

## References

* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57, 2011, Theorem 2, which gives the statement for Lipschitz denoisers, for
  moments of the signal and noise, and almost surely.  The smoothing argument here is different.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 22.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- Smooth denoisers `g m` approximating the Lipschitz denoisers `η`, whose derivatives `η'` are
piecewise Lipschitz with jumps at the closed null sets `S t`: the `g m` have derivatives bounded
by `L`, are uniformly close to `η`, and `g' m` is close to `η'` away from shrinking neighbourhoods
of the jumps. -/
structure IsAmpApproximation (η η' : ℕ → ℝ → ℝ) (S : ℕ → Set ℝ) (g g' : ℕ → ℕ → ℝ → ℝ)
    (L J K : ℝ≥0) (M : ℕ → ℝ≥0) (e ρ : ℕ → ℝ) : Prop where
  isAmpDenoiser : ∀ m, IsAmpDenoiser (g m) (g' m) (fun _ => L) (fun _ => M m)
  lipschitzWith : ∀ t, LipschitzWith L (η t)
  abs_deriv_le : ∀ t x, |η' t x| ≤ L
  abs_deriv_sub_le_jump : ∀ r, 0 < r → ∀ t x y, |η' t x - η' t y| ≤ K * |x - y| +
    J * (Set.indicator (Metric.thickening r (S t)) 1 y + Set.indicator {z | r ≤ |x - z|} 1 y)
  isClosed_jumps : ∀ t, IsClosed (S t)
  volume_jumps : ∀ t, volume (S t) = 0
  tendsto_error : Tendsto e atTop (𝓝 0)
  error_nonneg : ∀ m, 0 ≤ e m
  tendsto_radius : Tendsto ρ atTop (𝓝 0)
  radius_pos : ∀ m, 0 < ρ m
  abs_sub_le : ∀ m t x, |g m t x - η t x| ≤ e m
  abs_deriv_sub_le : ∀ m t x, x ∉ Metric.thickening (ρ m) (S t) → |g' m t x - η' t x| ≤ e m

/-! ### State evolution -/

section Limit

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {η η' : ℕ → ℝ → ℝ} {S : ℕ → Set ℝ} {g g' : ℕ → ℕ → ℝ → ℝ} {L J K : ℝ≥0} {M : ℕ → ℝ≥0}
  {e ρ : ℕ → ℝ}

/-- Integrals along the state evolution field are continuous in the noise level and in the
integrand. -/
private theorem tendsto_integral_field (hμx : ∀ᵐ x ∂μx, |x| ≤ R) {σ : ℕ → ℝ} {σ₀ : ℝ}
    (hσ : Tendsto σ atTop (𝓝 σ₀)) {h : ℕ → ℝ → ℝ → ℝ} {h₀ : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ m, Measurable fun q : ℝ × ℝ => h m (q.1 + σ m * q.2) q.1)
    (hb : ∀ᶠ m in atTop, ∀ u x, |h m u x| ≤ C * (1 + u ^ 2 + x ^ 2))
    (hlim : ∀ (u x : ℝ) (v : ℕ → ℝ), Tendsto v atTop (𝓝 u) →
      Tendsto (fun m => h m (v m) x) atTop (𝓝 (h₀ u x))) :
    Tendsto (fun m => ∫ q, h m (q.1 + σ m * q.2) q.1 ∂μx.prod (gaussianReal 0 1)) atTop
      (𝓝 (∫ q, h₀ (q.1 + σ₀ * q.2) q.1 ∂μx.prod (gaussianReal 0 1))) := by
  have hq2 : Integrable (fun q : ℝ × ℝ => ‖q.2‖ ^ 2) (μx.prod (gaussianReal 0 1)) := by
    simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.comp_snd μx
  have hq1 : ∀ᵐ q ∂μx.prod (gaussianReal 0 1), |q.1| ≤ R :=
    (Measure.quasiMeasurePreserving_fst (ν := gaussianReal 0 1)).ae hμx
  have hA : Tendsto (fun m => σ m • ContinuousLinearMap.id ℝ ℝ) atTop
      (𝓝 (σ₀ • ContinuousLinearMap.id ℝ ℝ)) := hσ.smul_const _
  refine tendsto_integral_comp_clm_of_polynomial_growth hA hq2
    (F := fun m q z => h m (q.1 + z) q.1) (F₀ := fun q z => h₀ (q.1 + z) q.1)
    (B := fun _ => C * (1 + 3 * R ^ 2)) (integrable_const _) (D := 2 * C) ?_ ?_ ?_
  · exact .of_forall fun m => (hm m).aestronglyMeasurable
  · filter_upwards [hb] with m hm'
    filter_upwards [hq1] with q hq
    intro z
    have h1 : q.1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have h2 := add_sq_le (a := q.1) (b := z)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
    calc
      |h m (q.1 + z) q.1| ≤ C * (1 + (q.1 + z) ^ 2 + q.1 ^ 2) := hm' _ _
      _ ≤ C * (1 + 3 * R ^ 2) + 2 * C * z ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left h1 hC, mul_le_mul_of_nonneg_left h2 hC]
  · exact ae_of_all _ fun q z z₀ hz => hlim _ _ _ (tendsto_const_nhds.add hz)

/-- The smoothed denoisers converge to the limit along convergent arguments. -/
private theorem tendsto_approx_apply (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ)
    {u : ℝ} {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun m => g m t (w m)) atTop (𝓝 (η t u)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun m => e m + L * |w m - u|) (fun m => ?_) ?_
  · have h2 := (h.lipschitzWith t).dist_le_mul (w m) u
    rw [Real.dist_eq, Real.dist_eq] at h2
    rw [Real.norm_eq_abs]
    exact (abs_sub_le _ (η t (w m)) _).trans (add_le_add (h.abs_sub_le m t _) h2)
  · simpa using h.tendsto_error.add (((hw.sub_const u).abs).const_mul (L : ℝ))

/-- State evolution of the smoothed denoisers converges to that of the limit. -/
private theorem tendsto_csStateEvolution_approx (hμx : ∀ᵐ x ∂μx, |x| ≤ R) {v : ℝ}
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ) :
    Tendsto (fun m => csStateEvolution μx v α (g m) t) atTop
      (𝓝 (csStateEvolution μx v α η t)) := by
  induction t with
  | zero => simp only [csStateEvolution_zero]; exact tendsto_const_nhds
  | succ t ih =>
    simp only [csStateEvolution_succ]
    refine (Tendsto.const_mul α ?_).const_add v
    set g₀ := |η t 0| + 1 with hg₀
    have hL := L.coe_nonneg
    refine tendsto_integral_field hμx ((Real.continuous_sqrt.tendsto _).comp ih)
      (h := fun m u x => (g m t u - x) ^ 2) (h₀ := fun u x => (η t u - x) ^ 2)
      (C := 2 * (2 * g₀ ^ 2 + 2 * L ^ 2 + 1)) (by positivity) (fun m => ?_) ?_
      (fun u x w hw => ?_)
    · have := (h.isAmpDenoiser m).measurable t
      fun_prop
    · filter_upwards [h.tendsto_error.eventually (eventually_le_nhds one_pos)] with m hm u x
      have h1 : |g m t u| ≤ g₀ + L * |u| := by
        have h2 := (h.lipschitzWith t).dist_le_mul u 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero] at h2
        have h3 := h.abs_sub_le m t u
        have h4 := abs_sub_abs_le_abs_sub (g m t u) (η t u)
        have h5 := abs_sub_abs_le_abs_sub (η t u) (η t 0)
        linarith
      have h6 : g m t u ^ 2 ≤ 2 * g₀ ^ 2 + 2 * L ^ 2 * u ^ 2 := by
        have h7 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h7
        refine h7.trans (add_sq_le.trans_eq ?_)
        rw [mul_pow, sq_abs]
        ring
      have h8 : (g m t u - x) ^ 2 ≤ 2 * (g m t u ^ 2 + x ^ 2) := by
        rw [sub_eq_add_neg, ← neg_sq x]
        exact add_sq_le
      rw [abs_of_nonneg (sq_nonneg _)]
      refine h8.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      nlinarith [sq_nonneg (g₀ * u), sq_nonneg (g₀ * x), sq_nonneg (L * x : ℝ), sq_nonneg u,
        sq_nonneg x]
    · exact ((tendsto_approx_apply h t hw).sub_const x).pow 2

omit [IsProbabilityMeasure μx] in
/-- The state evolution field avoids a closed set of Lebesgue measure zero. -/
private theorem integral_indicator_field_eq_zero {T : Set ℝ} (hT : MeasurableSet T)
    (hT0 : volume T = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ q, T.indicator 1 (q.1 + σ * q.2) ∂μx.prod (gaussianReal 0 1) = (0 : ℝ) := by
  have hmap := integral_map
    (μ := μx.prod (gaussianReal 0 1)) (φ := fun q : ℝ × ℝ => q.1 + σ * q.2)
    (f := T.indicator (1 : ℝ → ℝ)) (by fun_prop)
    ((measurable_const.indicator hT).aestronglyMeasurable)
  rw [← hmap, integral_indicator_one hT, measureReal_def,
    absolutelyContinuous_map_add_mul_prod_gaussianReal μx hσ hT0, ENNReal.toReal_zero]

/-- The state evolution field puts little mass near a closed set of Lebesgue measure zero. -/
private theorem exists_integral_thickenedIndicator_lt {T : Set ℝ}
    (hT : IsClosed T) (hT0 : volume T = 0) {σ : ℝ} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, ∃ hτ : 0 < τ, ∫ q, (thickenedIndicator hτ (Metric.thickening τ T) (q.1 + σ * q.2) : ℝ)
      ∂μx.prod (gaussianReal 0 1) < ε := by
  have hτ (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have h0 := integral_indicator_field_eq_zero (μx := μx) hT.measurableSet hT0 hσ
  have hlim : Tendsto (fun n => ∫ q, (thickenedIndicator (hτ n) (Metric.thickening (1 / (n + 1)) T)
      (q.1 + σ * q.2) : ℝ) ∂μx.prod (gaussianReal 0 1)) atTop
      (𝓝 (∫ q, T.indicator 1 (q.1 + σ * q.2) ∂μx.prod (gaussianReal 0 1))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => Eventually.of_forall fun q => ?_)
      (Eventually.of_forall fun q => ?_)
    · exact (NNReal.continuous_coe.comp ((thickenedIndicator _ _).continuous.comp
        (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast thickenedIndicator_le_one _ _ _
    set u := q.1 + σ * q.2
    by_cases hu : u ∈ T
    · refine tendsto_const_nhds.congr fun n => ?_
      rw [thickenedIndicator_one _ _ (Metric.self_subset_thickening (hτ n) T hu),
        Set.indicator_of_mem hu]
      simp
    · obtain ⟨d, hd, hdu⟩ : ∃ d > 0, u ∉ Metric.thickening d T := by
        have h1 : u ∉ closure T := by rwa [hT.closure_eq]
        rw [Metric.closure_eq_iInter_thickening] at h1
        simpa using h1
      have h2 : ∀ᶠ n : ℕ in atTop, 2 * (1 / ((n : ℝ) + 1)) < d := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
        rw [mul_zero] at this
        exact this.eventually (eventually_lt_nhds hd)
      refine tendsto_const_nhds.congr' (h2.mono fun n hn => ?_)
      have h3 : u ∉ Metric.thickening (1 / (n + 1)) (Metric.thickening (1 / (n + 1)) T) := by
        exact fun h => hdu (Metric.thickening_mono
          (show (1 : ℝ) / (n + 1) + 1 / (n + 1) ≤ d by linarith) T
          (Metric.thickening_thickening_subset _ _ _ h))
      dsimp only
      rw [thickenedIndicator_zero _ _ h3, Set.indicator_of_notMem hu]
      simp
  obtain ⟨n, hn⟩ := ((h0 ▸ hlim).eventually (eventually_lt_nhds hε)).exists
  exact ⟨_, hτ n, hn⟩

/-- The mass of a neighbourhood of the jumps along the smoothed state evolution converges. -/
private theorem tendsto_integral_thickenedIndicator_field (hμx : ∀ᵐ x ∂μx, |x| ≤ R) {v : ℝ}
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ) {τ : ℝ} (hτ : 0 < τ) (T : Set ℝ) :
    Tendsto (fun m => ∫ q, (thickenedIndicator hτ T
        (q.1 + √(csStateEvolution μx v α (g m) t) * q.2) : ℝ) ∂μx.prod (gaussianReal 0 1))
      atTop (𝓝 (∫ q, (thickenedIndicator hτ T
        (q.1 + √(csStateEvolution μx v α η t) * q.2) : ℝ) ∂μx.prod (gaussianReal 0 1))) := by
  set ψ : ℝ → ℝ := fun u => thickenedIndicator hτ T u with hψ_def
  have hψc : Continuous ψ := NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous
  have hψ1 (u : ℝ) : |ψ u| ≤ 1 := by
    rw [hψ_def, NNReal.abs_eq]
    exact_mod_cast thickenedIndicator_le_one _ _ _
  exact tendsto_integral_field hμx ((Real.continuous_sqrt.tendsto _).comp
    (tendsto_csStateEvolution_approx hμx h t)) (h := fun _ u _ => ψ u) (h₀ := fun u _ => ψ u)
    zero_le_one (fun _ => by fun_prop) (Eventually.of_forall fun _ u x =>
      (hψ1 u).trans (by nlinarith [sq_nonneg u, sq_nonneg x]))
    (fun u _ v hv => (hψc.tendsto u).comp hv)

/-- The errors of the smoothed estimates have linear growth in the noise, uniformly. -/
private theorem exists_abs_csAmpError_le (h : IsAmpApproximation η η' S g g' L J K M e ρ)
    (s : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m x u, |x| ≤ R → |csAmpError (g m) s x u| ≤ C * (1 + |u|) := by
  obtain ⟨E, hE⟩ := h.tendsto_error.bddAbove_range
  have hE0 : 0 ≤ E := (h.error_nonneg 0).trans (hE ⟨0, rfl⟩)
  cases s with
  | zero =>
    refine ⟨|R|, abs_nonneg R, fun m x u hx => ?_⟩
    rw [csAmpError, abs_neg]
    exact (hx.trans (le_abs_self R)).trans
      (le_mul_of_one_le_right (abs_nonneg R) (by linarith [abs_nonneg u]))
  | succ s =>
    refine ⟨|η s 0| + E + L * |R| + |R| + L, by positivity, fun m x u hx => ?_⟩
    have hx' := hx.trans (le_abs_self R)
    have h1 := ((h.isAmpDenoiser m).lipschitzWith s).dist_le_mul (x + u) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at h1
    have h2 := abs_sub_abs_le_abs_sub (g m s (x + u)) (g m s 0)
    have h3 := abs_sub_abs_le_abs_sub (g m s 0) (η s 0)
    have h4 := (h.abs_sub_le m s 0).trans (hE ⟨m, rfl⟩)
    have h5 := mul_le_mul_of_nonneg_left ((abs_add_le x u).trans (add_le_add_left hx' _))
      L.coe_nonneg
    have h6 := abs_sub (g m s (x + u)) x
    have h7 : 0 ≤ (|η s 0| + E + L * |R| + |R|) * |u| := by positivity
    rw [csAmpError]
    nlinarith [L.coe_nonneg, abs_nonneg u]

/-- The errors of the smoothed estimates converge along convergent noises. -/
private theorem tendsto_csAmpError_approx (h : IsAmpApproximation η η' S g g' L J K M e ρ)
    (s : ℕ) (x : ℝ) {u : ℝ} {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 u)) :
    Tendsto (fun m => csAmpError (g m) s x (w m)) atTop (𝓝 (csAmpError η s x u)) := by
  cases s with
  | zero => exact tendsto_const_nhds
  | succ s => exact (tendsto_approx_apply h s (hw.const_add x)).sub_const x

/-- The covariances of the smoothed state evolution form positive semidefinite matrices, in the
form read by the recursion. -/
private theorem posSemidef_csStateCovariance_approx (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) {v : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α)
    (m s t : ℕ) :
    (!![Nat.casesOn s 0 (csStateEvolution μx v α (g m)), csStateCovariance μx v α (g m) s t;
      csStateCovariance μx v α (g m) s t,
      Nat.casesOn t 0 (csStateEvolution μx v α (g m))]).PosSemidef := by
  have hdiag (n : ℕ) : csStateCovariance μx v α (g m) n n =
      Nat.casesOn n 0 (csStateEvolution μx v α (g m)) := by
    cases n with
    | zero => exact csStateCovariance_zero_left ..
    | succ n => exact csStateCovariance_self hμx (h.isAmpDenoiser m).lipschitzWith hv hα n
  have h1 := posSemidef_of_csStateCovariance (A := Fin 2) hμx (h.isAmpDenoiser m).lipschitzWith hv
      hα ![s, t]
  have e : (Matrix.of fun a a' : Fin 2 =>
      csStateCovariance μx v α (g m) (![s, t] a) (![s, t] a')) =
      !![Nat.casesOn s 0 (csStateEvolution μx v α (g m)), csStateCovariance μx v α (g m) s t;
        csStateCovariance μx v α (g m) s t,
        Nat.casesOn t 0 (csStateEvolution μx v α (g m))] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [hdiag s, rfl, csStateCovariance_comm .., hdiag t]
  rwa [e] at h1

/-- The covariances of the smoothed state evolution converge to those of the limit. -/
private theorem tendsto_csStateCovariance_approx (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) {v : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α)
    (s t : ℕ) :
    Tendsto (fun m => csStateCovariance μx v α (g m) s t) atTop
      (𝓝 (csStateCovariance μx v α η s t)) := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t =>
      simp only [csStateCovariance_succ_succ]
      refine (Tendsto.const_mul α ?_).const_add v
      have hτ (n : ℕ) : Tendsto (fun m => Nat.casesOn (motive := fun _ => ℝ) n 0
          (csStateEvolution μx v α (g m))) atTop
          (𝓝 (Nat.casesOn (motive := fun _ => ℝ) n 0 (csStateEvolution μx v α η))) := by
        cases n with
        | zero => exact tendsto_const_nhds
        | succ n => exact tendsto_csStateEvolution_approx hμx h n
      set Q := fun m => !![Nat.casesOn (motive := fun _ => ℝ) s 0 (csStateEvolution μx v α (g m)),
        csStateCovariance μx v α (g m) s t; csStateCovariance μx v α (g m) s t,
        Nat.casesOn (motive := fun _ => ℝ) t 0 (csStateEvolution μx v α (g m))] with hQ
      have hQlim : Tendsto Q atTop (𝓝 !![Nat.casesOn s 0 (csStateEvolution μx v α η),
          csStateCovariance μx v α η s t; csStateCovariance μx v α η s t,
          Nat.casesOn t 0 (csStateEvolution μx v α η)]) := by
        refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
        fin_cases i <;> fin_cases j
        exacts [hτ s, ih t, ih t, hτ t]
      have hQm (m : ℕ) : (Q m).PosSemidef :=
        posSemidef_csStateCovariance_approx hμx h hv hα m s t
      have hQ₀ := isClosed_setOfPred_posSemidef.mem_of_tendsto hQlim (Eventually.of_forall hQm)
      obtain ⟨C, hC, hb⟩ := exists_abs_csAmpError_le (R := R) h s
      obtain ⟨D, hD, hb'⟩ := exists_abs_csAmpError_le (R := R) h t
      have hmeas {η : ℕ → ℝ → ℝ} (hη : ∀ t, Measurable (η t)) (n : ℕ) (i : Fin 2) :=
        measurable_csAmpError hη n (measurable_fst (α := ℝ) (β := EuclideanSpace ℝ (Fin 2)))
          (z := fun q => q.2 i) (by fun_prop)
      have hg (m n : ℕ) := (h.isAmpDenoiser m).measurable n
      have hη (n : ℕ) : Measurable (η n) := (h.lipschitzWith n).continuous.measurable
      refine tendsto_integral_prod_multivariateGaussian hQm hQ₀ hQlim
        (F := fun m q => csAmpError (g m) s q.1 (q.2 0) * csAmpError (g m) t q.1 (q.2 1))
        (F₀ := fun q => csAmpError η s q.1 (q.2 0) * csAmpError η t q.1 (q.2 1))
        (fun m => ((hmeas (hg m) s 0).mul (hmeas (hg m) t 1)).stronglyMeasurable)
        ((hmeas hη s 0).mul (hmeas hη t 1)).stronglyMeasurable (D := 2 * C * D)
        (p := 2) (hμx.mono fun x hx m z => ?_) fun x z z₀ hz => ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 (i : Fin 2) : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
        refine (mul_le_mul ((hb m x _ hx).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (h1 0) 1) hC)) ((hb' m x _ hx).trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (h1 1) 1) hD)) (abs_nonneg _) (by positivity)).trans ?_
        nlinarith [mul_nonneg (mul_nonneg hC hD) (sq_nonneg (1 - ‖z‖))]
      · have hi (i : Fin 2) : Tendsto (fun m => z m i) atTop (𝓝 (z₀ i)) :=
          ((PiLp.continuous_apply 2 _ i).tendsto z₀).comp hz
        exact (tendsto_csAmpError_approx h s x (hi 0)).mul
          (tendsto_csAmpError_approx h t x (hi 1))

/-- The variance of the noise at time `t` is the covariance of that time with itself, for Lipschitz
denoisers as well. -/
theorem csStateCovariance_self_of_approximation (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) {v : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) (t : ℕ) :
    csStateCovariance μx v α η (t + 1) (t + 1) = csStateEvolution μx v α η t :=
  tendsto_nhds_unique (tendsto_csStateCovariance_approx hμx h hv hα (t + 1) (t + 1))
    ((tendsto_csStateEvolution_approx hμx h t).congr fun m =>
      (csStateCovariance_self hμx (h.isAmpDenoiser m).lipschitzWith hv hα t).symm)

/-- The limit of the test function along the smoothed covariances. -/
private theorem tendsto_integral_test_joint {A : Type*} [Fintype A] [DecidableEq A]
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (h : IsAmpApproximation η η' S g g' L J K M e ρ) {v : ℝ}
    (hv : 0 ≤ v) (hα : 0 ≤ α) (k : A → ℕ) {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ}
    (hC : 0 ≤ Cψ) (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) :
    Tendsto (fun m => ∫ q, ψ (fun a => q.1 + q.2 a, q.1) ∂μx.prod (multivariateGaussian 0
        (Matrix.of fun a a' => csStateCovariance μx v α (g m) (k a + 1) (k a' + 1)))) atTop
      (𝓝 (∫ q, ψ (fun a => q.1 + q.2 a, q.1) ∂μx.prod (multivariateGaussian 0
        (Matrix.of fun a a' => csStateCovariance μx v α η (k a + 1) (k a' + 1))))) := by
  have hlim : Tendsto (fun m => Matrix.of fun a a' =>
      csStateCovariance μx v α (g m) (k a + 1) (k a' + 1)) atTop
      (𝓝 (Matrix.of fun a a' => csStateCovariance μx v α η (k a + 1) (k a' + 1))) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun a' =>
      tendsto_csStateCovariance_approx hμx h hv hα _ _
  have hpsd (m : ℕ) := posSemidef_of_csStateCovariance hμx (h.isAmpDenoiser m).lipschitzWith hv hα
    fun a => k a + 1
  have hψm' : StronglyMeasurable
      fun q : ℝ × EuclideanSpace ℝ A => ψ (fun a => q.1 + q.2 a, q.1) :=
    (hψm.comp (by fun_prop)).stronglyMeasurable
  refine tendsto_integral_prod_multivariateGaussian hpsd
    (isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall hpsd)) hlim
    (F := fun _ q => ψ (fun a => q.1 + q.2 a, q.1)) (fun _ => hψm') hψm'
    (D := Cψ * (2 + 2 * Fintype.card A * R ^ 2)) (p := 2)
    (hμx.mono fun x hx m z => ?_) fun x z z₀ hz => ?_
  · rw [Real.norm_eq_abs, mul_assoc]
    refine (hψC _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hx2 : x ^ 2 ≤ R ^ 2 := sq_le_sq.2 (hx.trans (le_abs_self R))
    have h1 : ∑ a, (x + z a) ^ 2 ≤ 2 * Fintype.card A * R ^ 2 + 2 * ‖z‖ ^ 2 := by
      refine (sum_le_sum fun a _ => show (x + z a) ^ 2 ≤ 2 * R ^ 2 + 2 * z a ^ 2 by
        nlinarith [sq_nonneg (x - z a)]).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
        EuclideanSpace.real_norm_sq_eq, ← mul_sum]
      ring
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A)) (sq_nonneg R))
      (sq_nonneg ‖z‖)]
  · refine tendsto_apply_of_pseudoLipschitz hψL x (tendsto_pi_nhds.2 fun a => ?_)
    exact (((PiLp.continuous_apply 2 _ a).tendsto z₀).comp hz).const_add x

/-- One step of the comparison of the iteration with that of a smoothed denoiser. -/
private theorem norm_csAmp_succ_sub_le_of_approximation {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {y : ι → ℝ} {a c W τ δ ν : ℝ} {t m : ℕ}
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (hn : 0 < Fintype.card ι)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι) (ha : 0 ≤ a) (hc : 0 ≤ c) (hτ : 0 < τ)
    (hρm : ρ m ≤ τ) (hA : ∀ v, ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hx : ‖WithLp.toLp 2 ((csAmp A y η η' t).1 - (csAmp A y (g m) (g' m) t).1)‖ /
      √(Fintype.card ι) ≤ δ)
    (hz : ‖WithLp.toLp 2 ((csAmp A y η η' t).2 - (csAmp A y (g m) (g' m) t).2)‖ /
      √(Fintype.card ι) ≤ δ)
    (hW : ‖WithLp.toLp 2 (csAmp A y η η' t).2‖ / √(Fintype.card ι) ≤ W)
    (hν : (Fintype.card ι : ℝ)⁻¹ * ∑ j, Set.indicator (Metric.thickening τ (S t)) 1
      (csAmpObservation A y (g m) (g' m) t j) ≤ ν) :
    let C := (a + 1) * (L * (a + 1) + √c) + c * L +
      W * (c + (J + (2 * L : ℝ≥0)) + J * (a + 1) ^ 2 + K * √c * (a + 1))
    ‖WithLp.toLp 2 ((csAmp A y η η' (t + 1)).1 - (csAmp A y (g m) (g' m) (t + 1)).1)‖ /
        √(Fintype.card ι) ≤ C * (δ + e m + ν + (δ / τ) ^ 2) ∧
      ‖WithLp.toLp 2 ((csAmp A y η η' (t + 1)).2 - (csAmp A y (g m) (g' m) (t + 1)).2)‖ /
        √(Fintype.card ι) ≤ C * (δ + e m + ν + (δ / τ) ^ 2) := by
  have h' := norm_csAmp_succ_sub_le (y' := y) (ε := 0) (η := η) (η' := η') (g := g m) (g' := g' m)
    (e := e m) (τ := τ) (δ := δ) (B := 2 * L) (t := t) hn hdn ha hc (h.error_nonneg m) hτ hA hAt
    (h.lipschitzWith t)
    (h.abs_sub_le m t) (h.abs_deriv_sub_le_jump τ hτ t)
    (fun x hx => h.abs_deriv_sub_le m t x fun hm => hx (Metric.thickening_mono hρm _ hm))
    (fun x => (abs_sub _ _).trans (by
      push_cast
      linarith [(h.isAmpDenoiser m).abs_deriv_le t x, h.abs_deriv_le t x]))
    ((h.isAmpDenoiser m).abs_deriv_le t) hx hz hW hν (by simp)
  simpa only [add_zero] using h'

/-- An event covered by three events of vanishing probability has vanishing probability. -/
private theorem tendsto_measureReal_of_subset_union₃ {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] (μ : ∀ N, Measure (Ω N)) [∀ N, IsFiniteMeasure (μ N)]
    {E A B C : ∀ N, Set (Ω N)} (h : ∀ᶠ N in atTop, E N ⊆ A N ∪ B N ∪ C N)
    (hA : Tendsto (fun N => (μ N).real (A N)) atTop (𝓝 0))
    (hB : Tendsto (fun N => (μ N).real (B N)) atTop (𝓝 0))
    (hC : Tendsto (fun N => (μ N).real (C N)) atTop (𝓝 0)) :
    Tendsto (fun N => (μ N).real (E N)) atTop (𝓝 0) := by
  have hsum := (hA.add hB).add hC
  simp only [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [h] with N hN
  exact (measureReal_mono hN (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))

/-- Few coordinates of an effective observation lie near the jumps when the smooth test function
for that neighbourhood has a small average. -/
private theorem inv_card_mul_sum_indicator_le {ι κ : Type*} [Fintype ι] [Fintype κ] {T : Set ℝ}
    {τ c η₀ E : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hη₀ : 0 ≤ η₀) (hn : 0 < Fintype.card ι)
    (hdn : (Fintype.card κ : ℝ) ≤ c * Fintype.card ι) (hE : E < η₀ / (2 * c)) (r : κ → ℝ)
    (hr : |(Fintype.card κ : ℝ)⁻¹ * ∑ j, (thickenedIndicator hτ (Metric.thickening τ T) (r j) : ℝ)
      - E| ≤ η₀ / (2 * c)) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j, Set.indicator (Metric.thickening τ T) 1 (r j) ≤ η₀ := by
  set ψ : ℝ → ℝ := fun u => thickenedIndicator hτ (Metric.thickening τ T) u with hψ_def
  have h2 : (Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (r j) ≤ η₀ / c := by
    have h3 := (le_abs_self _).trans hr
    have h4 : η₀ / (2 * c) + η₀ / (2 * c) = η₀ / c := by ring
    linarith
  have h5 (j : κ) : Set.indicator (Metric.thickening τ T) 1 (r j) ≤ ψ (r j) := by
    by_cases hj : r j ∈ Metric.thickening τ T
    · rw [Set.indicator_of_mem hj, hψ_def]
      simp [thickenedIndicator_one _ _ hj]
    · rw [Set.indicator_of_notMem hj]
      exact NNReal.coe_nonneg _
  have h6 : ∑ j, ψ (r j) ≤ Fintype.card κ * (η₀ / c) := by
    rcases eq_or_ne (Fintype.card κ : ℝ) 0 with hk | hk
    · have : IsEmpty κ := Fintype.card_eq_zero_iff.1 (by exact_mod_cast hk)
      simp
    · exact (inv_mul_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) hk.symm)).1 h2
  rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
  refine (sum_le_sum fun j _ => h5 j).trans (h6.trans ?_)
  refine (mul_le_mul_of_nonneg_right hdn (by positivity)).trans_eq ?_
  field_simp

/-- The tolerances of one step of the comparison. -/
private theorem exists_step_tolerance {C τ ε : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ≤ ε / (4 * (C + 1)),
      C * (δ + e + ε / (4 * (C + 1)) + (δ / τ) ^ 2) ≤ ε := by
  set η₀ := ε / (4 * (C + 1)) with hη₀_def
  have hη₀ : 0 < η₀ := by positivity
  set δ := min η₀ (τ * √η₀) with hδ_def
  have hδ : 0 < δ := lt_min hη₀ (mul_pos hτ (Real.sqrt_pos.2 hη₀))
  refine ⟨δ, hδ, fun e he => ?_⟩
  have h2 : (δ / τ) ^ 2 ≤ η₀ := by
    have h3 : δ / τ ≤ √η₀ := (div_le_iff₀' hτ).2 (min_le_right _ _)
    exact (pow_le_pow_left₀ (by positivity) h3 2).trans_eq (Real.sq_sqrt hη₀.le)
  have h4 : δ + e + η₀ + (δ / τ) ^ 2 ≤ 4 * η₀ := by
    linarith [show δ ≤ η₀ from min_le_left _ _]
  refine (mul_le_mul_of_nonneg_left h4 hC).trans ?_
  have h5 : 4 * (C + 1) * η₀ = ε := by
    rw [hη₀_def]
    field_simp
  linarith

/-- The tolerance for the comparison of the averages. -/
private theorem exists_average_tolerance {q a k l ε : ℝ} (hq : 0 < q) (ha : 0 < a) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ l * (q * ((a + 1) * δ)) ≤ 1 ∧
      k * (l * (q * ((a + 1) * δ))) ≤ ε / 2 := by
  have hqa : 0 < (l + 1) * q * (a + 1) := by positivity
  set δ := min 1 (min (1 / ((l + 1) * q * (a + 1))) (ε / (3 * (k + 1) * ((l + 1) * q * (a + 1)))))
    with hδ_def
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have h0 : 0 ≤ q * ((a + 1) * δ) := by positivity
  have h1 : δ * ((l + 1) * q * (a + 1)) ≤ 1 :=
    (le_div_iff₀ hqa).1 ((min_le_right _ _).trans (min_le_left _ _))
  have h2 : δ * (3 * (k + 1) * ((l + 1) * q * (a + 1))) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h3 : 0 ≤ (l + 1) * (q * ((a + 1) * δ)) := by positivity
  refine ⟨δ, hδ, min_le_left _ _, by nlinarith, ?_⟩
  have h4 : k * (l * (q * ((a + 1) * δ))) ≤ k * ((l + 1) * (q * ((a + 1) * δ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) h0) hk
  nlinarith

/-- With at least `α / 2` unknowns per measurement, averages over the unknowns are controlled by
the root mean square at the scale of the measurements. -/
private theorem inv_card_le_of_half_mul_card_le {α n d : ℝ} (hα : 0 < α) (hn : 0 < n)
    (h : α / 2 * n ≤ d) : d⁻¹ ≤ √(2 / α) ^ 2 / n := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h
  rw [Real.sq_sqrt (by positivity), inv_eq_one_div, div_le_div_iff₀ hd hn, one_mul,
    div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith

/-- The effective observations of two iterations which are close are close, and bounded. -/
private theorem norm_csAmpObservation_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {y : ι → ℝ} {η η' g g' : ℕ → ℝ → ℝ} {a V δ : ℝ} {t : ℕ} (ha : 0 ≤ a)
    (hδ : δ ≤ 1) (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hxV : ‖WithLp.toLp 2 (csAmp A y η η' t).1‖ / √(Fintype.card ι) ≤ V)
    (hzV : ‖WithLp.toLp 2 (csAmp A y η η' t).2‖ / √(Fintype.card ι) ≤ V)
    (hx : ‖WithLp.toLp 2 ((csAmp A y η η' t).1 - (csAmp A y g g' t).1)‖ /
      √(Fintype.card ι) ≤ δ)
    (hz : ‖WithLp.toLp 2 ((csAmp A y η η' t).2 - (csAmp A y g g' t).2)‖ /
      √(Fintype.card ι) ≤ δ) :
    ‖WithLp.toLp 2 (csAmpObservation A y η η' t - csAmpObservation A y g g' t)‖ /
        √(Fintype.card ι) ≤ (a + 1) * δ ∧
      ‖WithLp.toLp 2 (csAmpObservation A y g g' t)‖ / √(Fintype.card ι) ≤ (a + 1) * (V + 1) := by
  set r := csAmpObservation A y η η' t with hr
  set s := csAmpObservation A y g g' t with hs
  have hrs : ‖WithLp.toLp 2 (r - s)‖ / √(Fintype.card ι) ≤ (a + 1) * δ := by
    have e1 : r - s = Aᵀ *ᵥ ((csAmp A y η η' t).2 - (csAmp A y g g' t).2) +
        ((csAmp A y η η' t).1 - (csAmp A y g g' t).1) := by
      rw [hr, hs, csAmpObservation_def, csAmpObservation_def, mulVec_sub]
      abel
    rw [e1, add_mul, one_mul]
    exact norm_transpose_mulVec_add_le ha hAt hz hx
  refine ⟨hrs, ?_⟩
  have h3 : ‖WithLp.toLp 2 r‖ / √(Fintype.card ι) ≤ (a + 1) * V := by
    rw [hr, csAmpObservation_def, add_mul, one_mul]
    exact norm_transpose_mulVec_add_le ha hAt hzV hxV
  have h4 : ‖WithLp.toLp 2 s‖ ≤ ‖WithLp.toLp 2 r‖ + ‖WithLp.toLp 2 (r - s)‖ := by
    rw [WithLp.toLp_sub]
    exact norm_le_norm_add_norm_sub _ _
  refine (div_le_div_of_nonneg_right h4 (Real.sqrt_nonneg _)).trans ?_
  rw [add_div]
  have h6 : (a + 1) * δ ≤ a + 1 := mul_le_of_le_one_right (by positivity) hδ
  linarith [show (a + 1) * (V + 1) = (a + 1) * V + (a + 1) by ring]

/-- Averages of a pseudo-Lipschitz function of the effective observations at several times of two
iterations which are close are close. -/
private theorem abs_average_csAmp_joint_sub_le {ι κ T : Type*} [Fintype ι] [Fintype κ] [Fintype T]
    {A : Matrix ι κ ℝ} {y : ι → ℝ} {η η' g g' : ℕ → ℝ → ℝ} {ψ : (T → ℝ) × ℝ → ℝ} {Lψ : ℝ≥0}
    (hψ : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    {a q V δ : ℝ} (k : T → ℕ) (hn : (0 : ℝ) < Fintype.card ι) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hV : 0 ≤ V) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hsmall : √(Fintype.card T) * (q * ((a + 1) * δ)) ≤ 1)
    (hk : (Fintype.card κ : ℝ)⁻¹ ≤ q ^ 2 / Fintype.card ι)
    (hk0 : (0 : ℝ) < Fintype.card κ)
    (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hxV : ∀ b, ‖WithLp.toLp 2 (csAmp A y η η' (k b)).1‖ / √(Fintype.card ι) ≤ V)
    (hzV : ∀ b, ‖WithLp.toLp 2 (csAmp A y η η' (k b)).2‖ / √(Fintype.card ι) ≤ V)
    (hx : ∀ b, ‖WithLp.toLp 2 ((csAmp A y η η' (k b)).1 - (csAmp A y g g' (k b)).1)‖ /
      √(Fintype.card ι) ≤ δ)
    (hz : ∀ b, ‖WithLp.toLp 2 ((csAmp A y η η' (k b)).2 - (csAmp A y g g' (k b)).2)‖ /
      √(Fintype.card ι) ≤ δ) (x : κ → ℝ) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (fun b => csAmpObservation A y η η' (k b) j, x j) -
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (fun b => csAmpObservation A y g g' (k b) j, x j)| ≤
      Lψ * √(3 * (2 + 4 * (Fintype.card T * (q * ((a + 1) * (V + 1))) ^ 2))) *
        (√(Fintype.card T) * (q * ((a + 1) * δ))) := by
  have hsn : √(Fintype.card ι) ≤ q * √(Fintype.card κ) := by
    rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (sq_nonneg q)]
    refine Real.sqrt_le_sqrt ?_
    rwa [inv_eq_one_div, div_le_div_iff₀ hk0 hn, one_mul] at hk
  have hbound {w : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (h : ‖WithLp.toLp 2 w‖ / √(Fintype.card ι) ≤ c) :
      ‖WithLp.toLp 2 w‖ ≤ q * c * √(Fintype.card κ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn)] at h
    exact (h.trans (mul_le_mul_of_nonneg_left hsn hc)).trans_eq (by ring)
  have hobs (b : T) := norm_csAmpObservation_sub_le ha hδ hAt (hxV b) (hzV b) (hx b) (hz b)
  refine abs_average_sub_le_of_norm_sub_le hψ
    (fun b => WithLp.toLp 2 (csAmpObservation A y η η' (k b)))
    (fun b => WithLp.toLp 2 (csAmpObservation A y g g' (k b))) x
    (B := Fintype.card T * (q * ((a + 1) * (V + 1))) ^ 2) (d := q * ((a + 1) * δ))
    (by positivity) (by positivity) hsmall ?_ fun b => ?_
  · rw [sum_comm, mul_sum]
    refine (sum_le_sum fun b _ => show _ ≤ (q * ((a + 1) * (V + 1))) ^ 2 from ?_).trans_eq (by
      rw [sum_const, card_univ, nsmul_eq_mul])
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbound (by positivity) (hobs b).2) 2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hk0.le] at h1
    rwa [inv_mul_le_iff₀ hk0, mul_comm (Fintype.card κ : ℝ)]
  · rw [← WithLp.toLp_sub]
    exact hbound (by positivity) (hobs b).1

section Main

variable {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]

local notation "ℙ[" N "]" => Measure.prod (Measure.prod (Measure.pi fun _ : ι N => μw)
  (Measure.pi fun _ : κ N => μx)) (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
local notation "𝐖[" N ", " p "]" =>
  Matrix.of fun i j => Prod.snd p (i, j) / √(Fintype.card (ι N))
local notation "𝐲[" N ", " p "]" =>
  𝐖[N, p] *ᵥ Prod.snd (Prod.fst p) + Prod.fst (Prod.fst p)

/-- The number of unknowns is eventually comparable to the number of measurements. -/
private theorem eventually_card (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α)) :
    ∀ᶠ N in atTop, 0 < Fintype.card (ι N) ∧
      (Fintype.card (κ N) : ℝ) ≤ (α + 1) * Fintype.card (ι N) ∧
      α / 2 * Fintype.card (ι N) ≤ Fintype.card (κ N) := by
  filter_upwards [hn.eventually_gt_atTop 0,
    hmn.eventually (eventually_le_nhds (lt_add_one α)),
    hmn.eventually (eventually_ge_nhds (half_lt_self hα))] with N h0 h1 h2
  have h : (0 : ℝ) < Fintype.card (ι N) := by exact_mod_cast h0
  exact ⟨h0, (div_le_iff₀ h).1 h1, (le_div_iff₀ h).1 h2⟩

variable [∀ N, DecidableEq (κ N)]

/-- With high probability the matrix has bounded operator norm, whatever the laws of the signal and
the noise. -/
theorem exists_tendsto_measureReal_csAmp_opNorm_gt (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α)) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun N => (ℙ[N]).real {p | a < ‖𝐖[N, p]‖}) atTop (𝓝 0) := by
  classical
  obtain ⟨a, ha, h⟩ := exists_stdGaussian_real_l2_opNorm_gt_le_exp (α + 1)
  refine ⟨a, ha, squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (g := fun N => a * Real.exp (-(Fintype.card (ι N) : ℝ))) ?_ ?_⟩
  swap
  · have h1 : Tendsto (fun N => (Fintype.card (ι N) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul a
  filter_upwards [eventually_card hα hn hmn] with N ⟨h0, h1, _⟩
  have hsn : (0 : ℝ) < √(Fintype.card (ι N)) := Real.sqrt_pos.2 (by exact_mod_cast h0)
  set E := {ξ : EuclideanSpace ℝ (ι N × κ N) |
    a * √(Fintype.card (ι N)) < ‖Matrix.of fun i j => ξ (i, j)‖} with hE
  have hsnd := measurePreserving_snd (μ := (Measure.pi fun _ : ι N => μw).prod
    (Measure.pi fun _ : κ N => μx)) (ν := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
  have hEm : MeasurableSet E := measurableSet_lt measurable_const
    (show Continuous fun ξ : EuclideanSpace ℝ (ι N × κ N) => ‖Matrix.of fun i j => ξ (i, j)‖ from
      continuous_norm.comp (continuous_pi fun i => continuous_pi fun j =>
        PiLp.continuous_apply 2 (fun _ : ι N × κ N => ℝ) (i, j))).measurable
  refine le_trans ?_ (h (ι N) (κ N) h1)
  rw [← hsnd.measureReal_preimage hEm.nullMeasurableSet]
  refine measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)
  have hW : 𝐖[N, p] = (√(Fintype.card (ι N)))⁻¹ • Matrix.of fun i j => p.2 (i, j) := by
    ext i j
    simp [div_eq_inv_mul]
  change a * √(Fintype.card (ι N)) < ‖Matrix.of fun i j => p.2 (i, j)‖
  have hp' : a < ‖𝐖[N, p]‖ := hp
  rwa [hW, norm_smul, norm_inv, Real.norm_of_nonneg hsn.le, lt_inv_mul_iff₀ hsn, mul_comm] at hp'

/-- With high probability the matrix has bounded operator norm, and the signal and the noise are
bounded. -/
theorem exists_tendsto_measureReal_csAmp_bad (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun N => (ℙ[N]).real {p | ¬ (‖𝐖[N, p]‖ ≤ a ∧
      (∀ i, |p.1.1 i| ≤ R) ∧ ∀ j, |p.1.2 j| ≤ R)}) atTop (𝓝 0) := by
  obtain ⟨a, ha, h⟩ := exists_tendsto_measureReal_csAmp_opNorm_gt (μx := μx) (μw := μw) hα hn hmn
  refine ⟨a, ha, squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) h⟩
  have hw : ∀ᵐ w ∂Measure.pi fun _ : ι N => μw, ∀ i, |w i| ≤ R := eventually_all.2 fun i =>
    (measurePreserving_eval (fun _ : ι N => μw) i).quasiMeasurePreserving.ae hμw
  have hx : ∀ᵐ x ∂Measure.pi fun _ : κ N => μx, ∀ j, |x j| ≤ R := eventually_all.2 fun j =>
    (measurePreserving_eval (fun _ : κ N => μx) j).quasiMeasurePreserving.ae hμx
  have h2 := (Measure.quasiMeasurePreserving_fst
    (ν := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).ae
    ((Measure.quasiMeasurePreserving_fst.ae hw).and (Measure.quasiMeasurePreserving_snd.ae hx))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h2] with p hp hbad
  by_contra hc
  exact hbad ⟨not_lt.1 hc, hp⟩

omit [∀ N, DecidableEq (κ N)] in
/-- State evolution for the mass of a neighbourhood of the jumps. -/
private theorem tendsto_measureReal_csAmp_thickenedIndicator (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) {f f' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}
    (hf : IsAmpDenoiser f f' L M) (t : ℕ) {τ : ℝ} (hτ : 0 < τ) (T : Set ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun N => (ℙ[N]).real {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
        ∑ j, (thickenedIndicator hτ T (csAmpObservation 𝐖[N, p] 𝐲[N, p] f f' t j) : ℝ) -
      ∫ q, (thickenedIndicator hτ T (q.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α f t) * q.2) : ℝ)
        ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  set ψ : ℝ → ℝ := fun u => thickenedIndicator hτ T u with hψ_def
  have hψm : Measurable ψ :=
    (NNReal.continuous_coe.comp (thickenedIndicator _ _).continuous).measurable
  have hψ1 (u : ℝ) : |ψ u| ≤ 1 := by
    rw [hψ_def, NNReal.abs_eq]
    exact_mod_cast thickenedIndicator_le_one _ _ _
  have hψL (u u' : ℝ) : |ψ u - ψ u'| ≤ τ.toNNReal⁻¹ * |u - u'| :=
    (lipschitzWith_thickenedIndicator hτ T).dist_le_mul u u'
  exact tendsto_measureReal_csAmp hα hn hmn hμx hμw hf t (ψ := fun q => ψ q.1)
    (hψm.comp measurable_fst) (Cψ := 1) zero_le_one
    (fun x _ => (hψ1 x).trans (by nlinarith [sq_nonneg x])) (Lψ := τ.toNNReal⁻¹)
    (fun x x' _ => (hψL x x').trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (NNReal.coe_nonneg _) (by
        linarith [abs_nonneg x, abs_nonneg x'])) (abs_nonneg _))) hε

/-- With high probability the iterations for the denoisers and for their smoothings stay close. -/
private theorem eventually_tendsto_measureReal_csAmp_dist (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hR : 0 ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) {a : ℝ}
    (ha : 0 < a) (hbad : Tendsto (fun N => (ℙ[N]).real {p | ¬ (‖𝐖[N, p]‖ ≤ a ∧
      (∀ i, |p.1.1 i| ≤ R) ∧ ∀ j, |p.1.2 j| ≤ R)}) atTop (𝓝 0)) (t : ℕ)
    (hv : ∀ s < t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, Tendsto (fun N => (ℙ[N]).real {p |
      ε < ‖WithLp.toLp 2 ((csAmp 𝐖[N, p] 𝐲[N, p] η η' t).1 -
          (csAmp 𝐖[N, p] 𝐲[N, p] (g m) (g' m) t).1)‖ / √(Fintype.card (ι N)) ∨
        ε < ‖WithLp.toLp 2 ((csAmp 𝐖[N, p] 𝐲[N, p] η η' t).2 -
          (csAmp 𝐖[N, p] 𝐲[N, p] (g m) (g' m) t).2)‖ / √(Fintype.card (ι N))}) atTop (𝓝 0) := by
  classical
  induction t generalizing ε with
  | zero =>
    refine Eventually.of_forall fun m => tendsto_const_nhds.congr fun N => ?_
    have h0 : {p : ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N) |
        ε < ‖WithLp.toLp 2 ((csAmp 𝐖[N, p] 𝐲[N, p] η η' 0).1 -
            (csAmp 𝐖[N, p] 𝐲[N, p] (g m) (g' m) 0).1)‖ / √(Fintype.card (ι N)) ∨
          ε < ‖WithLp.toLp 2 ((csAmp 𝐖[N, p] 𝐲[N, p] η η' 0).2 -
            (csAmp 𝐖[N, p] 𝐲[N, p] (g m) (g' m) 0).2)‖ / √(Fintype.card (ι N))} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      exact hε.le.not_gt (by simpa [csAmp_zero] using hp)
    rw [h0, measureReal_empty]
  | succ t ih =>
    obtain ⟨c, hc_def, hc⟩ : ∃ c : ℝ, c = α + 1 ∧ 0 < c := ⟨_, rfl, by positivity⟩
    obtain ⟨W, hW0, hbound⟩ :=
      exists_forall_norm_csAmp_le h.lipschitzWith h.abs_deriv_le ha.le hc.le hR t
    set C := (a + 1) * (L * (a + 1) + √c) + c * L +
      W * (c + (J + (2 * L : ℝ≥0)) + J * (a + 1) ^ 2 + K * √c * (a + 1)) with hC_def
    have hC : 0 ≤ C := by positivity
    set σ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) with hσ_def
    have hσ : σ ≠ 0 := (Real.sqrt_pos.2 (hv t t.lt_succ_self)).ne'
    set η₀ := ε / (4 * (C + 1)) with hη₀_def
    have hη₀ : 0 < η₀ := by positivity
    obtain ⟨τ, hτ, hE⟩ := exists_integral_thickenedIndicator_lt (μx := μx) (h.isClosed_jumps t)
      (h.volume_jumps t) hσ (show 0 < η₀ / (2 * c) by positivity)
    obtain ⟨δ, hδ, hstep_le⟩ := exists_step_tolerance hC hτ hε
    have hlim := tendsto_integral_thickenedIndicator_field (α := α) (v := ∫ x, x ^ 2 ∂μw) hμx h t
      hτ (Metric.thickening τ (S t))
    rw [← hσ_def] at hlim
    have hD' := ih (fun s hs => hv s (hs.trans t.lt_succ_self)) hδ
    filter_upwards [hD', hlim.eventually (eventually_lt_nhds hE),
      h.tendsto_error.eventually (eventually_le_nhds (lt_min hη₀ one_pos)),
      h.tendsto_radius.eventually (eventually_le_nhds hτ)] with m hD hEm hem hρm
    have hν := tendsto_measureReal_csAmp_thickenedIndicator hα hn hmn hμx hμw (h.isAmpDenoiser m)
      t hτ (Metric.thickening τ (S t)) (show 0 < η₀ / (2 * c) by positivity)
    refine tendsto_measureReal_of_subset_union₃ _ ?_ hbad hD hν
    filter_upwards [eventually_card hα hn hmn] with N ⟨h0, h1, _⟩
    intro p hp
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le, not_lt] at hcon
    obtain ⟨⟨⟨hW, hwb, hxb⟩, hx, hz⟩, hF⟩ := hcon
    rw [← hc_def] at h1
    have hzW := (hbound (ι N) (κ N) _ _ _ h0 h1 hW hwb hxb).2
    obtain ⟨hA, hAt, -⟩ := csAmp_bounds h0 h1 hc.le hR hW hwb hxb
    have hmass := inv_card_mul_sum_indicator_le hτ hc hη₀.le h0 h1 hEm _ hF.le
    have hfin := hstep_le (e m) (hem.trans (min_le_left _ _))
    have hstep := norm_csAmp_succ_sub_le_of_approximation h h0 h1 ha.le hc.le hτ hρm hA hAt hx hz
      hzW hmass
    exact hp.elim (hstep.1.trans hfin).not_gt (hstep.2.trans hfin).not_gt

end Main

/-- The bound on the iterates, uniformly over finitely many times. -/
private theorem exists_forall_norm_csAmp_le_of_finite {A : Type*} [Finite A] {η η' : ℕ → ℝ → ℝ}
    {L : ℝ≥0} (hη : ∀ t, LipschitzWith L (η t)) (hη' : ∀ t x, |η' t x| ≤ L) {a c R : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hR : 0 ≤ R) (k : A → ℕ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (b : A) (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ]
      (B : Matrix ι κ ℝ) (w : ι → ℝ) (x : κ → ℝ), 0 < Fintype.card ι →
      (Fintype.card κ : ℝ) ≤ c * Fintype.card ι → ‖B‖ ≤ a → (∀ i, |w i| ≤ R) →
      (∀ j, |x j| ≤ R) →
      ‖WithLp.toLp 2 (csAmp B (B *ᵥ x + w) η η' (k b)).1‖ / √(Fintype.card ι) ≤ W ∧
        ‖WithLp.toLp 2 (csAmp B (B *ᵥ x + w) η η' (k b)).2‖ / √(Fintype.card ι) ≤ W := by
  have := Fintype.ofFinite A
  choose V hV0 hbound using fun b : A => exists_forall_norm_csAmp_le hη hη' ha hc hR (k b)
  refine ⟨∑ b, V b, sum_nonneg fun b _ => hV0 b, fun b ι κ _ _ _ B w x h0 h1 hB hw hx => ?_⟩
  have hV : V b ≤ ∑ b, V b := single_le_sum (fun b _ => hV0 b) (mem_univ b)
  obtain ⟨h2, h3⟩ := hbound b ι κ B w x h0 h1 hB hw hx
  exact ⟨h2.trans hV, h3.trans hV⟩

/-- **State evolution at several times for Lipschitz denoisers** which are limits of denoisers
with a Lipschitz derivative (Bayati and Montanari, lasso risk, Theorem 4.2, which treats two
times). The covariances of the effective noises are `csStateCovariance`, and the variances of state
evolution are positive before the times observed. -/
theorem tendsto_measureReal_csAmp_joint_of_approximation (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ)
    {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    (hv : ∀ a, ∀ s < k a, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η s)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    {ε : ℝ} (hε : 0 < ε) :
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    letI Γ := Matrix.of fun a a' =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (k a + 1) (k a' + 1)
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (fun a => csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (k a) j,
            p.1.2 j) -
        ∫ q, ψ (fun a => q.1 + q.2 a, q.1)
          ∂μx.prod (multivariateGaussian 0 Γ)|}) atTop (𝓝 0) := by
  classical
  set R' := |R| with hR'
  have hμx' : ∀ᵐ x ∂μx, |x| ≤ R' := hμx.mono fun x hx => hx.trans (le_abs_self R)
  have hμw' : ∀ᵐ x ∂μw, |x| ≤ R' := hμw.mono fun x hx => hx.trans (le_abs_self R)
  have hR : 0 ≤ R' := abs_nonneg R
  have hv2 : 0 ≤ ∫ x, x ^ 2 ∂μw := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨a, ha, hbad⟩ := exists_tendsto_measureReal_csAmp_bad hα hn hmn hμx' hμw'
  have hc : 0 < α + 1 := by positivity
  obtain ⟨W, hW0, hbound⟩ :=
    exists_forall_norm_csAmp_le_of_finite h.lipschitzWith h.abs_deriv_le ha.le hc.le hR k
  set q := √(2 / α) with hq_def
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  set k₀ := (Lψ : ℝ) * √(3 * (2 + 4 * (Fintype.card A * (q * ((a + 1) * (W + 1))) ^ 2)))
    with hk_def
  have hk0 : 0 ≤ k₀ := by positivity
  obtain ⟨δ, hδ, hδ1, hsmall, hkδ⟩ := exists_average_tolerance hq ha hk0
    (Real.sqrt_nonneg (Fintype.card A : ℝ)) hε
  have hlim := tendsto_integral_test_joint (α := α) (v := ∫ x, x ^ 2 ∂μw) hμx' h hv2 hα.le k
    hψm hC hψC hψL
  have hD := eventually_all.2 fun b => eventually_tendsto_measureReal_csAmp_dist hα hn hmn hμx'
    hμw' hR h ha hbad (k b) (hv b) hδ
  obtain ⟨m, hD, hI, hem⟩ := (hD.and ((hlim.eventually
    (Metric.ball_mem_nhds _ (half_pos (half_pos hε)))).and
      (h.tendsto_error.eventually (eventually_le_nhds one_pos)))).exists
  rw [Real.dist_eq] at hI
  have hν := tendsto_measureReal_csAmp_joint hα hn hmn hμx' hμw' (h.isAmpDenoiser m) k hψm hC
    hψC hψL (show 0 < ε / 4 by positivity)
  have hD' := tendsto_finsetSum univ fun b (_ : b ∈ univ) => hD b
  rw [sum_const_zero] at hD'
  refine tendsto_measureReal_of_subset_union₃ _ ?_ hbad
    (squeeze_zero (fun N => measureReal_nonneg) (fun N => measureReal_iUnion_fintype_le _) hD') hν
  filter_upwards [eventually_card hα hn hmn] with N ⟨h0, h1, h2⟩
  intro p hp
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not,
    not_le, not_lt] at hcon
  obtain ⟨⟨⟨hW, hwb, hxb⟩, hdist⟩, hF⟩ := hcon
  have hn0 : (0 : ℝ) < Fintype.card (ι N) := by exact_mod_cast h0
  have hk0' : (0 : ℝ) < Fintype.card (κ N) := lt_of_lt_of_le (by positivity) h2
  obtain ⟨-, hAt, -⟩ := csAmp_bounds h0 h1 hc.le hR hW hwb hxb
  refine (show |_ - _| < ε from ?_).not_ge hp
  have hb := fun b => hbound b (ι N) (κ N) _ _ _ h0 h1 hW hwb hxb
  have hav := abs_average_csAmp_joint_sub_le hψL k hn0 ha.le hq.le hW0 hδ.le hδ1 hsmall
    (inv_card_le_of_half_mul_card_le hα hn0 h2) hk0' hAt (fun b => (hb b).1) (fun b => (hb b).2)
    (fun b => (hdist b).1) (fun b => (hdist b).2) p.1.2
  refine (abs_sub_le _ _ _).trans_lt (lt_of_lt_of_le (add_lt_add_of_le_of_lt (hav.trans hkδ)
    ((abs_sub_le _ (∫ q, ψ (fun a => q.1 + q.2 a, q.1) ∂μx.prod (multivariateGaussian 0
      (Matrix.of fun a a' => csStateCovariance μx (∫ x, x ^ 2 ∂μw) α (g m) (k a + 1)
        (k a' + 1)))) _).trans_lt (add_lt_add hF hI))) ?_)
  linarith

/-- **State evolution of approximate message passing in compressed sensing for Lipschitz
denoisers** which are limits of denoisers with a Lipschitz derivative (Bayati and Montanari 2011,
Theorem 2). The matrix has i.i.d. `N(0, 1/n)` entries, `card κ / card ι → α`, the signal and the
noise are i.i.d. and bounded, and the variances of state evolution are positive before time `t`
(as they are when the noise is not almost surely zero, by `le_csStateEvolution`). -/
theorem tendsto_measureReal_csAmp_of_approximation (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ)
    (hv : ∀ s < t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η s)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    letI τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' t j, p.1.2 j) -
        ∫ q, ψ (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  have hv2 : 0 ≤ ∫ x, x ^ 2 ∂μw := integral_nonneg fun _ => sq_nonneg _
  have key := tendsto_measureReal_csAmp_joint_of_approximation hα hn hmn hμx hμw h
    (fun _ : Unit => t) (fun _ => hv) (ψ := fun q => ψ (q.1 (), q.2))
    (hψm.comp (by fun_prop)) hC (fun x v => by simpa using hψC (x ()) v)
    (fun x x' v => pseudoLipschitz_unit hψL x x' v) hε
  have hS : (Matrix.of fun _ _ : Unit =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (t + 1) (t + 1)) =
      diagonal fun _ => csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t := by
    ext a b
    simp [csStateCovariance_self_of_approximation hμx h hv2 hα.le]
  have hPSD : (diagonal fun _ : Unit =>
      csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t).PosSemidef :=
    PosSemidef.diagonal fun _ => csStateEvolution_nonneg μx hv2 hα.le η t
  have hI := integral_prod_multivariateGaussian_eval (μx := μx) hPSD ()
    (F := fun q => ψ (q.1 + q.2, q.1)) (hψm.comp (by fun_prop))
  rw [diagonal_apply_eq] at hI
  simp only [hS, hI] at key
  exact key


end Limit

end ProbabilityTheory
