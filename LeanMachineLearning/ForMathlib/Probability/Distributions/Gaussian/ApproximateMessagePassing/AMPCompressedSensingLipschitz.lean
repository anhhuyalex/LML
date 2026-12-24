/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingStability
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm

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

* `ProbabilityTheory.tendsto_measureReal_csAmp_of_approximation`: state evolution.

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
  set B := |σ₀| + 1 with hB
  have hq2 : Integrable (fun q : ℝ × ℝ => q.2 ^ 2) (μx.prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq.comp_snd μx
  have hq1 : ∀ᵐ q ∂μx.prod (gaussianReal 0 1), |q.1| ≤ R :=
    (Measure.quasiMeasurePreserving_fst (ν := gaussianReal 0 1)).ae hμx
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => C * (1 + (2 * R ^ 2 + 2 * B ^ 2 * q.2 ^ 2) + R ^ 2))
    (Eventually.of_forall fun m => (hm m).aestronglyMeasurable) ?_ ?_ ?_
  · have hσB : ∀ᶠ m in atTop, |σ m| ≤ B :=
      (hσ.abs.eventually (eventually_le_nhds (lt_add_one _)))
    filter_upwards [hb, hσB] with m hm' hσm
    filter_upwards [hq1] with q hq
    rw [Real.norm_eq_abs]
    refine (hm' _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have h1 : q.1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have h2 : (σ m * q.2) ^ 2 ≤ B ^ 2 * q.2 ^ 2 := by
      rw [mul_pow, ← sq_abs (σ m)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hσm 2) (sq_nonneg _)
    have h3 := add_sq_le (a := q.1) (b := σ m * q.2)
    linarith
  · exact (((integrable_const _).add ((integrable_const _).add (hq2.const_mul _))).add
      (integrable_const _)).const_mul C
  · exact Eventually.of_forall fun q => hlim _ _ _ (tendsto_const_nhds.add (hσ.mul_const _))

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
    · refine ((tendsto_iff_norm_sub_tendsto_zero.2 ?_).sub_const x).pow 2
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun m => e m + L * |w m - u|)
        (fun m => ?_) ?_
      · have h2 := (h.lipschitzWith t).dist_le_mul (w m) u
        rw [Real.dist_eq, Real.dist_eq] at h2
        rw [Real.norm_eq_abs]
        exact (abs_sub_le _ (η t (w m)) _).trans (add_le_add (h.abs_sub_le m t _) h2)
      · simpa using h.tendsto_error.add (((hw.sub_const u).abs).const_mul (L : ℝ))

omit [IsProbabilityMeasure μx] in
/-- The state evolution field avoids a closed set of Lebesgue measure zero. -/
private theorem integral_indicator_field_eq_zero {T : Set ℝ} (hT : IsClosed T)
    (hT0 : volume T = 0) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ q, T.indicator 1 (q.1 + σ * q.2) ∂μx.prod (gaussianReal 0 1) = (0 : ℝ) := by
  refine integral_eq_zero_of_ae (((measure_eq_zero_iff_ae_notMem (s :=
    (fun q : ℝ × ℝ => q.1 + σ * q.2) ⁻¹' T)).1 ?_).mono fun q hq => ?_)
  · rw [Measure.measure_prod_null (hT.measurableSet.preimage (by fun_prop))]
    refine Eventually.of_forall fun x => ?_
    have h1 : (gaussianReal 0 1).map (fun z => x + σ * z) =
        gaussianReal x (.mk (σ ^ 2) (sq_nonneg σ)) := by
      rw [show (fun z => x + σ * z) = (x + ·) ∘ (σ * ·) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      simp
    have h2 : gaussianReal x (.mk (σ ^ 2) (sq_nonneg σ)) T = 0 :=
      gaussianReal_absolutelyContinuous x
        (fun h => pow_ne_zero 2 hσ (by simpa using congrArg NNReal.toReal h)) hT0
    rw [← h1, Measure.map_apply (by fun_prop) hT.measurableSet] at h2
    exact h2
  · exact Set.indicator_of_notMem (s := T) hq _

/-- The state evolution field puts little mass near a closed set of Lebesgue measure zero. -/
private theorem exists_integral_thickenedIndicator_lt {T : Set ℝ}
    (hT : IsClosed T) (hT0 : volume T = 0) {σ : ℝ} (hσ : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, ∃ hτ : 0 < τ, ∫ q, (thickenedIndicator hτ (Metric.thickening τ T) (q.1 + σ * q.2) : ℝ)
      ∂μx.prod (gaussianReal 0 1) < ε := by
  have hτ (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have h0 := integral_indicator_field_eq_zero (μx := μx) hT hT0 hσ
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

/-- The test function of state evolution along the smoothed noise levels. -/
private theorem tendsto_integral_test_field (hμx : ∀ᵐ x ∂μx, |x| ≤ R) {v : ℝ}
    (h : IsAmpApproximation η η' S g g' L J K M e ρ) (t : ℕ) {ψ : ℝ × ℝ → ℝ}
    (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ) (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2))
    {Lψ : ℝ≥0} (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|) :
    Tendsto (fun m => ∫ z, ψ (z.1 + √(csStateEvolution μx v α (g m) t) * z.2, z.1)
        ∂μx.prod (gaussianReal 0 1)) atTop
      (𝓝 (∫ z, ψ (z.1 + √(csStateEvolution μx v α η t) * z.2, z.1)
        ∂μx.prod (gaussianReal 0 1))) := by
  have hψc (x : ℝ) : Continuous fun u => ψ (u, x) := continuous_iff_continuousAt.2 fun u => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun v => Lψ * (1 + |v| + |u|) * |v - u|) (fun v => hψL v u x) ?_)
    have h1 : Continuous fun v : ℝ => Lψ * (1 + |v| + |u|) * |v - u| := by fun_prop
    simpa using h1.tendsto u
  exact tendsto_integral_field hμx ((Real.continuous_sqrt.tendsto _).comp
    (tendsto_csStateEvolution_approx hμx h t)) (h := fun _ u x => ψ (u, x))
    (h₀ := fun u x => ψ (u, x)) hC (fun _ => hψm.comp (by fun_prop))
    (Eventually.of_forall fun _ u x => (hψC u x).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) hC))
    (fun u x v hv => ((hψc x).tendsto u).comp hv)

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
        √(Fintype.card ι) ≤ C * (δ + e m + ν + (δ / τ) ^ 2) :=
  norm_csAmp_succ_sub_le (η := η) (η' := η') (g := g m) (g' := g' m) (e := e m) (τ := τ) (δ := δ)
    (B := 2 * L) (t := t) hn hdn ha hc (h.error_nonneg m) hτ hA hAt (h.lipschitzWith t)
    (h.abs_sub_le m t) (h.abs_deriv_sub_le_jump τ hτ t)
    (fun x hx => h.abs_deriv_sub_le m t x fun hm => hx (Metric.thickening_mono hρm _ hm))
    (fun x => (abs_sub _ _).trans (by
      push_cast
      linarith [(h.isAmpDenoiser m).abs_deriv_le t x, h.abs_deriv_le t x]))
    ((h.isAmpDenoiser m).abs_deriv_le t) hx hz hW hν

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
private theorem exists_average_tolerance {q a k ε : ℝ} (hq : 0 < q) (ha : 0 < a) (hk : 0 ≤ k)
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ q * ((a + 1) * δ) ≤ 1 ∧
      k * (q * ((a + 1) * δ)) ≤ ε / 2 := by
  have hqa : 0 < q * (a + 1) := by positivity
  set δ := min 1 (min (1 / (q * (a + 1))) (ε / (3 * (k + 1) * (q * (a + 1))))) with hδ_def
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, min_le_left _ _, ?_, ?_⟩
  · rw [← mul_assoc, mul_comm, ← le_div_iff₀ hqa]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · have h1 : δ * (3 * (k + 1) * (q * (a + 1))) ≤ ε :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 0 ≤ q * (a + 1) * δ := by positivity
    nlinarith

/-- With at least `α / 2` unknowns per measurement, averages over the unknowns are controlled by
the root mean square at the scale of the measurements. -/
private theorem inv_card_le_of_half_mul_card_le {α n d : ℝ} (hα : 0 < α) (hn : 0 < n)
    (h : α / 2 * n ≤ d) : d⁻¹ ≤ √(2 / α) ^ 2 / n := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h
  rw [Real.sq_sqrt (by positivity), inv_eq_one_div, div_le_div_iff₀ hd hn, one_mul,
    div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith

/-- Averages of a pseudo-Lipschitz function of the effective observations of two iterations which
are close are close. -/
private theorem abs_average_csAmp_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι κ ℝ} {y : ι → ℝ} {η η' g g' : ℕ → ℝ → ℝ} {ψ : ℝ × ℝ → ℝ} {Lψ : ℝ≥0}
    (hψ : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {a q V δ : ℝ} {t : ℕ} (hn : (0 : ℝ) < Fintype.card ι) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hδ : δ ≤ 1) (hqδ : q * ((a + 1) * δ) ≤ 1)
    (hk : (Fintype.card κ : ℝ)⁻¹ ≤ q ^ 2 / Fintype.card ι)
    (hAt : ∀ v, ‖WithLp.toLp 2 (Aᵀ *ᵥ v)‖ ≤ a * ‖WithLp.toLp 2 v‖)
    (hxV : ‖WithLp.toLp 2 (csAmp A y η η' t).1‖ / √(Fintype.card ι) ≤ V)
    (hzV : ‖WithLp.toLp 2 (csAmp A y η η' t).2‖ / √(Fintype.card ι) ≤ V)
    (hx : ‖WithLp.toLp 2 ((csAmp A y η η' t).1 - (csAmp A y g g' t).1)‖ /
      √(Fintype.card ι) ≤ δ)
    (hz : ‖WithLp.toLp 2 ((csAmp A y η η' t).2 - (csAmp A y g g' t).2)‖ /
      √(Fintype.card ι) ≤ δ) (x : κ → ℝ) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (csAmpObservation A y η η' t j, x j) -
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ψ (csAmpObservation A y g g' t j, x j)| ≤
      Lψ * √(3 * (2 + 4 * (q * ((a + 1) * (V + 1))) ^ 2)) * (q * ((a + 1) * δ)) := by
  set r := csAmpObservation A y η η' t with hr
  set s := csAmpObservation A y g g' t with hs
  have hrs : ‖WithLp.toLp 2 (r - s)‖ / √(Fintype.card ι) ≤ (a + 1) * δ := by
    have e1 : r - s = Aᵀ *ᵥ ((csAmp A y η η' t).2 - (csAmp A y g g' t).2) +
        ((csAmp A y η η' t).1 - (csAmp A y g g' t).1) := by
      rw [hr, hs, csAmpObservation_def, csAmpObservation_def, mulVec_sub]
      abel
    rw [e1, add_mul, one_mul]
    exact norm_transpose_mulVec_add_le ha hAt hz hx
  have hsV : ‖WithLp.toLp 2 s‖ / √(Fintype.card ι) ≤ (a + 1) * (V + 1) := by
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
  exact abs_average_observation_sub_le hψ r s x hn hq hk hsV hrs hqδ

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

/-- With high probability the matrix has bounded operator norm, and the signal and the noise are
bounded. -/
private theorem exists_tendsto_measureReal_csAmp_bad (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun N => (ℙ[N]).real {p | ¬ (‖𝐖[N, p]‖ ≤ a ∧
      (∀ i, |p.1.1 i| ≤ R) ∧ ∀ j, |p.1.2 j| ≤ R)}) atTop (𝓝 0) := by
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
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have hw : ∀ᵐ w ∂Measure.pi fun _ : ι N => μw, ∀ i, |w i| ≤ R := eventually_all.2 fun i =>
    (measurePreserving_eval (fun _ : ι N => μw) i).quasiMeasurePreserving.ae hμw
  have hx : ∀ᵐ x ∂Measure.pi fun _ : κ N => μx, ∀ j, |x j| ≤ R := eventually_all.2 fun j =>
    (measurePreserving_eval (fun _ : κ N => μx) j).quasiMeasurePreserving.ae hμx
  have h2 := (Measure.quasiMeasurePreserving_fst
    (ν := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).ae
    ((Measure.quasiMeasurePreserving_fst.ae hw).and (Measure.quasiMeasurePreserving_snd.ae hx))
  filter_upwards [h2] with p hp hbad
  have hW : 𝐖[N, p] = (√(Fintype.card (ι N)))⁻¹ • Matrix.of fun i j => p.2 (i, j) := by
    ext i j
    simp [div_eq_inv_mul]
  change a * √(Fintype.card (ι N)) < ‖Matrix.of fun i j => p.2 (i, j)‖
  by_contra hc
  refine hbad ⟨?_, hp⟩
  rw [hW, norm_smul, norm_inv, Real.norm_of_nonneg hsn.le, inv_mul_le_iff₀ hsn, mul_comm]
  exact not_lt.1 hc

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
  classical
  set R' := |R| with hR'
  have hμx' : ∀ᵐ x ∂μx, |x| ≤ R' := hμx.mono fun x hx => hx.trans (le_abs_self R)
  have hμw' : ∀ᵐ x ∂μw, |x| ≤ R' := hμw.mono fun x hx => hx.trans (le_abs_self R)
  have hR : 0 ≤ R' := abs_nonneg R
  obtain ⟨a, ha, hbad⟩ := exists_tendsto_measureReal_csAmp_bad hα hn hmn hμx' hμw'
  set c := α + 1 with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨V, hV0, hbound⟩ :=
    exists_forall_norm_csAmp_le h.lipschitzWith h.abs_deriv_le ha.le hc.le hR t
  set q := √(2 / α) with hq_def
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  set k := (Lψ : ℝ) * √(3 * (2 + 4 * (q * ((a + 1) * (V + 1))) ^ 2)) with hk_def
  have hk0 : 0 ≤ k := by positivity
  obtain ⟨δ, hδ, hδ1, hqδ, hkδ⟩ := exists_average_tolerance hq ha hk0 hε
  set σ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) with hσ_def
  have hlim := tendsto_integral_test_field (α := α) (v := ∫ x, x ^ 2 ∂μw) hμx' h t hψm hC hψC hψL
  rw [← hσ_def] at hlim
  obtain ⟨m, hD, hI, hem⟩ := ((eventually_tendsto_measureReal_csAmp_dist hα hn hmn hμx' hμw' hR h
    ha hbad t hv hδ).and ((hlim.eventually (Metric.ball_mem_nhds _ (half_pos (half_pos hε)))).and
      (h.tendsto_error.eventually (eventually_le_nhds one_pos)))).exists
  rw [Real.dist_eq] at hI
  have hν := tendsto_measureReal_csAmp hα hn hmn hμx' hμw' (h.isAmpDenoiser m) t hψm hC hψC hψL
    (show 0 < ε / 4 by positivity)
  refine tendsto_measureReal_of_subset_union₃ _ ?_ hbad hD hν
  filter_upwards [eventually_card hα hn hmn] with N ⟨h0, h1, h2⟩
  intro p hp
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le, not_lt] at hcon
  obtain ⟨⟨⟨hW, hwb, hxb⟩, hx, hz⟩, hF⟩ := hcon
  obtain ⟨-, hAt, -⟩ := csAmp_bounds h0 h1 hc.le hR hW hwb hxb
  obtain ⟨hxW, hzW⟩ := hbound (ι N) (κ N) _ _ _ h0 h1 hW hwb hxb
  refine (show |_ - _| < ε from ?_).not_ge hp
  have hcard := inv_card_le_of_half_mul_card_le hα (by exact_mod_cast h0) h2
  have hav := abs_average_csAmp_sub_le hψL (by exact_mod_cast h0) ha.le hq.le hδ1 hqδ hcard hAt
    hxW hzW hx hz p.1.2
  have h8 (u : ℝ) := abs_sub_le u
    (∫ z, ψ (z.1 + √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α (g m) t) * z.2, z.1)
      ∂μx.prod (gaussianReal 0 1)) (∫ z, ψ (z.1 + σ * z.2, z.1) ∂μx.prod (gaussianReal 0 1))
  refine (abs_sub_le _ _ _).trans_lt (lt_of_lt_of_le (add_lt_add_of_le_of_lt (hav.trans hkδ)
    ((h8 _).trans_lt (add_lt_add hF hI))) ?_)
  linarith

end Limit

end ProbabilityTheory
