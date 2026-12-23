/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.GrowthConvergenceCompact
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintVolumeLimit
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimumLimit

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereFormula
public import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereVolume
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The Gardner formula on the sphere for thresholds of any sign

Let `g k`, `k < M`, be independent standard Gaussian vectors in a Euclidean space of dimension `N`.
The Gardner volume is the proportion of the unit sphere with `⟪g k, u⟫ ≥ τ k` for all `k`. For one
threshold `τ ≥ 0` Talagrand's book gives its exponential rate up to the critical density. This file
gives the rate for thresholds of any sign, if `M ≤ α₀ N` with `α₀ < 1`. The thresholds can be
different. For one threshold the rate is the same Gardner formula.

For a negative threshold a solution can be lost when it is moved outward, so the monotonicity in
the radius that is used for `τ ≥ 0` fails. It is not needed at a density below one. There the rate
of the volume of the solutions in a ball is strictly increasing in the radius of the ball. So
almost all of the volume is in a thin shell at the boundary. On the shell the sphere and the ball
differ by a small relative change of the thresholds, and the rate is continuous in the thresholds.

## Main results

* `SpinGlasses.tendsto_log_uniformSphereMeasure_forall_le_inner`: the limit for a law of thresholds.
* `SpinGlasses.coe_gardnerFormula_eq_thresholdLawHardInf`: for one threshold the limit is the
  Gardner formula.
* `SpinGlasses.exists_measureReal_not_exp_le_gardnerVolume_le_exp`: bounded thresholds, with one
  constant for all sizes and all thresholds.
* `SpinGlasses.exists_measureReal_gardnerVolume_notMem_Ico_le_of_lt_one`: the Gardner formula for
  one threshold of any sign.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Springer, 2011, Section 8.4,
  Theorem 8.4.1 and Research Problems 8.4.2 and 8.4.3.
* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469, Theorem 3.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace SpinGlasses

/-- The constant `log (2 π e) / 2`. -/
local notation "c₀" => (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ)

/-! ### A small relative change of the thresholds -/

section Rate

/-- The square after a relative change of the threshold by at most `δ`. -/
private theorem sq_add_mul_abs_le (δ t : ℝ) : (t + δ * |t|) ^ 2 ≤ (1 + |δ|) ^ 2 * t ^ 2 := by
  rw [← mul_pow, sq_le_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |δ|), one_add_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_abs])

variable {ν : Measure ℝ}

/-- The second moment is finite after a relative change of the thresholds. -/
private theorem integrable_sq_map_relative (hν : Integrable (fun t => t ^ 2) ν) (δ : ℝ) :
    Integrable (fun t => t ^ 2) (ν.map fun t => t + δ * |t|) := by
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (hν.const_mul ((1 + |δ|) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_add_mul_abs_le δ t

/-- A relative change of the thresholds does not change the load. -/
private theorem measureReal_univ_map_relative (ν : Measure ℝ) (δ : ℝ) :
    (ν.map fun t => t + δ * |t|).real univ = ν.real univ := by
  rw [map_measureReal_apply (by fun_prop) .univ, preimage_univ]

variable [IsFiniteMeasure ν]

/-- The rate is continuous under a small relative change of the thresholds. -/
private theorem tendsto_thresholdLawHardInf_relative (hν1 : ν.real univ ≤ 1)
    (hν : Integrable (fun t => t ^ 2) ν) (ρ : ℝ) :
    Tendsto (fun δ : ℝ => thresholdLawHardInf (ν.map fun t => t + δ * |t|) ρ) (𝓝 0)
      (𝓝 (thresholdLawHardInf ν ρ)) := by
  have h : TendstoWithGrowth (fun t => max t 0 ^ 2) (fun δ : ℝ => ν.map fun t => t + δ * |t|)
      (𝓝 0) (ν.map id) := by
    refine tendstoWithGrowth_map (K := 4) hν (fun t => sq_nonneg _) (fun δ => by fun_prop)
      continuous_id ?_ fun t => ?_
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with δ hδ t
      have h1 : |δ| ≤ 1 := by simpa using hδ
      have h2 : (1 + |δ|) ^ 2 ≤ (1 + 1) ^ 2 := by gcongr
      have h3 := (max_zero_sq_le _).trans ((sq_add_mul_abs_le δ t).trans
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg t)))
      linarith only [h3]
    · exact (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  rw [Measure.map_id] at h
  exact tendsto_thresholdLawHardInf
    (.of_forall fun δ => (measureReal_univ_map_relative ν δ).trans_le hν1)
    (.of_forall fun δ => (integrable_sq_map_relative hν δ).max_zero_sq) hν1 hν.max_zero_sq h
    tendsto_const_nhds

omit [IsFiniteMeasure ν] in
/-- The empirical measures of the changed thresholds converge to the changed law. -/
private theorem tendstoWithGrowth_relative {ι : Type*} {l : Filter ι} {n M : ι → ℕ}
    {τ : ∀ i, Fin (M i) → ℝ} (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) (δ : ℝ) :
    TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k + δ * |τ i k|)) l
      (ν.map fun t => t + δ * |t|) := by
  have hφ : Continuous fun t : ℝ => t + δ * |t| := by fun_prop
  have h1 := h.map (w' := fun t => t ^ 2) (fun t => sq_nonneg t) hφ (K := (1 + |δ|) ^ 2) fun t => by
    have h2 : 1 ≤ (1 + |δ|) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg δ))
    linarith only [h2, sq_add_mul_abs_le δ t]
  simpa only [map_smul_sum_dirac _ _ hφ.measurable] using h1

end Rate

/-! ### The sphere and the ball -/

/-- The scaled volume of the solutions in the ball of squared radius `ρ`. -/
local macro "sol[" n:term ", " F:term ", " G:term ", " τ:term ", " ρ:term "]" : term =>
  `(ENNReal.ofReal (√($n : ℝ) ^ $n) *
    volume {y : $F | (∀ k, $τ k ≤ inner ℝ ($G k) y) ∧ ‖y‖ ^ 2 ≤ $ρ})

/-- The scaled volume of the unit ball. -/
local macro "ball[" n:term ", " F:term "]" : term =>
  `(ENNReal.ofReal (√($n : ℝ) ^ $n) * volume ((fun z : $F => ‖z‖) ⁻¹' Icc 0 1))

section OneDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : ℕ}

/-- A multiple `s x` with `s` near one, for a lower bound `t` of `x`. -/
private theorem add_neg_mul_abs_le_mul {δ s t x : ℝ} (hδ : δ < 1) (hs : s ∈ Icc (1 - δ) 1)
    (h : t ≤ x) : t + -δ * |t| ≤ s * x := by
  have h1 := mul_le_mul_of_nonneg_left h ((sub_pos.2 hδ).le.trans hs.1)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self t) (sub_nonneg.2 hs.2)
  have h3 := mul_le_mul_of_nonneg_right hs.1 (abs_nonneg t)
  linarith only [h1, h2, h3]

/-- The converse direction, with a larger bound for `s x`. -/
private theorem le_of_add_mul_abs_le_mul {δ s t x : ℝ} (hδ : δ < 1) (hs : s ∈ Icc (1 - δ) 1)
    (h : t + δ * |t| ≤ s * x) : t ≤ x := by
  refine le_of_mul_le_mul_left ?_ ((sub_pos.2 hδ).trans_le hs.1)
  have h2 := mul_le_mul_of_nonneg_left (neg_abs_le t) (sub_nonneg.2 hs.2)
  have h3 := mul_le_mul_of_nonneg_right hs.1 (abs_nonneg t)
  linarith only [h, h2, h3]

variable [Nontrivial E]

/-- The upper bound for the sphere by the ball. -/
private theorem uniformSphereMeasure_mul_ball_le (n : ℕ) (G : Fin M → E) (τ : Fin M → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal δ * (uniformSphereMeasure E {u : sphere (0 : E) 1 | ∀ k, τ k ≤ ⟪G k, (u : E)⟫} *
      ball[n, E]) ≤ sol[n, E, G, (fun k => τ k + -δ * |τ k|), 1] := by
  have h := uniformSphereMeasure_mul_volume_le (R := 2)
    (A := {y : E | ∀ k, τ k + -δ * |τ k| ≤ ⟪G k, y⟫})
    (measurable_subtypeVal (measurableSet_forall_le_inner τ G)) (measurableSet_Icc (a := 1 - δ))
    (fun s hs => hs.2.trans_lt one_lt_two) fun u hu s hs k => by
      rw [real_inner_smul_right]
      exact add_neg_mul_abs_le_mul hδ1 hs (hu k)
  calc _ = ENNReal.ofReal (√(n : ℝ) ^ n) *
        (uniformSphereMeasure E {u : sphere (0 : E) 1 | ∀ k, τ k ≤ ⟪G k, (u : E)⟫} *
          (ENNReal.ofReal δ * volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1))) := by ring
    _ ≤ _ := by
      gcongr
      refine (mul_le_mul_right (ofReal_mul_volume_closedBall_le_volume_shell hδ.le hδ1.le) _).trans
        (h.trans (measure_mono fun y hy => ⟨hy.1, ?_⟩))
      exact pow_le_one₀ (norm_nonneg y) hy.2.2

/-- The lower bound for the sphere by the ball. -/
private theorem sol_le_uniformSphereMeasure_mul_ball_add (n : ℕ) (G : Fin M → E) (τ : Fin M → ℝ)
    {δ : ℝ} (hδ1 : δ < 1) :
    sol[n, E, G, (fun k => τ k + δ * |τ k|), 1] ≤
      uniformSphereMeasure E {u : sphere (0 : E) 1 | ∀ k, τ k ≤ ⟪G k, (u : E)⟫} * ball[n, E] +
        sol[n, E, G, (fun k => τ k + δ * |τ k|), ((1 - δ) ^ 2)] := by
  have h := volume_inter_norm_le (R := 2) (A := {y : E | ∀ k, τ k + δ * |τ k| ≤ ⟪G k, y⟫})
    (measurable_subtypeVal (measurableSet_forall_le_inner τ G)) (measurableSet_Icc (a := 1 - δ))
    (fun s hs => hs.2.trans_lt one_lt_two) fun u s hs hu k =>
      le_of_add_mul_abs_le_mul hδ1 hs (by simpa only [real_inner_smul_right] using hu k)
  have hball : volume ((fun z : E => ‖z‖) ⁻¹' Icc (1 - δ) 1) ≤
      volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1) :=
    measure_mono (preimage_mono (Icc_subset_Icc_left (sub_pos.2 hδ1).le))
  rw [mul_left_comm, ← mul_add]
  gcongr
  refine le_trans ?_ (add_le_add_left (h.trans (mul_le_mul_right hball _)) _)
  refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
  rcases le_total (1 - δ) ‖y‖ with h1 | h1
  · exact Or.inl ⟨hy.1, h1, (sq_le_one_iff₀ (norm_nonneg y)).1 hy.2⟩
  · exact Or.inr ⟨hy.1, pow_le_pow_left₀ (norm_nonneg y) h1 2⟩

end OneDimension

/-! ### The limit for a law of thresholds -/

section Limit

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} {τ : ∀ i, Fin (M i) → ℝ} {ν : Measure ℝ}
  [IsFiniteMeasure ν] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℝ (F i)] [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)]
  [∀ i, BorelSpace (F i)]

/-- The exponential rate of the scaled volume of the unit ball is `log (2 π e) / 2`. -/
private theorem tendsto_log_ball (hF : ∀ i, Module.finrank ℝ (F i) = n i) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ENNReal.log ball[(n i), (F i)] / (n i : EReal)) l (𝓝 (c₀ : EReal)) := by
  have h := tendsto_log_volume_hardConstraint_ball_of_finrank_eq (l := l) (M := fun _ => 0)
    (τ := fun _ _ => 0) (ν := 0) hF hn (by simp) integrable_zero_measure
    (by simpa using tendstoWithGrowth_const _ _ _) 1
  rw [thresholdLawHardInf_zero one_pos, Real.log_one, zero_div, EReal.coe_zero, zero_add] at h
  intro s hs
  refine (eventually_fst_exponentiallyLikely_iff (P := fun i => Measure.pi fun _ : Fin 0 =>
    stdGaussian (F i)) hn).1 ((h.eventually_mem hs).mono fun z hz => ?_)
  have e : {y : F z.1 | (∀ k : Fin 0, (0 : ℝ) ≤ ⟪z.2 k, y⟫) ∧ ‖y‖ ^ 2 ≤ 1} =
      (fun y : F z.1 => ‖y‖) ⁻¹' Icc 0 1 := by
    ext y
    simp
  rwa [e] at hz

/-- The rate of the uniform measure times the volume of the ball. -/
private theorem tendsto_log_uniformSphereMeasure_mul_ball (hF : ∀ i, Module.finrank ℝ (F i) = n i)
    (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1) (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) :
    Tendsto (fun z : Σ i, Fin (M i) → F i => ENNReal.log (uniformSphereMeasure (F z.1)
        {u : sphere (0 : F z.1) 1 | ∀ k, τ z.1 k ≤ ⟪z.2 k, (u : F z.1)⟫} * ball[(n z.1), (F z.1)]) /
          (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i))
      (𝓝 (thresholdLawHardInf ν 1 + c₀)) := by
  have hn' : Tendsto (fun z : Σ i, Fin (M i) → F i => n z.1) (exponentiallyLikely l n
    fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i)) atTop :=
    hn.comp tendsto_fst_exponentiallyLikely
  have hnt : ∀ᶠ z : Σ i, Fin (M i) → F i in exponentiallyLikely l n
      fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i), Nontrivial (F z.1) :=
    (hn'.eventually_gt_atTop 0).mono fun z hz =>
      Module.nontrivial_of_finrank_pos (R := ℝ) (hF z.1 ▸ hz)
  have hmass (δ : ℝ) := (measureReal_univ_map_relative ν δ).trans_lt hν1
  have hlim (δ ρ : ℝ) := tendsto_log_volume_hardConstraint_ball_of_finrank_eq hF hn (hmass δ)
    (integrable_sq_map_relative hν δ) (tendstoWithGrowth_relative h δ) ρ
  have hcont := tendsto_thresholdLawHardInf_relative hν1.le hν 1
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  refine (ENNReal.tendsto_log_div_natCast_iff hn').2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hδc, hδ0, hδ1⟩ := (((hcont.eventually (lt_mem_nhds
      (EReal.coe_lt_add_coe_iff.1 hc))).filter_mono nhdsWithin_le_nhds).and hδ).exists
    refine ENNReal.eventually_exp_le_of_le_add hn' (hlim δ 1) (hlim δ ((1 - δ) ^ 2))
      (EReal.add_lt_add_right_coe ?_ _) (hnt.mono fun z hz =>
        sol_le_uniformSphereMeasure_mul_ball_add (n z.1) z.2 (τ z.1) hδ1)
      (EReal.coe_lt_add_coe_iff.2 hδc)
    by_cases hbot : thresholdLawHardInf (ν.map fun t => t + δ * |t|) ((1 - δ) ^ 2) = ⊥
    · exact hbot ▸ bot_lt_of_lt hδc
    · exact thresholdLawHardInf_lt_of_lt (hmass δ).le (integrable_sq_map_relative hν δ).max_zero_sq
        (pow_lt_one₀ (sub_pos.2 hδ1).le (sub_lt_self 1 hδ0) two_ne_zero) hbot
  · obtain ⟨c₁, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have hneg : Tendsto (fun δ : ℝ => -δ) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' continuous_neg 0 0 neg_zero).mono_left nhdsWithin_le_nhds
    obtain ⟨δ, hδc, hδ0, hδ1⟩ := (((hcont.comp hneg).eventually (gt_mem_nhds
      (EReal.add_coe_lt_coe_iff.1 h1))).and hδ).exists
    have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ0).ne'
    filter_upwards [hnt, ((ENNReal.tendsto_log_div_natCast_iff hn').1 (hlim (-δ) 1)).2 c₁
        (EReal.add_coe_lt_coe_iff.2 hδc),
      ENNReal.eventually_mul_exp_le hn' (EReal.coe_lt_coe_iff.1 h2) (ENNReal.inv_ne_top.2 hδ')]
      with z hz hz1 hz2
    refine le_trans ?_ hz2
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hδ') (.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact (uniformSphereMeasure_mul_ball_le (n z.1) z.2 (τ z.1) hδ0 hδ1).trans hz1

/-- **The exponential rate of the solutions on the sphere, for a law of thresholds of any sign.**
The space `F i` has the dimension `n i`, which tends to infinity along `l`, and `G k` are
independent standard Gaussian vectors in `F i`. The measures `n⁻¹ ∑ k, δ_{τ k}` converge with
quadratic growth to a measure `ν` of mass less than one with a second moment. Then the normalized
logarithm of the uniform measure of the unit vectors `u` with `⟪G k, u⟫ ≥ τ k` for all `k`
converges to `thresholdLawHardInf ν 1`, outside events of exponentially small probability. The
limit can be `-∞`. -/
theorem tendsto_log_uniformSphereMeasure_forall_le_inner (hF : ∀ i, Module.finrank ℝ (F i) = n i)
    (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1) (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν) :
    Tendsto (fun z : Σ i, Fin (M i) → F i => ENNReal.log (uniformSphereMeasure (F z.1)
        {u : sphere (0 : F z.1) 1 | ∀ k, τ z.1 k ≤ ⟪z.2 k, (u : F z.1)⟫}) / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i))
      (𝓝 (thresholdLawHardInf ν 1)) := by
  have h1 := ENNReal.tendsto_log_div_div_natCast
    (tendsto_log_uniformSphereMeasure_mul_ball hF hn hν1 hν h)
    ((tendsto_log_ball hF hn).comp tendsto_fst_exponentiallyLikely)
  rw [EReal.add_sub_cancel_right] at h1
  refine h1.congr' ?_
  filter_upwards [(hn.comp tendsto_fst_exponentiallyLikely).eventually (eventually_gt_atTop 0)]
    with z hz
  have hnt : Nontrivial (F z.1) := Module.nontrivial_of_finrank_pos (R := ℝ) (hF z.1 ▸ hz)
  have hb := volume_norm_preimage_Icc (E := F z.1) le_rfl zero_le_one
  rw [zero_pow Module.finrank_pos.ne', one_pow, sub_zero, ENNReal.ofReal_one, one_mul] at hb
  simp only [hb]
  rw [ENNReal.mul_div_cancel_right]
  · exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hz)) _)).ne'
      (measure_ball_pos volume _ one_pos).ne'
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

end Limit

/-! ### One threshold -/

/-- **The Gardner formula is the rate for one threshold.** Below the critical density the infimum in
the formula is finite, and it is the value of `thresholdLawHardInf` for the measure `α δ_τ` at the
squared radius one. The threshold can have any sign. -/
theorem coe_gardnerFormula_eq_thresholdLawHardInf {α : ℝ≥0} {τ : ℝ}
    (hα : α < gardnerCriticalDensity τ) :
    (gardnerFormula α τ : EReal) = thresholdLawHardInf (α • Measure.dirac τ) 1 := by
  have hmeas : ENNReal.ofReal α • Measure.dirac τ = α • Measure.dirac τ := by
    rw [ENNReal.ofReal_coe_nnreal]; rfl
  have hne : thresholdLawHardInf (α • Measure.dirac τ) 1 ≠ ⊥ := by
    rw [thresholdLawHardInf_ne_bot_iff (integrable_dirac (by simp)).smul_measure_nnreal,
      integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
    rw [gardnerCriticalDensity_def, ← one_div,
      lt_div_iff₀ (integral_max_add_zero_sq_pos τ)] at hα
    simpa only [Real.sqrt_one, one_mul, add_comm τ] using hα
  have hform : gardnerFormula α τ =
      sInf ((fun q => thresholdLawHardFunctional (α • Measure.dirac τ) 0 0 q 1) '' Ico 0 1) := by
    simp only [gardnerFormula_eq_sInf α 0 τ, add_zero, ← hmeas,
      thresholdLawHardFunctional_smul_dirac α.coe_nonneg]
  have hlow (q : ℝ) (hq : q ∈ Ico (0 : ℝ) 1) :
      (thresholdLawHardInf (α • Measure.dirac τ) 1).toReal ≤
        thresholdLawHardFunctional (α • Measure.dirac τ) 0 0 q 1 := by
    rw [← EReal.coe_le_coe_iff, coe_toReal_thresholdLawHardInf hne]
    exact thresholdLawHardInf_le _ hq.1 hq.2
  rw [hform]
  refine le_antisymm ((le_thresholdLawHardInf_iff one_pos).2 fun q hq hq1 =>
    EReal.coe_le_coe_iff.2 (csInf_le ⟨_, forall_mem_image.2 hlow⟩ (mem_image_of_mem _ ⟨hq, hq1⟩)))
    ?_
  rw [← coe_toReal_thresholdLawHardInf hne, EReal.coe_le_coe_iff]
  exact le_csInf ((nonempty_Ico.2 one_pos).image _) (forall_mem_image.2 hlow)

/-! ### Explicit constants -/

section Explicit

/-- The two exponential bounds along a filter, with the rate for the empirical measure of the
thresholds. -/
private theorem eventually_exp_le_gardnerVolume_le_exp {ι : Type*} {l : Filter ι} {n M : ι → ℕ}
    {τ : ∀ i, Fin (M i) → ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]
    (hF : ∀ i, Module.finrank ℝ (F i) = n i) (hn : Tendsto n l atTop) (hν1 : ν.real univ < 1)
    (hν : Integrable (fun t => t ^ 2) ν)
    (h : TendstoWithGrowth (fun t => t ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) l ν)
    (hfin : thresholdLawHardInf ν 1 ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (F i),
      Real.exp (n z.1 * ((thresholdLawHardInf ((n z.1 : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ z.1 k))
          1).toReal - ε)) ≤ gardnerVolume (τ z.1) z.2 ∧
        gardnerVolume (τ z.1) z.2 ≤ Real.exp (n z.1 * ((thresholdLawHardInf
          ((n z.1 : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ z.1 k)) 1).toReal + ε)) := by
  obtain ⟨h1, h2⟩ := (ENNReal.tendsto_log_div_natCast_iff
    (hn.comp tendsto_fst_exponentiallyLikely)).1
    (tendsto_log_uniformSphereMeasure_forall_le_inner hF hn hν1 hν h)
  rw [← coe_toReal_thresholdLawHardInf hfin] at h1 h2
  have h3 := (EReal.tendsto_toReal (thresholdLawHardInf_lt_top ν 1).ne hfin).comp
    (tendsto_thresholdLawHardInf (((h.tendsto_measureReal_univ fun t => sq_nonneg t).eventually
      (gt_mem_nhds hν1)).mono fun _ => le_of_lt)
      (.of_forall fun i => integrable_smul_sum_dirac _ _ _)
      hν1.le hν.max_zero_sq h.max_sq (tendsto_const_nhds (x := (1 : ℝ))))
  filter_upwards [h1 _ (EReal.coe_lt_coe_iff.2 (sub_lt_self _ (half_pos hε))),
    h2 _ (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ (half_pos hε))),
    tendsto_fst_exponentiallyLikely.eventually
      (Metric.tendsto_nhds.1 h3 (ε / 2) (half_pos hε))] with z hz1 hz2 hz3
  rw [Function.comp_apply, Real.dist_eq, abs_lt] at hz3
  exact ⟨(Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hz3.2])
      (Nat.cast_nonneg _))).trans ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hz1),
    ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).1 hz2).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only [hz3.1])
        (Nat.cast_nonneg _)))⟩

/-- The empirical measure of bounded thresholds: its mass and its support. -/
private theorem empirical_mass_le_and_support {N M : ℕ} {τ : Fin M → ℝ} {α₀ L : ℝ}
    (hM : (M : ℝ) ≤ α₀ * N) (hτ : ∀ k, |τ k| ≤ L) :
    ((N : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ k)) univ ≤ (α₀.toNNReal : ℝ≥0) ∧
      ((N : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ k)) (Icc (-L) L)ᶜ = 0 := by
  constructor
  · rcases N.eq_zero_or_pos with rfl | hN
    · simp
    rw [← ofReal_measureReal, measureReal_univ_smul_sum_dirac, Fintype.card_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [NNReal.coe_inv, NNReal.coe_natCast]
    exact (inv_mul_le_iff₀' (Nat.cast_pos.2 hN)).2 hM
  · rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_zero, smul_zero]
    intro k _
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem]
    exact fun h => h (abs_le.1 (hτ k))

/-- **Limits of the laws of bounded thresholds.** Along an ultrafilter the empirical measures of
bounded thresholds have a limit, and the uniform conditions give a finite rate for it. -/
private theorem exists_law_of_ultrafilter {ι : Type*} {U : Ultrafilter ι} {N M : ι → ℕ}
    {τ : ∀ i, Fin (M i) → ℝ} {α₀ b L : ℝ} (hα₀ : α₀ < 1) (hb : b < 1)
    (h : ∀ᶠ i in U, (M i : ℝ) ≤ α₀ * N i ∧ (∀ k, |τ i k| ≤ L) ∧
      (N i : ℝ)⁻¹ * ∑ k, ∫ z, max (τ i k + z) 0 ^ 2 ∂gaussianReal 0 1 ≤ b) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.real univ < 1 ∧ Integrable (fun t => t ^ 2) ν ∧
      thresholdLawHardInf ν 1 ≠ ⊥ ∧ TendstoWithGrowth (fun t => t ^ 2)
        (fun i => (N i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ i k)) U ν := by
  obtain ⟨ν, hν1, hνL, hν⟩ := exists_tendstoWithGrowth_of_isCompact (isCompact_Icc (a := -L)
    (b := L)) (h.mono fun i hi => (empirical_mass_le_and_support hi.1 hi.2.1).1)
    (h.mono fun i hi => (empirical_mass_le_and_support hi.1 hi.2.1).2) fun t => t ^ 2
  have hfin : IsFiniteMeasure ν := ⟨hν1.trans_lt ENNReal.coe_lt_top⟩
  have hmass : ν.real univ < 1 := (ENNReal.toReal_mono ENNReal.coe_ne_top hν1).trans_lt
    (by simpa using hα₀)
  have hint : Integrable (fun t => t ^ 2) ν := (integrable_const (L ^ 2)).mono' (by fun_prop) <| by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνL] with t ht
    have ht' := not_not.1 ht
    rw [Real.norm_of_nonneg (sq_nonneg t)]
    exact sq_le_sq' ht'.1 ht'.2
  refine ⟨ν, hfin, hmass, hint, ?_, hν⟩
  rw [thresholdLawHardInf_ne_bot_iff hint.max_zero_sq]
  refine (le_of_tendsto (tendsto_integral_integral_max_sq
    (((hν.tendsto_measureReal_univ fun t => sq_nonneg t).eventually (gt_mem_nhds hmass)).mono
      fun _ => le_of_lt) (.of_forall fun i => integrable_smul_sum_dirac _ _ _) hν.max_sq
    (tendsto_const_nhds (x := (1 : ℝ)))) (h.mono fun i hi => ?_)).trans_lt hb
  simpa only [integral_smul_sum_dirac, Real.sqrt_one, one_mul, NNReal.coe_inv, NNReal.coe_natCast]
    using hi.2.2

/-- **The Gardner volume for bounded thresholds of any sign, with one constant.** Fix a density
`α₀ < 1`, a bound `L` for the thresholds, a number `b < 1` and `ε > 0`. There is `K` such that the
following holds for all `N`, `M ≤ α₀ N` and all thresholds with `|τ k| ≤ L` and
`N⁻¹ ∑ k, 𝔼 (τ k + z)₊² ≤ b`. Outside an event of probability at most `K exp (-N / K)`, the Gardner
volume is between `exp (N (I - ε))` and `exp (N (I + ε))`, where `I` is the rate
`thresholdLawHardInf` of the empirical measure `N⁻¹ ∑ k, δ_{τ k}` at the squared radius one. The
proof is by compactness and gives no value for `K`. -/
theorem exists_measureReal_not_exp_le_gardnerVolume_le_exp {α₀ b ε : ℝ} (L : ℝ) (hα₀ : α₀ < 1)
    (hb : b < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (τ : Fin M → ℝ), (M : ℝ) ≤ α₀ * N → (∀ k, |τ k| ≤ L) →
      (N : ℝ)⁻¹ * ∑ k, ∫ z, max (τ k + z) 0 ^ 2 ∂gaussianReal 0 1 ≤ b →
      (Measure.pi fun _ : Fin M => stdGaussian (EuclideanSpace ℝ (Fin N))).real {g |
        ¬(Real.exp (N * ((thresholdLawHardInf ((N : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ k)) 1).toReal -
            ε)) ≤ gardnerVolume τ g ∧
          gardnerVolume τ g ≤ Real.exp (N * ((thresholdLawHardInf
            ((N : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (τ k)) 1).toReal + ε)))} ≤
        K * Real.exp (-N / K) := by
  -- the index is a triple of `N`, `M` and the thresholds
  set l : Filter (Σ p : ℕ × ℕ, Fin p.2 → ℝ) := comap (fun i => i.1.1) atTop ⊓
    𝓟 {i | (i.1.2 : ℝ) ≤ α₀ * i.1.1 ∧ (∀ k, |i.2 k| ≤ L) ∧
      (i.1.1 : ℝ)⁻¹ * ∑ k, ∫ z, max (i.2 k + z) 0 ^ 2 ∂gaussianReal 0 1 ≤ b} with hl
  obtain ⟨K₀, hK₀, h⟩ := mem_exponentiallyLikely_iff.1 <|
    mem_exponentiallyLikely_of_forall_ultrafilter (l := l)
    (n := fun i => i.1.1)
    (P := fun i => Measure.pi fun _ : Fin i.1.2 => stdGaussian (EuclideanSpace ℝ (Fin i.1.1)))
    (A := {z | Real.exp (z.1.1.1 * ((thresholdLawHardInf
          ((z.1.1.1 : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (z.1.2 k)) 1).toReal - ε)) ≤
        gardnerVolume z.1.2 z.2 ∧ gardnerVolume z.1.2 z.2 ≤ Real.exp (z.1.1.1 *
          ((thresholdLawHardInf ((z.1.1.1 : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (z.1.2 k)) 1).toReal +
            ε))}) fun U hU => by
      obtain ⟨ν, hν, hν1, hν2, hne, hlim⟩ := exists_law_of_ultrafilter (U := U)
        (N := fun i => i.1.1) (M := fun i => i.1.2) (τ := fun i => i.2) hα₀ hb
        (hU (mem_inf_of_right (mem_principal_self _)))
      exact eventually_exp_le_gardnerVolume_le_exp (fun i => finrank_euclideanSpace_fin)
        (tendsto_comap.mono_left (hU.trans inf_le_left)) hν1 hν2 hlim hne hε
  rw [hl, eventually_inf_principal, eventually_comap] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  obtain ⟨K, hK, H⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt N₀ hK₀
  refine ⟨K, hK, fun N M τ hM hτ hb' => H N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hN₀ N (Nat.cast_lt.1 hN).le ⟨(N, M), τ⟩ rfl ⟨hM, hτ, hb'⟩)

/-- **The Gardner formula on the sphere for a threshold of any sign, at density below one.** Let `τ`
be real, let `α₀ < 1` be less than the critical density of `τ`, and let `ε > 0`. For `M ≤ α₀ N`
independent standard Gaussian vectors in `ℝ^N`, the Gardner volume `V` with the threshold `τ` is
positive, and `log V / N` differs from `gardnerFormula (M / N) τ` by at most `ε`, outside an event
of probability at most `K exp (-N / K)`. The constant `K` depends only on `τ, α₀, ε`.

For `τ ≤ 0` the critical density is at least two, so `α₀ < 1` is the only condition. For `τ ≥ 0` the
theorem `SpinGlasses.exists_measureReal_gardnerVolume_notMem_Ico_le` also covers densities between
one and the critical density. -/
theorem exists_measureReal_gardnerVolume_notMem_Ico_le_of_lt_one {τ α₀ ε : ℝ} (hα₀ : α₀ < 1)
    (hα₀c : α₀ < gardnerCriticalDensity τ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N M : ℕ, (M : ℝ) ≤ α₀ * N →
      (Measure.pi fun _ : Fin M => stdGaussian (EuclideanSpace ℝ (Fin N))).real
          {g | gardnerVolume (fun _ => τ) g ∉
            Ico (Real.exp (N * (gardnerFormula (M / N) τ - ε)))
              (Real.exp (N * (gardnerFormula (M / N) τ + ε)))} ≤
        K * Real.exp (-N / K) := by
  have hE := integral_max_add_zero_sq_pos τ
  have hb : α₀ * ∫ z, max (z + τ) 0 ^ 2 ∂gaussianReal 0 1 < 1 := by
    rwa [gardnerCriticalDensity_def, ← one_div, lt_div_iff₀ hE] at hα₀c
  obtain ⟨K₀, hK₀, h⟩ := exists_measureReal_not_exp_le_gardnerVolume_le_exp |τ| hα₀ hb
    (half_pos hε)
  obtain ⟨K, hK, H⟩ := Real.exists_forall_le_mul_exp_neg_div_of_lt 0 hK₀
  refine ⟨K, hK, fun N M hM => H N _ N.cast_nonneg measureReal_le_one fun hN => ?_⟩
  have hMN : (M : ℝ) / N ≤ α₀ := (div_le_iff₀ hN).2 hM
  have hlaw : (N : ℝ≥0)⁻¹ • ∑ _k : Fin M, Measure.dirac τ =
      ((M : ℝ≥0) / N) • (Measure.dirac τ : Measure ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0,
      smul_smul, div_eq_inv_mul]
  have hform := coe_gardnerFormula_eq_thresholdLawHardInf (α := (M : ℝ≥0) / N) (τ := τ)
    (by simpa using hMN.trans_lt hα₀c)
  have h1 := h N M (fun _ => τ) hM (fun _ => le_rfl) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← div_eq_inv_mul]
    simp only [add_comm τ]
    exact mul_le_mul_of_nonneg_right hMN hE.le)
  rw [hlaw, ← hform, EReal.toReal_coe] at h1
  refine (measureReal_mono fun g => mt fun hg => ⟨(Real.exp_le_exp.2 ?_).trans hg.1,
    hg.2.trans_lt (Real.exp_lt_exp.2 ?_)⟩).trans h1
  · push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [hε]) hN.le
  · push_cast
    exact mul_lt_mul_of_pos_left (by linarith only [hε]) hN

end Explicit

end SpinGlasses
