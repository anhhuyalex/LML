/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialGrowthRate
import LeanMachineLearning.SpinGlasses.Talagrand.Gardner.SphereSlices
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintOverlapVolumeLimit
import Mathlib.Topology.MetricSpace.Thickening

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# The exponential rate of the solutions of hard constraints on the sphere

Let `E` be a Euclidean space of dimension `n + 1`, and let `e` be a unit vector of `E`. The
constraints for a point `u` of the unit sphere are `⟪S_k e + G_k, u⟫ ≥ κ` for `k < M`, where `S_k`
are real numbers, and `G_k` are independent standard Gaussian vectors in the orthogonal complement
of `e`. Let `n → ∞`, and let the measures `n⁻¹ ∑ k, δ_{S_k}` converge with quadratic growth to a
measure `μ` of mass less than one.

The main result is the exponential rate of the uniform measure of the solutions with an overlap
`⟪e, u⟫` in an interval `I` with more than one point. It is the supremum over `x ∈ I` of
`thresholdLawHardInf` for the law of `κ - x S` under `μ` and the squared radius `1 - x²`. The limit
can be `-∞`. The numbers `S_k` are not random here.

The sphere is compared with a thin shell in the unit ball. This changes the threshold and the
overlap by a small amount, and the rate is continuous in both. For the lower bound one also needs
that a smaller ball has a smaller rate.

## Main results

* `SpinGlasses.tendsto_log_uniformSphereMeasure_hardConstraint_overlap`: the limit.
* `SpinGlasses.tendsto_log_volume_ball`: the volume of a ball of radius `√n`.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace SpinGlasses

/-- The rate at the overlap `x`, for the threshold `κ` and the radius `t`. -/
local notation "rate[" μ ", " κ ", " x ", " t "]" =>
  thresholdLawHardInf (Measure.map (fun s : ℝ => κ - x * s) μ) (t ^ 2 - x ^ 2)

/-- The constant `log (2 π e) / 2`. -/
local notation "c₀" => (Real.log (2 * Real.pi * Real.exp 1) / 2 : ℝ)

/-! ### The rate near an interval -/

section Rate

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {κ : ℝ} {I : Set ℝ}

/-- Upper semicontinuity: a bound for the rate on `I` holds in a neighborhood of `I` and for a
slightly smaller threshold, up to an arbitrarily small error. -/
private theorem exists_forall_cthickening_rate_le (hμ1 : μ.real univ ≤ 1)
    (hμ : Integrable (fun s => s ^ 2) μ) (hI : Bornology.IsBounded I) {c c' : EReal} (hc : c < c')
    (h : ∀ x ∈ I, rate[μ, κ, x, 1] ≤ c) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ cthickening δ I, rate[μ, (κ - δ * |κ|), x, 1] ≤ c' := by
  have hcont := continuous_thresholdLawHardInf_overlap hμ1 hμ
  have hclosed : IsClosed {x : ℝ | rate[μ, κ, x, 1] ≤ c} := isClosed_le
    (hcont.comp (by fun_prop : Continuous fun x : ℝ => (κ, x, (1 : ℝ)))) continuous_const
  have hcl : ∀ x ∈ closure I, rate[μ, κ, x, 1] ≤ c := fun x hx =>
    closure_minimal (show I ⊆ {x : ℝ | rate[μ, κ, x, 1] ≤ c} from h) hclosed hx
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 0, ∀ x ∈ closure I, rate[μ, (κ - p.1 * |κ|), (x + p.2), 1] < c' := by
    refine hI.isCompact_closure.eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : Continuous fun q : (ℝ × ℝ) × ℝ => rate[μ, (κ - q.1.1 * |κ|), (q.2 + q.1.2), 1] :=
      hcont.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
        (κ - q.1.1 * |κ|, q.2 + q.1.2, (1 : ℝ)))
    exact (h1.tendsto (0, x)).eventually (gt_mem_nhds (by simpa using (hcl x hx).trans_lt hc))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hδ : 0 < min (η / 2) (1 / 2) := by positivity
  refine ⟨min (η / 2) (1 / 2), hδ, (min_le_right _ _).trans_lt (by norm_num), fun x hx => ?_⟩
  rw [← cthickening_closure, hI.isCompact_closure.cthickening_eq_biUnion_closedBall hδ.le] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
  have hlt : min (η / 2) (1 / 2) < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have h2 := hball (min (η / 2) (1 / 2), x - y) (by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_of_nonneg hδ.le]
    exact ⟨hlt, (mem_closedBall_iff_norm.1 hxy).trans_lt hlt⟩) y hy
  simpa using h2.le

/-- Lower semicontinuity: a value above `c` in an interval `I` gives a small closed interval inside
`I` with a value above `c` for a slightly larger threshold. -/
private theorem exists_Icc_rate_gt (hμ1 : μ.real univ ≤ 1) (hμ : Integrable (fun s => s ^ 2) μ)
    (hI : I.OrdConnected) (hI' : I.Nontrivial) {c : EReal} {x : ℝ} (hx : x ∈ I)
    (hc : c < rate[μ, κ, x, 1]) :
    ∃ x₁ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (∀ y ∈ Icc (x₁ - δ) (x₁ + δ), ∀ y', |y' - y| ≤ δ → y' ∈ I) ∧
      c < rate[μ, (κ + δ * |κ|), x₁, 1] := by
  have hcont := continuous_thresholdLawHardInf_overlap hμ1 hμ
  have hopen : IsOpen {y : ℝ | c < rate[μ, κ, y, 1]} := isOpen_lt continuous_const
    (hcont.comp (by fun_prop : Continuous fun x : ℝ => (κ, x, (1 : ℝ))))
  have hint : (interior I).Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := hI'.exists_lt
    exact ⟨(a + b) / 2, interior_mono (hI.out ha hb) (by
      rw [interior_Icc]
      exact ⟨by linarith only [hab], by linarith only [hab]⟩)⟩
  obtain ⟨x₁, hx₁, hx₁I⟩ := mem_closure_iff.1
    ((Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) hI.convex hint).ge
      (subset_closure hx)) _ hopen hc
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₁I)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c < rate[μ, (κ + δ * |κ|), x₁, 1] :=
    (((hcont.comp (by fun_prop : Continuous fun δ : ℝ => (κ + δ * |κ|, x₁, (1 : ℝ)))).tendsto
      0).eventually (lt_mem_nhds (by simpa using hx₁))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0, hδ1⟩ :=
    (hev.and (Ioo_mem_nhdsGT (show 0 < min 1 (η / 2) by positivity))).exists
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hδ1
  refine ⟨x₁, δ, hδ0, h1, fun y hy y' hy' => hball ?_, hδ⟩
  rw [mem_ball, Real.dist_eq]
  have h3 := abs_le.1 hy'
  exact abs_lt.2 ⟨by linarith only [h2, h3.1, hy.1], by linarith only [h2, h3.2, hy.2]⟩

/-- A smaller radius has a smaller supremum of the rate over a compact set, if the supremum is not
`-∞`. -/
private theorem biSup_rate_lt (hμ1 : μ.real univ ≤ 1) (hμ : Integrable (fun s => s ^ 2) μ)
    {J : Set ℝ} (hJ : IsCompact J) (hJ' : J.Nonempty) {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1)
    (h : (⨆ x ∈ J, rate[μ, κ, x, 1]) ≠ ⊥) :
    ⨆ x ∈ J, rate[μ, κ, x, t] < ⨆ x ∈ J, rate[μ, κ, x, 1] := by
  obtain ⟨x, hx, hmax⟩ := hJ.exists_isMaxOn hJ'
    ((continuous_thresholdLawHardInf_overlap hμ1 hμ).comp
      (by fun_prop : Continuous fun x : ℝ => (κ, x, t))).continuousOn
  refine (iSup₂_le fun y hy => hmax hy).trans_lt ?_
  by_cases hbot : rate[μ, κ, x, t] = ⊥
  · exact lt_of_eq_of_lt hbot (bot_lt_iff_ne_bot.2 h)
  refine (thresholdLawHardInf_lt_of_lt
    ((map_measureReal_apply (by fun_prop) MeasurableSet.univ).trans_le hμ1)
    (integrable_sq_map_sub_mul hμ κ x).max_zero_sq (sub_lt_sub_right ?_ (x ^ 2)) hbot).trans_le
    (le_iSup₂ (f := fun x _ => rate[μ, κ, x, 1]) x hx)
  exact pow_lt_pow_left₀ ht1 ht two_ne_zero

end Rate

/-! ### The sphere and the slices -/

/-- The scaled volume of the solutions with the overlap `x`. -/
local macro "slice[" n:term ", " F:term ", " G:term ", " S:term ", " κ:term ", " x:term ", " t:term
    "]" : term =>
  `(ENNReal.ofReal (√($n : ℝ) ^ $n) *
    volume {y : $F | (∀ k, $κ - $x * $S k ≤ inner ℝ ($G k) y) ∧ ‖y‖ ^ 2 ≤ $t ^ 2 - $x ^ 2})

/-- The solutions on the sphere with the overlap in `I`. -/
local macro "sphereSol[" E:term ", " e:term ", " G:term ", " S:term ", " κ:term ", " I:term "]" :
    term =>
  `({u : sphere (0 : $E) 1 | (∀ k, $κ ≤ inner ℝ ($S k • $e + ($G k : $E)) (u : $E)) ∧
    inner ℝ $e (u : $E) ∈ $I})

section OneDimension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {e : E} {M : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The rows in the direction of `e` and in the orthogonal complement. -/
private theorem inner_row (he : ‖e‖ = 1) (s : ℝ) (g y : (ℝ ∙ e)ᗮ) :
    ⟪s • e + (g : E), e⟫ = s ∧ ⟪s • e + (g : E), (y : E)⟫ = ⟪g, y⟫ := by
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 g.property]
    ring
  · rw [inner_add_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.property, mul_zero, zero_add]
    rfl

/-- The volume of a shell of the unit ball is at least the fraction `δ` of the volume of the ball.
-/
private theorem ofReal_mul_volume_ball_le [Nontrivial E] {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal δ * volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1) ≤
      volume ((fun z : E => ‖z‖) ⁻¹' Icc (1 - δ) 1) := by
  have hd : Module.finrank ℝ E ≠ 0 := Module.finrank_pos.ne'
  rw [volume_norm_preimage_Icc le_rfl zero_le_one,
    volume_norm_preimage_Icc (sub_pos.2 hδ1).le (sub_le_self 1 hδ.le), ← mul_assoc,
    ← ENNReal.ofReal_mul hδ.le, zero_pow hd]
  gcongr
  have h1 : (1 - δ) ^ Module.finrank ℝ E ≤ 1 - δ :=
    pow_le_of_le_one (sub_pos.2 hδ1).le (sub_le_self 1 hδ.le) hd
  rw [one_pow]
  linarith only [h1]

/-- The upper bound for the sphere by the slices. -/
private theorem uniformSphereMeasure_mul_le_lintegral_slice [Nontrivial E] (he : ‖e‖ = 1) (n : ℕ)
    (G : Fin M → (ℝ ∙ e)ᗮ) (S : Fin M → ℝ) (κ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {I : Set ℝ}
    (hI : MeasurableSet I) :
    ENNReal.ofReal δ * (uniformSphereMeasure E sphereSol[E, e, G, S, κ, I] *
        (ENNReal.ofReal (√(n : ℝ) ^ n) * volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1))) ≤
      ∫⁻ x in cthickening δ I, slice[n, (ℝ ∙ e)ᗮ, G, S, (κ - δ * |κ|), x, (1 : ℝ)] := by
  have h := uniformSphereMeasure_overlap_mul_volume_le he (fun _ => κ)
    (fun k => S k • e + (G k : E)) hδ1.le hI isClosed_cthickening.measurableSet
    (J := cthickening δ I) fun x hx y hxy => mem_cthickening_of_dist_le y x δ I hx hxy
  simp only [fun k => (inner_row he (S k) (G k) 0).1, fun k y => (inner_row he (S k) (G k) y).2]
    at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ = ENNReal.ofReal (√(n : ℝ) ^ n) * (uniformSphereMeasure E sphereSol[E, e, G, S, κ, I] *
        (ENNReal.ofReal δ * volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1))) := by ring
    _ ≤ _ := by
      gcongr
      refine ((mul_le_mul_right (ofReal_mul_volume_ball_le hδ hδ1) _).trans h).trans ?_
      exact lintegral_mono fun x => measure_mono fun y hy => ⟨hy.1, hy.2.2⟩

/-- The lower bound for the sphere by the slices. -/
private theorem lintegral_slice_le_uniformSphereMeasure_mul_add [Nontrivial E] (he : ‖e‖ = 1)
    (n : ℕ) (G : Fin M → (ℝ ∙ e)ᗮ) (S : Fin M → ℝ) (κ : ℝ) {δ : ℝ} (hδ1 : δ < 1) {I J : Set ℝ}
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hJI : ∀ x ∈ J, ∀ y, |y - x| ≤ δ → y ∈ I) :
    ∫⁻ x in J, slice[n, (ℝ ∙ e)ᗮ, G, S, (κ + δ * |κ|), x, (1 : ℝ)] ≤
      uniformSphereMeasure E sphereSol[E, e, G, S, κ, I] *
        (ENNReal.ofReal (√(n : ℝ) ^ n) * volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1)) +
      ∫⁻ x in J, slice[n, (ℝ ∙ e)ᗮ, G, S, (κ + δ * |κ|), x, (1 - δ)] := by
  have h := lintegral_volume_overlap_le he (fun _ => κ)
    (fun k => S k • e + (G k : E)) hδ1 hI hJ hJI
  simp only [fun k => (inner_row he (S k) (G k) 0).1, fun k y => (inner_row he (S k) (G k) y).2]
    at h
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hball : volume ((fun z : E => ‖z‖) ⁻¹' Icc (1 - δ) 1) ≤
      volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1) :=
    measure_mono (preimage_mono (Icc_subset_Icc_left (sub_pos.2 hδ1).le))
  rw [mul_left_comm, ← mul_add]
  gcongr
  refine le_trans ?_ (add_le_add_left (h.trans (mul_le_mul_right hball _)) _)
  rw [← lintegral_add_right']
  · refine lintegral_mono fun x => (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
    rcases le_total ((1 - δ) ^ 2 - x ^ 2) (‖y‖ ^ 2) with h1 | h1
    · exact Or.inl ⟨hy.1, h1, hy.2⟩
    · exact Or.inr ⟨hy.1, h1⟩
  · exact (logConcave_volume_hardConstraint_overlap G S _ (1 - δ)).measurable.aemeasurable

end OneDimension

/-! ### The limit -/

section Limit

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] {e : ∀ i, E i} {S : ∀ i, Fin (M i) → ℝ}

omit [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] in
/-- The dimension of the orthogonal complement of a unit vector. -/
private theorem finrank_orthogonal (hE : ∀ i, Module.finrank ℝ (E i) = n i + 1)
    (he : ∀ i, ‖e i‖ = 1) (i : ι) : Module.finrank ℝ (ℝ ∙ e i)ᗮ = n i := by
  have : Fact (Module.finrank ℝ (E i) = n i + 1) := ⟨hE i⟩
  exact Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.1 (he i ▸ one_ne_zero))

/-- The volume of the unit ball by slices. -/
private theorem volume_ball_eq_lintegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E} (he : ‖e‖ = 1)
    (g : Fin 0 → (ℝ ∙ e)ᗮ) (S : Fin 0 → ℝ) :
    volume ((fun z : E => ‖z‖) ⁻¹' Icc 0 1) = ∫⁻ x in Icc (-1 : ℝ) 1,
      volume {y : (ℝ ∙ e)ᗮ | (∀ k, 0 - x * S k ≤ inner ℝ (g k) y) ∧ ‖y‖ ^ 2 ≤ 1 ^ 2 - x ^ 2} := by
  have h := volume_constraints_shell_eq_lintegral he (fun _ : Fin 0 => (0 : ℝ)) (fun _ => 0)
    (measurableSet_Icc (a := (-1 : ℝ)) (b := 1)) le_rfl zero_le_one
  have h1 : {z : E | (∀ k : Fin 0, (0 : ℝ) ≤ ⟪(0 : E), z⟫) ∧ ⟪e, z⟫ ∈ Icc (-1 : ℝ) 1} ∩
      (fun z : E => ‖z‖) ⁻¹' Icc 0 1 = (fun z : E => ‖z‖) ⁻¹' Icc 0 1 := by
    refine inter_eq_right.2 fun z hz => ⟨fun k => k.elim0, abs_le.1 ?_⟩
    exact (abs_real_inner_le_norm e z).trans (by rw [he, one_mul]; exact hz.2)
  rw [h1] at h
  rw [h]
  refine lintegral_congr fun x => congrArg volume (Set.ext fun y => ?_)
  have h2 : (0 : ℝ) ^ 2 - x ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [zero_pow two_ne_zero, zero_sub]
    exact (neg_nonpos.2 (sq_nonneg x)).trans (sq_nonneg _)
  simp only [IsEmpty.forall_iff, true_and, mem_ofPred_eq, h2]

/-- Without constraints the supremum of the rate over all overlaps is zero. -/
private theorem biSup_rate_zero :
    ⨆ x ∈ Icc (-1 : ℝ) 1, rate[(0 : Measure ℝ), 0, x, 1] = 0 := by
  simp only [Measure.map_zero]
  refine le_antisymm (iSup₂_le fun x _ => ?_) ?_
  · rcases le_or_gt ((1 : ℝ) ^ 2 - x ^ 2) 0 with h | h
    · exact (thresholdLawHardInf_of_nonpos _ h).trans_le bot_le
    · rw [thresholdLawHardInf_zero h]
      have h1 : Real.log (1 ^ 2 - x ^ 2) ≤ 0 :=
        Real.log_nonpos h.le (by linarith only [sq_nonneg x])
      exact EReal.coe_nonpos.2 (div_nonpos_of_nonpos_of_nonneg h1 zero_le_two)
  · refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun x _ => thresholdLawHardInf 0
      ((1 : ℝ) ^ 2 - x ^ 2)) (0 : ℝ) ⟨by norm_num, zero_le_one⟩)
    rw [thresholdLawHardInf_zero (by norm_num)]
    simp

/-- **The exponential rate of the volume of a ball of radius `√n`** in dimension `n + 1` is
`log (2 π e) / 2`. -/
theorem tendsto_log_volume_ball (hE : ∀ i, Module.finrank ℝ (E i) = n i + 1)
    (he : ∀ i, ‖e i‖ = 1) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ENNReal.log (ENNReal.ofReal (√(n i : ℝ) ^ n i) *
      volume ((fun z : E i => ‖z‖) ⁻¹' Icc 0 1)) / n i) l (𝓝 (c₀ : EReal)) := by
  have h := tendsto_log_lintegral_volume_hardConstraint (l := l) (M := fun _ => 0)
    (F := fun i => (ℝ ∙ e i)ᗮ) (S := fun _ _ => 0) (μ := 0) (finrank_orthogonal hE he) hn
    (by simp) integrable_zero_measure (by simpa using tendstoWithGrowth_const _ _ _) 0 1
    (ordConnected_Icc (a := (-1 : ℝ)) (b := 1)) ⟨-1, by norm_num, 1, by norm_num, by norm_num⟩
    (isBounded_Icc _ _)
  rw [biSup_rate_zero, zero_add] at h
  intro s hs
  refine (eventually_fst_exponentiallyLikely_iff (P := fun i => Measure.pi fun _ : Fin 0 =>
    stdGaussian (ℝ ∙ e i)ᗮ) hn).1 ((h.eventually_mem hs).mono fun z hz => ?_)
  rwa [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← volume_ball_eq_lintegral (he z.1) z.2 fun _ => 0] at hz

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The rate of the uniform measure times the volume of the ball. -/
private theorem tendsto_log_uniformSphereMeasure_mul (hE : ∀ i, Module.finrank ℝ (E i) = n i + 1)
    (he : ∀ i, ‖e i‖ = 1) (hn : Tendsto n l atTop) (hμ1 : μ.real univ < 1)
    (hμ : Integrable (fun s => s ^ 2) μ) (h : TendstoWithGrowth (fun s => s ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (S i k)) l μ) (κ : ℝ) {I : Set ℝ}
    (hI : I.OrdConnected) (hI' : I.Nontrivial) (hIb : Bornology.IsBounded I) :
    Tendsto (fun z : Σ i, Fin (M i) → (ℝ ∙ e i)ᗮ =>
        ENNReal.log (uniformSphereMeasure (E z.1) sphereSol[(E z.1), (e z.1), z.2, (S z.1), κ, I] *
          (ENNReal.ofReal (√(n z.1 : ℝ) ^ n z.1) *
            volume ((fun z : E z.1 => ‖z‖) ⁻¹' Icc 0 1))) / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (ℝ ∙ e i)ᗮ)
      (𝓝 ((⨆ x ∈ I, rate[μ, κ, x, 1]) + c₀)) := by
  have hn' : Tendsto (fun z : Σ i, Fin (M i) → (ℝ ∙ e i)ᗮ => n z.1) (exponentiallyLikely l n
    fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (ℝ ∙ e i)ᗮ) atTop :=
    hn.comp tendsto_fst_exponentiallyLikely
  have hnt (i : ι) : Nontrivial (E i) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (hE i ▸ Nat.succ_pos _)
  have hlim (κ' t : ℝ) {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
      (hJb : Bornology.IsBounded J) := tendsto_log_lintegral_volume_hardConstraint
    (F := fun i => (ℝ ∙ e i)ᗮ) (finrank_orthogonal hE he) hn hμ1 hμ h κ' t hJ hJ' hJb
  refine (ENNReal.tendsto_log_div_natCast_iff hn').2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨x, hx, hcx⟩ := by
      simpa only [lt_iSup_iff, exists_prop] using EReal.coe_lt_add_coe_iff.1 hc
    obtain ⟨x₁, δ, hδ, hδ1, hJI, hx₁⟩ := exists_Icc_rate_gt hμ1.le hμ hI hI' hx hcx
    have hlt : x₁ - δ < x₁ + δ := by linarith only [hδ]
    have hx₁J : x₁ ∈ Icc (x₁ - δ) (x₁ + δ) :=
      ⟨by linarith only [hδ], by linarith only [hδ]⟩
    have hsup := hx₁.trans_le (le_iSup₂ (f := fun x _ => rate[μ, (κ + δ * |κ|), x, 1]) x₁ hx₁J)
    have hJn : (Icc (x₁ - δ) (x₁ + δ)).Nontrivial :=
      ⟨_, left_mem_Icc.2 hlt.le, _, right_mem_Icc.2 hlt.le, hlt.ne⟩
    exact ENNReal.eventually_exp_le_of_le_add hn'
      (hlim (κ + δ * |κ|) 1 ordConnected_Icc hJn (isBounded_Icc _ _))
      (hlim (κ + δ * |κ|) (1 - δ) ordConnected_Icc hJn (isBounded_Icc _ _))
      (EReal.add_lt_add_right_coe (biSup_rate_lt hμ1.le hμ isCompact_Icc hJn.nonempty
        (sub_pos.2 hδ1).le (sub_lt_self 1 hδ) (bot_lt_of_lt hsup).ne') _)
      (.of_forall fun z => lintegral_slice_le_uniformSphereMeasure_mul_add (he z.1) (n z.1) z.2
        (S z.1) κ hδ1 hI.measurableSet measurableSet_Icc hJI)
      (EReal.coe_lt_add_coe_iff.2 hsup)
  · obtain ⟨c₁, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨c₂, h3, h4⟩ := exists_between (EReal.coe_lt_coe_iff.1 h2)
    obtain ⟨δ, hδ, hδ1, hJ⟩ := exists_forall_cthickening_rate_le hμ1.le hμ (κ := κ) hIb
      (EReal.add_coe_lt_coe_iff.1 h1)
      fun x hx => le_iSup₂ (f := fun x _ => rate[μ, κ, x, 1]) x hx
    have hr := ((ENNReal.tendsto_log_div_natCast_iff hn').1 (hlim (κ - δ * |κ|) 1
      (hI.convex.cthickening δ).ordConnected (hI'.mono (self_subset_cthickening I))
      hIb.cthickening)).2 c₂ (lt_of_le_of_lt (add_le_add_left (iSup₂_le hJ) _) (by
        rw [← EReal.coe_add, sub_add_cancel]
        exact EReal.coe_lt_coe_iff.2 h3))
    have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
    filter_upwards [hr, ENNReal.eventually_mul_exp_le hn' h4 (ENNReal.inv_ne_top.2 hδ')]
      with z hz1 hz2
    refine le_trans ?_ hz2
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hδ') (.inl ENNReal.ofReal_ne_top),
      mul_comm]
    exact (uniformSphereMeasure_mul_le_lintegral_slice (he z.1) (n z.1) z.2 (S z.1) κ hδ hδ1
      hI.measurableSet).trans hz1

/-- **The exponential rate of the solutions of hard constraints on the sphere.** The dimension
`n + 1` of the space `E` tends to infinity along `l`, and `e` is a unit vector of `E`. The rows are
`S k • e + G k`, where `G k` are independent standard Gaussian vectors in the orthogonal complement
of `e`. The measures `n⁻¹ ∑ k, δ_{S k}` converge with quadratic growth to a measure `μ` of mass less
than one with a second moment. Then for every bounded interval `I` with more than one point, the
normalized logarithm of the uniform measure of the solutions with an overlap in `I` converges to the
supremum over `x ∈ I` of the rate at `x`, outside events of exponentially small probability. The
limit can be `-∞`. -/
theorem tendsto_log_uniformSphereMeasure_hardConstraint_overlap
    (hE : ∀ i, Module.finrank ℝ (E i) = n i + 1) (he : ∀ i, ‖e i‖ = 1) (hn : Tendsto n l atTop)
    (hμ1 : μ.real univ < 1) (hμ : Integrable (fun s => s ^ 2) μ)
    (h : TendstoWithGrowth (fun s => s ^ 2)
      (fun i => (n i : ℝ≥0)⁻¹ • ∑ k, Measure.dirac (S i k)) l μ) (κ : ℝ) {I : Set ℝ}
    (hI : I.OrdConnected) (hI' : I.Nontrivial) (hIb : Bornology.IsBounded I) :
    Tendsto (fun z : Σ i, Fin (M i) → (ℝ ∙ e i)ᗮ =>
        ENNReal.log (uniformSphereMeasure (E z.1) {u : sphere (0 : E z.1) 1 |
          (∀ k, κ ≤ ⟪S z.1 k • e z.1 + (z.2 k : E z.1), (u : E z.1)⟫) ∧
            ⟪e z.1, (u : E z.1)⟫ ∈ I}) / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (ℝ ∙ e i)ᗮ)
      (𝓝 (⨆ x ∈ I, thresholdLawHardInf (μ.map fun s => κ - x * s) (1 - x ^ 2))) := by
  have h1 := ENNReal.tendsto_log_div_div_natCast
    (tendsto_log_uniformSphereMeasure_mul hE he hn hμ1 hμ h κ hI hI' hIb)
    ((tendsto_log_volume_ball hE he hn).comp tendsto_fst_exponentiallyLikely)
  rw [EReal.add_sub_cancel_right] at h1
  simp only [one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [(hn.comp tendsto_fst_exponentiallyLikely).eventually (eventually_gt_atTop 0)]
    with z hz
  have hnt : Nontrivial (E z.1) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (hE z.1 ▸ Nat.succ_pos _)
  have hb := volume_norm_preimage_Icc (E := E z.1) le_rfl zero_le_one
  rw [ENNReal.mul_div_cancel_right]
  · refine mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hz)) _)).ne'
      ?_
    rw [hb, zero_pow Module.finrank_pos.ne', one_pow, sub_zero, ENNReal.ofReal_one, one_mul]
    exact (measure_ball_pos volume _ one_pos).ne'
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [hb]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

end Limit

end SpinGlasses
