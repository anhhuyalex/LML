/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LipschitzBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.NegativeMoment

/-!
# Small-ball bounds and limits of logarithmic integrals

Let `θ` be a probability measure on `[0, ∞)`. A bound on the mass that `θ` gives to a small interval
`[0, t)` is called a small-ball bound. Such a bound controls the negative part of the logarithm. We
show that a small-ball bound passes to limits in the quadratic transport cost
`Δ = transportCost (fun z => edist z.1 z.2 ^ 2)`, and that `∫ log dθ_N → ∫ log dθ` if `θ_N → θ` in
`Δ`, the second moments are bounded, and one small-ball bound holds for all `θ_N`.

## Main statements

* `MeasureTheory.measure_inv_lt_le_mul_lintegral`: `P (X⁻¹ < t) ≤ t E X` for a positive
  variable `X`.
* `MeasureTheory.measure_Iic_le_of_tendsto_transportCost_edist_sq`: a linear small-ball bound passes
  to the limit.
* `MeasureTheory.measure_eq_one_of_tendsto_transportCost_edist_sq`: the support passes to the limit.
* `MeasureTheory.integrable_id_of_transportCost_edist_sq_ne_top`: a law at finite cost from a law
  with a finite first moment has a finite first moment.
* `MeasureTheory.lintegral_enorm_sq_lt_top_of_tendsto_transportCost_edist_sq`: a bound on the second
  moments gives a finite second moment of the limit.
* `MeasureTheory.ae_pos_and_integrable_log_of_smallBall`: a linear small-ball bound and a finite
  first moment give a positive variable with an integrable logarithm.
* `MeasureTheory.tendsto_integral_log_of_tendsto_transportCost_edist_sq`: convergence of `∫ log`
  under a small-ball bound `θ_N [0, t) ≤ (t / x₀) ^ c`;
  `MeasureTheory.tendsto_integral_log_of_measure_Iio_le_mul` is the linear case.
-/

public section

open TauCeti

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- **Markov's inequality for the inverse of a positive variable:** `P (X⁻¹ < t) ≤ t E X`. -/
theorem measure_inv_lt_le_mul_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hX0 : ∀ᵐ ω ∂P, 0 < X ω) {t : ℝ} (ht : 0 < t) :
    P {ω | (X ω)⁻¹ < t} ≤ ENNReal.ofReal t * ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
  have hsub : P {ω | (X ω)⁻¹ < t} ≤ P {ω | ENNReal.ofReal t⁻¹ ≤ ENNReal.ofReal (X ω)} :=
    measure_mono_ae (hX0.mono fun ω hω h =>
      ENNReal.ofReal_le_ofReal ((inv_lt_comm₀ hω ht).1 h).le)
  have h := mul_meas_ge_le_lintegral₀ hX.ennreal_ofReal (ENNReal.ofReal t⁻¹)
  calc P {ω | (X ω)⁻¹ < t}
      ≤ ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * P {ω | (X ω)⁻¹ < t}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one,
          one_mul]
    _ ≤ _ := by gcongr; exact (mul_le_mul_right hsub _).trans h

/-- **Small-ball bound from a `Δ`-limit:** if `Δ(θ_N, θ) → 0` for probability measures on `ℝ` and
for every `t > 0` eventually `θ_N (Iio t) ≤ K t`, then `θ (Iic t) ≤ K t` for every `t > 0`.
Quadratic transport convergence implies weak convergence, so
`θ (Iic t) ≤ θ (Iio s) ≤ liminf θ_N (Iio s) ≤ K s` for every `s > t`; let `s ↓ t`. -/
theorem measure_Iic_le_of_tendsto_transportCost_edist_sq {ι : Type*} {L : Filter ι} [L.NeBot]
    [L.IsCountablyGenerated] {θs : ι → Measure ℝ} [∀ N, IsProbabilityMeasure (θs N)]
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hΔ : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (θs N) θ) L (𝓝 0))
    {K : ℝ} (htail : ∀ t : ℝ, 0 < t → ∀ᶠ N in L, θs N (Iio t) ≤ ENNReal.ofReal (K * t))
    {t : ℝ} (ht : 0 < t) : θ (Iic t) ≤ ENNReal.ofReal (K * t) := by
  have hcont : ContinuousWithinAt (fun s => ENNReal.ofReal (K * s)) (Ioi t) t :=
    (ENNReal.continuous_ofReal.comp (continuous_const_mul K)).continuousWithinAt
  refine ge_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun s (hs : t < s) => ?_)
  exact (measure_mono (Set.Iic_subset_Iio.2 hs)).trans
    (measure_le_of_tendsto_transportCost_edist_sq hΔ isOpen_Iio (htail s (ht.trans hs)))

/-- **The support passes to a `Δ`-limit.** If `Δ(θ_N, θ) → 0` and eventually `θ_N` is carried by the
closed set `F`, then `θ` is carried by `F`. -/
theorem measure_eq_one_of_tendsto_transportCost_edist_sq {α ι : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] {L : Filter ι} [L.NeBot]
    [L.IsCountablyGenerated] {θs : ι → Measure α} [∀ i, IsProbabilityMeasure (θs i)] {θ : Measure α}
    [IsProbabilityMeasure θ]
    (hΔ : Tendsto (fun i => transportCost (fun z => edist z.1 z.2 ^ 2) (θs i) θ) L (𝓝 0))
    {F : Set α} (hF : IsClosed F) (h : ∀ᶠ i in L, θs i F = 1) : θ F = 1 := by
  have h0 : θ Fᶜ ≤ 0 := measure_le_of_tendsto_transportCost_edist_sq hΔ hF.isOpen_compl (c := 0)
    (h.mono fun i hi => ((prob_compl_eq_zero_iff hF.measurableSet).2 hi).le)
  exact (prob_compl_eq_zero_iff hF.measurableSet).1 (nonpos_iff_eq_zero.1 h0)

/-- **First moments and the transport cost:** `∫ d(x, a) dμ ≤ W₁(μ, ν) + ∫ d(y, a) dν`. -/
theorem lintegral_edist_le_transportCost_add {α : Type*} [PseudoEMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ ν : Measure α)
    (a : α) : ∫⁻ x, edist x a ∂μ ≤
      transportCost (fun z => edist z.1 z.2) μ ν + ∫⁻ y, edist y a ∂ν := by
  have hm : Measurable fun x : α => edist x a := by fun_prop
  rw [transportCost_def, ENNReal.iInf_add]
  refine le_iInf fun γ => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hγ => ?_
  calc ∫⁻ x, edist x a ∂μ = ∫⁻ p, edist p.1 a ∂γ := by
        rw [← hγ.fst_eq, Measure.fst, lintegral_map hm measurable_fst]
    _ ≤ ∫⁻ p, (edist p.1 p.2 + edist p.2 a) ∂γ := lintegral_mono fun p => edist_triangle _ _ _
    _ = _ := by
        have hm_snd : Measurable (fun p : α × α => edist p.2 a) := hm.comp measurable_snd
        rw [lintegral_add_right _ hm_snd, ← hγ.snd_eq,
          Measure.snd, lintegral_map hm measurable_snd]

/-- **Integrability through the transport cost.** A law on `ℝ` at finite quadratic transport cost
from a law with a finite first moment has a finite first moment. -/
theorem integrable_id_of_transportCost_edist_sq_ne_top {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (hΔ : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ ν ≠ ⊤)
    (hν : Integrable (fun x => x) ν) : Integrable (fun x => x) μ := by
  have h1 : transportCost (fun z : ℝ × ℝ => edist z.1 z.2) μ ν < ⊤ := by
    have h := (transportCost_edist_sq_le μ ν).trans_lt (lt_top_iff_ne_top.2 hΔ)
    exact lt_top_iff_ne_top.2 fun h' => by simp [h'] at h
  refine ⟨aestronglyMeasurable_id, ?_⟩
  have h := lintegral_edist_le_transportCost_add μ ν 0
  simp only [edist_zero_right] at h
  exact h.trans_lt (ENNReal.add_lt_top.2 ⟨h1, hν.2⟩)

/-- **A finite second moment passes to a `Δ`-limit** if the second moments of `θ_N` are bounded. -/
theorem lintegral_enorm_sq_lt_top_of_tendsto_transportCost_edist_sq {ι : Type*} {L : Filter ι}
    [L.NeBot] {θs : ι → Measure ℝ} {θ : Measure ℝ}
    (hΔ : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (θs N) θ) L
        (𝓝 0)) {C : ℝ}
    (hC : ∀ᶠ N in L, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(θs N) ≤ ENNReal.ofReal C) :
    ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ < ⊤ := by
  obtain ⟨N, hN, hCN⟩ := ((hΔ.eventually (gt_mem_nhds one_pos)).and hC).exists
  have h := lintegral_edist_sq_le_two_mul_transportCost_add θ (θs N) 0
  rw [transportCost_comm fun x y => by rw [edist_comm]] at h
  simp only [edist_zero_right, ← ENNReal.rpow_two] at h
  refine h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top ?_,
    ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hCN.trans_lt ENNReal.ofReal_lt_top)⟩)
  simpa only [ENNReal.rpow_two] using hN.trans ENNReal.one_lt_top

/-- A finite second moment gives an integrable square. -/
private lemma integrable_sq_of_lintegral_lt_top {θ : Measure ℝ}
    (h : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ < ⊤) : Integrable (fun x : ℝ => x ^ 2) θ :=
  ⟨(continuous_pow 2).aestronglyMeasurable, by
    simpa only [hasFiniteIntegral_iff_eNorm, eNorm_pow, ENNReal.rpow_two] using h⟩

/-- **Positivity and log-integrability from a linear small-ball bound:** if `θ` is a probability
measure on `[0, ∞)` with finite first moment and `θ (Iic t) ≤ K t` for all `t > 0`, then `x > 0` for
almost every `x`, and `log x` is integrable. This is the case `c = 1` of
`ProbabilityTheory.ae_pos_and_integrable_log_of_measureReal_le_le`. -/
theorem ae_pos_and_integrable_log_of_smallBall {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hsupp : θ (Ici (0 : ℝ)) = 1) (hint : Integrable (fun x : ℝ => x) θ)
    {K : ℝ} (hball : ∀ t : ℝ, 0 < t → θ (Iic t) ≤ ENNReal.ofReal (K * t)) :
    (∀ᵐ x ∂θ, 0 < x) ∧ Integrable (fun x : ℝ => log x) θ := by
  have hx₀ : 0 < (|K| + 1)⁻¹ := by positivity
  refine ProbabilityTheory.ae_pos_and_integrable_log_of_measureReal_le_le hint
    ((mem_ae_iff_prob_eq_one measurableSet_Ici).2 hsupp) hx₀ zero_lt_one fun t ht _ => ?_
  rw [rpow_one, div_inv_eq_mul, mul_comm]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((hball t ht).trans
    (ENNReal.ofReal_le_ofReal (by gcongr; linarith [le_abs_self K])))

/-- **Limits of laws on `[0, b]` with a small-ball bound.** If laws `θs N` carried by `[0, b]`
satisfy `θs N [0, t) ≤ K t` for large `N` and converge to `θ` in the quadratic transport cost, then
`θ` is carried by `(0, b]` and `log x` is integrable for `θ`. -/
theorem measure_Icc_eq_one_and_integrable_log_of_tendsto_transportCost {ι : Type*} {L : Filter ι}
    [L.NeBot] [L.IsCountablyGenerated] {θs : ι → Measure ℝ} [∀ N, IsProbabilityMeasure (θs N)]
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hΔ : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (θs N) θ) L (𝓝 0))
    {b : ℝ} (hsupp : ∀ᶠ N in L, θs N (Icc 0 b) = 1) {K : ℝ}
    (htail : ∀ t : ℝ, 0 < t → ∀ᶠ N in L, θs N (Iio t) ≤ ENNReal.ofReal (K * t)) :
    θ (Icc 0 b) = 1 ∧ (∀ᵐ x ∂θ, 0 < x) ∧ Integrable (fun x : ℝ => log x) θ := by
  have h := measure_eq_one_of_tendsto_transportCost_edist_sq hΔ isClosed_Icc hsupp
  exact ⟨h, ae_pos_and_integrable_log_of_smallBall
    (le_antisymm prob_le_one (h.ge.trans (measure_mono Set.Icc_subset_Ici_self)))
    (Integrable.of_mem_Icc 0 b aemeasurable_id ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 h))
    fun t ht => measure_Iic_le_of_tendsto_transportCost_edist_sq hΔ htail ht⟩

/-! ### The truncated logarithm -/

/-- The truncated logarithm `x ↦ log (max δ (min R x))` is `δ⁻¹`-Lipschitz for `δ > 0`. -/
private lemma lipschitzWith_log_clamp {δ : ℝ} (hδ0 : 0 < δ) (R : ℝ) :
    LipschitzWith δ.toNNReal⁻¹ (fun x : ℝ => log (max δ (min R x))) := by
  have hclamp : LipschitzWith 1 fun x : ℝ => max δ (min R x) :=
    (LipschitzWith.id.const_min R).const_max δ
  have h := (Real.lipschitzOnWith_log_Ici (Real.toNNReal_pos.2 hδ0)).comp
    (hclamp.lipschitzOnWith (s := Set.univ)) fun x _ => by
      rw [Set.mem_Ici, Real.coe_toNNReal δ hδ0.le]; exact le_max_left _ _
  rwa [mul_one, lipschitzOnWith_univ] at h

/-- The truncated logarithm is bounded, hence integrable for every finite measure. -/
private lemma integrable_log_clamp (ρ : Measure ℝ) [IsFiniteMeasure ρ] {δ R : ℝ} (hδ0 : 0 < δ)
    (hδR : δ ≤ R) : Integrable (fun x : ℝ => log (max δ (min R x))) ρ :=
  Integrable.of_bound (lipschitzWith_log_clamp hδ0 R).continuous.aestronglyMeasurable
    (max |log δ| |log R|) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      have h1 : δ ≤ max δ (min R x) := le_max_left _ _
      have h2 : max δ (min R x) ≤ R := max_le hδR (min_le_left _ _)
      exact abs_le_max_abs_abs (log_le_log hδ0 h1) (log_le_log (hδ0.trans_le h1) h2))

/-- **Pointwise error of the truncated logarithm:** for `x > 0`, `0 < δ ≤ 1 ≤ R` and `k > 0`,
`|log x - log (max δ (min R x))| ≤ (2 / k) δ ^ (k / 2) x ^ (-k) + x ^ 2 / R`. -/
private lemma abs_log_sub_log_clamp_le {x δ R k : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 1 ≤ R) (hk : 0 < k) :
    |log x - log (max δ (min R x))| ≤ 2 / k * δ ^ (k / 2) * x ^ (-k) + x ^ 2 / R := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have h1 : 0 ≤ 2 / k * δ ^ (k / 2) * x ^ (-k) := by positivity
  have h2 : 0 ≤ x ^ 2 / R := by positivity
  rcases le_total x δ with hxδ | hδx
  · rw [min_eq_right (hxδ.trans (hδ1.trans hR)), max_eq_left hxδ,
      abs_of_nonpos (sub_nonpos.2 (log_le_log hx hxδ))]
    have hlog : -log x ≤ 2 / k * x ^ (-(k / 2)) := by
      have h := log_le_rpow_div (inv_nonneg.2 hx.le) (half_pos hk)
      rw [log_inv, inv_rpow hx.le, ← rpow_neg hx.le] at h
      exact h.trans_eq (by field_simp)
    have hpow : x ^ (-(k / 2)) ≤ δ ^ (k / 2) * x ^ (-k) := by
      rw [show -(k / 2) = k / 2 + -k by ring, rpow_add hx]
      gcongr
    calc -(log x - log δ) ≤ -log x := by linarith [log_nonpos hδ0.le hδ1]
      _ ≤ 2 / k * (δ ^ (k / 2) * x ^ (-k)) := hlog.trans (by gcongr)
      _ ≤ _ := by linarith
  · rcases le_total x R with hxR | hRx
    · rw [min_eq_right hxR, max_eq_right hδx, sub_self, abs_zero]
      positivity
    · rw [min_eq_left hRx, max_eq_right (hδ1.trans hR),
        abs_of_nonneg (sub_nonneg.2 (log_le_log hR0 hRx)), ← log_div hx.ne' hR0.ne']
      calc log (x / R) ≤ x / R := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        _ ≤ x ^ 2 / R := by gcongr; nlinarith
        _ ≤ _ := by linarith

/-- **Integrated error of the truncated logarithm.** If `ρ [0, t) ≤ (t / x₀) ^ c` for small `t`, the
error is at most `(8 / c) δ ^ (c / 4) (x₀ / 2) ^ (-c / 2) + M₂ / R`, where `M₂` bounds the second
moment. -/
private lemma abs_integral_log_sub_clamp_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρs : ρ (Ici (0 : ℝ)) = 1) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hρm : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ρ ≤ ENNReal.ofReal M₂) {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c)
    (hρt : ∀ t : ℝ, 0 < t → t ≤ x₀ → ρ (Iio t) ≤ ENNReal.ofReal ((t / x₀) ^ c))
    {δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    |∫ x, log x ∂ρ - ∫ x, log (max δ (min R x)) ∂ρ| ≤
      8 / c * (x₀ / 2) ^ (-(c / 2)) * δ ^ (c / 4) + M₂ / R := by
  have h0 : 0 ≤ᵐ[ρ] fun x : ℝ => x := (mem_ae_iff_prob_eq_one measurableSet_Ici).2 hρs
  have hsq := integrable_sq_of_lintegral_lt_top (hρm.trans_lt ENNReal.ofReal_lt_top)
  have hid : Integrable (fun x : ℝ => x) ρ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hsq |>.integrable one_le_two
  have htail : ∀ x, 0 < x → x ≤ x₀ / 2 → ρ.real {y | y ≤ x} ≤ (x / (x₀ / 2)) ^ c := fun x hx hx' =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) (by
      refine (measure_mono (Iic_subset_Iio.2 (by linarith : x < 2 * x))).trans
        ((hρt (2 * x) (by positivity) (by linarith)).trans_eq ?_)
      congr 2; field_simp)
  obtain ⟨hpos, hlog⟩ := ProbabilityTheory.ae_pos_and_integrable_log_of_measureReal_le_le hid h0
    (half_pos hx₀) hc htail
  obtain ⟨hneg, hneg_le⟩ := ProbabilityTheory.integrable_rpow_neg_of_measureReal_le_le
    aemeasurable_id h0 (half_pos hx₀) (half_pos hc) (half_lt_self hc) htail
  simp only [id] at hneg hneg_le
  have hsq_le : ∫ x, x ^ 2 ∂ρ ≤ M₂ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hsq.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hM₂ ((lintegral_congr fun x => ?_).trans_le hρm)
    rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg x)]
  rw [← integral_sub hlog (integrable_log_clamp ρ hδ0 (hδ1.trans hR))]
  calc |∫ x, (log x - log (max δ (min R x))) ∂ρ|
      ≤ ∫ x, (2 / (c / 2) * δ ^ (c / 2 / 2) * x ^ (-(c / 2)) + x ^ 2 / R) ∂ρ :=
        norm_integral_le_of_norm_le (f := fun x => log x - log (max δ (min R x)))
          (g := fun x => 2 / (c / 2) * δ ^ (c / 2 / 2) * x ^ (-(c / 2)) + x ^ 2 / R)
          ((hneg.const_mul _).add (hsq.div_const R))
          (hpos.mono fun x hx => abs_log_sub_log_clamp_le hx hδ0 hδ1 hR (half_pos hc))
    _ = 2 / (c / 2) * δ ^ (c / 2 / 2) * (∫ x, x ^ (-(c / 2)) ∂ρ) + (∫ x, x ^ 2 ∂ρ) / R := by
        rw [integral_add (hneg.const_mul _) (hsq.div_const R), integral_const_mul, integral_div]
    _ ≤ 2 / (c / 2) * δ ^ (c / 2 / 2) * ((x₀ / 2) ^ (-(c / 2)) * (c / (c - c / 2))) +
          M₂ / R := by gcongr
    _ = 8 / c * (x₀ / 2) ^ (-(c / 2)) * δ ^ (c / 4) + M₂ / R := by
        rw [sub_half, div_div c 2 2, show (2 : ℝ) * 2 = 4 by norm_num]
        field_simp; ring

/-- **Uniform truncation.** For every `ε > 0` there are `δ` and `R` such that the truncation changes
`∫ log dρ` by at most `ε`, for all probability measures `ρ` on `[0, ∞)` with the same bound on the
second moment and the same small-ball bound. -/
private lemma exists_abs_integral_log_sub_clamp_le {M₂ x₀ c ε : ℝ} (hM₂ : 0 ≤ M₂) (hx₀ : 0 < x₀)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ δ ≤ R ∧ ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → ρ (Ici (0 : ℝ)) = 1 →
      ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ρ ≤ ENNReal.ofReal M₂ →
      (∀ t : ℝ, 0 < t → t ≤ x₀ → ρ (Iio t) ≤ ENNReal.ofReal ((t / x₀) ^ c)) →
      |∫ x, log x ∂ρ - ∫ x, log (max δ (min R x)) ∂ρ| ≤ ε := by
  have h1 : Tendsto (fun δ : ℝ => 8 / c * (x₀ / 2) ^ (-(c / 2)) * δ ^ (c / 4)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun δ : ℝ => δ ^ (c / 4)) 0 :=
      continuousAt_id.rpow_const (Or.inr (by positivity))
    simpa [ContinuousAt, zero_rpow (by positivity : c / 4 ≠ 0)] using
      (h.mono_left nhdsWithin_le_nhds).const_mul (8 / c * (x₀ / 2) ^ (-(c / 2)))
  have h2 : Tendsto (fun R : ℝ => M₂ / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := ((h1.eventually (ge_mem_nhds (half_pos hε))).and
    (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨R, hR, hR1⟩ := ((h2.eventually (ge_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop 1)).exists
  exact ⟨δ, R, hδ0, hδ1.trans hR1, fun ρ _ hs hm ht =>
    (abs_integral_log_sub_clamp_le hs hM₂ hm hx₀ hc ht hδ0 hδ1 hR1).trans
      ((add_le_add hδ hR).trans_eq (add_halves ε))⟩

/-- **Convergence of `∫ log` from `Δ`-convergence, bounded second moments and a uniform small-ball
bound.** Let `θs N` be probability measures on `[0, ∞)` and `θ` a probability measure with
`Δ(θs N, θ) → 0`. Suppose that eventually the second moment of `θs N` is at most `C₂` and
`θs N [0, t) ≤ (t / x₀) ^ c` for all `0 < t ≤ x₀`, where `x₀ > 0` and `c > 0`. Then
`∫ log x ∂(θs N) → ∫ log x ∂θ`. -/
theorem tendsto_integral_log_of_tendsto_transportCost_edist_sq {ι : Type*} {L : Filter ι}
    [L.IsCountablyGenerated] {θs : ι → Measure ℝ} [∀ N, IsProbabilityMeasure (θs N)]
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hθs_supp : ∀ᶠ N in L, θs N (Ici (0 : ℝ)) = 1)
    {C₂ : ℝ} (hθs_mom2 : ∀ᶠ N in L, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(θs N) ≤ ENNReal.ofReal C₂)
    {x₀ c : ℝ} (hx₀ : 0 < x₀) (hc : 0 < c)
    (htail : ∀ᶠ N in L, ∀ t : ℝ, 0 < t → t ≤ x₀ → θs N (Iio t) ≤ ENNReal.ofReal ((t / x₀) ^ c))
    (hΔ : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (θs N) θ) L (𝓝 0)) :
    Tendsto (fun N => ∫ x, log x ∂(θs N)) L (𝓝 (∫ x, log x ∂θ)) := by
  rcases L.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have hθ_supp : θ (Ici (0 : ℝ)) = 1 :=
    measure_eq_one_of_tendsto_transportCost_edist_sq hΔ isClosed_Ici hθs_supp
  have hθ_mom2 := lintegral_enorm_sq_lt_top_of_tendsto_transportCost_edist_sq hΔ hθs_mom2
  set M₂ : ℝ := max C₂ (∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ).toReal
  have hθ_m2 : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂θ ≤ ENNReal.ofReal M₂ :=
    (ENNReal.ofReal_toReal hθ_mom2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, R, hδ0, hδR, herr⟩ := exists_abs_integral_log_sub_clamp_le
    (ENNReal.toReal_nonneg.trans (le_max_right C₂ _) : 0 ≤ M₂) hx₀ hc (by positivity : 0 < ε / 3)
  have hlim := tendsto_integral_of_tendsto_transportCost_edist_sq hΔ (lipschitzWith_log_clamp hδ0 R)
    (fun N => integrable_log_clamp (θs N) hδ0 hδR) (integrable_log_clamp θ hδ0 hδR)
  have hθ := herr θ inferInstance hθ_supp hθ_m2 fun t ht htx =>
    measure_le_of_tendsto_transportCost_edist_sq hΔ isOpen_Iio
      (htail.mono fun _ h => h t ht htx)
  filter_upwards [hθs_supp, hθs_mom2, htail, Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)]
    with N hs hm ht hN
  have hN' := herr (θs N) inferInstance hs
    (hm.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) ht
  rw [Real.dist_eq] at hN ⊢
  rw [abs_le] at hN' hθ
  rw [abs_lt] at hN ⊢
  exact ⟨by linarith [hN.1, hN'.1, hθ.2], by linarith [hN.2, hN'.2, hθ.1]⟩

/-- **Convergence of `∫ log` from a linear small-ball bound `θs N [0, t) ≤ K t`**: the case `c = 1`
of `tendsto_integral_log_of_tendsto_transportCost_edist_sq`. -/
theorem tendsto_integral_log_of_measure_Iio_le_mul {ι : Type*} {L : Filter ι}
    [L.IsCountablyGenerated] {θs : ι → Measure ℝ} [∀ N, IsProbabilityMeasure (θs N)]
    {θ : Measure ℝ} [IsProbabilityMeasure θ]
    (hθs_supp : ∀ᶠ N in L, θs N (Ici (0 : ℝ)) = 1)
    {C₂ : ℝ} (hθs_mom2 : ∀ᶠ N in L, ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂(θs N) ≤ ENNReal.ofReal C₂)
    {K : ℝ} (hK : 0 < K)
    (htail : ∀ᶠ N in L, ∀ t : ℝ, 0 < t → θs N (Iio t) ≤ ENNReal.ofReal (K * t))
    (hΔ : Tendsto (fun N => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (θs N) θ) L (𝓝 0)) :
    Tendsto (fun N => ∫ x, log x ∂(θs N)) L (𝓝 (∫ x, log x ∂θ)) := by
  refine tendsto_integral_log_of_tendsto_transportCost_edist_sq hθs_supp hθs_mom2 (inv_pos.2 hK)
    one_pos (htail.mono fun N h t ht _ => ?_) hΔ
  rw [rpow_one, div_inv_eq_mul, mul_comm]
  exact h t ht

end MeasureTheory
