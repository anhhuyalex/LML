/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostWeakLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# Compactness of measures with a bounded moment for the quadratic transport cost

Talagrand's Lemma 7.6.3: the probability measures `θ` on `ℝ⁺` with `∫ x⁴ dθ ≤ C` form a compact
set for the quadratic transport cost `Δ(μ, ν) = inf E (X - Y)²`. We prove the sequential form in
any finite-dimensional real normed space, for any moment of order `p > 2` ("there is really nothing
specific about the power 4", the book's remark before the lemma).

The book truncates each measure at level `b` on the half-line and glues the limits of the
truncations ("the pieces fit together"). We use Prokhorov's theorem instead: the moment bound makes
the sequence tight, so a subsequence converges weakly to some `ν`. The radial retraction onto the
closed ball of radius `b` (`TauCeti.radialRetraction b`) is continuous, so the truncated
measures converge weakly on the compact ball, hence for the transport cost of the distance
(`MeasureTheory.tendsto_transportCost_edist_of_tendsto`) and for `Δ ≤ 2b W₁`. The truncation itself
costs at most `C / b ^ (p - 2)`, and the quasi-triangle inequality (7.72) concludes.

## Main declarations

* `MeasureTheory.transportCost_edist_sq_map_radialRetraction_le`: Talagrand (7.84) for the radial
  retraction, `Δ(θ, θ_b) ≤ ∫ ‖x‖ᵖ dθ / b ^ (p - 2)`.
* `MeasureTheory.exists_tendsto_transportCost_edist_sq_subseq`: Talagrand, Lemma 7.6.3.
-/

@[expose] public section

open TauCeti

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal

namespace MeasureTheory

/-- `C / b ^ q → 0` as `b → ∞`, for a finite `C` and `q > 0`. -/
theorem tendsto_div_ofReal_rpow_atTop {C : ℝ≥0∞} (hC : C ≠ ⊤) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun b : ℝ => C / ENNReal.ofReal b ^ q) atTop (𝓝 0) := by
  have h : Tendsto (fun b : ℝ => ENNReal.ofReal (b ^ q)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hq)
  have h' := ENNReal.Tendsto.const_mul (tendsto_inv_iff.2 h) (Or.inr hC)
  rw [ENNReal.inv_top, mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [div_eq_mul_inv, ENNReal.ofReal_rpow_of_nonneg hb hq.le]

section Truncation

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto the ball of radius `b > 0` moves `x` by at most
`‖x‖ᵖ / b ^ (p - 2)` in squared distance, for `p ≥ 2`. -/
theorem sq_norm_sub_radialRetraction_le {b : ℝ} (hb : 0 < b) {p : ℝ} (hp : 2 ≤ p) (x : E) :
    ‖x - radialRetraction b x‖ ^ 2 ≤ ‖x‖ ^ p / b ^ (p - 2) := by
  rw [norm_sub_radialRetraction hb.le]
  rcases le_or_gt ‖x‖ b with hx | hx
  · rw [max_eq_right (sub_nonpos.2 hx), zero_pow two_ne_zero]
    positivity
  have hx0 : 0 < ‖x‖ := hb.trans hx
  rw [max_eq_left (sub_nonneg.2 hx.le), le_div_iff₀ (by positivity)]
  calc (‖x‖ - b) ^ 2 * b ^ (p - 2) ≤ ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (p - 2) := by
        rw [Real.rpow_two]
        exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.2 hx.le) (sub_le_self _ hb.le) 2)
          (Real.rpow_le_rpow hb.le hx.le (by linarith)) (by positivity) (by positivity)
    _ = ‖x‖ ^ p := by rw [← Real.rpow_add hx0]; ring_nf

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **Truncation (Talagrand (7.84)), radial form.** Pushing the mass of `θ` outside the ball of
radius `b > 0` radially onto its sphere costs at most `∫ ‖x‖ᵖ dθ / b ^ (p - 2)` in the quadratic
transport cost, for every `p ≥ 2`. -/
theorem transportCost_edist_sq_map_radialRetraction_le (θ : Measure E) {b : ℝ} (hb : 0 < b) {p : ℝ}
    (hp : 2 ≤ p) :
    transportCost (fun z : E × E => edist z.1 z.2 ^ 2) θ (θ.map (radialRetraction b)) ≤
      (∫⁻ x, ‖x‖ₑ ^ p ∂θ) / ENNReal.ofReal b ^ (p - 2) := by
  have hm := (lipschitzWith_radialRetraction (E := E) hb.le).continuous.measurable
  refine (transportCost_le_lintegral_of_hasLaw_of_hasLaw (P := θ) (X := id)
      (Y := radialRetraction b)
    ⟨measurable_id.aemeasurable, Measure.map_id⟩ ⟨hm.aemeasurable, rfl⟩
    (measurable_edist.pow_const 2)).trans ?_
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _
    (by simp [ENNReal.rpow_eq_zero_iff, hb])]
  refine lintegral_mono fun x => ?_
  rw [← div_eq_mul_inv, ENNReal.ofReal_rpow_of_nonneg hb.le (by linarith), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
    ← ENNReal.ofReal_div_of_pos (by positivity), id, edist_dist, dist_eq_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sq_norm_sub_radialRetraction_le hb hp x)

end Truncation

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Markov's inequality for a moment of order `p > 0`**: the mass outside the closed ball of
radius `R > 0` is at most `∫ ‖x‖ᵖ / R ^ p`. -/
theorem measure_compl_closedBall_le_lintegral_div {F : Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] (θ : Measure F) {p : ℝ} (hp : 0 < p) {R : ℝ}
    (hR : 0 < R) :
    θ (closedBall 0 R)ᶜ ≤ (∫⁻ x, ‖x‖ₑ ^ p ∂θ) / ENNReal.ofReal R ^ p := by
  refine (measure_mono fun x hx => ?_).trans (meas_ge_le_lintegral_div
    (continuous_eNorm.measurable.pow_const p).aemeasurable
    (by simp [ENNReal.rpow_eq_zero_iff, hR, hp])
    (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
  refine ENNReal.rpow_le_rpow (?_ : _ ≤ ‖x‖ₑ) hp.le
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx.le

/-- A family of measures on a finite-dimensional normed space whose moments of order `p > 0` are
bounded by one finite constant is tight, by Markov's inequality. -/
theorem isTightMeasureSet_of_lintegral_enorm_rpow_le {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {T : Set (Measure E)} (hT : ∀ θ ∈ T, ∫⁻ x, ‖x‖ₑ ^ p ∂θ ≤ C) : IsTightMeasureSet T := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hRε, hR⟩ := (((tendsto_div_ofReal_rpow_atTop hC hp).eventually
    (eventually_le_nhds hε)).and (eventually_gt_atTop 0)).exists
  exact ⟨closedBall 0 R, isCompact_closedBall 0 R, fun θ hθ =>
    (measure_compl_closedBall_le_lintegral_div θ hp hR).trans
      ((ENNReal.div_le_div_right (hT θ hθ) _).trans hRε)⟩

/-- If `P k` converges weakly to `ν`, then the images of `P k` under the radial retraction
onto the ball of radius `b ≥ 0` converge to the image of `ν` in the quadratic transport cost: they
live on a compact ball, where weak convergence implies convergence of the transport cost. -/
theorem tendsto_transportCost_edist_sq_map_radialRetraction {P : ℕ → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E} (hP : Tendsto P atTop (𝓝 ν)) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun k => transportCost (fun z : E × E => edist z.1 z.2 ^ 2)
      ((P k : Measure E).map (radialRetraction b)) ((ν : Measure E).map (radialRetraction b)))
        atTop (𝓝 0) := by
  set K : Set E := closedBall 0 b
  have hK : IsClosed K := isClosed_closedBall
  have : PolishSpace K := hK.polishSpace
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 b)
  have : Nonempty K := ⟨⟨0, mem_closedBall_self hb⟩⟩
  have hr : Continuous (radialRetractionToClosedBall (E := E) hb) :=
    continuous_radialRetractionToClosedBall hb
  have he : MeasurableEmbedding ((↑) : K → E) := MeasurableEmbedding.subtypeVal hK.measurableSet
  have hval : ∀ ρ : Measure E, (ρ.map (radialRetractionToClosedBall hb)).map ((↑) : K → E) =
      ρ.map (radialRetraction b) := fun ρ => by
    rw [Measure.map_map he.measurable hr.measurable]
    exact congrArg ρ.map (funext (coe_radialRetractionToClosedBall hb))
  have hD : ∀ x y : K, edist x y ≤ ENNReal.ofReal (2 * b) := fun x y => by
    rw [edist_dist, Subtype.dist_eq]
    refine ENNReal.ofReal_le_ofReal ((dist_triangle_right (x : E) y 0).trans ?_)
    linarith [mem_closedBall.1 x.property, mem_closedBall.1 y.property]
  have hW := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * b))
    (tendsto_transportCost_edist_of_tendsto hD ENNReal.ofReal_ne_top
      (fun k => (P k).map (radialRetractionToClosedBall hb))
      (ν.map (radialRetractionToClosedBall hb))
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hr))
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hW
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hW (fun _ => zero_le)
    fun k => ?_
  rw [← hval, ← hval, transportCost_map_embedding (c := fun z : K × K => edist z.1 z.2 ^ 2)
    (cB := fun z : E × E => edist z.1 z.2 ^ 2) he (fun _ _ => rfl)]
  exact transportCost_edist_sq_le_mul hD ENNReal.ofReal_ne_top _ _

/-- If the images of `θ` and `ν` under a map `f` move both measures by at most `δ`, and
the truncated measures are at cost at most `δ`, then `θ` and `ν` are at cost at most `12 δ`. -/
private lemma transportCost_edist_sq_le_of_map_le (θ ν : Measure E) [IsProbabilityMeasure θ]
    [IsProbabilityMeasure ν] {f : E → E} (hf : Measurable f) {δ : ℝ≥0∞}
    (hθ : transportCost (fun z : E × E => edist z.1 z.2 ^ 2) θ (θ.map f) ≤ δ)
    (hν : transportCost (fun z : E × E => edist z.1 z.2 ^ 2) ν (ν.map f) ≤ δ)
    (h : transportCost (fun z : E × E => edist z.1 z.2 ^ 2) (θ.map f) (ν.map f) ≤ δ) :
    transportCost (fun z : E × E => edist z.1 z.2 ^ 2) θ ν ≤ 12 * δ := by
  have : IsProbabilityMeasure (θ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [transportCost_edist_sq_comm] at hν
  calc transportCost (fun z : E × E => edist z.1 z.2 ^ 2) θ ν ≤ 2 * (δ + 2 * (δ + δ)) :=
        (transportCost_edist_sq_le_two_mul_add _ (θ.map f) _).trans (by
          gcongr
          exact (transportCost_edist_sq_le_two_mul_add _ (ν.map f) _).trans (by gcongr))
    _ = 10 * δ := by ring
    _ ≤ 12 * δ := by gcongr; norm_num

/-- **Talagrand, Lemma 7.6.3 (compactness of `D(C)`), sequential form.** Let `θ n` be probability
measures on a finite-dimensional real normed space with `∫ ‖x‖ᵖ dθ n ≤ C < ∞` for some `p > 2`.
Some subsequence converges for the quadratic transport cost `Δ` to a probability measure `ν` with
`∫ ‖x‖ᵖ dν ≤ C`, and `ν` is carried by every closed set carrying all the `θ n` (so the book's
`D(C)` on `ℝ⁺` is sequentially compact). -/
theorem exists_tendsto_transportCost_edist_sq_subseq {p : ℝ} (hp : 2 < p) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (θ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (θ n)]
    (hθ : ∀ n, ∫⁻ x, ‖x‖ₑ ^ p ∂θ n ≤ C) :
    ∃ (φ : ℕ → ℕ) (ν : Measure E), StrictMono φ ∧ IsProbabilityMeasure ν ∧
      ∫⁻ x, ‖x‖ₑ ^ p ∂ν ≤ C ∧ (∀ F, IsClosed F → (∀ n, θ n F = 1) → ν F = 1) ∧
      Tendsto (fun k => transportCost (fun z : E × E => edist z.1 z.2 ^ 2) (θ (φ k)) ν) atTop
        (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨θ n, inferInstance⟩
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range P} :=
    isTightMeasureSet_of_lintegral_enorm_rpow_le hp0 hC (by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hθ n)
  obtain ⟨ν, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    fun n => subset_closure ⟨n, rfl⟩
  -- the moment bound passes to the limit
  have hνC : ∫⁻ x, ‖x‖ₑ ^ p ∂(ν : Measure E) ≤ C := by
    have h := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μ := (ν : Measure E)) (μs := fun k => θ (φ k)) (f := fun x => ‖x‖ ^ p)
      (continuous_norm.rpow_const fun _ => Or.inr hp0.le) (fun x => by positivity)
      (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG)
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
      at h
    exact h.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun k => hθ (φ k)))
  refine ⟨φ, ν, hφ, inferInstance, hνC, fun F hF h1 => ?_, ?_⟩
  · refine le_antisymm prob_le_one ?_
    refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF)
    exact le_limsup_of_frequently_le' (Frequently.of_forall fun k => (h1 (φ k)).ge)
  -- truncate both measures at a level that costs at most `ε / 12`
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hδ : 0 < ε / 12 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨b, hbδ, hb⟩ := (((tendsto_div_ofReal_rpow_atTop hC
    (by linarith : 0 < p - 2)).eventually (eventually_le_nhds hδ)).and
      (eventually_gt_atTop 0)).exists
  have htr : ∀ ρ : Measure E, ∫⁻ x,
      ‖x‖ₑ ^ p ∂ρ ≤ C → transportCost (fun z : E × E => edist z.1 z.2 ^ 2)
      ρ (ρ.map (radialRetraction b)) ≤ ε / 12 := fun ρ hρ =>
    (transportCost_edist_sq_map_radialRetraction_le ρ hb hp.le).trans
      ((ENNReal.div_le_div_right hρ _).trans hbδ)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1
    (tendsto_transportCost_edist_sq_map_radialRetraction hlim hb.le)) _ hδ] with k hk
  exact (transportCost_edist_sq_le_of_map_le (θ (φ k)) ν
    (lipschitzWith_radialRetraction hb.le).continuous.measurable
    (htr _ (hθ _)) (htr _ hνC) hk).trans_eq (ENNReal.mul_div_cancel (by norm_num) (by norm_num))

end Compact

end MeasureTheory
