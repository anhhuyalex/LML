/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralAverage

/-!
# Transfer of limits through random measures, in the quadratic transport cost

Let `emp ω` be a random measure, for example an empirical measure, that is close in mean to a
deterministic law `θ` in the quadratic transport cost `Δ`. The results of this file pass a limit of
`θ` on to quantities that depend on `emp ω`.

* `MeasureTheory.tendsto_transportCost_of_empirical_coupling`: the limit of a second sequence of
  laws that is controlled by the distances of `emp ω`.
* `MeasureTheory.tendsto_transportCost_dite_of_tendsto_mid`: the limit of laws that are defined only
  where a property holds.
* `MeasureTheory.enorm_sub_integral_sq_le`: the limit of the integral of a Lipschitz function, when
  this integral is the same for almost every `emp ω`.
-/

@[expose] public section

open TauCeti

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- **Transfer through an empirical measure** (the common part of the proofs of Talagrand,
Propositions 7.6.4 and 7.6.6). The random measures `emp k` are close in mean to the laws `θ k`, and
`θ k → m`. The law `η k` is close to the random law `bar k a` as soon as `emp k a` is close to its
independent copies, and `bar k a` is close to `T` as soon as `emp k a` is close to `m`. Then
`η k → T`. All distances are quadratic transport costs, and `G k` is an almost sure property that
the last bound needs. -/
theorem tendsto_transportCost_of_empirical_coupling {X : Type*} [MeasurableSpace X]
    [PseudoEMetricSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {emp bar : ∀ k, Ω k → Measure X} {G : ∀ k, Ω k → Prop}
    {θ η : ℕ → Measure X} {m T : Measure X} [∀ k, IsProbabilityMeasure (θ k)]
    [∀ k a, IsProbabilityMeasure (bar k a)] {C₁ C₂ : ℝ≥0∞} (hC₁ : C₁ ≠ ⊤) (hC₂ : C₂ ≠ ⊤)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hemp : Tendsto (fun k => ∫⁻ a, transportCost (fun z : X × X => edist z.1 z.2 ^ 2)
      (emp k a) (θ k) ∂P k) atTop (𝓝 0))
    (hθ : Tendsto (fun k => transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (θ k) m) atTop (𝓝 0))
    (hbar : ∀ᶠ k in atTop, ∀ᵐ a ∂P k, G k a ∧
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (bar k a) (η k) ≤
        C₁ * ∫⁻ a', transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (emp k a) (emp k a') ∂P k)
    (hT : ∀ᶠ k in atTop, ∀ a, G k a →
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) m (emp k a) ≤ 1 →
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) T (bar k a) ≤
        r k + C₂ * transportCost (fun z : X × X => edist z.1 z.2 ^ 2) m (emp k a)) :
    Tendsto (fun k => transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (η k) T) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (θ 0)
  let Δ : Measure X → Measure X → ℝ≥0∞ := transportCost fun z : X × X => edist z.1 z.2 ^ 2
  let I : ℕ → ℝ≥0∞ := fun k => ∫⁻ a, Δ (emp k a) (θ k) ∂P k
  let e : ℕ → ℝ≥0∞ := fun k => I k + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hmul : ∀ {C : ℝ≥0∞} {f : ℕ → ℝ≥0∞}, C ≠ ⊤ → Tendsto f atTop (𝓝 0) →
      Tendsto (fun k => C * f k) atTop (𝓝 0) := fun hC hf => by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr hC)
  have he : Tendsto e atTop (𝓝 0) := by
    have h := hemp.add (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at h
    exact h
  have hs : Tendsto (fun k => 2 * (Δ (θ k) m + e k)) atTop (𝓝 0) :=
    hmul ENNReal.ofNat_ne_top (by simpa only [add_zero] using hθ.add he)
  have hlim : Tendsto (fun k => 2 * (C₁ * (2 * (e k + I k)) +
      (r k + C₂ * (2 * (Δ (θ k) m + e k))))) atTop (𝓝 0) := by
    refine hmul ENNReal.ofNat_ne_top ?_
    have h1 : Tendsto (fun k => C₁ * (2 * (e k + I k))) atTop (𝓝 0) :=
      hmul hC₁ (hmul ENNReal.ofNat_ne_top (by simpa only [add_zero] using he.add hemp))
    simpa only [add_zero] using h1.add (hr.add (hmul hC₂ hs))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hbar, hT, ENNReal.tendsto_nhds_zero.1 hs 1 one_pos] with k hbar hT hs1
  obtain ⟨a, ⟨hG, ha⟩, hae⟩ := exists_and_le_lintegral_add hbar (fun b => Δ (emp k b) (θ k))
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (k + 1)))
  have hm : Δ m (emp k a) ≤ 2 * (Δ (θ k) m + e k) := by
    refine (transportCost_edist_sq_le_two_mul_add m (θ k) (emp k a)).trans ?_
    rw [transportCost_edist_sq_comm m, transportCost_edist_sq_comm (θ k) (emp k a)]
    exact mul_le_mul_right (add_le_add le_rfl hae) 2
  have hcopies : ∫⁻ a', Δ (emp k a) (emp k a') ∂P k ≤ 2 * (e k + I k) := by
    have hpt : ∀ a', Δ (emp k a) (emp k a') ≤ 2 * e k + 2 * Δ (emp k a') (θ k) := fun a' => by
      refine (transportCost_edist_sq_le_two_mul_add _ (θ k) _).trans ?_
      rw [transportCost_edist_sq_comm (θ k) (emp k a'), mul_add]
      exact add_le_add (mul_le_mul_right hae 2) le_rfl
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    exact (mul_add _ _ _).symm
  refine (transportCost_edist_sq_le_two_mul_add (η k) (bar k a) T).trans
    (mul_le_mul_right (add_le_add ?_ ?_) 2)
  · rw [transportCost_edist_sq_comm]
    exact ha.trans (mul_le_mul_right hcopies C₁)
  · rw [transportCost_edist_sq_comm]
    exact (hT a hG (hm.trans hs1)).trans (add_le_add le_rfl (mul_le_mul_right hm C₂))

/-- **Convergence through a middle law, for a family defined only where `P N` holds**, as for the
laws of a ratio whose index type is empty for small `N`: if `Δ(μ_N, θ_N) → 0` and
`Δ(θ_N, η) → 0`, then `Δ(μ_N, η) → 0`. -/
theorem tendsto_transportCost_dite_of_tendsto_mid {P : ℕ → Prop} [DecidablePred P]
    {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] (hP : ∀ᶠ N in atTop, P N)
    {μ : ∀ N, P N → Measure X} {θ : ℕ → Measure X} {η : Measure X}
    (hθ : ∀ᶠ N in atTop, IsFiniteMeasure (θ N))
    (h₁ : Tendsto (fun N => if h : P N then
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N h) (θ N) else 0) atTop (𝓝 0))
    (h₂ : Tendsto (fun N =>
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (θ N) η) atTop (𝓝 0)) :
    Tendsto (fun N => if h : P N then
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N h) η else 0) atTop (𝓝 0) :=
  (tendsto_transportCost_edist_sq_trans (μs := fun N => if h : P N then μ N h else 0) hθ
    (h₁.congr' (hP.mono fun N h => by simp only [h, dite_eq_left])) h₂).congr'
    (hP.mono fun N h => by simp only [h, dite_eq_left])

/-- **The integral for a limit of random measures with a fixed integral.** If `∫ g d(emp a) = c`
for almost every `a`, then `∫ g dμ` differs from `c` by at most the distances `E Δ(emp, θ)` and
`Δ(θ, μ)`. Here `g` is `K`-Lipschitz with values in a normed space. -/
theorem enorm_sub_integral_sq_le {X E : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {emp : Ω → Measure X} {θ μ : Measure X} [IsFiniteMeasure θ]
    [IsProbabilityMeasure μ] {g : X → E} {K : NNReal} (hg : LipschitzWith K g)
    (hμ : Integrable g μ) {c : E}
    (h : ∀ᵐ a ∂P, IsProbabilityMeasure (emp a) ∧ Integrable g (emp a) ∧ ∫ x, g x ∂emp a = c) :
    ‖c - ∫ x, g x ∂μ‖ₑ ^ 2 ≤ (K : ℝ≥0∞) ^ 2 *
      (2 * (∫⁻ a, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (emp a) θ ∂P +
        transportCost (fun z : X × X => edist z.1 z.2 ^ 2) θ μ)) := by
  calc ‖c - ∫ x, g x ∂μ‖ₑ ^ 2 = ∫⁻ _, ‖c - ∫ x, g x ∂μ‖ₑ ^ 2 ∂P := by simp
    _ ≤ ∫⁻ a, (K : ℝ≥0∞) ^ 2 * (2 * (transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (emp a) θ +
          transportCost (fun z : X × X => edist z.1 z.2 ^ 2) θ μ)) ∂P := by
        refine lintegral_mono_ae (h.mono fun a ⟨_, hint, hmean⟩ => ?_)
        rw [← hmean]
        exact (enorm_integral_sub_sq_le_transportCost hg hint hμ).trans
          (mul_le_mul_right (transportCost_edist_sq_le_two_mul_add _ θ _) _)
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end MeasureTheory
