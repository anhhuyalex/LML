/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LintegralAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostUniformContinuousOn
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic

/-!
# Random empirical measures close to a random law, in the quadratic transport cost

For every `N` let `U N ω j`, `j < K N`, be finitely many random points and let `Y N ω` be a random
variable on a second probability space, all with values in a bounded interval. This file relates
the quadratic transport cost between the empirical measure of the points and the law of `Y N ω` to
the mean squares of the differences of the integrals of test functions. It is the model-free part
of Corollaries 7.5.5 and 7.5.6 and of Propositions 7.5.9 and 7.5.10 of Talagrand's *Mean Field
Models for Spin Glasses* (Volume I).

## Main statements

* `MeasureTheory.exists_measurable_ge_empirical_map_of_tendsto_integral_sq`: convergence for
  Lipschitz test functions gives convergence of the mean transport cost, with a measurable upper
  bound.
* `MeasureTheory.tendsto_integral_sq_integral_sub_of_continuousOn`: conversely, convergence of the
  mean transport cost gives the convergence for every continuous test function.
* `MeasureTheory.eventually_abs_integral_mul_sub_le_of_continuousOn`: for exchangeable points, the
  off-diagonal covariances tend to `0`.
* `MeasureTheory.limsup_lintegral_transportCost_and_prod_le_of_envelope` and
  `MeasureTheory.limsup_lintegral_transportCost_and_prod_le_of_copies`: upper limits of the mean
  cost to a deterministic measure and of the mean cost between two independent copies.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

section General

variable {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]

/-- A bound for the quadratic transport cost along a chain of five measures. The weights suit the
case that the first and the last step are truncations. -/
theorem transportCost_edist_sq_le_of_chain (μ₀ μ₁ μ₂ μ₃ μ₄ : Measure X) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    transportCost (fun z : X × X => edist z.1 z.2 ^ 2) μ₀ μ₄ ≤
      2 * transportCost (fun z : X × X => edist z.1 z.2 ^ 2) μ₀ μ₁ +
        (4 * transportCost (fun z : X × X => edist z.1 z.2 ^ 2) μ₃ μ₄ +
          (8 * transportCost (fun z : X × X => edist z.1 z.2 ^ 2) μ₁ μ₂ +
            8 * transportCost (fun z : X × X => edist z.1 z.2 ^ 2) μ₂ μ₃)) := by
  refine (transportCost_edist_sq_le_two_mul_add μ₀ μ₁ μ₄).trans ?_
  refine (mul_le_mul_right (add_le_add_right
    ((transportCost_edist_sq_le_two_mul_add μ₁ μ₃ μ₄).trans (mul_le_mul_right (add_le_add_left
      (transportCost_edist_sq_le_two_mul_add μ₁ μ₂ μ₃) _) 2)) _) 2).trans_eq ?_
  ring

/-- Independent-copy product bound from a measurable upper envelope `G`:
if `Δ(μ a, θ) ≤ G a` a.e. for a finite measure `θ`, then
`∫⁻ p, Δ(μ p.1, μ p.2) ∂(P × P) ≤ 4 * ∫⁻ a, G a ∂P`. -/
theorem lintegral_prod_transportCost_le_four_mul_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Measure X} {θ : Measure X}
    [IsFiniteMeasure θ] {G : Ω → ℝ≥0∞} (hGm : Measurable G)
    (hG : ∀ᵐ a ∂P, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ a) θ ≤ G a) :
    ∫⁻ p, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ p.1) (μ p.2) ∂(P.prod P) ≤
      4 * ∫⁻ a, G a ∂P := by
  have hprod_ae : ∀ᵐ p ∂(P.prod P),
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ p.1) θ ≤ G p.1 ∧
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ p.2) θ ≤ G p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hG).and (Measure.quasiMeasurePreserving_snd.ae hG)
  calc ∫⁻ p, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ p.1) (μ p.2) ∂(P.prod P)
      ≤ ∫⁻ p, (2 * G p.1 + 2 * G p.2) ∂(P.prod P) :=
        lintegral_mono_ae (hprod_ae.mono fun p ⟨h1, h2⟩ => by
          rw [← mul_add]
          refine (transportCost_edist_sq_le_two_mul_add (μ p.1) θ (μ p.2)).trans ?_
          rw [transportCost_edist_sq_comm θ]
          exact mul_le_mul_right (add_le_add h1 h2) 2)
    _ = ∫⁻ p, 2 * G p.1 ∂(P.prod P) + ∫⁻ p, 2 * G p.2 ∂(P.prod P) :=
        lintegral_add_left (measurable_const.mul (hGm.comp measurable_fst)) _
    _ = 2 * ∫⁻ p, G p.1 ∂(P.prod P) + 2 * ∫⁻ p, G p.2 ∂(P.prod P) := by
        rw [lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    _ = 2 * ∫⁻ a, G a ∂P + 2 * ∫⁻ a, G a ∂P := by
        have h1 : ∫⁻ p, G p.1 ∂(P.prod P) = ∫⁻ a, G a ∂P := by
          rw [lintegral_prod (fun p => G p.1) (hGm.comp measurable_fst).aemeasurable]
          simp [lintegral_const]
        have h2 : ∫⁻ p, G p.2 ∂(P.prod P) = ∫⁻ a, G a ∂P := by
          rw [lintegral_prod (fun p => G p.2) (hGm.comp measurable_snd).aemeasurable]
          simp [lintegral_const]
        rw [h1, h2]
    _ = 4 * ∫⁻ a, G a ∂P := by rw [← add_mul]; norm_num

/-- **From a measurable upper bound to the upper limits.** If eventually a.e.
`Δ(μ N a, θ N) ≤ G N a` for a measurable envelope `G N` with
`∫⁻ G N ≤ c + K * (∫⁻ g N + C * J N)` where `∫⁻ g N → 0`, then
`limsup E Δ(μ N, θ N) ≤ K C limsup J + c` and `limsup E Δ(μ N, μ N~) ≤ 4 K C limsup J + 4 c`. -/
theorem limsup_lintegral_transportCost_and_prod_le_of_envelope
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {μ : ∀ N, Ω N → Measure X} {θ : ℕ → Measure X}
    (hθ_fin : ∀ᶠ N in atTop, IsFiniteMeasure (θ N))
    {G g : ∀ N, Ω N → ℝ≥0∞} (hGm : ∀ N, Measurable (G N))
    {J : ℕ → ℝ≥0∞} {c K C : ℝ≥0∞} (hK : K ≠ ⊤) (hC : C ≠ ⊤)
    (hG_ge : ∀ᶠ N in atTop, ∀ᵐ a ∂(P N),
      transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N a) (θ N) ≤ G N a)
    (hG_int : ∀ᶠ N in atTop,
      ∫⁻ a, G N a ∂(P N) ≤ c + K * (∫⁻ a, g N a ∂(P N) + C * J N))
    (hglim : Tendsto (fun N => ∫⁻ a, g N a ∂(P N)) atTop (𝓝 0)) :
    limsup (fun N => ∫⁻ a, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N a) (θ N) ∂(P N))
        atTop ≤ (K * C) * limsup J atTop + c ∧
    limsup (fun N => ∫⁻ p, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N p.1) (μ N p.2)
        ∂((P N).prod (P N))) atTop ≤
      (4 * (K * C)) * limsup J atTop + 4 * c := by
  have h1 : ∀ᶠ N in atTop,
      ∫⁻ a, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N a) (θ N) ∂(P N) ≤
        c + K * (∫⁻ a, g N a ∂(P N) + C * J N) := by
    filter_upwards [hG_ge, hG_int] with _ hge hint
    exact (lintegral_mono_ae hge).trans hint
  have h2 : ∀ᶠ N in atTop,
      ∫⁻ p, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N p.1) (μ N p.2)
          ∂((P N).prod (P N)) ≤
        4 * c + (4 * K) * (∫⁻ a, g N a ∂(P N) + C * J N) := by
    filter_upwards [hθ_fin, hG_ge, hG_int] with N hfin hge hint
    calc ∫⁻ p, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N p.1) (μ N p.2)
            ∂((P N).prod (P N))
        ≤ 4 * ∫⁻ a, G N a ∂(P N) :=
          lintegral_prod_transportCost_le_four_mul_of_ae_le (hGm N) hge
      _ ≤ 4 * (c + K * (∫⁻ a, g N a ∂(P N) + C * J N)) := mul_le_mul_right hint 4
      _ = 4 * c + (4 * K) * (∫⁻ a, g N a ∂(P N) + C * J N) := by rw [mul_add, mul_assoc]
  have hlim_sum : limsup (fun N => ∫⁻ a, g N a ∂(P N) + C * J N) atTop ≤ C * limsup J atTop := by
    have hadd := ENNReal.limsup_add_le' (f := atTop) (fun N => ∫⁻ a, g N a ∂(P N))
      (fun N => C * J N)
    rw [hglim.limsup_eq, zero_add] at hadd
    exact hadd.trans (ENNReal.limsup_const_mul_of_ne_top hC).le
  have hstep : ∀ (u : ℕ → ℝ≥0∞) (c' K' : ℝ≥0∞), K' ≠ ⊤ →
      (∀ᶠ N in atTop, u N ≤ c' + K' * (∫⁻ a, g N a ∂(P N) + C * J N)) →
      limsup u atTop ≤ (K' * C) * limsup J atTop + c' := fun u c' K' hK' hu => by
    have ha := limsup_le_limsup hu (by isBoundedDefault) (by isBoundedDefault)
    have hb := ENNReal.limsup_add_le' (f := atTop) (fun _ => c')
      (fun N => K' * (∫⁻ a, g N a ∂(P N) + C * J N))
    have hc := (ENNReal.limsup_const_mul_of_ne_top hK').le.trans (mul_le_mul_right hlim_sum K')
    refine (ha.trans hb).trans ?_
    rw [limsup_const, add_comm, mul_assoc]
    exact add_le_add hc le_rfl
  exact ⟨hstep _ c K hK h1, (hstep _ (4 * c) (4 * K) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK)
    h2).trans_eq (by rw [mul_assoc 4 K C])⟩

/-- **Upper limits when the distance is controlled by independent copies.** Suppose that eventually,
for almost every `a`, `Δ(μ_N a, θ_N) ≤ A_N a + K (g_N a + C ∫ D_N(a, a') dP_N(a'))`, where
`∫ A_N ≤ c` and `∫ g_N → 0`. Then the upper limits of `E Δ(μ_N, θ_N)` and of `E Δ(μ_N, μ_N~)`, for
an independent copy `μ_N~`, are bounded by the upper limit of the mean of `D_N` over two independent
copies. This is the common part of Talagrand's Propositions 7.5.9 and 7.5.10. -/
theorem limsup_lintegral_transportCost_and_prod_le_of_copies
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {μ : ∀ N, Ω N → Measure X} {θ : ℕ → Measure X} (hθ : ∀ᶠ N in atTop, IsFiniteMeasure (θ N))
    {D : ∀ N, Ω N × Ω N → ℝ≥0∞} (hD : ∀ N, Measurable (D N)) {A g : ∀ N, Ω N → ℝ≥0∞}
    (hA : ∀ N, Measurable (A N)) (hg : ∀ N, Measurable (g N)) {c K C : ℝ≥0∞} (hK : K ≠ ⊤)
    (hC : C ≠ ⊤)
    (hle : ∀ᶠ N in atTop, ∀ᵐ a ∂P N,
        transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N a) (θ N) ≤
      A N a + K * (g N a + C * ∫⁻ a', D N (a, a') ∂P N))
    (hAc : ∀ᶠ N in atTop, ∫⁻ a, A N a ∂P N ≤ c)
    (hlim : Tendsto (fun N => ∫⁻ a, g N a ∂P N) atTop (𝓝 0)) :
    limsup (fun N => ∫⁻ a, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N a) (θ N) ∂P N)
        atTop ≤ K * C * limsup (fun N => ∫⁻ p, D N p ∂(P N).prod (P N)) atTop + c ∧
    limsup (fun N => ∫⁻ p, transportCost (fun z : X × X => edist z.1 z.2 ^ 2) (μ N p.1) (μ N p.2)
        ∂((P N).prod (P N))) atTop ≤
      4 * (K * C) * limsup (fun N => ∫⁻ p, D N p ∂(P N).prod (P N)) atTop + 4 * c := by
  refine limsup_lintegral_transportCost_and_prod_le_of_envelope hθ
    (fun N => (hA N).add (((hg N).add ((hD N).lintegral_prod_right'.const_mul C)).const_mul K))
    hK hC hle (hAc.mono fun N hN => ?_) hlim
  simp only [Pi.add_apply]
  rw [lintegral_add_left (hA N), lintegral_const_mul' _ _ hK, lintegral_add_left (hg N),
    lintegral_const_mul_lintegral_eq_prod (hD N).aemeasurable]
  gcongr

end General

/-- **Common form of Corollary 7.5.6 for `u` on `[0, 1]` and for the truncated `w` on `[0, b]`.**
The points `X_N ω i`, `i < K N`, and the random variable `Y_N ω` take their values in `[0, b]`
almost surely. Suppose that for every Lipschitz function `f` with values in `[0, 1]` the mean
square of the difference between the average of `f (X_N ω i)` and `∫ f (Y_N ω ξ) dQ_N(ξ)` tends to
`0`. Then there are measurable functions `g_N` with `Δ(μ_N ω, ν_N ω) ≤ g_N ω` almost surely for
large `N` and `E g_N → 0`. Here `μ_N ω` is the empirical measure of the points and `ν_N ω` is the
law of `Y_N ω`. -/
theorem exists_measurable_ge_empirical_map_of_tendsto_integral_sq
    {Ω Ξ : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ξ N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Q : ∀ N, Measure (Ξ N)} [∀ N, IsProbabilityMeasure (Q N)] {K : ℕ → ℕ}
    {X : ∀ N, Ω N → Fin (K N) → ℝ} {Y : ∀ N, Ω N → Ξ N → ℝ} {b : ℝ} (hb : 0 < b)
    (hK : ∀ᶠ N in atTop, 0 < K N) (hXm : ∀ N i, Measurable fun ω => X N ω i)
    (hYm : ∀ N, Measurable (Function.uncurry (Y N)))
    (hXb : ∀ N, ∀ᵐ ω ∂P N, ∀ i, X N ω i ∈ Set.Icc 0 b)
    (hYb : ∀ N, ∀ᵐ ω ∂P N, ∀ᵐ ξ ∂Q N, Y N ω ξ ∈ Set.Icc 0 b)
    (htend : ∀ {f : ℝ → ℝ} {L : NNReal}, LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      Tendsto (fun N => ∫ ω, ((K N : ℝ)⁻¹ * ∑ i, f (X N ω i) -
        ∫ ξ, f (Y N ω ξ) ∂Q N) ^ 2 ∂P N) atTop (𝓝 0)) :
    ∃ g : ∀ N, Ω N → ℝ≥0∞, (∀ N, Measurable (g N)) ∧
      (∀ᶠ N in atTop, ∀ᵐ ω ∂P N, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (X N ω)) ((Q N).map (Y N ω)) ≤ g N ω) ∧
      Tendsto (fun N => ∫⁻ ω, g N ω ∂P N) atTop (𝓝 0) := by
  have hYma : ∀ N ω, Measurable (Y N ω) := fun N ω =>
    (hYm N).comp (measurable_const.prodMk measurable_id)
  -- for the finitely many `N` with `K N = 0` the empirical measure is replaced by `δ₀`
  let μ (N : ℕ) (ω : Ω N) : Measure ℝ :=
    if 0 < K N then empiricalFiniteMeasure (X N ω) else Measure.dirac 0
  have hμ : ∀ {N}, 0 < K N → ∀ ω, μ N ω = empiricalFiniteMeasure (X N ω) := fun h _ => ite_eq_left h
  have hμint : ∀ {N}, 0 < K N → ∀ (f : ℝ → ℝ) ω,
      ∫ x, f x ∂μ N ω = (K N : ℝ)⁻¹ * ∑ i, f (X N ω i) := fun {N} h f ω => by
    rw [hμ h, integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin,
        smul_eq_mul]
  have hνint : ∀ {f : ℝ → ℝ}, Continuous f → ∀ N ω,
      ∫ x, f x ∂(Q N).map (Y N ω) = ∫ ξ, f (Y N ω ξ) ∂Q N := fun hf N ω =>
    integral_map (hYma N ω).aemeasurable hf.aestronglyMeasurable
  have hμprob : ∀ N ω, IsProbabilityMeasure (μ N ω) := fun N ω => by
    rcases Nat.eq_zero_or_pos (K N) with h | h
    · simp only [μ, h, lt_irrefl, ite_false]; infer_instance
    · have : Nonempty (Fin (K N)) := Fin.pos_iff_nonempty.1 h
      rw [hμ h]; infer_instance
  have hμb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, μ N ω (Set.Icc 0 b)ᶜ = 0 := by
    filter_upwards [hK] with N hKN
    refine (hXb N).mono fun ω hω => ?_
    rw [hμ hKN]
    exact ae_iff.1 (ae_empiricalMeasure_mem measurableSet_Icc hω)
  have hνb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, (Q N).map (Y N ω) (Set.Icc 0 b)ᶜ = 0 :=
    Eventually.of_forall fun N => (hYb N).mono fun ω hω =>
      ae_iff.1 ((ae_map_iff (hYma N ω).aemeasurable measurableSet_Icc).2 hω)
  obtain ⟨g, hgm, hgle, hglim⟩ := exists_measurable_ge_transportCost_edist_sq_tendsto_zero (P := P)
    hb μ (fun N ω => (Q N).map (Y N ω)) hμprob (fun N ω => inferInstance) hμb hνb
    (fun f L hfL _ N => by
      simp only [hνint hfL.continuous]
      refine Measurable.sub ?_ (hfL.continuous.measurable.comp
        (hYm N)).stronglyMeasurable.integral_prod_right'.measurable
      rcases Nat.eq_zero_or_pos (K N) with h | h
      · simp only [μ, h, lt_irrefl, ite_false]; exact measurable_const
      · simp only [hμint h]
        exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          hfL.continuous.measurable.comp (hXm N i)))
    fun f L hfL hf01 => (htend hfL hf01).congr' (hK.mono fun N hKN => by
      simp only [hμint hKN, hνint hfL.continuous])
  refine ⟨g, hgm, ?_, hglim⟩
  filter_upwards [hgle, hK] with N hN hKN
  exact hN.mono fun ω h => by rwa [hμ hKN] at h

section ContinuousTest

variable {Ω Λ : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Λ N)]
  {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Q : ∀ N, Measure (Λ N)} [∀ N, IsProbabilityMeasure (Q N)]
  {K : ℕ → ℕ} {U : ∀ N, Ω N → Fin (K N) → ℝ} {Y : ∀ N, Ω N → Λ N → ℝ} {b : ℝ}

/-- **Corollary 7.5.5 for continuous test functions, common form for rows and columns.** The random
measures `μ_N ω`, the empirical measure of the points `U N ω j`, and `ν_N ω`, the law of `Y N ω`,
are carried by `[0, b]`. If `E Δ(μ_N, ν_N) → 0`, then `E (∫ f dμ_N - ∫ f dν_N)² → 0` for every `f`
that is continuous on `[0, b]`. -/
theorem tendsto_integral_sq_integral_sub_of_continuousOn (hK : Tendsto K atTop atTop)
    (hY : ∀ N ω, Measurable (Y N ω))
    (hUb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ j, U N ω j ∈ Set.Icc 0 b)
    (hYb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ᵐ c ∂Q N, Y N ω c ∈ Set.Icc 0 b)
    (hΔ : Tendsto (fun N => ∫⁻ ω, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure (U N ω)) ((Q N).map (Y N ω)) ∂P N) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    Tendsto (fun N => ∫ ω, (∫ x, f x ∂empiricalFiniteMeasure (U N ω) -
      ∫ x, f x ∂(Q N).map (Y N ω)) ^ 2 ∂P N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have h := (isCompact_Icc.uniformContinuousOn_of_continuous
    hf).tendsto_integral_sq_norm_integral_sub_of_tendsto_transportCost measurableSet_Icc
    (C := C.toNNReal) (fun x hx => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
      exact (hC x hx).trans (le_max_left _ _)) 2 (P := P)
    (μ := fun N ω => empiricalFiniteMeasure (U N ω)) (ν := fun N ω => (Q N).map (Y N ω))
    ?_ ?_ hΔ
  · simpa only [Real.norm_eq_abs, sq_abs] using h
  · filter_upwards [hUb, hK.eventually_ge_atTop 1] with N hN hK1
    have : Nonempty (Fin (K N)) := ⟨⟨0, hK1⟩⟩
    refine hN.mono fun ω hω => ⟨inferInstance, ?_⟩
    exact ae_empiricalMeasure_mem measurableSet_Icc hω
  · filter_upwards [hYb] with N hN
    refine hN.mono fun ω hω => ⟨inferInstance, ?_⟩
    exact (ae_map_iff (hY N ω).aemeasurable measurableSet_Icc).2 hω

/-- **Lemma 7.5.4 for continuous test functions, common form for rows and columns.** In the setting
of `tendsto_integral_sq_integral_sub_of_continuousOn`, suppose that the mean square of the average
is the combination of a diagonal and an off-diagonal term given by exchangeability (`hexch`). Then
the off-diagonal terms tend to `0`, uniformly over the pairs of distinct indices. -/
theorem eventually_abs_integral_mul_sub_le_of_continuousOn (hK : Tendsto K atTop atTop)
    (hb : 0 ≤ b) (hY : ∀ N ω, Measurable (Y N ω))
    (hUb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ j, U N ω j ∈ Set.Icc 0 b)
    (hYb : ∀ᶠ N in atTop, ∀ᵐ ω ∂P N, ∀ᵐ c ∂Q N, Y N ω c ∈ Set.Icc 0 b)
    (hΔ : Tendsto (fun N => ∫⁻ ω, transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure (U N ω)) ((Q N).map (Y N ω)) ∂P N) atTop (𝓝 0))
    (hexch : ∀ f : ℝ → ℝ, Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) → ∀ N (j₁ j₂ : Fin (K N)),
      j₁ ≠ j₂ → ∫ ω, ((K N : ℝ)⁻¹ * ∑ j, f (U N ω j) - ∫ c, f (Y N ω c) ∂Q N) ^ 2 ∂P N =
        (K N : ℝ)⁻¹ * ∫ ω, (f (U N ω j₁) - ∫ c, f (Y N ω c) ∂Q N) ^ 2 ∂P N +
          ((K N : ℝ) - 1) / K N * ∫ ω, (f (U N ω j₁) - ∫ c, f (Y N ω c) ∂Q N) *
            (f (U N ω j₂) - ∫ c, f (Y N ω c) ∂Q N) ∂P N)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ j₁ j₂ : Fin (K N), j₁ ≠ j₂ →
      |∫ ω, (f (U N ω j₁) - ∫ x, f x ∂(Q N).map (Y N ω)) *
        (f (U N ω j₂) - ∫ x, f x ∂(Q N).map (Y N ω)) ∂P N| ≤ ε := by
  -- replace `f` by a bounded continuous function that agrees with it on `[0, b]`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let F : ℝ → ℝ := Set.IccExtend hb ((Set.Icc 0 b).domRestrict f)
  have hF : Continuous F := hf.domRestrict.Icc_extend'
  have hFC : ∀ x, |F x| ≤ C := fun x => hC _ (Set.projIcc 0 b hb x).property
  have hFf : ∀ x ∈ Set.Icc 0 b, F x = f x := fun x hx => Set.IccExtend_of_mem hb _ hx
  have hlim := (tendsto_integral_sq_integral_sub_of_continuousOn hK hY hUb hYb hΔ
    (f := F) hF.continuousOn).const_mul 2
  have hKinv : Tendsto (fun N => 2 * (C + C) ^ 2 * ((K N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hK |>.const_mul (2 * (C + C) ^ 2)
  have hsum := hlim.add hKinv
  rw [mul_zero, add_zero] at hsum
  filter_upwards [hUb, hYb, hK.eventually_ge_atTop 2, hsum.eventually_le_const hε]
    with N hUN hYN hK2 hN j₁ j₂ hj
  have hmap : ∀ ω, ∫ x, F x ∂(Q N).map (Y N ω) = ∫ c, F (Y N ω c) ∂Q N := fun ω =>
    integral_map (hY N ω).aemeasurable hF.aestronglyMeasurable
  have hBC : ∀ ω, |∫ c, F (Y N ω c) ∂Q N| ≤ C := fun ω => by
    have h := norm_integral_le_of_ae_norm_le (μ := Q N) (f := fun c => F (Y N ω c)) (C := C)
      (Eventually.of_forall fun _ => hFC _)
    rwa [Real.norm_eq_abs] at h
  have hD : ∫ ω, (F (U N ω j₁) - ∫ c, F (Y N ω c) ∂Q N) ^ 2 ∂P N ≤ (C + C) ^ 2 := by
    refine (le_abs_self _).trans ?_
    have h := norm_integral_le_of_ae_norm_le (μ := P N)
      (f := fun ω => (F (U N ω j₁) - ∫ c, F (Y N ω c) ∂Q N) ^ 2) (C := (C + C) ^ 2)
      (Eventually.of_forall fun ω => ?_)
    · rwa [Real.norm_eq_abs] at h
    · rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hFC _) (hBC ω))) 2
  have hmean : ∀ ω, ∫ x, F x ∂empiricalFiniteMeasure (U N ω) = (K N : ℝ)⁻¹ * ∑ j, F (U N ω j) :=
    fun ω => by
      simpa [Fintype.card_fin] using
        integral_empiricalFiniteMeasure_of_measurableSingletonClass (x := U N ω) F
  simp only [hmap, hmean] at hN
  have hkey := abs_offDiag_le_of_average_eq (by exact_mod_cast hK2)
    (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) hD
    (hexch F hF.measurable C hFC N j₁ j₂ hj)
  have hcongr : ∫ ω, (f (U N ω j₁) - ∫ x, f x ∂(Q N).map (Y N ω)) *
      (f (U N ω j₂) - ∫ x, f x ∂(Q N).map (Y N ω)) ∂P N =
      ∫ ω, (F (U N ω j₁) - ∫ c, F (Y N ω c) ∂Q N) *
        (F (U N ω j₂) - ∫ c, F (Y N ω c) ∂Q N) ∂P N := by
    refine integral_congr_ae ?_
    filter_upwards [hUN, hYN] with ω h1 h2
    have hfF : ∫ x, f x ∂(Q N).map (Y N ω) = ∫ x, F x ∂(Q N).map (Y N ω) :=
      integral_congr_ae (((ae_map_iff (hY N ω).aemeasurable measurableSet_Icc).2 h2).mono
        fun x hx => (hFf x hx).symm)
    rw [hfF, hmap, hFf _ (h1 j₁), hFf _ (h1 j₂)]
  rw [hcongr]
  exact hkey.trans hN

end ContinuousTest

end MeasureTheory
