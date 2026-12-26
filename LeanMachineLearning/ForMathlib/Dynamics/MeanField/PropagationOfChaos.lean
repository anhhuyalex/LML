/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Dynamics.MeanField.Flow
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.KacChaos
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence
public import TauCeti.Probability.Exchangeability.IID

/-!
# Propagation of chaos for interacting particle systems

A finite system of particles moves by `x_k' = b (x_k, μ_t)`, where `μ_t` is the empirical measure of
the particles at time `t` and `b : E → P_p(E) → E` is Lipschitz in the position and in the law. For
`b x μ = ∫ K x y ∂μ` this is the system `x_k' = N⁻¹ ∑ j, K x_k x_j`.

The empirical measure at time `t` is exactly the image of the initial empirical measure under the
mean-field flow. So Dobrushin's estimate gives the mean-field limit, and the Sznitman–Tanaka theorem
gives propagation of chaos.

## Main statements

* `MeasureTheory.empirical_eq_meanFieldFlow`: the empirical measure follows the mean-field flow.
* `MeasureTheory.edist_empirical_meanFieldFlow_le`: the mean-field limit, with an explicit constant.
* `MeasureTheory.isKacChaotic_of_hasDerivAt`: propagation of chaos.
* `MeasureTheory.isKacChaotic_of_hasDerivAt_kernel`: the case of an interaction kernel.
* `MeasureTheory.isKacChaotic_of_hasDerivAt_of_iIndepFun`: independent initial positions.

## References

* F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494,
  Proposition 1.3.3 and Theorems 1.4.4, 1.4.5, 1.6.3 (a Lipschitz kernel on `ℝᵈ`, `p = 1`).
* L.-P. Chaintron and A. Diez, *Propagation of chaos: a review of models, methods and applications.
  I*, arXiv:2203.00446, Lemma 3.19.
* R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. 13 (1979), 115–123 (cited through Golse).
* A.-S. Sznitman, *Topics in propagation of chaos*, Lecture Notes in Math. 1464 (1991),
  Chapter I, Proposition 2.2.
-/

@[expose] public section

open Filter ODE ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {p : ℝ≥0∞}

section OfFintype

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {π : Measure κ} [IsProbabilityMeasure π]
  [Fact (1 ≤ p)]

/-- A family of points indexed by a finite probability space, as an element of `Lᵖ`. This is a
continuous linear map for the supremum norm. -/
noncomputable def Lp.ofFintype (p : ℝ≥0∞) [Fact (1 ≤ p)] (π : Measure κ) [IsProbabilityMeasure π] :
    (κ → E) →L[ℝ] Lp E p π :=
  LinearMap.mkContinuous
    { toFun := fun x => (MemLp.of_discrete (f := x)).toLp
      map_add' := fun x y => MemLp.toLp_add _ _
      map_smul' := fun c x => MemLp.toLp_const_smul c _ } 1 fun x => by
    refine (Lp.norm_le_of_ae_bound (norm_nonneg x) ?_).trans_eq (by simp [measureUnivNNReal])
    filter_upwards [(MemLp.of_discrete (f := x) (p := p) (μ := π)).coeFn_toLp] with k hk
    exact (congrArg norm hk).trans_le (norm_le_pi_norm x k)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Lp.coeFn_ofFintype (x : κ → E) : Lp.ofFintype p π x =ᵐ[π] x :=
  (MemLp.of_discrete (f := x)).coeFn_toLp

theorem Lp.law_ofFintype_uniformOn [Nonempty κ] (x : κ → E) :
    Lp.law (Lp.ofFintype p (uniformOn Set.univ) x) = WassersteinSpace.empirical p x := by
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [Lp.coe_law, Measure.map_congr (Lp.coeFn_ofFintype x), WassersteinSpace.coe_empirical,
    empiricalMeasureOfFintype_eq_map_uniformOn]

end OfFintype

variable [Nonempty κ] [CompleteSpace E] [Fact (1 ≤ p)] {b : E → WassersteinSpace p E → E}
  {L₁ L₂ : ℝ≥0} (hb₁ : ∀ μ, LipschitzWith L₁ fun x => b x μ) (hb₂ : ∀ x, LipschitzWith L₂ (b x))

/-- The empirical measure is a Lipschitz function of the points, for the supremum distance. -/
theorem lipschitzWith_empirical :
    LipschitzWith 1 (WassersteinSpace.empirical p : (κ → E) → WassersteinSpace p E) := by
  let _ : MeasurableSpace κ := ⊤
  have h := (Lp.lipschitzWith_law (E := E) (p := p) (π := uniformOn (Set.univ : Set κ))).comp
    ((Lp.ofFintype (E := E) p (uniformOn (Set.univ : Set κ))).lipschitzWith.weaken
      (K' := 1) (LinearMap.mkContinuous_norm_le _ zero_le_one _))
  rw [one_mul] at h
  convert h using 1
  exact funext fun x => (Lp.law_ofFintype_uniformOn x).symm

include hb₁ hb₂ in
/-- The vector field of the particle system is Lipschitz for the supremum norm. -/
theorem lipschitzWith_particleField :
    LipschitzWith (L₁ + L₂) fun (x : κ → E) k => b (x k) (WassersteinSpace.empirical p x) := by
  refine .of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun k => ?_
  refine (dist_triangle _ (b (y k) (WassersteinSpace.empirical p x)) _).trans ?_
  have h1 := (hb₁ (WassersteinSpace.empirical p x)).dist_le_mul (x k) (y k)
  have h2 := (hb₂ (y k)).dist_le_mul (WassersteinSpace.empirical p x)
    (WassersteinSpace.empirical p y)
  have h3 := lipschitzWith_empirical (p := p).dist_le_mul x y
  have h4 := dist_le_pi_dist x y k
  rw [NNReal.coe_one, one_mul] at h3
  push_cast
  rw [add_mul]
  exact add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))

/-- **The empirical measure follows the mean-field flow.** If the particles solve
`x_k' = b (x_k, μ_t)`, with `μ_t` their empirical measure, then `μ_t` is the image of `μ_0` under
the mean-field flow. -/
theorem empirical_eq_meanFieldFlow {x : ℝ → κ → E}
    (hx : ∀ t k, HasDerivAt (fun t => x t k) (b (x t k) (WassersteinSpace.empirical p (x t))) t)
    (t : ℝ) : WassersteinSpace.empirical p (x t) =
      meanFieldFlow b hb₁ hb₂ t (WassersteinSpace.empirical p (x 0)) := by
  let _ : MeasurableSpace κ := ⊤
  set A : (κ → E) →L[ℝ] Lp E p (uniformOn (Set.univ : Set κ)) := Lp.ofFintype p _ with hA
  have h := eq_globalSolution _ (lipschitzWith_meanFieldField hb₁ hb₂ (uniformOn Set.univ))
    (γ := fun t => A (x t)) fun t => by
      refine ((A.hasFDerivAt (x := x t)).comp_hasDerivAt t (hasDerivAt_pi.2 (hx t))).congr_deriv
        (Eq.symm ?_)
      refine Lp.ext ((coeFn_meanFieldField hb₁ _).trans ?_)
      filter_upwards [Lp.coeFn_ofFintype (p := p) (π := uniformOn Set.univ) (x t),
        Lp.coeFn_ofFintype (p := p) (π := uniformOn Set.univ)
          fun k => b (x t k) (WassersteinSpace.empirical p (x t))] with k h1 h2
      rw [h1, h2, Lp.law_ofFintype_uniformOn]
  refine (Lp.law_ofFintype_uniformOn _).symm.trans ((congrArg Lp.law (congrFun h t)).trans ?_)
  rw [law_globalSolution_meanFieldField, hA, Lp.law_ofFintype_uniformOn]

/-- **The mean-field limit.** The distance of the empirical measure of the particles to the solution
of the mean-field equation grows at most by the factor `exp ((L₁ + L₂) |t|)`. -/
theorem edist_empirical_meanFieldFlow_le {x : ℝ → κ → E}
    (hx : ∀ t k, HasDerivAt (fun t => x t k) (b (x t k) (WassersteinSpace.empirical p (x t))) t)
    (μ : WassersteinSpace p E) (t : ℝ) :
    edist (WassersteinSpace.empirical p (x t)) (meanFieldFlow b hb₁ hb₂ t μ) ≤
      ENNReal.ofReal (Real.exp ((L₁ + L₂) * |t|)) *
        edist (WassersteinSpace.empirical p (x 0)) μ := by
  rw [empirical_eq_meanFieldFlow hb₁ hb₂ hx]
  exact lipschitzWith_meanFieldFlow hb₁ hb₂ t _ _

/-- The solution of the particle system commutes with the permutations of the particles. -/
theorem globalSolution_particleField_comp_perm (σ : Equiv.Perm κ) (x : κ → E) (t : ℝ) :
    globalSolution _ (lipschitzWith_particleField hb₁ hb₂) (x ∘ σ) t =
      globalSolution _ (lipschitzWith_particleField hb₁ hb₂) x t ∘ σ := by
  have h := eq_globalSolution _ (lipschitzWith_particleField hb₁ hb₂)
    (γ := fun t => globalSolution _ (lipschitzWith_particleField hb₁ hb₂) x t ∘ σ) fun t => by
      refine hasDerivAt_pi.2 fun k => ?_
      have he : WassersteinSpace.empirical p
          (globalSolution _ (lipschitzWith_particleField hb₁ hb₂) x t ∘ σ) =
          WassersteinSpace.empirical p
            (globalSolution _ (lipschitzWith_particleField hb₁ hb₂) x t) :=
        WassersteinSpace.ext (by
          rw [WassersteinSpace.coe_empirical, WassersteinSpace.coe_empirical,
            empiricalMeasureOfFintype_comp_equiv])
      rw [he]
      exact hasDerivAt_pi.1 (hasDerivAt_globalSolution _ _ x t) (σ k)
  simpa using (congrFun h t).symm

section Chaos

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {l : Filter ι} {x : ∀ i, Ω i → ℝ → κ i → E}

/-- **Propagation of chaos.** Consider systems of particles which solve `x_k' = b (x_k, μ_t)`, with
`μ_t` their empirical measure and `b` Lipschitz in the position and in the law. Suppose that the
initial positions are exchangeable, that the number of particles tends to infinity and that the
initial empirical measures converge in probability to `μ`, in a Wasserstein distance. Then at every
time `t` the particles are chaotic, and their limit law is the image of `μ` under the mean-field
flow. -/
theorem isKacChaotic_of_hasDerivAt
    (hx : ∀ i ω t k, HasDerivAt (fun t => x i ω t k)
      (b (x i ω t k) (WassersteinSpace.empirical p (x i ω t))) t)
    (hx0 : ∀ i k, AEMeasurable (fun ω => x i ω 0 k) (P i))
    (hexch : ∀ i, ExchangeableFamily (P i) fun k ω => x i ω 0 k)
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) {μ : WassersteinSpace p E}
    (hμ : ∀ ε > 0, Tendsto
      (fun i => P i {ω | ε ≤ edist (WassersteinSpace.empirical p (x i ω 0)) μ}) l (𝓝 0)) (t : ℝ) :
    IsKacChaotic P (fun i k ω => x i ω t k) l
      (meanFieldFlow b hb₁ hb₂ t μ : ProbabilityMeasure E) := by
  have hsol (i : ι) (ω : Ω i) : x i ω t =
      globalSolution _ (lipschitzWith_particleField hb₁ hb₂) (x i ω 0) t :=
    congrFun (eq_globalSolution _ (lipschitzWith_particleField hb₁ hb₂)
      fun t => hasDerivAt_pi.2 (hx i ω t)) t
  have hΦ (i : ι) : Measurable fun y : κ i → E =>
      globalSolution _ (lipschitzWith_particleField hb₁ hb₂) y t :=
    ((continuous_globalSolution _ (lipschitzWith_particleField hb₁ hb₂)).comp
      (Continuous.prodMk_right t)).measurable
  refine isKacChaotic_of_tendsto_empiricalMeasure (fun i k => ?_) (fun i => ?_) hcard
    fun U hU => ?_
  · simp_rw [hsol]
    exact ((measurable_pi_apply k).comp (hΦ i)).comp_aemeasurable (.of_eval (hx0 i))
  · simp_rw [hsol]
    exact (hexch i).comp_equivariant (hx0 i) (hΦ i)
      fun σ y => globalSolution_particleField_comp_perm hb₁ hb₂ σ y t
  · have hcont := WassersteinSpace.continuous_toProbabilityMeasure.comp
      (lipschitzWith_meanFieldFlow hb₁ hb₂ t).continuous
    obtain ⟨ε, hε, hball⟩ := EMetric.mem_nhds_iff.1 (hcont.continuousAt (x := μ) hU)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hμ ε hε)
      (fun i => zero_le) fun i => measure_mono fun ω hω => ?_
    by_contra h
    refine hω ?_
    have := hball (Metric.mem_eball.2 (not_le.1 h))
    rw [Set.mem_preimage, Function.comp_apply, ← empirical_eq_meanFieldFlow hb₁ hb₂ (hx i ω),
      WassersteinSpace.coe_empirical] at this
    exact this

/-- **Propagation of chaos for an interaction kernel.** Consider systems of `N` particles which
solve `x_k' = N⁻¹ ∑ j, K x_k x_j`, for a kernel `K` which is Lipschitz in each variable. Suppose
that the initial positions are exchangeable, that `N` tends to infinity and that the initial
empirical measures converge in probability to `μ`, in a Wasserstein distance. Then at every time
the particles are chaotic, and their limit law solves the mean-field equation with the drift
`∫ K x y ∂μ`. -/
theorem isKacChaotic_of_hasDerivAt_kernel {K : E → E → E}
    (hK₁ : ∀ y, LipschitzWith L₁ fun x => K x y) (hK₂ : ∀ x, LipschitzWith L₂ (K x))
    (hx : ∀ i ω t k, HasDerivAt (fun t => x i ω t k)
      ((Fintype.card (κ i) : ℝ)⁻¹ • ∑ j, K (x i ω t k) (x i ω t j)) t)
    (hx0 : ∀ i k, AEMeasurable (fun ω => x i ω 0 k) (P i))
    (hexch : ∀ i, ExchangeableFamily (P i) fun k ω => x i ω 0 k)
    (hcard : Tendsto (fun i => Fintype.card (κ i)) l atTop) {μ : WassersteinSpace p E}
    (hμ : ∀ ε > 0, Tendsto
      (fun i => P i {ω | ε ≤ edist (WassersteinSpace.empirical p (x i ω 0)) μ}) l (𝓝 0)) (t : ℝ) :
    IsKacChaotic P (fun i k ω => x i ω t k) l
      (meanFieldFlow (fun x μ => ∫ y, K x y ∂((μ : ProbabilityMeasure E) : Measure E))
        (lipschitzWith_integral_kernel_left hK₁ hK₂) (lipschitzWith_integral_kernel_right hK₂) t μ :
        ProbabilityMeasure E) := by
  refine isKacChaotic_of_hasDerivAt _ _ (fun i ω t k => ?_) hx0 hexch hcard hμ t
  rw [WassersteinSpace.coe_empirical, integral_empiricalMeasureOfFintype
    (hK₂ _).continuous.stronglyMeasurable]
  exact hx i ω t k

end Chaos

/-- For independent initial positions with a common law of finite `p`-moment, `p < ∞`, the initial
empirical measures converge in probability in the Wasserstein distance. -/
theorem tendsto_measure_edist_empirical_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hp : p ≠ ∞) {ξ : ℕ → Ω → E}
    {μ : WassersteinSpace p E} (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) ((μ : ProbabilityMeasure E) : Measure E) P) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun n => P {ω | ε ≤ edist
      (WassersteinSpace.empirical p fun k : Fin (n + 1) => ξ k ω) μ}) atTop (𝓝 0) := by
  have hae := tendsto_wassersteinEDist_empiricalMeasure_ae
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp μ.hasFiniteMoment hindep hξ
  refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist (g := fun _ => μ) (fun n => ?_) ?_ ε hε
  · have hc : Continuous fun y : Fin (n + 1) → E => edist (WassersteinSpace.empirical p y) μ :=
      lipschitzWith_empirical.continuous.edist continuous_const
    exact hc.measurable.comp_aemeasurable (.of_eval fun k => (hξ k).aemeasurable)
  · filter_upwards [hae] with ω hω
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [WassersteinSpace.edist_def, WassersteinSpace.coe_empirical,
      empiricalMeasure_eq_empiricalMeasureOfFintype] using hω

/-- **Propagation of chaos from independent initial positions.** Let the initial positions be the
first `n + 1` terms of a sequence of independent random variables whose common law `μ` has a finite
`p`-moment, `p < ∞`. Then at every time `t` the particles are chaotic, and their limit law is the
image of `μ` under the mean-field flow. -/
theorem isKacChaotic_of_hasDerivAt_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hp : p ≠ ∞) {ξ : ℕ → Ω → E}
    {μ : WassersteinSpace p E} (hindep : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) ((μ : ProbabilityMeasure E) : Measure E) P)
    {x : ∀ n : ℕ, Ω → ℝ → Fin (n + 1) → E} (hx0 : ∀ n ω k, x n ω 0 k = ξ k ω)
    (hx : ∀ n ω t k, HasDerivAt (fun t => x n ω t k)
      (b (x n ω t k) (WassersteinSpace.empirical p (x n ω t))) t) (t : ℝ) :
    IsKacChaotic (fun _ => P) (fun n k ω => x n ω t k) atTop
      (meanFieldFlow b hb₁ hb₂ t μ : ProbabilityMeasure E) := by
  have hx0' (n : ℕ) (ω : Ω) : x n ω 0 = fun k : Fin (n + 1) => ξ k ω := funext (hx0 n ω)
  refine isKacChaotic_of_hasDerivAt hb₁ hb₂ hx (fun n k => ?_) (fun n => ?_)
    (by simpa using tendsto_add_atTop_nat 1) (μ := μ) (fun ε hε => ?_) t
  · simpa only [hx0] using (hξ k).aemeasurable
  · simp only [hx0]
    exact ((MixedIIDWith.of_iIndepFun_map_eq hindep (fun k => (hξ k).aemeasurable)
      fun k => (hξ k).map_eq).exchangeableFamily).comp_injective Fin.val_injective
  · simp only [hx0']
    exact tendsto_measure_edist_empirical_of_iIndepFun hp hindep hξ hε

end MeasureTheory
