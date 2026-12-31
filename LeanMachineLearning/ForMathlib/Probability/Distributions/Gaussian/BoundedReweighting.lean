/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PolynomialApproximation
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum

/-!
# Bounded reweighting of convergent joint overlap–covariance arrays (Lemma 4.7)

Let `G` be a random probability measure on a measurable space `S`, carrying an array kernel
`q : S → S → X` valued in a separable metrizable Borel space `X`, together with continuous maps
`obs : X → O` (base observables) and `covK : X → κ → κ → ℝ` (conditional covariance matrix of a
finite family `κ` of fresh centered Gaussian fields `g : S × κ → Ω → ℝ` independent of `G`).

For any finite replica type `R`, any bounded continuous test function `F` of the base observables
and field evaluations on `R` replicas, any continuous positive factor `A : (κ → ℝ) → ℝ` bounded
between `c` and `C` (`0 < c ≤ C`), and any function `φ : ℝ → ℝ` continuous on `[c, C]`, the
expectation
```
  𝔼[φ(∫ A(g(s, ·)) dG(s)) · ∫ F(obs(q|_σ), g|_σ) · ∏_{r ∈ R} A(g(σ_r, ·)) dG^R(σ)]
```
is the value of a continuous functional on the law of the infinite array
`l, l' ↦ q (σ l) (σ l')` of an i.i.d. sample `σ` from `G`.

The functions `F` and `A` can also depend on an independent random parameter `t` with a law `τ`.
They are continuous for each `t`, jointly measurable, and bounded uniformly in `t`; no continuity in
`t` is needed. The expectation is then also over `t`.

Setting:
* `φ = 1`, `A = 1` gives unweighted tests (part 1 of Lemma 4.7);
* `φ z = z⁻¹ ^ |R|` gives reweighted `R`-replica tests under `G` tilted by `A` (part 2);
* `R = Fin 0`, `F = 1`, `φ = Real.log` gives `𝔼 log ∫ A dG` (part 3).

Taking `X = ℝ`, `obs = id`, `covK r i j = if i = j then r else 0` applies directly to independent
fresh Gaussian patterns with overlap covariance `R` (Proposition 6.2). Taking `X = O × (κ → κ → ℝ)`
recovers the general joint array statement of OpenAI Lemma 4.7.

## Main declarations

* `ProbabilityTheory.exists_continuousMap_integral_pi_gaussian`: unweighted tests (part 1).
* `ProbabilityTheory.exists_continuousMap_integral_mul_integral_pi_gaussian`: unified form.
* `ProbabilityTheory.exists_continuousMap_integral_tilted_pi_gaussian`: reweighted tests (part 2).
* `ProbabilityTheory.exists_continuousMap_integral_log_integral_gaussian`: `𝔼 log ∫ A dG` (part 3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Function Set
open scoped NNReal ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator BoundedContinuousFunction

universe u u' v

namespace ProbabilityTheory

section MatrixHelpers

variable {R κ : Type*} [Fintype R] [Fintype κ] [DecidableEq R] [DecidableEq κ]

omit [Fintype R] [Fintype κ] [DecidableEq R] [DecidableEq κ] in
/-- Continuity of flattening a block array `R → R → κ → κ → ℝ` into a matrix on `R × κ`. -/
theorem continuous_blockMatrix :
    Continuous fun K : R → R → κ → κ → ℝ => Matrix.of fun p p' : R × κ => K p.1 p'.1 p.2 p'.2 := by
  refine continuous_pi fun p => continuous_pi fun p' => ?_
  simp only [Matrix.of_apply]
  fun_prop

/-- The centered Gaussian expectation of a bounded continuous function of `(Q, g)` is bounded and
continuous on the closed cone where the covariance matrix is positive semidefinite, and extends to
a bounded continuous function on the whole product space with the same bound. -/
theorem exists_boundedContinuousFunction_gaussianExpectation {O : Type*}
    [TopologicalSpace O] [FirstCountableTopology O]
    [NormalSpace ((R → R → O) × (R → R → κ → κ → ℝ))]
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |F p| ≤ M) :
    ∃ Φ : ((R → R → O) × (R → R → κ → κ → ℝ)) →ᵇ ℝ,
      ‖Φ‖ ≤ M ∧
      ∀ (Q : R → R → O) (K : R → R → κ → κ → ℝ),
        (Matrix.of fun p p' : R × κ => K p.1 p'.1 p.2 p'.2).PosSemidef →
        Φ (Q, K) = ∫ x, F (Q, fun r i => x (r, i))
          ∂(multivariateGaussian 0 (Matrix.of fun p p' : R × κ => K p.1 p'.1 p.2 p'.2)) := by
  let S_closed : Set ((R → R → O) × (R → R → κ → κ → ℝ)) :=
    {p | (Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2).PosSemidef}
  have hS_closed : IsClosed S_closed :=
    isClosed_setOfPred_posSemidef.preimage (continuous_blockMatrix.comp continuous_snd)
  let G : (R → R → O) × (R → R → κ → κ → ℝ) → ℝ := fun p =>
    ∫ x, F (p.1, fun r i => x (r, i))
      ∂(multivariateGaussian 0 (Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2))
  have hG_bd : ∀ p, ‖G p‖ ≤ M := fun p => by
    have := norm_integral_le_of_norm_le_const
      (μ := multivariateGaussian 0 (Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2))
      (f := fun x => F (p.1, fun r i => x (r, i))) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hM _)
    simpa using this
  have hG_cont : ContinuousOn G S_closed :=
    (continuousOn_integral_multivariateGaussian_prod
      (g := fun z : (R → R → O) × EuclideanSpace ℝ (R × κ) => F (z.1, fun r i => z.2 (r, i)))
      (hF.comp (continuous_fst.prodMk (continuous_pi fun r => continuous_pi fun i =>
        (EuclideanSpace.proj (r, i)).continuous.comp continuous_snd)))
      fun z => (Real.norm_eq_abs _).trans_le (hM _)).comp
      (f := fun p : (R → R → O) × (R → R → κ → κ → ℝ) =>
        (p.1, Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2))
      (continuous_fst.prodMk (continuous_blockMatrix.comp continuous_snd)).continuousOn
      fun _ hp => ⟨Set.mem_univ _, hp⟩
  let g_res : S_closed →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (S_closed.domRestrict G)
      (continuousOn_iff_continuous_domRestrict.1 hG_cont) M (fun p => hG_bd p.val)
  obtain ⟨Φ, hΦ_norm, hΦ_eq⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed g_res hS_closed
  refine ⟨Φ, hΦ_norm.trans_le ((BoundedContinuousFunction.norm_le hM0).2 fun p => hG_bd p.val),
    fun Q K hK => ?_⟩
  exact congrArg (fun f : S_closed →ᵇ ℝ => f ⟨(Q, K), hK⟩) hΦ_eq

/-- Express the joint Gaussian integral over `R` replicas using `multivariateGaussian`. -/
theorem integral_pi_gaussian_eq_integral_multivariateGaussian {S Ω X O : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace κ]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace O] [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O]
    (G : Measure S) [IsProbabilityMeasure G] {q : S → S → X} (hq : Measurable (uncurry q))
    {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ}
    {P : Measure Ω} {g : S × κ → Ω → ℝ} (hgm : Measurable (uncurry g))
    (hg : IsGaussianProcess g P) (hg0 : ∀ x, ∫ ω, g x ω ∂P = 0)
    (hgK : ∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j)
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ p, |F p| ≤ M) :
    ∫ ω, ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω)
        ∂(Measure.pi fun _ => G) ∂P =
      ∫ σ : R → S, ∫ x, F (fun r r' => obs (q (σ r) (σ r')), fun r i => x (r, i))
        ∂(multivariateGaussian 0 (Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2))
        ∂(Measure.pi fun _ => G) := by
  have hP := hg.isProbabilityMeasure
  have hF_meas : Measurable fun p : Ω × (R → S) =>
      F (fun r r' => obs (q (p.2 r) (p.2 r')), fun r i => g (p.2 r, i) p.1) := by
    refine hF.measurable.comp (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun r' =>
        hobs.measurable.comp (hq.comp (f := fun p : Ω × (R → S) => (p.2 r, p.2 r')) (by fun_prop))
    · exact measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i =>
        hgm.comp (f := fun p : Ω × (R → S) => ((p.2 r, i), p.1)) (by fun_prop)
  have hint : Integrable (fun p : Ω × (R → S) =>
      F (fun r r' => obs (q (p.2 r) (p.2 r')), fun r i => g (p.2 r, i) p.1))
      (P.prod (Measure.pi fun _ => G)) :=
    .of_bound hF_meas.aestronglyMeasurable M (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hM _)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have hgl : HasGaussianLaw (fun ω (p : R × κ) => g (σ p.1, p.2) ω) P :=
    (hg.comp_right fun p : R × κ => (σ p.1, p.2)).hasGaussianLaw_pi
  have hcov : (Matrix.of fun p p' : R × κ =>
      cov[fun ω => g (σ p.1, p.2) ω, fun ω => g (σ p'.1, p'.2) ω; P]) =
      Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2 := by
    ext p p'
    rw [Matrix.of_apply, Matrix.of_apply,
      covariance_eq_sub (hgl.eval p).memLp_two (hgl.eval p').memLp_two]
    rw [hg0 _, hg0 _, mul_zero,
      sub_zero]
    exact hgK (σ p.1) (σ p'.1) p.2 p'.2
  have hlaw := map_toLp_eq_multivariateGaussian (X := fun (p : R × κ) ω => g (σ p.1, p.2) ω)
    hgl (fun p => hg0 _)
  rw [hcov] at hlaw
  dsimp only
  rw [← hlaw, integral_map
    (f := fun x : EuclideanSpace ℝ (R × κ) => F (fun r r' => obs (q (σ r) (σ r')),
      fun r i => x.ofLp (r, i)))
    (hgl.toLp_pi 2).aemeasurable
    (hF.comp (continuous_const.prodMk (continuous_pi fun r => continuous_pi fun i =>
      (EuclideanSpace.proj (r, i)).continuous))).aestronglyMeasurable]

omit [Fintype R] [Fintype κ] [DecidableEq R] [DecidableEq κ] in
/-- Block covariance matrix of a Gaussian process at finitely many replicas is PSD. -/
theorem posSemidef_blockMatrix_of_isGaussianProcess {S Ω X : Type*} [Finite R] [Finite κ]
    [MeasurableSpace Ω]
    {q : S → S → X} {covK : X → κ → κ → ℝ} {P : Measure Ω} {g : S × κ → Ω → ℝ}
    (hg : IsGaussianProcess g P) (hg0 : ∀ x, ∫ ω, g x ω ∂P = 0)
    (hgK : ∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) (σ : R → S) :
    (Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2).PosSemidef := by
  have := Fintype.ofFinite R
  have := Fintype.ofFinite κ
  have hP := hg.isProbabilityMeasure
  have hgl : HasGaussianLaw (fun ω (p : R × κ) => g (σ p.1, p.2) ω) P :=
    (hg.comp_right fun p : R × κ => (σ p.1, p.2)).hasGaussianLaw_pi
  have hcov : (Matrix.of fun p p' : R × κ =>
      cov[fun ω => g (σ p.1, p.2) ω, fun ω => g (σ p'.1, p'.2) ω; P]) =
      Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2 := by
    ext p p'
    rw [Matrix.of_apply, Matrix.of_apply,
      covariance_eq_sub (hgl.eval p).memLp_two (hgl.eval p').memLp_two]
    rw [hg0 _, hg0 _, mul_zero,
      sub_zero]
    exact hgK (σ p.1) (σ p'.1) p.2 p'.2
  rw [← hcov]
  exact posSemidef_covariance fun p => (hgl.eval p).memLp_two

end MatrixHelpers

section ContinuousFunctionals

variable {X O κ T : Type*} [Finite κ]
  [MeasurableSpace κ] [MeasurableSpace T]
  [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace O] [TopologicalSpace.MetrizableSpace O] [SecondCountableTopology O]
  [MeasurableSpace O] [BorelSpace O]

omit [TopologicalSpace.MetrizableSpace X] in
/-- **Lemma 4.7, part (1): unweighted expectations of base observables and fresh Gaussian fields.**
For any finite replica type `R` and any bounded continuous test function `F` of the base
observables and field evaluations on `R` replicas, there is a continuous functional `Φ` on the law
of the infinite array `q` such that `𝔼_{G, g} ⟨F(obs(q|_σ), g|_σ)⟩ = Φ(Λ)`. -/
theorem exists_continuousMap_integral_pi_gaussian {R : Type*} [Fintype R]
    {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ} (hcovK : Continuous covK)
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |F p| ≤ M) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (D : Type v) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
          (G : D → Measure S) [∀ d, IsProbabilityMeasure (G d)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × κ → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) =
            (μ.bind fun d => Measure.infinitePi fun _ : ℕ => G d).map
              (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ d, ∫ ω, ∫ σ : R → S,
            F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω)
              ∂(Measure.pi fun _ => G d) ∂P ∂μ := by
  have := Fintype.ofFinite κ
  classical
  obtain ⟨φ, -, hφ_eq⟩ :=
    exists_boundedContinuousFunction_gaussianExpectation (R := R) (κ := κ) (O := O) hF hM0 hM
  let e : R ↪ ℕ := (Fintype.equivFin R).toEmbedding.trans Fin.valEmbedding
  let g_fin : (R → R → X) → ℝ := fun B =>
    φ (fun r r' => obs (B r r'), fun r r' => covK (B r r'))
  have hg_fin : Continuous g_fin := φ.continuous.comp
    ((continuous_pi fun r => continuous_pi fun r' =>
        hobs.comp (f := fun B : R → R → X => B r r') (by fun_prop)).prodMk
      (continuous_pi fun r => continuous_pi fun r' =>
        hcovK.comp (f := fun B : R → R → X => B r r') (by fun_prop)))
  let φ' : (ℕ → ℕ → X) →ᵇ ℝ :=
    (φ.compContinuous ⟨fun B : R → R → X => (fun r r' => obs (B r r'), fun r r' => covK (B r r')),
      (continuous_pi fun r => continuous_pi fun r' =>
          hobs.comp (f := fun B : R → R → X => B r r') (by fun_prop)).prodMk
        (continuous_pi fun r => continuous_pi fun r' =>
          hcovK.comp (f := fun B : R → R → X => B r r') (by fun_prop))⟩).compContinuous
      ⟨fun B r r' => B (e r) (e r'),
        continuous_pi fun r => continuous_pi fun r' => by fun_prop⟩
  refine ⟨⟨fun Λ => ∫ B, φ' B ∂(Λ : Measure _),
      ProbabilityMeasure.continuous_integral φ'⟩,
    fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => ?_⟩
  have hval (B : ℕ → ℕ → X) : φ' B = g_fin fun r r' => B (e r) (e r') := rfl
  simp only [ContinuousMap.coe_mk, hval]
  rw [hΛ, integral_map_bind_infinitePi_comp hG hq e.injective
    (g := g_fin) hg_fin.stronglyMeasurable (C := ‖φ‖) fun _ => φ.norm_coe_le_norm _]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only [g_fin]
  rw [integral_pi_gaussian_eq_integral_multivariateGaussian (G d) hq hobs hgm hg hg0 hgK
    hF hM]
  exact integral_congr_ae (ae_of_all _ fun σ =>
    hφ_eq _ _ (posSemidef_blockMatrix_of_isGaussianProcess hg hg0 hgK σ))

/-- **Fubini for a random parameter of a replica average.** The parameter `t` of a bounded function
can be averaged first, before the average over the replicas. -/
private theorem integral_integral_integral_pi_eq_integral_prod {R S D Ω : Type*} [Fintype R]
    [MeasurableSpace S] [MeasurableSpace D] [MeasurableSpace Ω] {τ : Measure T}
    [IsProbabilityMeasure τ] {μ : Measure D} [IsProbabilityMeasure μ] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : D → Measure S} [∀ d, IsProbabilityMeasure (G d)]
    (hG : Measurable G) {H : T × (Ω × (R → S)) → ℝ} (hH : Measurable H) {M : ℝ}
    (hM : ∀ x, |H x| ≤ M) :
    ∫ d, ∫ ω, ∫ σ, ∫ t, H (t, ω, σ) ∂τ ∂(Measure.pi fun _ : R => G d) ∂P ∂μ =
      ∫ p, ∫ ω, ∫ σ, H (p.1, ω, σ) ∂(Measure.pi fun _ : R => G p.2) ∂P ∂(τ.prod μ) := by
  have hM' (x) : ‖H x‖ ≤ M := (Real.norm_eq_abs _).trans_le (hM x)
  have : ∀ x : (T × D) × Ω, IsZeroOrProbabilityMeasure (Measure.pi fun _ : R => G x.1.2) :=
    fun _ => inferInstance
  have h1 : StronglyMeasurable fun x : (T × D) × Ω =>
      ∫ σ, H (x.1.1, x.2, σ) ∂(Measure.pi fun _ : R => G x.1.2) :=
    StronglyMeasurable.integral_of_measurable
      (m := fun x : (T × D) × Ω => Measure.pi fun _ : R => G x.1.2)
      ((Measure.measurable_pi_family fun _ => hG).comp measurable_fst.snd)
      (f := fun (x : (T × D) × Ω) σ => H (x.1.1, x.2, σ))
      (hH.comp (by fun_prop)).stronglyMeasurable
  have hb (x : (T × D) × Ω) : ‖∫ σ, H (x.1.1, x.2, σ) ∂(Measure.pi fun _ : R => G x.1.2)‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : R => G x.1.2)
      (ae_of_all _ fun σ => hM' (x.1.1, x.2, σ))
  have hb' (p : T × D) :
      ‖∫ ω, ∫ σ, H (p.1, ω, σ) ∂(Measure.pi fun _ : R => G p.2) ∂P‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun ω => hb (p, ω))
  rw [integral_prod_symm _ (.of_bound h1.integral_prod_right'.aestronglyMeasurable M
    (ae_of_all _ hb'))]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only
  rw [integral_integral_swap (f := fun t ω => ∫ σ, H (t, ω, σ) ∂(Measure.pi fun _ : R => G d))
    (.of_bound (h1.comp_measurable (g := fun x : T × Ω => ((x.1, d), x.2))
      (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun x => hb ((x.1, d), x.2)))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact (integral_integral_swap (f := fun t σ => H (t, ω, σ))
    (.of_bound (hH.comp (by fun_prop)).aestronglyMeasurable M (ae_of_all _ fun x => hM' _))).symm

/-- **More replicas give powers of the normalizer.** The mean over `|R| + k` replicas of a function
of the first `|R|` replicas times the product of the weights `a` of all replicas is the `k`-th power
of the mean of `a` times the mean over `|R|` replicas. -/
private theorem integral_pi_sum_mul_prod {R S : Type*} [Fintype R] [MeasurableSpace S]
    (G : Measure S) [IsProbabilityMeasure G] {k : ℕ} (f : (R → S) → ℝ) (a : S → ℝ) :
    ∫ σ : R ⊕ Fin k → S, f (fun r => σ (Sum.inl r)) * ∏ j, a (σ j) ∂(Measure.pi fun _ => G) =
      (∫ s, a s ∂G) ^ k * ∫ σ : R → S, f σ * ∏ r, a (σ r) ∂(Measure.pi fun _ => G) := by
  have hpow : (∫ s, a s ∂G) ^ k = ∫ σ : Fin k → S, ∏ j, a (σ j) ∂(Measure.pi fun _ => G) := by
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
  rw [← (measurePreserving_sumPiEquivProdPi_symm fun _ : R ⊕ Fin k => G).integral_comp', mul_comm,
    hpow, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [Fintype.prod_sum_type]
  exact (mul_assoc _ _ _).symm

/-- A bound for a function times a product of bounded weights. -/
private theorem abs_mul_prod_le {R : Type*} [Fintype R] {x M C : ℝ} {a : R → ℝ} (hx : |x| ≤ M)
    (ha : ∀ r, |a r| ≤ C) : |x * ∏ r, a r| ≤ M * C ^ Fintype.card R :=
  abs_mul_le_mul_of_abs_le hx (Finset.univ.abs_prod_le_pow_card fun r _ => ha r)

omit [TopologicalSpace.MetrizableSpace X] in
/-- **Power-moment representation of fresh Gaussian integrals.** Let `t` be a random parameter with
the law `τ`. For any continuous `A t` bounded by `C`, any bounded continuous `F t` on `R` replicas,
and any `k : ℕ`, the expectation
`𝔼_{t, G, g} [(∫ A t (g(s, ·)) dG(s))^k · ∫ F t (obs(q|_σ), g|_σ) · ∏_r A t (g(σ_r, ·)) dG^R(σ)]`
is a continuous functional of the law of the infinite array `q`, obtained by applying
`exists_continuousMap_integral_pi_gaussian` to `R ⊕ Fin k` replicas and to the mean of the test
function over `t`. -/
theorem exists_continuousMap_integral_pow_mul_integral_pi_gaussian {R : Type*} [Fintype R]
    (τ : Measure T) [IsProbabilityMeasure τ] {obs : X → O} (hobs : Continuous obs)
    {covK : X → κ → κ → ℝ} (hcovK : Continuous covK) {A : T → (κ → ℝ) → ℝ}
    (hAm : Measurable (uncurry A)) (hA : ∀ t, Continuous (A t)) {C : ℝ} (hC0 : 0 ≤ C)
    (hA_bd : ∀ t x, |A t x| ≤ C) {F : T → (R → R → O) × (R → κ → ℝ) → ℝ}
    (hFm : Measurable (uncurry F)) (hF : ∀ t, Continuous (F t)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t p, |F t p| ≤ M) (k : ℕ) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (D : Type v) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
          (G : D → Measure S) [∀ d, IsProbabilityMeasure (G d)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × κ → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) =
            (μ.bind fun d => Measure.infinitePi fun _ : ℕ => G d).map
              (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ p, ∫ ω,
            (∫ s, A p.1 (fun i => g (s, i) ω) ∂G p.2) ^ k *
              ∫ σ : R → S, F p.1 (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A p.1 (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G p.2) ∂P
              ∂(τ.prod μ) := by
  have := Fintype.ofFinite κ
  let Fk : T → ((R ⊕ Fin k) → (R ⊕ Fin k) → O) × ((R ⊕ Fin k) → κ → ℝ) → ℝ := fun t p =>
    F t (fun r r' => p.1 (Sum.inl r) (Sum.inl r'), fun r => p.2 (Sum.inl r)) *
      ∏ j : R ⊕ Fin k, A t (p.2 j)
  have hFk_cont (t : T) : Continuous (Fk t) :=
    ((hF t).comp (Continuous.prodMk
      (continuous_pi fun r => continuous_pi fun r' => by fun_prop)
      (continuous_pi fun r => by fun_prop))).mul (by have := hA t; fun_prop)
  have hFkm : Measurable (uncurry Fk) :=
    (hFm.comp (by fun_prop : Measurable fun x : T × (((R ⊕ Fin k) → (R ⊕ Fin k) → O) ×
      ((R ⊕ Fin k) → κ → ℝ)) => (x.1, (fun r r' => x.2.1 (Sum.inl r) (Sum.inl r') : R → R → O),
        (fun r => x.2.2 (Sum.inl r) : R → κ → ℝ)))).mul
      (Finset.measurable_prod _ fun j _ => hAm.comp (by fun_prop :
        Measurable fun x : T × (((R ⊕ Fin k) → (R ⊕ Fin k) → O) × ((R ⊕ Fin k) → κ → ℝ)) =>
          (x.1, x.2.2 j)))
  have hFk_bd (t p) : |Fk t p| ≤ M * C ^ Fintype.card (R ⊕ Fin k) :=
    abs_mul_prod_le (hM _ _) fun _ => hA_bd _ _
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_pi_gaussian.{u, u', v} (R := R ⊕ Fin k)
    hobs hcovK (F := fun p => ∫ t, Fk t p ∂τ)
    (continuous_of_dominated (fun p => (hFkm.comp measurable_prodMk_right).aestronglyMeasurable)
      (fun p => ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (hFk_bd t p))
      (integrable_const _) (ae_of_all _ hFk_cont)) (by positivity)
    fun p => abs_integral_le_of_forall_abs_le _ fun t => hFk_bd t p
  refine ⟨Φ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => ?_⟩
  have hP := hg.isProbabilityMeasure
  rw [hΦ S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ,
    integral_integral_integral_pi_eq_integral_prod hG
      (H := fun x : T × (Ω × (R ⊕ Fin k → S)) => Fk x.1 (fun j j' => obs (q (x.2.2 j) (x.2.2 j')),
        fun j i => g (x.2.2 j, i) x.2.1))
      (hFkm.comp (measurable_fst.prodMk (.prodMk (measurable_pi_iff.2 fun r =>
        measurable_pi_iff.2 fun r' => hobs.measurable.comp (hq.comp
          (f := fun x : T × (Ω × (R ⊕ Fin k → S)) => (x.2.2 r, x.2.2 r')) (by fun_prop)))
        (by fun_prop)))) fun x => hFk_bd _ _]
  refine integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun ω => ?_))
  exact integral_pi_sum_mul_prod (G p.2) (fun σ : R → S =>
    F p.1 (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω))
      fun s => A p.1 fun i => g (s, i) ω

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [TopologicalSpace.MetrizableSpace O] [SecondCountableTopology O] in
/-- The normalizer `(t, d, ω) ↦ ∫ A t (g(s, ·)(ω)) dG_d(s)` and the weighted replica average
`(t, d, ω) ↦ ∫ F t (obs(q|_σ), g|_σ(ω)) ∏_r A t (g(σ_r, ·)(ω)) dG_d^R(σ)` are strongly
measurable. -/
theorem stronglyMeasurable_normalizer_replicaAverage {R S D Ω : Type*} [Fintype R]
    [MeasurableSpace S] [MeasurableSpace D] [MeasurableSpace Ω] {obs : X → O}
    (hobs : Continuous obs) {A : T → (κ → ℝ) → ℝ} (hA : Measurable (uncurry A))
    {F : T → (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Measurable (uncurry F)) {q : S → S → X}
    (hq : Measurable (uncurry q)) {G : D → Measure S} [∀ d, IsProbabilityMeasure (G d)]
    (hG : Measurable G) {g : S × κ → Ω → ℝ} (hgm : Measurable (uncurry g)) :
    StronglyMeasurable (fun p : (T × D) × Ω => ∫ s, A p.1.1 (fun i => g (s, i) p.2) ∂G p.1.2) ∧
      StronglyMeasurable (fun p : (T × D) × Ω =>
        ∫ σ : R → S, F p.1.1 (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
          ∏ r : R, A p.1.1 (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1.2)) := by
  have := Fintype.ofFinite κ
  have : ∀ p : (T × D) × Ω, IsZeroOrProbabilityMeasure (G p.1.2) := fun _ => inferInstance
  have : ∀ p : (T × D) × Ω, IsZeroOrProbabilityMeasure (Measure.pi fun _ : R => G p.1.2) :=
    fun _ => inferInstance
  refine ⟨StronglyMeasurable.integral_of_measurable (m := fun p : (T × D) × Ω => G p.1.2)
    (hG.comp measurable_fst.snd)
    (f := fun (p : (T × D) × Ω) (s : S) => A p.1.1 (fun i => g (s, i) p.2))
    (hA.comp (by fun_prop : Measurable fun x : ((T × D) × Ω) × S =>
      (x.1.1.1, fun i => g (x.2, i) x.1.2))).stronglyMeasurable,
    StronglyMeasurable.integral_of_measurable
      (m := fun p : (T × D) × Ω => Measure.pi fun _ : R => G p.1.2)
      ((Measure.measurable_pi_family fun _ => hG).comp measurable_fst.snd)
      (Measurable.stronglyMeasurable (f := fun x : ((T × D) × Ω) × (R → S) =>
        F x.1.1.1 (fun r r' => obs (q (x.2 r) (x.2 r')), fun r i => g (x.2 r, i) x.1.2) *
          ∏ r : R, A x.1.1.1 (fun i => g (x.2 r, i) x.1.2)) ?_)⟩
  refine (hF.comp (measurable_fst.fst.fst.prodMk ((measurable_pi_iff.2 fun r =>
    measurable_pi_iff.2 fun r' => hobs.measurable.comp (hq.comp
      (f := fun x : ((T × D) × Ω) × (R → S) => (x.2 r, x.2 r')) (by fun_prop))).prodMk
        (by fun_prop)))).mul (Finset.measurable_prod _ fun r _ => hA.comp
          (by fun_prop : Measurable fun x : ((T × D) × Ω) × (R → S) =>
            (x.1.1.1, fun i => g (x.2 r, i) x.1.2)))

/-- **Lemma 4.7, unified form, with a random parameter.** Let `t` be a random parameter with the law
`τ`, independent of the random measure and of the fields. For any continuous positive factors
`A t : (κ → ℝ) → ℝ` bounded between `c` and `C` (`0 < c ≤ C`), any continuous `φ : ℝ → ℝ` on
`[c, C]`, and any continuous `F t` on `R` replicas with a common bound, the expectation
`𝔼_{t, G, g} [φ(∫ A t (g(s, ·)) dG(s)) · ∫ F t (obs(q|_σ), g|_σ) · ∏_r A t (g(σ_r, ·)) dG^R(σ)]`
is a continuous functional of the law of the infinite array `q`. In `t` the functions need only be
measurable. -/
theorem exists_continuousMap_integral_mul_integral_pi_gaussian {R : Type*} [Fintype R]
    (τ : Measure T) [IsProbabilityMeasure τ] {obs : X → O} (hobs : Continuous obs)
    {covK : X → κ → κ → ℝ} (hcovK : Continuous covK) {A : T → (κ → ℝ) → ℝ}
    (hAm : Measurable (uncurry A)) (hA : ∀ t, Continuous (A t)) {c C : ℝ} (hc : 0 < c)
    (hAc : ∀ t x, c ≤ A t x) (hAC : ∀ t x, A t x ≤ C) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc c C))
    {F : T → (R → R → O) × (R → κ → ℝ) → ℝ} (hFm : Measurable (uncurry F))
    (hF : ∀ t, Continuous (F t)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t p, |F t p| ≤ M) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (D : Type v) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
          (G : D → Measure S) [∀ d, IsProbabilityMeasure (G d)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × κ → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) =
            (μ.bind fun d => Measure.infinitePi fun _ : ℕ => G d).map
              (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ p, ∫ ω,
            φ (∫ s, A p.1 (fun i => g (s, i) ω) ∂G p.2) *
              ∫ σ : R → S, F p.1 (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A p.1 (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G p.2) ∂P
              ∂(τ.prod μ) := by
  have := Fintype.ofFinite κ
  obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure τ
  have hcC : c ≤ C := (hAc t 0).trans (hAC t 0)
  have hC0 : 0 ≤ C := hc.le.trans hcC
  have hA_bd : ∀ t x, |A t x| ≤ C := fun t x =>
    (abs_of_pos (hc.trans_le (hAc t x))).trans_le (hAC t x)
  have hε_pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun _ => Nat.one_div_pos_of_nat
  have hscale : 0 < M * C ^ Fintype.card R + 1 := by positivity
  choose poly hpoly_err using fun n : ℕ =>
    exists_polynomial_near_of_continuousOn c C φ hφ _ (div_pos (hε_pos n) hscale)
  choose Φterm hΦterm using fun k : ℕ =>
    exists_continuousMap_integral_pow_mul_integral_pi_gaussian.{u, u', v}
      τ hobs hcovK hAm hA hC0 hA_bd hFm hF hM0 hM k
  let Ψn : ℕ → C(ProbabilityMeasure (ℕ → ℕ → X), ℝ) := fun n =>
    ⟨fun Λ => ∑ k ∈ Finset.range ((poly n).natDegree + 1), (poly n).coeff k * Φterm k Λ,
      by fun_prop⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_forall_eq_of_dist_le Ψn
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨Ψ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => hΨ _ _ fun n => ?_⟩
  have hP := hg.isProbabilityMeasure
  -- the normalizer `Z` and the weighted replica average `W`, as functions of `(t, d, ω)`
  let Z : (T × D) × Ω → ℝ := fun p => ∫ s, A p.1.1 (fun i => g (s, i) p.2) ∂G p.1.2
  let W : (T × D) × Ω → ℝ := fun p =>
    ∫ σ : R → S, F p.1.1 (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
      ∏ r : R, A p.1.1 (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1.2)
  obtain ⟨hZ_m, hW_m⟩ := stronglyMeasurable_normalizer_replicaAverage hobs hAm hFm hq hG hgm
  have hZ_mem (p) : Z p ∈ Icc c C := integral_mem_Icc_of_ae_mem_Icc
    (hAm.comp (by fun_prop :
      Measurable fun s => (p.1.1, fun i => g (s, i) p.2))).aestronglyMeasurable
      (ae_of_all _ fun s => ⟨hAc _ _, hAC _ _⟩)
  have hW_bd : ∀ p, |W p| ≤ M * C ^ Fintype.card R := fun p =>
    abs_integral_le_of_forall_abs_le _ fun σ => abs_mul_prod_le (hM _ _) fun _ => hA_bd _ _
  have hint := fun {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc c C)) =>
    integrable_comp_smul_of_continuousOn (ν := (τ.prod μ).prod P) hcC hZ_m.aestronglyMeasurable
      hW_m.aestronglyMeasurable hZ_mem hW_bd hψ
  have hval : Ψn n Λ = ∑ k ∈ Finset.range ((poly n).natDegree + 1),
      (poly n).coeff k • ∫ p, Z p ^ k • W p ∂((τ.prod μ).prod P) := by
    dsimp only [Ψn, ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΦterm k S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ,
      integral_prod _ (hint (continuous_pow k).continuousOn)]
    rfl
  have htarget : ∫ p, φ (Z p) • W p ∂((τ.prod μ).prod P) =
      ∫ d, ∫ ω, φ (Z (d, ω)) * W (d, ω) ∂P ∂(τ.prod μ) := integral_prod _ (hint hφ)
  rw [dist_eq_norm, hval, ← htarget]
  refine (norm_integral_comp_smul_sub_sum_coeff_smul_le hcC hZ_m.aestronglyMeasurable
    hW_m.aestronglyMeasurable hZ_mem hW_bd hφ fun z hz => (hpoly_err n z hz).le).trans ?_
  rw [probReal_univ, mul_one, div_mul_eq_mul_div, div_le_iff₀ hscale]
  nlinarith [hε_pos n]

/-- **Lemma 4.7, part (2): reweighted `R`-replica expectations** under `G` tilted by `A t`, for a
random parameter `t` with the law `τ`. -/
theorem exists_continuousMap_integral_tilted_pi_gaussian {R : Type*} [Fintype R]
    (τ : Measure T) [IsProbabilityMeasure τ] {obs : X → O} (hobs : Continuous obs)
    {covK : X → κ → κ → ℝ} (hcovK : Continuous covK) {A : T → (κ → ℝ) → ℝ}
    (hAm : Measurable (uncurry A)) (hA : ∀ t, Continuous (A t)) {c C : ℝ} (hc : 0 < c)
    (hAc : ∀ t x, c ≤ A t x) (hAC : ∀ t x, A t x ≤ C)
    {F : T → (R → R → O) × (R → κ → ℝ) → ℝ} (hFm : Measurable (uncurry F))
    (hF : ∀ t, Continuous (F t)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t p, |F t p| ≤ M) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (D : Type v) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
          (G : D → Measure S) [∀ d, IsProbabilityMeasure (G d)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × κ → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) =
            (μ.bind fun d => Measure.infinitePi fun _ : ℕ => G d).map
              (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ p, ∫ ω,
            (∫ s, A p.1 (fun i => g (s, i) ω) ∂G p.2)⁻¹ ^ Fintype.card R *
              ∫ σ : R → S, F p.1 (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A p.1 (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G p.2) ∂P
              ∂(τ.prod μ) :=
  exists_continuousMap_integral_mul_integral_pi_gaussian τ hobs hcovK hAm hA hc hAc hAC
    ((continuousOn_inv₀.mono fun z (hz : z ∈ Icc c C) => (hc.trans_le hz.1).ne').pow
      (Fintype.card R)) hFm hF hM0 hM

/-- **Lemma 4.7, part (3): expected logarithm of the normalizing integral** `𝔼 log ∫ A t dG`, for a
random parameter `t` with the law `τ`. -/
theorem exists_continuousMap_integral_log_integral_gaussian (τ : Measure T) [IsProbabilityMeasure τ]
    {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ} (hcovK : Continuous covK)
    {A : T → (κ → ℝ) → ℝ} (hAm : Measurable (uncurry A)) (hA : ∀ t, Continuous (A t)) {c C : ℝ}
    (hc : 0 < c) (hAc : ∀ t x, c ≤ A t x) (hAC : ∀ t x, A t x ≤ C) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (D : Type v) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
          (G : D → Measure S) [∀ d, IsProbabilityMeasure (G d)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × κ → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) =
            (μ.bind fun d => Measure.infinitePi fun _ : ℕ => G d).map
              (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ p, ∫ ω, Real.log (∫ s, A p.1 (fun i => g (s, i) ω) ∂G p.2) ∂P ∂(τ.prod μ) := by
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_integral_mul_integral_pi_gaussian.{u, u', v}
    (X := X) (O := O) (R := Fin 0) τ hobs hcovK hAm hA hc hAc hAC
    (Real.continuousOn_log.mono fun z hz => (hc.trans_le hz.1).ne')
    (F := fun _ _ => (1 : ℝ)) measurable_const (fun _ => continuous_const) zero_le_one
    (fun _ _ => by simp)
  exact ⟨Ψ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => by
    simpa [MeasureTheory.integral_const, probReal_univ] using
      hΨ S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ⟩

end ContinuousFunctionals

end ProbabilityTheory
