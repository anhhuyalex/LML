/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianContinuity
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianVector
public import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.TietzeExtension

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
  change Continuous fun K : R → R → κ → κ → ℝ => K p.1 p'.1 p.2 p'.2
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
  have hG_cont : ContinuousOn G S_closed := by
    have hsqrt : ContinuousOn (fun S : Matrix (R × κ) (R × κ) ℝ => CFC.sqrt S)
        {S | S.PosSemidef} :=
      CFC.continuousOn_sqrt.mono fun S hS => Matrix.nonneg_iff_posSemidef.2 hS
    have hrep_fun : G = fun p =>
        ∫ y, F (p.1, fun r i =>
          Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2)) y (r, i))
          ∂(stdGaussian (EuclideanSpace ℝ (R × κ))) := funext fun p => by
      dsimp only [G]
      rw [multivariateGaussian, integral_map
        (f := fun x : EuclideanSpace ℝ (R × κ) => F (p.1, fun r i => x.ofLp (r, i)))
        (by fun_prop)
        (hF.comp (continuous_const.prodMk (continuous_pi fun r => continuous_pi fun i =>
          (EuclideanSpace.proj (r, i)).continuous))).aestronglyMeasurable]
      simp only [zero_add]
    have happ : ∀ y : EuclideanSpace ℝ (R × κ),
        Continuous fun A : Matrix (R × κ) (R × κ) ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) A y :=
      fun y => by
        let L : Matrix (R × κ) (R × κ) ℝ →ₗ[ℝ] EuclideanSpace ℝ (R × κ) :=
          { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℝ) A y
            map_add' := fun A B => by rw [map_add]; rfl
            map_smul' := fun c A => by rw [map_smul]; rfl }
        exact L.continuous_of_finiteDimensional
    rw [hrep_fun]
    refine continuousOn_of_dominated (bound := fun _ => M)
      (fun p _ => (hF.comp (continuous_const.prodMk (continuous_pi fun r => continuous_pi fun i =>
        (EuclideanSpace.proj (r, i)).continuous.comp
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2))).continuous)))
        |>.aestronglyMeasurable)
      (fun p _ => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM _)
      (integrable_const _) (ae_of_all _ fun y => ?_)
    have hc : ContinuousOn (fun p : (R → R → O) × (R → R → κ → κ → ℝ) =>
        CFC.sqrt (Matrix.of fun q q' : R × κ => p.2 q.1 q'.1 q.2 q'.2)) S_closed :=
      hsqrt.comp (continuous_blockMatrix.comp continuous_snd).continuousOn (fun _ h => h)
    refine hF.comp_continuousOn (continuousOn_fst.prodMk ?_)
    refine continuousOn_pi.2 fun r => continuousOn_pi.2 fun i => ?_
    exact ((EuclideanSpace.proj (r, i)).continuous.comp (happ y)).comp_continuousOn hc
  let g_res : S_closed →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (S_closed.domRestrict G)
      (continuousOn_iff_continuous_domRestrict.1 hG_cont) M (fun p => hG_bd p.1)
  obtain ⟨Φ, hΦ_norm, hΦ_eq⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed g_res hS_closed
  refine ⟨Φ, hΦ_norm.trans_le ((BoundedContinuousFunction.norm_le hM0).2 fun p => hG_bd p.1),
    fun Q K hK => ?_⟩
  exact congrArg (fun f : S_closed →ᵇ ℝ => f ⟨(Q, K), hK⟩) hΦ_eq

private theorem hasGaussianLaw_comp_of_isGaussianProcess {T ι Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq T] {P : Measure Ω} {g : T → Ω → ℝ} (hg : IsGaussianProcess g P)
    (f : ι → T) : HasGaussianLaw (fun ω i => g (f i) ω) P := by
  let I : Finset T := Finset.univ.image f
  have hI : HasGaussianLaw (fun ω => I.restrict fun t => g t ω) P := hg.hasGaussianLaw I
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x i => x ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact hI.map L

/-- Express the joint Gaussian integral over `R` replicas using `multivariateGaussian`. -/
theorem integral_pi_gaussian_eq_integral_multivariateGaussian {S Ω X O : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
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
  classical
  have hgl : HasGaussianLaw (fun ω (p : R × κ) => g (σ p.1, p.2) ω) P :=
    hasGaussianLaw_comp_of_isGaussianProcess hg fun (p : R × κ) => (σ p.1, p.2)
  have hcov : (Matrix.of fun p p' : R × κ =>
      cov[fun ω => g (σ p.1, p.2) ω, fun ω => g (σ p'.1, p'.2) ω; P]) =
      Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2 := by
    ext p p'
    rw [Matrix.of_apply, Matrix.of_apply,
      covariance_eq_sub (hgl.eval p).memLp_two (hgl.eval p').memLp_two, hg0 _, hg0 _, mul_zero,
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

omit [DecidableEq R] in
/-- Block covariance matrix of a Gaussian process at finitely many replicas is PSD. -/
theorem posSemidef_blockMatrix_of_isGaussianProcess {S Ω X : Type*} [MeasurableSpace Ω]
    {q : S → S → X} {covK : X → κ → κ → ℝ} {P : Measure Ω} {g : S × κ → Ω → ℝ}
    (hg : IsGaussianProcess g P) (hg0 : ∀ x, ∫ ω, g x ω ∂P = 0)
    (hgK : ∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) (σ : R → S) :
    (Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2).PosSemidef := by
  classical
  have hP := hg.isProbabilityMeasure
  have hgl : HasGaussianLaw (fun ω (p : R × κ) => g (σ p.1, p.2) ω) P :=
    hasGaussianLaw_comp_of_isGaussianProcess hg fun (p : R × κ) => (σ p.1, p.2)
  have hcov : (Matrix.of fun p p' : R × κ =>
      cov[fun ω => g (σ p.1, p.2) ω, fun ω => g (σ p'.1, p'.2) ω; P]) =
      Matrix.of fun p p' : R × κ => covK (q (σ p.1) (σ p'.1)) p.2 p'.2 := by
    ext p p'
    rw [Matrix.of_apply, Matrix.of_apply,
      covariance_eq_sub (hgl.eval p).memLp_two (hgl.eval p').memLp_two, hg0 _, hg0 _, mul_zero,
      sub_zero]
    exact hgK (σ p.1) (σ p'.1) p.2 p'.2
  rw [← hcov]
  exact posSemidef_covariance_matrix hgl

end MatrixHelpers

section ContinuousFunctionals

variable {X O κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace O] [TopologicalSpace.MetrizableSpace O] [SecondCountableTopology O]
  [MeasurableSpace O] [BorelSpace O]

omit [TopologicalSpace.MetrizableSpace X] in
/-- **Lemma 4.7, part (1): unweighted expectations of base observables and fresh Gaussian fields.**
For any finite replica type `R` and any bounded continuous test function `F` of the base
observables and field evaluations on `R` replicas, there is a continuous functional `Φ` on the law
of the infinite array `q` such that `𝔼_{G, g} ⟨F(obs(q|_σ), g|_σ)⟩ = Φ(Λ)`. -/
theorem exists_continuousMap_integral_pi_gaussian {R : Type*} [Fintype R] [DecidableEq R]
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
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ'⟩,
    fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => ?_⟩
  change ∫ B : ℕ → ℕ → X, g_fin (fun r r' => B (e r) (e r')) ∂(Λ : Measure _) = _
  rw [hΛ, integral_map_bind_infinitePi_comp hG hq e.injective
    (g := g_fin) hg_fin.stronglyMeasurable (C := ‖φ‖) fun _ => φ.norm_coe_le_norm _]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only [g_fin]
  rw [integral_pi_gaussian_eq_integral_multivariateGaussian (G d) hq hobs hgm hg hg0 hgK
    hF hM]
  exact integral_congr_ae (ae_of_all _ fun σ =>
    hφ_eq _ _ (posSemidef_blockMatrix_of_isGaussianProcess hg hg0 hgK σ))

private theorem abs_prod_le_pow_card {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hf : ∀ i ∈ s, |f i| ≤ C) : |∏ i ∈ s, f i| ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) hC0

omit [TopologicalSpace.MetrizableSpace X] in
/-- **Power-moment representation of fresh Gaussian integrals.** For any continuous `A` bounded by
`C`, any bounded continuous `F` on `R` replicas, and any `k : ℕ`, the expectation
`𝔼_{G, g} [(∫ A(g(s, ·)) dG(s))^k · ∫ F(obs(q|_σ), g|_σ) · ∏_r A(g(σ_r, ·)) dG^R(σ)]`
is a continuous functional of the law of the infinite array `q`, obtained by applying
`exists_continuousMap_integral_pi_gaussian` to `R ⊕ Fin k` replicas. -/
theorem exists_continuousMap_integral_pow_mul_integral_pi_gaussian {R : Type*} [Fintype R]
    [DecidableEq R] {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ}
    (hcovK : Continuous covK) {A : (κ → ℝ) → ℝ} (hA : Continuous A) {C : ℝ} (hC0 : 0 ≤ C)
    (hA_bd : ∀ x, |A x| ≤ C) {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p, |F p| ≤ M) (k : ℕ) :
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
          Φ Λ = ∫ d, ∫ ω,
            (∫ s, A (fun i => g (s, i) ω) ∂G d) ^ k *
              ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G d) ∂P ∂μ := by
  let Fk : ((R ⊕ Fin k) → (R ⊕ Fin k) → O) × ((R ⊕ Fin k) → κ → ℝ) → ℝ := fun p =>
    F (fun r r' => p.1 (Sum.inl r) (Sum.inl r'), fun r => p.2 (Sum.inl r)) *
      ∏ t : R ⊕ Fin k, A (p.2 t)
  have hFk_cont : Continuous Fk :=
    (hF.comp (Continuous.prodMk
      (continuous_pi fun r => continuous_pi fun r' => by fun_prop)
      (continuous_pi fun r => by fun_prop))).mul (by fun_prop)
  have hFk_bd : ∀ p, |Fk p| ≤ M * C ^ (Fintype.card R + k) := fun p => by
    dsimp only [Fk]
    rw [abs_mul]
    exact mul_le_mul (hM _) ((abs_prod_le_pow_card Finset.univ hC0 fun t _ => hA_bd _).trans_eq
      (by simp [Fintype.card_sum])) (abs_nonneg _) hM0
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_pi_gaussian.{u, u', v} (R := R ⊕ Fin k)
    hobs hcovK hFk_cont (by positivity) hFk_bd
  refine ⟨Φ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => ?_⟩
  rw [hΦ S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ]
  refine integral_congr_ae (ae_of_all _ fun d => integral_congr_ae (ae_of_all _ fun ω => ?_))
  have hsplit := MeasureTheory.measurePreserving_sumPiEquivProdPi_symm
    (fun _ : R ⊕ Fin k => G d)
  have hrew := hsplit.integral_comp' (g := fun τ : R ⊕ Fin k → S =>
    Fk (fun t t' => obs (q (τ t) (τ t')), fun t i => g (τ t, i) ω))
  dsimp only
  rw [← hrew]
  have hprod_eq : ∀ p : (R → S) × (Fin k → S),
      Fk (fun t t' => obs (q ((MeasurableEquiv.sumPiEquivProdPi (fun _ => S)).symm p t)
            ((MeasurableEquiv.sumPiEquivProdPi (fun _ => S)).symm p t')),
          fun t i => g ((MeasurableEquiv.sumPiEquivProdPi (fun _ => S)).symm p t, i) ω) =
        (F (fun r r' => obs (q (p.1 r) (p.1 r')), fun r i => g (p.1 r, i) ω) *
          ∏ r : R, A (fun i => g (p.1 r, i) ω)) *
          ∏ j : Fin k, A (fun i => g (p.2 j, i) ω) := fun p => by
    dsimp only [Fk]
    rw [Fintype.prod_sum_type]
    have h1 : ∀ r : R, (MeasurableEquiv.sumPiEquivProdPi (fun _ => S)).symm p (Sum.inl r) =
        p.1 r := fun _ => rfl
    have h2 : ∀ j : Fin k, (MeasurableEquiv.sumPiEquivProdPi (fun _ => S)).symm p (Sum.inr j) =
        p.2 j := fun _ => rfl
    simp only [h1, h2]
    ring
  simp_rw [hprod_eq]
  rw [MeasureTheory.integral_prod_mul
    (f := fun p1 : R → S => F (fun r r' => obs (q (p1 r) (p1 r')), fun r i => g (p1 r, i) ω) *
      ∏ r : R, A (fun i => g (p1 r, i) ω))
    (g := fun p2 : Fin k → S => ∏ j : Fin k, A (fun i => g (p2 j, i) ω)), mul_comm]
  congr 1
  have hpow := MeasureTheory.integral_fintype_prod_eq_pow (μ := G d)
    (f := fun s : S => A (fun i => g (s, i) ω)) (ι := Fin k)
  rw [Fintype.card_fin] at hpow
  exact hpow

/-- **Lemma 4.7, unified form:** for any continuous positive factor `A : (κ → ℝ) → ℝ` bounded
between `c` and `C` (`0 < c ≤ C`), any continuous `φ : ℝ → ℝ` on `[c, C]`, and any bounded
continuous `F` on `R` replicas, the expectation
`𝔼_{G, g} [φ(∫ A(g(s, ·)) dG(s)) · ∫ F(obs(q|_σ), g|_σ) · ∏_r A(g(σ_r, ·)) dG^R(σ)]`
is a continuous functional of the law of the infinite array `q`. -/
theorem exists_continuousMap_integral_mul_integral_pi_gaussian {R : Type*} [Fintype R]
    [DecidableEq R] {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ}
    (hcovK : Continuous covK) {A : (κ → ℝ) → ℝ} (hA : Continuous A) {c C : ℝ} (hc : 0 < c)
    (hAc : ∀ x, c ≤ A x) (hAC : ∀ x, A x ≤ C) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc c C))
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |F p| ≤ M) :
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
          Ψ Λ = ∫ d, ∫ ω,
            φ (∫ s, A (fun i => g (s, i) ω) ∂G d) *
              ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G d) ∂P ∂μ := by
  have hcC : c ≤ C := le_trans (hAc 0) (hAC 0)
  have hC0 : 0 ≤ C := hc.le.trans hcC
  have hA_bd : ∀ x, |A x| ≤ C := fun x => (abs_of_pos (hc.trans_le (hAc x))).trans_le (hAC x)
  have hε_pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun _ => Nat.one_div_pos_of_nat
  have hscale : 0 < M * C ^ Fintype.card R + 1 := by positivity
  choose poly hpoly_err using fun n : ℕ =>
    exists_polynomial_near_of_continuousOn c C φ hφ _ (div_pos (hε_pos n) hscale)
  choose Φterm hΦterm using fun k : ℕ =>
    exists_continuousMap_integral_pow_mul_integral_pi_gaussian.{u, u', v}
      hobs hcovK hA hC0 hA_bd hF hM0 hM k
  let Ψn : ℕ → C(ProbabilityMeasure (ℕ → ℕ → X), ℝ) := fun n =>
    ⟨fun Λ => ∑ k ∈ Finset.range ((poly n).natDegree + 1), (poly n).coeff k * Φterm k Λ,
      by fun_prop⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_forall_eq_of_dist_le Ψn
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨Ψ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => hΨ _ _ fun n => ?_⟩
  have hP := hg.isProbabilityMeasure
  have hZ_mem : ∀ d ω, ∫ s, A (fun i => g (s, i) ω) ∂G d ∈ Icc c C := fun d ω => by
    have hAm : Measurable fun s : S => A (fun i => g (s, i) ω) :=
      hA.measurable.comp (measurable_pi_iff.2 fun i =>
        hgm.comp (f := fun s : S => ((s, i), ω)) (by fun_prop))
    have hint_A : Integrable (fun s => A (fun i => g (s, i) ω)) (G d) :=
      .of_bound hAm.aestronglyMeasurable C
        (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact hA_bd _)
    exact ⟨by simpa using integral_mono (integrable_const c) hint_A fun s => hAc _,
      by simpa using integral_mono hint_A (integrable_const C) fun s => hAC _⟩
  have hF_bd : ∀ d ω, |∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
      ∏ r : R, A (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G d)| ≤
      M * C ^ Fintype.card R := fun d ω => by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : R => G d)
      (f := fun σ => F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
        ∏ r : R, A (fun i => g (σ r, i) ω)) (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (d := C ^ Fintype.card R) (hM _)
          ((abs_prod_le_pow_card Finset.univ hC0 fun r _ => hA_bd _).trans_eq (by simp))
          (abs_nonneg _) hM0)
    simpa only [probReal_univ, mul_one] using h
  have hmeas_inner : Measurable fun p : D × Ω =>
      ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
        ∏ r : R, A (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1) := by
    let κ' : Kernel (D × Ω) (R → S) :=
      ⟨fun p => Measure.pi fun _ => G p.1, (Measure.measurable_pi_const hG).comp measurable_fst⟩
    have : IsMarkovKernel κ' := ⟨fun p => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩
    have hf_m : Measurable fun x : (D × Ω) × (R → S) =>
        F (fun r r' => obs (q (x.2 r) (x.2 r')), fun r i => g (x.2 r, i) x.1.2) *
          ∏ r : R, A (fun i => g (x.2 r, i) x.1.2) :=
      (hF.measurable.comp ((measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun r' =>
        hobs.measurable.comp (hq.comp (f := fun x : (D × Ω) × (R → S) => (x.2 r, x.2 r'))
          (by fun_prop)))
        |>.prodMk (measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i =>
          hgm.comp (f := fun x : (D × Ω) × (R → S) => ((x.2 r, i), x.1.2)) (by fun_prop)))).mul
        (Finset.measurable_prod _ fun r _ => hA.measurable.comp (measurable_pi_iff.2 fun i =>
          hgm.comp (f := fun x : (D × Ω) × (R → S) => ((x.2 r, i), x.1.2)) (by fun_prop)))
    exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ')
      (f := fun (p : D × Ω) (σ : R → S) =>
        F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
          ∏ r : R, A (fun i => g (σ r, i) p.2))
      hf_m.stronglyMeasurable).measurable
  have hmeas_Z : Measurable fun p : D × Ω => ∫ s, A (fun i => g (s, i) p.2) ∂G p.1 := by
    let κ' : Kernel (D × Ω) S := ⟨fun p => G p.1, hG.comp measurable_fst⟩
    have : IsMarkovKernel κ' := ⟨fun p => inferInstance⟩
    have hf_m : Measurable fun x : (D × Ω) × S => A (fun i => g (x.2, i) x.1.2) :=
      hA.measurable.comp (measurable_pi_iff.2 fun i =>
        hgm.comp (f := fun x : (D × Ω) × S => ((x.2, i), x.1.2)) (by fun_prop))
    exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ')
      (f := fun (p : D × Ω) (s : S) => A (fun i => g (s, i) p.2))
      hf_m.stronglyMeasurable).measurable
  let I_fun : (ℝ → ℝ) → D → Ω → ℝ := fun ψ d ω =>
    ψ (∫ s, A (fun i => g (s, i) ω) ∂G d) *
      ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
        ∏ r : R, A (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G d)
  have hI_int : ∀ {ψ : ℝ → ℝ} {B : ℝ}, ContinuousOn ψ (Icc c C) → 0 ≤ B →
      (∀ z ∈ Icc c C, ‖ψ z‖ ≤ B) →
      Integrable (fun p : D × Ω => I_fun ψ p.1 p.2) (μ.prod P) := fun {ψ B} hψc hB0 hBψ => by
    let g_r : (Icc c C) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      ((Icc c C).domRestrict ψ) (continuousOn_iff_continuous_domRestrict.1 hψc) B
      (fun z => hBψ z.1 z.2)
    obtain ⟨ψ', -, hψ'_eq⟩ :=
      BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed g_r isClosed_Icc
    have heq : (fun p : D × Ω => I_fun ψ p.1 p.2) = fun p => I_fun ψ' p.1 p.2 :=
      funext fun p => by
        dsimp only [I_fun]
        have hpt := congrArg (fun f : (Icc c C) →ᵇ ℝ => f ⟨_, hZ_mem p.1 p.2⟩) hψ'_eq
        exact congrArg (· * _) hpt.symm
    rw [heq]
    refine .of_bound ((ψ'.continuous.measurable.comp hmeas_Z).mul hmeas_inner).aestronglyMeasurable
      (B * (M * C ^ Fintype.card R)) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (by
      have h := congrArg (fun f : (Icc c C) →ᵇ ℝ => f ⟨_, hZ_mem p.1 p.2⟩) hψ'_eq
      change |ψ' _| ≤ B
      have h' : ψ' (∫ s, A (fun i => g (s, i) p.2) ∂G p.1) =
          ψ (∫ s, A (fun i => g (s, i) p.2) ∂G p.1) := h
      rw [h']; simpa [Real.norm_eq_abs] using hBψ _ (hZ_mem p.1 p.2))
      (hF_bd p.1 p.2) (abs_nonneg _) hB0
  have hval : Ψn n Λ = ∫ d, ∫ ω, I_fun (fun z => (poly n).eval z) d ω ∂P ∂μ := by
    dsimp only [Ψn, ContinuousMap.coe_mk]
    simp_rw [hΦterm _ S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ]
    have hint_k : ∀ k : ℕ, Integrable (fun p : D × Ω => I_fun (fun z => z ^ k) p.1 p.2)
        (μ.prod P) := fun k => hI_int (continuous_pow k).continuousOn (pow_nonneg hC0 k)
      fun z hz => by
        change |z ^ k| ≤ C ^ k
        rw [abs_pow, abs_of_pos (hc.trans_le hz.1)]
        exact pow_le_pow_left₀ (hc.trans_le hz.1).le hz.2 k
    calc ∑ k ∈ Finset.range ((poly n).natDegree + 1), (poly n).coeff k *
          ∫ d, ∫ ω, I_fun (fun z => z ^ k) d ω ∂P ∂μ
        = ∑ k ∈ Finset.range ((poly n).natDegree + 1),
            ∫ p : D × Ω, (poly n).coeff k * I_fun (fun z => z ^ k) p.1 p.2 ∂(μ.prod P) :=
          Finset.sum_congr rfl fun k _ => by
            rw [← integral_prod _ (hint_k k), ← integral_const_mul]
      _ = ∫ p : D × Ω, ∑ k ∈ Finset.range ((poly n).natDegree + 1),
            (poly n).coeff k * I_fun (fun z => z ^ k) p.1 p.2 ∂(μ.prod P) :=
          (integral_finsetSum _ fun k _ => (hint_k k).const_mul _).symm
      _ = ∫ p : D × Ω, I_fun (fun z => (poly n).eval z) p.1 p.2 ∂(μ.prod P) :=
          integral_congr_ae (ae_of_all _ fun p => by
            simp only [I_fun, Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc])
      _ = ∫ d, ∫ ω, I_fun (fun z => (poly n).eval z) d ω ∂P ∂μ := by
          obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn (poly n).continuousOn
          exact integral_prod _ (hI_int (poly n).continuousOn
            (le_trans (norm_nonneg _) (hBp c ⟨le_rfl, hcC⟩)) hBp)
  rw [dist_eq_norm, hval]
  obtain ⟨Bφ, hBφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn (poly n).continuousOn
  have h1 := hI_int hφ (le_trans (norm_nonneg _) (hBφ c ⟨le_rfl, hcC⟩)) hBφ
  have h2 := hI_int (poly n).continuousOn (le_trans (norm_nonneg _) (hBp c ⟨le_rfl, hcC⟩)) hBp
  rw [← integral_prod _ h1, ← integral_prod _ h2, ← integral_sub h1 h2]
  have hres := norm_integral_le_of_norm_le_const (μ := μ.prod P)
    (f := fun p : D × Ω => I_fun φ p.1 p.2 - I_fun (fun x => (poly n).eval x) p.1 p.2)
    (ae_of_all _ fun p => by
      dsimp only [I_fun]
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
      calc |(poly n).eval (∫ s, A (fun i => g (s, i) p.2) ∂G p.1) -
              φ (∫ s, A (fun i => g (s, i) p.2) ∂G p.1)| *
            |∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
              ∏ r : R, A (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1)|
          ≤ ((1 / ((n : ℝ) + 1)) / (M * C ^ Fintype.card R + 1)) * (M * C ^ Fintype.card R) :=
            mul_le_mul (hpoly_err n _ (hZ_mem p.1 p.2)).le (hF_bd p.1 p.2) (abs_nonneg _)
              (by positivity)
        _ ≤ 1 / ((n : ℝ) + 1) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hscale]
            nlinarith [hε_pos n])
  simpa using hres

/-- **Lemma 4.7, part (2): reweighted `R`-replica expectations** under `G` tilted by `A`. -/
theorem exists_continuousMap_integral_tilted_pi_gaussian {R : Type*} [Fintype R]
    [DecidableEq R] {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ}
    (hcovK : Continuous covK) {A : (κ → ℝ) → ℝ} (hA : Continuous A) {c C : ℝ} (hc : 0 < c)
    (hAc : ∀ x, c ≤ A x) (hAC : ∀ x, A x ≤ C)
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |F p| ≤ M) :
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
          Ψ Λ = ∫ d, ∫ ω,
            (∫ s, A (fun i => g (s, i) ω) ∂G d)⁻¹ ^ Fintype.card R *
              ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G d) ∂P ∂μ :=
  exists_continuousMap_integral_mul_integral_pi_gaussian hobs hcovK hA hc hAc hAC
    ((continuousOn_inv₀.mono fun z (hz : z ∈ Icc c C) => (hc.trans_le hz.1).ne').pow
      (Fintype.card R)) hF hM0 hM

/-- **Lemma 4.7, part (3): expected logarithm of the normalizing integral** `𝔼 log ∫ A dG`. -/
theorem exists_continuousMap_integral_log_integral_gaussian {obs : X → O} (hobs : Continuous obs)
    {covK : X → κ → κ → ℝ} (hcovK : Continuous covK)
    {A : (κ → ℝ) → ℝ} (hA : Continuous A) {c C : ℝ} (hc : 0 < c)
    (hAc : ∀ x, c ≤ A x) (hAC : ∀ x, A x ≤ C) :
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
          Ψ Λ = ∫ d, ∫ ω, Real.log (∫ s, A (fun i => g (s, i) ω) ∂G d) ∂P ∂μ := by
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_integral_mul_integral_pi_gaussian.{u, u', v}
    (X := X) (O := O) (R := Fin 0) hobs hcovK hA hc hAc hAC
    (Real.continuousOn_log.mono fun z hz => (hc.trans_le hz.1).ne')
    (F := fun _ => (1 : ℝ)) continuous_const zero_le_one (fun _ => by simp)
  exact ⟨Ψ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK Λ hΛ => by
    simpa [MeasureTheory.integral_const, probReal_univ] using
      hΨ S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ⟩

end ContinuousFunctionals

end ProbabilityTheory
