/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Synchronization
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ContactPointPerturbation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TreeOverlapVectors
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import TauCeti.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeries
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Poisson.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeriesLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MeanContinuity
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The finite-leaf enriched model for the upper bound on the Ising perceptron

In Section 5 of OpenAI (2026), the upper bound `limsup 𝔼 p_N ≤ α V_f(q) + S_I(q)` for a step path
`q` on a partition `0 = ζ_0 < … < ζ_k = 1` uses an enriched Gibbs measure on pairs `(σ, γ)` of an
Ising spin configuration `σ ∈ {-1, 1}^N` and a leaf `γ` of a depth-`r` Ruelle cascade (`r = k - 1`).
To apply the finite-state-space contact-point perturbation theorem (`ContactPointPerturbation.lean`)
and Gaussian covariance-path differentiation (`CovarianceDependence.lean`), we work with a finite
nonempty subset `L` of cascade leaves and positive weights `w` of the pairs `(σ, γ)`. The paper has
the uniform weights of the spins times the weights of the leaves, `w (σ, γ) = 2⁻ᴺ v γ`. Other
weights of the spins describe an external field or a constraint on the spins.

The perturbation differs from (5.2) of the paper in three harmless ways. It is a series over all
exponent pairs `(p₁, p₂) ∈ ℕ²` with any summable weights `b ≥ 0`, not over `j ≤ N` with the
weights `√N e_N 2^{-j}`. It includes the constant monomial `(0, 0)`, a common Gaussian shift
that changes neither the Gibbs measure nor `𝔼 log Z`. And the tree overlap is
`T = (γ ∧ η + 1) / (r + 1)`, the paper's `T` plus `1 / k`. The Ghirlanda–Guerra identities are
linear in the covariance, so by the binomial expansion they hold for every `R^p T^d` of the
paper exactly when they hold for every `R^p (T + 1/k)^d`.

The vectors for the covariances are in `TreeOverlapVectors.lean`. The mean of the log-partition
function is studied in `EnrichedMeanLogPartition.lean`, and the Ghirlanda–Guerra identities in
`EnrichedGhirlandaGuerra.lean`.

## Main declarations

* `SpinGlasses.enrichedBaseEnergy` and `SpinGlasses.enrichedLogPartition`: the base energy and
  log-partition function of the finite-leaf enriched model with `n` patterns, hierarchical field
  `h`, and countable joint-monomial perturbation `u`;
  `SpinGlasses.measurable_enrichedBaseEnergy_uncurry` and
  `SpinGlasses.measurable_enrichedLogPartition_uncurry`: joint measurability for weights that
  depend measurably on a parameter.
* `SpinGlasses.variance_enrichedBaseEnergy_add_le`,
  `SpinGlasses.variance_enrichedLogPartition_poisson_le` and
  `SpinGlasses.integral_abs_enrichedLogPartition_sub_le_poisson`: Lemma 5.2 (for fixed weights
  `w`, combining Gaussian Poincaré, Efron–Stein, and Poisson variance), and its `L¹` form.
* `SpinGlasses.hasDerivAt_integral_poissonMeasure_enrichedLogPartition`: Lemma 5.3, Eq. (5.8)
  (derivative in the Poisson pattern mean `t > 0`).
* `SpinGlasses.hasDerivWithinAt_Ici_integral_hierarchicalField_sub`: Lemma 5.3, Eq. (5.7)
  (right directional derivative in the field path `h` with arbitrary independent random bias `B`).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1, Lemmas 5.2 and 5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section EnrichedModel

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- The Gaussian disorder space for the hierarchical magnetic field on `L`. -/
abbrev FieldDisorder (N : ℕ) (L : Finset (Fin r → V)) : Type _ :=
  TreeGramIndex L × Fin N → ℝ

/-- The Gaussian disorder space for the countable joint-monomial perturbation. -/
abbrev JointPerturbDisorder (N : ℕ) (L : Finset (Fin r → V)) : Type _ :=
  ∀ p : ℕ × ℕ, (Fin p.1 → Fin N) × TreeGramIndex L → ℝ

/-- Standard Gaussian law of the hierarchical magnetic field disorder on `L`. -/
scoped notation "fieldLaw[" N ", " L "]" =>
  (Measure.pi fun _ : TreeGramIndex L × Fin N => gaussianReal 0 1)

/-- Standard Gaussian law of the countable joint-monomial perturbation on `L`. -/
scoped notation "perturbLaw[" N ", " L "]" =>
  gaussianField[fun p : ℕ × ℕ => (Fin p.1 → Fin N) × TreeGramIndex L]

/-- The law of a sequence of independent patterns `g j`, `j : ℕ`, with the common law `ρ` on any
space; the first `n` of them enter the energy, `n` being Poisson distributed. -/
scoped notation "patternSeqLaw[" ρ "]" => (Measure.infinitePi fun _ : ℕ => ρ)

/-- The law of the Gaussian disorder (field and perturbation) of the finite-leaf model on `L`. -/
scoped notation "disorderLaw[" N ", " L "]" => (Measure.prod fieldLaw[N, L] perturbLaw[N, L])

/-- The law of the Gaussian disorder and of the pattern sequence of the finite-leaf model. -/
scoped notation "enrichedLaw[" N ", " L ", " ρ "]" =>
  (Measure.prod disorderLaw[N, L] patternSeqLaw[ρ])

/-- **The base energy of the finite-leaf enriched model** (without patterns):
`log (w (σ, γ)) + z(γ) · σ + ∑' p, b p * u p * (jointMonomialVec (σ, γ) p ⬝ᵥ ξ p)`
minus `N h_r / 2`. Here `w` are positive weights of the pairs, `h` is the field path, `b` are
positive summable perturbation scales, and `u` are bounded perturbation parameters. -/
noncomputable def enrichedBaseEnergy {L : Finset (Fin r → V)} (w : (Fin N → ℤˣ) × L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FieldDisorder N L × JointPerturbDisorder N L) (x : (Fin N → ℤˣ) × L) : ℝ :=
  Real.log (w x) - N * h (Fin.last r) / 2 +
    hierarchicalFieldVec h x ⬝ᵥ ω.1 +
    ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p

/-- **The log-partition function of the finite-leaf enriched model** with `n` patterns
`g 0, …, g (n-1)`:
`log ∑_{(σ, γ)} exp (enrichedBaseEnergy (σ, γ) + ∑_{j < n} f (N^{-1/2} σ · g_j))`. -/
noncomputable def enrichedLogPartition {𝒳 : Type*} {L : Finset (Fin r → V)}
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (w : (Fin N → ℤˣ) × L → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) : ℝ :=
  Real.log (∑ x : (Fin N → ℤˣ) × L,
    Real.exp (enrichedBaseEnergy w h b u ω.1 x +
      ∑ j ∈ Finset.range n, f x.1 (ω.2 j)))

/-- The energy of the enriched model is the energy without the perturbation plus the
perturbation. -/
theorem enrichedLogPartition_eq_log_sum_exp_add_perturbation {𝒳 : Type*} {L : Finset (Fin r → V)}
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (w : (Fin N → ℤˣ) × L → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (n : ℕ) (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) :
    enrichedLogPartition f w h b u n ω = Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp ((Real.log (w x) - N * h (Fin.last r) / 2 +
        hierarchicalFieldVec h x ⬝ᵥ ω.1.1 + ∑ j ∈ Finset.range n, f x.1 (ω.2 j)) +
          ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.1.2 p)) := by
  refine congrArg Real.log (Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_)
  rw [enrichedBaseEnergy, add_right_comm]

/-- The log-partition function of the enriched model without the perturbation. -/
theorem enrichedLogPartition_zero_perturbation {𝒳 : Type*} {L : Finset (Fin r → V)}
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (w : (Fin N → ℤˣ) × L → ℝ) (h : Fin (r + 1) → ℝ) (b : ℕ × ℕ → ℝ)
    (n : ℕ) (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) :
    enrichedLogPartition f w h b 0 n ω = Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (Real.log (w x) - N * h (Fin.last r) / 2 +
        hierarchicalFieldVec h x ⬝ᵥ ω.1.1 + ∑ j ∈ Finset.range n, f x.1 (ω.2 j))) := by
  simp only [enrichedLogPartition_eq_log_sum_exp_add_perturbation, Pi.zero_apply, mul_zero,
    zero_smul, zero_dotProduct, tsum_zero, add_zero]

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **The Gibbs measure of the finite-leaf enriched model** with `n` patterns at the disorder
`ω = (base disorder, patterns)`: the counting measure on `(σ, γ)` tilted by the energy inside
`enrichedLogPartition f w h b u n ω`. -/
scoped notation "enrichedGibbs[" N ", " f ", " w ", " h ", " b ", " u ", " n ", " ω "]" =>
  Measure.count.tilted fun x : (Fin N → ℤˣ) × _ =>
    enrichedBaseEnergy w h b u (Prod.fst ω) x +
      ∑ j ∈ Finset.range n, f (Prod.fst x) (Prod.snd ω j)

/-- **The overlap kernel of the enriched model.** For configurations `x = (σ, γ)` and
`y = (σ', γ')` it pairs the spin overlap `N⁻¹ σ · σ'` with the leaf overlap
`(|γ ∧ γ'| + 1) / (r + 1)`, where `|γ ∧ γ'|` is the length of the common prefix. -/
scoped notation "enrichedOverlap[" N ", " r "]" =>
  fun x y : (Fin N → ℤˣ) × _ => ((N : ℝ)⁻¹ * ((fun i => ((Prod.fst x i : ℤ) : ℝ)) ⬝ᵥ
    fun i => ((Prod.fst y i : ℤ) : ℝ)),
    ((Fin.prefixOverlap (Subtype.val (Prod.snd x)) (Subtype.val (Prod.snd y)) : ℕ) +
      1 : ℝ) / (r + 1))

/-- **The overlap array of a sample of the enriched model**: the entry `(l, l')` is
`enrichedOverlap[N, r] (σ l) (σ l')`, written out so that it is a plain lambda term. -/
scoped notation "enrichedOverlapArray[" N ", " r "]" =>
  fun (σ : _ → (Fin N → ℤˣ) × _) l l' =>
    ((N : ℝ)⁻¹ * ((fun i => ((Prod.fst (σ l) i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((Prod.fst (σ l') i : ℤ) : ℝ)),
      ((Fin.prefixOverlap (Subtype.val (Prod.snd (σ l))) (Subtype.val (Prod.snd (σ l'))) : ℕ) +
        1 : ℝ) / (r + 1))

/-- The overlap array of a sample of the enriched model is a measurable function of the sample,
for any index set of the replicas. -/
theorem measurable_enrichedOverlapArray {L : Finset (Fin r → V)} {ι : Type*}
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] :
    Measurable (enrichedOverlapArray[N, r] : (ι → (Fin N → ℤˣ) × L) → ι → ι → ℝ × ℝ) :=
  measurable_array_of_uncurry (K := enrichedOverlap[N, r]) (measurable_of_finite _)

/-- Both entries of the overlap kernel of the enriched model lie in `[-1, 1]`. -/
theorem abs_enrichedOverlap_le_one {L : Finset (Fin r → V)} (x y : (Fin N → ℤˣ) × L) :
    |(enrichedOverlap[N, r] x y).1| ≤ 1 ∧ |(enrichedOverlap[N, r] x y).2| ≤ 1 :=
  ⟨abs_inv_mul_units_dotProduct_le_one (by simp) _ _, abs_prefixOverlap_add_one_div_le_one _ _⟩

/-- Under the image of any law of samples, every entry of the overlap array lies almost surely in
each measurable set that contains all values of the overlap kernel. -/
theorem ae_map_enrichedOverlapArray_mem_of_forall {L : Finset (Fin r → V)}
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    (Q : Measure (ℕ → (Fin N → ℤˣ) × L)) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (h : ∀ x y : (Fin N → ℤˣ) × L, enrichedOverlap[N, r] x y ∈ P) (l l' : ℕ) :
    ∀ᵐ B ∂Q.map enrichedOverlapArray[N, r], B l l' ∈ P :=
  (ae_map_iff measurable_enrichedOverlapArray.aemeasurable
    (hP.preimage (by fun_prop : Measurable fun B : ℕ → ℕ → ℝ × ℝ => B l l'))).2
    (ae_of_all _ fun σ => h (σ l) (σ l'))

/-- The base energy is jointly measurable in the disorder and in weights `w ω_c` that depend
measurably on a parameter `ω_c`. -/
theorem measurable_enrichedBaseEnergy_uncurry {L : Finset (Fin r → V)} {Ω : Type*}
    [MeasurableSpace Ω] {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L) :
    Measurable fun p : Ω × (FieldDisorder N L × JointPerturbDisorder N L) =>
      enrichedBaseEnergy (w p.1) h b u p.2 x := by
  simp only [enrichedBaseEnergy]
  refine (((Real.measurable_log.comp ((hw x).comp measurable_fst)).sub
    measurable_const).add ?_).add ?_
  · simp only [dotProduct]
    exact (Finset.measurable_sum _ fun (k : TreeGramIndex L × Fin N) _ =>
      measurable_const.mul (measurable_pi_apply k)).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_tsum_dotProduct _).comp (measurable_snd.comp measurable_snd)

theorem measurable_enrichedBaseEnergy {L : Finset (Fin r → V)} (w : (Fin N → ℤˣ) × L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L) :
    Measurable fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      enrichedBaseEnergy w h b u ω x := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have hm := (measurable_enrichedBaseEnergy_uncurry (w := fun _ : Unit => w)
      (fun _ => measurable_const) h b u x).comp (measurable_const (a := ()).prodMk measurable_id)
  exact hm

/-- The energy of the enriched model at a configuration `x` is jointly measurable in the pattern
count, the disorder and weights `w ω_c` that depend measurably on a parameter `ω_c`. -/
theorem measurable_enrichedEnergy_uncurry {L : Finset (Fin r → V)} {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {w : Ω → (Fin N → ℤˣ) × L → ℝ}
    (hw : ∀ x, Measurable fun ω => w ω x) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (x : (Fin N → ℤˣ) × L) :
    Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳))) => enrichedBaseEnergy (w q.1) h b u q.2.2.1 x +
        ∑ j ∈ Finset.range q.2.1, f x.1 (q.2.2.2 j) := by
  have hjoint : ∀ n : ℕ, Measurable fun p : Ω × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳)) => enrichedBaseEnergy (w p.1) h b u p.2.1 x +
        ∑ j ∈ Finset.range n, f x.1 (p.2.2 j) := fun n =>
    ((measurable_enrichedBaseEnergy_uncurry hw h b u x).comp
      (measurable_fst.prodMk measurable_snd.fst)).add (by fun_prop)
  have h2 := measurable_from_prod_countable_right (f := fun q : ℕ × (Ω ×
      ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) =>
      enrichedBaseEnergy (w q.2.1) h b u q.2.2.1 x +
        ∑ j ∈ Finset.range q.1, f x.1 (q.2.2.2 j)) hjoint
  have hg : Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳))) => (q.2.1, (q.1, q.2.2)) := by fun_prop
  have h3 := h2.comp hg
  simp only [Function.comp_def] at h3
  exact h3

/-- The enriched log-partition function is jointly measurable in the pattern count, the disorder and
weights `w ω_c` that depend measurably on a parameter `ω_c`. -/
theorem measurable_enrichedLogPartition_uncurry {L : Finset (Fin r → V)} {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {w : Ω → (Fin N → ℤˣ) × L → ℝ}
    (hw : ∀ x, Measurable fun ω => w ω x) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) :
    Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳))) => enrichedLogPartition f (w q.1) h b u q.2.1 q.2.2 :=
  Real.measurable_log.comp (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp
    (measurable_enrichedEnergy_uncurry hf hw h b u x))

/-- The mean enriched log-partition function is jointly measurable in the pattern count and in a
parameter `ω_c` on which the weights depend measurably. -/
theorem stronglyMeasurable_integral_enrichedLogPartition_uncurry {L : Finset (Fin r → V)}
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω]
    {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) :
    StronglyMeasurable fun q : Ω × ℕ =>
      ∫ ω, enrichedLogPartition f (w q.1) h b u q.2 ω ∂enrichedLaw[N, L, ρ] :=
  ((measurable_enrichedLogPartition_uncurry (N := N) hf hw h b u).stronglyMeasurable.comp_measurable
    (MeasurableEquiv.prodAssoc (α := Ω) (β := ℕ)).measurable).integral_prod_right'

/-- The disorder average of a Gibbs average of finitely many replicas is jointly measurable in the
pattern count and in a parameter `ω_c` on which the weights depend measurably. -/
theorem stronglyMeasurable_integral_pi_enrichedGibbs_uncurry {L : Finset (Fin r → V)}
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω]
    {w : Ω → (Fin N → ℤˣ) × L → ℝ} (hw : ∀ x, Measurable fun ω => w ω x) (h : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) {J : Type*} [Fintype J] (Φ : (J → (Fin N → ℤˣ) × L) → ℝ) :
    StronglyMeasurable fun q : Ω × ℕ => ∫ ω, ∫ τ, Φ τ
      ∂(Measure.pi fun _ : J => enrichedGibbs[N, f, w q.1, h, b, u, q.2, ω])
      ∂enrichedLaw[N, L, ρ] :=
  ((measurable_integral_pi_count_tilted (measurable_enrichedEnergy_uncurry (N := N) hf hw h b u)
    (Θ := fun _ => Φ) fun _ => measurable_const).stronglyMeasurable.comp_measurable
      (MeasurableEquiv.prodAssoc (α := Ω) (β := ℕ)).measurable).integral_prod_right'

/-- The Gibbs measure of the enriched model depends measurably on the pattern count, the disorder
and weights `w ω_c` that depend measurably on a parameter `ω_c`. -/
theorem measurable_enrichedGibbs_uncurry {L : Finset (Fin r → V)} {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) {Ω : Type*} [MeasurableSpace Ω] {w : Ω → (Fin N → ℤˣ) × L → ℝ}
    (hw : ∀ x, Measurable fun ω => w ω x) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] :
    Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → 𝒳))) => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2] :=
  measurable_count_tilted _ fun x => measurable_enrichedEnergy_uncurry hf hw h b u x

/-- The random part of `enrichedBaseEnergy`: the hierarchical field plus the joint-monomial
perturbation, as a function of the disorder `ω` and of the configuration `x = (σ, α)`. -/
scoped notation "enrichedField[" h ", " b ", " u "]" =>
  (fun (ω : FieldDisorder _ _ × JointPerturbDisorder _ _) (x : (Fin _ → ℤˣ) × _) =>
    hierarchicalFieldVec h x ⬝ᵥ Prod.fst ω +
      ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ Prod.snd ω p)

/-- The random part of `enrichedBaseEnergy` (hierarchical field plus joint-monomial perturbation)
is a centered Gaussian field on `(Fin N → ℤˣ) × L` with covariance
`(σ · σ') h(α ∧ α') + ∑ p, (b p u p)² (J x p · J y p)` and variance at most `N h_r + K² ∑ b²`. -/
theorem hasGaussianLaw_enrichedField_add_perturb (hN : N ≠ 0) {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) :
    HasGaussianLaw enrichedField[h, b, u] disorderLaw[N, L] ∧
    (∀ x, ∫ ω, enrichedField[h, b, u] ω x ∂disorderLaw[N, L] = 0) ∧
    (∀ x y : (Fin N → ℤˣ) × L,
      ∫ ω, enrichedField[h, b, u] ω x * enrichedField[h, b, u] ω y ∂disorderLaw[N, L] =
        ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p)) ∧
    (∀ x, ∫ ω, enrichedField[h, b, u] ω x ^ 2 ∂disorderLaw[N, L] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) := by
  have h1 : HasGaussianLaw (fun (ω : FieldDisorder N L) (x : (Fin N → ℤˣ) × L) =>
      hierarchicalFieldVec h x ⬝ᵥ ω) (fieldLaw[N, L]) :=
    hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)
  have h1_0 : ∀ x : (Fin N → ℤˣ) × L,
      ∫ ω, hierarchicalFieldVec h x ⬝ᵥ ω ∂fieldLaw[N, L] = 0 := fun x =>
    integral_dotProduct_pi_gaussianReal _
  have hc1 : ∀ (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ),
      jointMonomialVec x p ⬝ᵥ jointMonomialVec x p = 1 :=
    fun x p => dotProduct_jointMonomialVec_self hN x p
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc1 hu
  have h2 := hasGaussianLaw_tsum_dotProduct hs
  have h2_0 : ∀ x : (Fin N → ℤˣ) × L,
      ∫ ω, ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω p ∂perturbLaw[N, L] = 0 :=
    fun x => integral_tsum_dotProduct_eq_zero (hs x)
  obtain ⟨hG, hG0, hGcov⟩ := h1.add_prod_of_centered h2 h1_0 h2_0 id id
  refine ⟨hG, hG0, fun x y => ?_, fun x => ?_⟩
  · have hcov := hGcov x y
    simp only [id] at hcov
    rw [hcov, integral_dotProduct_mul_dotProduct_pi_gaussianReal,
      dotProduct_hierarchicalFieldVec h0 hm,
      integral_tsum_dotProduct_mul_tsum_dotProduct (hs x) (hs y)]
    congr 1
    refine tsum_congr fun p => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  · refine (integral_congr_ae (ae_of_all _ fun ω => sq _)).trans_le ?_
    have hcov_x := hGcov x x
    simp only [id] at hcov_x
    refine hcov_x.trans_le ?_
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal,
      dotProduct_hierarchicalFieldVec_self h0 hm x,
      integral_tsum_dotProduct_mul_tsum_dotProduct (hs x) (hs x)]
    exact add_le_add_right (tsum_smul_dotProduct_self_le hb hc1 hu x) _

/-- **Variance of the base log-partition function with arbitrary deterministic shift `c`**
(Gaussian Poincaré part of Lemma 5.2): for fixed weights `w` and any deterministic shift
`c : (Fin N → ℤˣ) × L → ℝ`,
`Var[log ∑ exp (enrichedBaseEnergy + c)] ≤ N h_r + K² ∑ b²`. -/
theorem variance_enrichedBaseEnergy_add_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (c : (Fin N → ℤˣ) × L → ℝ) :
    MemLp (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x))) 2 disorderLaw[N, L] ∧
    Var[fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x)); disorderLaw[N, L]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 := by
  set P := disorderLaw[N, L]
  obtain ⟨hG, -, -, hV⟩ := hasGaussianLaw_enrichedField_add_perturb (L := L) hN h0 hm hb hb0 hu
  let det : (Fin N → ℤˣ) × L → ℝ := fun x =>
    Real.log (w x) - N * h (Fin.last r) / 2 + c x
  have heq : (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x))) =
      fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp ((hierarchicalFieldVec h x ⬝ᵥ ω.1 +
          ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p) + det x)) := by
    funext ω; congr 1; refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_
    simp only [enrichedBaseEnergy, det]; ring
  rw [heq]
  exact ⟨hG.memLp_log_sum_exp det, variance_log_sum_exp_le_of_hasGaussianLaw hG hV det⟩

private theorem memLp_two_baseLogPartition (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) :
    MemLp (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω x))) 2
      disorderLaw[N, L] := by
  simpa only [Pi.zero_apply, add_zero] using
    (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu 0).1

omit [IsProbabilityMeasure ρ] in
private theorem aemeasurable_patternTerm {L : Finset (Fin r → V)} {f : (Fin N → ℤˣ) → 𝒳 → ℝ}
    (hf : ∀ σ, Measurable (f σ)) (j : ℕ) (x : (Fin N → ℤˣ) × L) :
    AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳) =>
      f x.1 (ω.2 j))
      enrichedLaw[N, L, ρ] := by
  fun_prop

/-- **One more pattern changes the mean enriched log-partition function by at most `C`**, for any
fixed weights `w` and `|f| ≤ C`. -/
theorem norm_integral_enrichedLogPartition_succ_sub_le (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0)
    (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu : ∀ p, |u p| ≤ K) (n : ℕ) :
    ‖∫ ω, enrichedLogPartition f w h b u (n + 1) ω
        ∂enrichedLaw[N, L, ρ] -
      ∫ ω, enrichedLogPartition f w h b u n ω
        ∂enrichedLaw[N, L, ρ]‖ ≤ C :=
  (Real.norm_eq_abs _).trans_le
    (abs_integral_log_sum_exp_add_sum_range_succ_sub_le _
      (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
      (aemeasurable_patternTerm hf)
      (((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).integrable one_le_two).comp_fst _)
      (fun _ _ _ => hC _ _) n)

/-- **Square integrability of the enriched log-partition function** with `n` patterns, for any
fixed weights `w` and bounded measurable `f`. -/
theorem memLp_two_enrichedLogPartition (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ}
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (n : ℕ) :
    MemLp (enrichedLogPartition f w h b u n) 2
      enrichedLaw[N, L, ρ] :=
  memLp_two_log_sum_exp_add_sum_range _
    (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
    (aemeasurable_patternTerm hf) (fun _ _ _ => hC _ _)
    ((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).comp_fst _) n

/-- **Integrability of the enriched log-partition function** with `n` patterns, for any fixed
weights `w` and bounded measurable `f`. -/
theorem integrable_enrichedLogPartition (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ}
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (n : ℕ) :
    Integrable (enrichedLogPartition f w h b u n)
      enrichedLaw[N, L, ρ] :=
  (memLp_two_enrichedLogPartition hN hf hC w h0 hm hb hb0 hu n).integrable one_le_two

/-- **Integrability of the mean enriched log-partition function in the Poisson pattern count**:
one more pattern changes the mean by at most `C`, so it grows at most linearly. -/
theorem integrable_integral_enrichedLogPartition_poissonMeasure (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0)
    (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu : ∀ p, |u p| ≤ K) (s : ℝ≥0) :
    Integrable (fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂enrichedLaw[N, L, ρ])
      (poissonMeasure s) :=
  integrable_poissonMeasure_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂enrichedLaw[N, L, ρ])
    (norm_integral_enrichedLogPartition_succ_sub_le hN hf hC w h0 hm hb hb0 hu) s

/-- **Square integrability of the enriched log-partition function with Poisson patterns**: with a
`Po(r_Po)` number of patterns, independent of the disorder, `L_N` is in `L²`. -/
theorem memLp_two_enrichedLogPartition_poisson (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (rPo : ℝ≥0) :
    MemLp (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) =>
      enrichedLogPartition f w h b u d.1 d.2) 2
      ((poissonMeasure rPo).prod enrichedLaw[N, L, ρ]) :=
  memLp_two_log_sum_exp_add_sum_range_prod enrichedLaw[N, L, ρ]
    (B := fun ω x => enrichedBaseEnergy w h b u ω.1 x)
    (ε := fun j ω x => f x.1 (ω.2 j))
    (fun x => (measurable_enrichedBaseEnergy w h b u x).comp measurable_fst)
    (fun j _ => by fun_prop) (fun _ _ _ => hC _ _)
    ((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).comp_fst _) rPo

/-- **Variance of the finite-leaf enriched log-partition function with Poisson patterns**
(OpenAI, Lemma 5.2, for fixed weights `w`):
`Var[L_N] ≤ N h_r + K² ∑ b² + 2 C² r_Po`, where `|f| ≤ C` and `r_Po` is the Poisson pattern mean.
Dividing by `N²` gives `Var[P_N] ≤ C_H / N` whenever `h_r ≤ H`, `K² ∑ b² = O(N)`, and
`r_Po = N t ≤ N α`. -/
theorem variance_enrichedLogPartition_poisson_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (rPo : ℝ≥0) :
    Var[fun p : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳)) =>
        enrichedLogPartition f w h b u p.1 p.2;
      (poissonMeasure rPo).prod enrichedLaw[N, L, ρ]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo := by
  have hVB := fun c => (variance_enrichedBaseEnergy_add_le (L := L) hN w h0 hm hb hb0 hu c).2
  exact variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le disorderLaw[N, L] ρ
    (B := enrichedBaseEnergy w h b u) (measurable_enrichedBaseEnergy w h b u)
    (g := fun _ x y => f x.1 y) (fun _ x => hf x.1) (fun _ _ _ => hC _ _)
    (memLp_two_baseLogPartition hN w h0 hm hb hb0 hu) hVB rPo

/-- **Mean absolute deviation of the finite-leaf enriched log-partition function with Poisson
patterns**: the `L¹` form of `variance_enrichedLogPartition_poisson_le`,
`𝔼 |L_N - 𝔼 L_N| ≤ √(N h_r + K² ∑ b² + 2 C² r_Po)`. -/
theorem integral_abs_enrichedLogPartition_sub_le_poisson (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (rPo : ℝ≥0) :
    ∫ d, |enrichedLogPartition f w h b u d.1 d.2 -
        ∫ d', enrichedLogPartition f w h b u d'.1 d'.2
          ∂(poissonMeasure rPo).prod enrichedLaw[N, L, ρ]|
      ∂(poissonMeasure rPo).prod enrichedLaw[N, L, ρ] ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo) :=
  (TauCeti.integral_abs_sub_integral_le_sqrt_variance
    (memLp_two_enrichedLogPartition_poisson hN hf hC w
    h0 hm hb hb0 hu rPo)).trans
    (Real.sqrt_le_sqrt (variance_enrichedLogPartition_poisson_le hN hf hC w h0 hm hb hb0 hu rPo))

/-- **Mean absolute deviation of the finite-leaf enriched log-partition function** with `n`
patterns:
`𝔼 |L_N - 𝔼 L_N| ≤ √(N h_r + K² ∑ b²) + 2 C n`. The square root is the contribution of the Gaussian
disorder, and each pattern changes `L_N` by at most `C`. -/
theorem integral_abs_enrichedLogPartition_sub_integral_le (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) :
    ∫ ω, |enrichedLogPartition f w h b u n ω -
        ∫ ω', enrichedLogPartition f w h b u n ω' ∂enrichedLaw[N, L, ρ]| ∂enrichedLaw[N, L, ρ] ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) + 2 * (C * n) := by
  have hzero := integral_abs_enrichedLogPartition_sub_le_poisson (ρ := ρ) hN hf hC w h0 hm hb hb0
    hu 0
  simp only [TauCeti.Probability.poissonMeasure_zero, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left (0 : ℕ)).integral_map, NNReal.coe_zero, mul_zero,
    add_zero] at hzero
  have hi := integrable_enrichedLogPartition (ρ := ρ) hN hf hC w h0 hm hb hb0 hu
  have hdiff := integral_abs_sub_integral_le_of_ae_abs_sub_le (hi n) (hi 0) (c := C * n)
    (ae_of_all _ fun ω => by
      have h1 := abs_log_sum_exp_add_sum_range_sub_zero_le
        (B := fun ω' x => enrichedBaseEnergy w h b u ω'.1 x) (ε := fun j ω' x => f x.1 (ω'.2 j))
        (C := (C : ℝ)) (fun _ _ _ => hC _ _) n ω
      simpa only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero,
        mul_comm (n : ℝ)] using h1)
  linarith only [hzero, hdiff]

/-- **Time derivative of the finite-leaf enriched free energy** (OpenAI, Lemma 5.3, Eq. (5.8)):
for `t > 0`, the derivative in `t` of the expected enriched log-partition function with
`Po(N t)` patterns is `N` times the expected increment from adding one fresh independent pattern. -/
theorem hasDerivAt_integral_poissonMeasure_enrichedLogPartition (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0)
    (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu : ∀ p, |u p| ≤ K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
        ∫ n, ∫ ω, enrichedLogPartition f w h b u n ω
          ∂enrichedLaw[N, L, ρ]
          ∂poissonMeasure (N * s).toNNReal)
      (N * ∫ n, ∫ ω, (enrichedLogPartition f w h b u (n + 1) ω -
          enrichedLogPartition f w h b u n ω)
          ∂enrichedLaw[N, L, ρ]
          ∂poissonMeasure (N * t).toNNReal) t := by
  have hcomp := (hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range
    enrichedLaw[N, L, ρ]
    (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
    (aemeasurable_patternTerm hf)
    (((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).integrable one_le_two).comp_fst _)
    (fun _ _ _ => hC _ _) (by positivity : 0 < (N : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (N : ℝ))
  refine hcomp.congr_deriv ?_
  rw [mul_one, mul_comm]
  rfl

/-- **Right directional derivative in the field path `h` with independent random bias `B`**
(OpenAI, Lemma 5.3, Eq. (5.7)): for any random bias `B : Ω₀ → (Fin N → ℤˣ) × L → ℝ` independent of
the hierarchical Gaussian field `z(γ) · σ`, the right derivative at `a = 0` of
`a ↦ 𝔼 log ∑_{(σ, γ)} exp (z_{h + a λ}(γ) · σ + B(σ, γ)) - a N λ_r / 2` equals
`-½ 𝔼⟨(σ¹ · σ²) λ(γ¹ ∧ γ²)⟩` (the diagonal `N λ_r / 2` cancels with the deterministic term).
-/
theorem hasDerivWithinAt_Ici_integral_hierarchicalField_sub
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {h lam : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam)
    {B : Ω₀ → (Fin N → ℤˣ) × L → ℝ} (hBm : ∀ x, Measurable (fun ω₀ => B ω₀ x))
    (hB0 : Integrable (fun ω₀ =>
      ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x))
      ∂fieldLaw[N, L]) P₀) :
    HasDerivWithinAt
      (fun a : ℝ =>
        (∫ ω₀, ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
            Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z + B ω₀ x))
          ∂fieldLaw[N, L] ∂P₀) - a * (N * lam (Fin.last r) / 2))
      (-(2 : ℝ)⁻¹ * ∫ ω₀, ∫ z, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)
        ∂fieldLaw[N, L] ∂P₀)
      (Set.Ici 0) 0 := by
  let Cmat : Matrix ((Fin N → ℤˣ) × L) ((Fin N → ℤˣ) × L) ℝ :=
    Matrix.of fun x y => 1 * (hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y)
  let Kmat : Matrix ((Fin N → ℤˣ) × L) ((Fin N → ℤˣ) × L) ℝ :=
    Matrix.of fun x y => 1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam y)
  have hCpsd : Cmat.PosSemidef :=
    Matrix.posSemidef_of_const_mul_dotProduct (hierarchicalFieldVec h) zero_le_one
  have hKpsd : Kmat.PosSemidef :=
    Matrix.posSemidef_of_const_mul_dotProduct (hierarchicalFieldVec lam) zero_le_one
  have hC' (x y) : Cmat x y = hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y := one_mul _
  have hK' (x y) : Kmat x y = hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam y := one_mul _
  let Z : ℝ → ((Fin N → ℤˣ) × L) → FieldDisorder N L → ℝ := fun a x z =>
    hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z
  have hZ : ∀ a ≥ 0, HasGaussianLaw (fun z x => Z a x z) fieldLaw[N, L] := fun a _ =>
    hasGaussianLaw_dotProduct_family (hierarchicalFieldVec (fun i => h i + a * lam i))
  have hZ0 : ∀ a ≥ 0, ∀ x, ∫ z, Z a x z ∂fieldLaw[N, L] = 0 := fun a _ x =>
    integral_dotProduct_pi_gaussianReal _
  have hZc : ∀ a ≥ 0, ∀ x y, ∫ z, Z a x z * Z a y z ∂fieldLaw[N, L] = Cmat x y + a * Kmat x y := by
    intro a ha x y
    have ha0 : 0 ≤ h 0 + a * lam 0 := add_nonneg h0 (mul_nonneg ha hlam0)
    have ham : Monotone (fun i => h i + a * lam i) := hm.add (hlam_m.const_mul ha)
    refine (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).trans ?_
    rw [hC', hK', dotProduct_hierarchicalFieldVec ha0 ham]
    rw [dotProduct_hierarchicalFieldVec h0 hm, dotProduct_hierarchicalFieldVec hlam0 hlam_m]
    ring
  have hZ0eq : (fun ω₀ => ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (Z 0 x z + B ω₀ x)) ∂fieldLaw[N, L]) =
      (fun ω₀ => ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)) ∂fieldLaw[N, L]) := by
    funext ω₀; refine integral_congr_ae (ae_of_all _ fun z => congrArg Real.log ?_)
    refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_
    simp only [Z, zero_mul, add_zero]
  have hKdiag : ∀ x : (Fin N → ℤˣ) × L, Kmat x x = N * lam (Fin.last r) := fun x => by
    rw [hK', dotProduct_hierarchicalFieldVec_self hlam0 hlam_m]
  have hKoff : ∀ x y : (Fin N → ℤˣ) × L,
      Kmat x y = ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        lam (Fin.prefixOverlap x.2.val y.2.val) := fun x y => by
    rw [hK', dotProduct_hierarchicalFieldVec hlam0 hlam_m]
  have hd_main := hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag
    (P := fun _ => fieldLaw[N, L]) (Z := Z) P₀ hCpsd hKpsd hZ hZ0 hZc hBm (hZ0eq ▸ hB0) hKdiag
  have hd_sub : HasDerivWithinAt (fun a : ℝ => a * (N * lam (Fin.last r) / 2))
      (1 * (N * lam (Fin.last r) / 2)) (Set.Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (N * lam (Fin.last r) / 2)).hasDerivWithinAt
  refine (hd_main.sub hd_sub).congr_deriv ?_
  simp only [hKoff, Z, zero_mul, add_zero]
  ring

end EnrichedModel

end SpinGlasses
