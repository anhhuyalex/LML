/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.PositivePartSquare
import LeanMachineLearning.ForMathlib.Probability.EmpiricalMeasureGrowth
import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikelyRate
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintOverlapVolumeLimit
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintSphereLimit
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

public import LeanMachineLearning.ForMathlib.Probability.ExponentiallyLikely
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardFunctionalInfimum
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialGrowthRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalGrowth
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Hard constraints on the sphere with random independent rows

The rows are independent random vectors `g_k = S_k e + G_k` of a Euclidean space `E` of dimension `n
+ 1`. Here `e` is a unit vector, `S_k` has the law `ρ`, and `G_k` is a standard Gaussian vector in
the orthogonal complement of `e` that is independent of `S_k`. The number `M` of the rows satisfies
`M / n → α` with `α < 1`.

The exponential rate of the uniform measure of the points `u` of the sphere with `⟪g_k, u⟫ ≥ κ` for
all `k` and with an overlap `⟪e, u⟫` in an interval `I` is the supremum over `x ∈ I` of
`thresholdLawHardInf` for `α` times the law of `κ - x S` and the squared radius `1 - x²`.

* If `exp (c S²)` is integrable for some `c > 0`, the error probability is exponentially small.
* If only `S²` is integrable, the error probability tends to zero.

The proof fixes the values `S_k`. By the law of large numbers their empirical measure converges to
`α ρ`, and the theorem for nonrandom values applies.

## Main results

* `SpinGlasses.tendsto_log_uniformSphereMeasure_exponentiallyLikely`
* `SpinGlasses.tendsto_log_uniformSphereMeasure_asymptoticallyLikely`
* `SpinGlasses.exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp`: a finite limit, with
  explicit constants.
* `SpinGlasses.exists_measureReal_exp_lt_uniformSphereMeasure`: the limit `-∞`, with explicit
  constants.
* `SpinGlasses.exists_measureReal_not_exp_le_cond_uniformSphereMeasure_le_exp`: the overlap of a
  random solution, with explicit constants.
* `SpinGlasses.thresholdLawHardInf_overlap_ne_bot_iff`: the overlaps with a finite rate.

## References

* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace SpinGlasses

/-! ### Measurability -/

section Measurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalized logarithm of the measure of the solutions is a measurable function of the
rows. -/
theorem measurable_log_uniformSphereMeasure_hardConstraint (e : E) (n M : ℕ) (κ : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) :
    Measurable fun g : Fin M → E => ENNReal.log (uniformSphereMeasure E
      {u : sphere (0 : E) 1 | (∀ k, κ ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ I}) / (n : EReal) := by
  have hdiv : Measurable fun a : EReal => a / (n : EReal) :=
    Monotone.measurable fun a b hab =>
      EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.zero_le n) hab
  refine hdiv.comp (ENNReal.measurable_log.comp ?_)
  have hm : MeasurableSet {p : (Fin M → E) × sphere (0 : E) 1 |
      (∀ k, κ ≤ ⟪p.1 k, (p.2 : E)⟫) ∧ ⟪e, (p.2 : E)⟫ ∈ I} := by
    have h1 : MeasurableSet {p : (Fin M → E) × sphere (0 : E) 1 | ∀ k, κ ≤ ⟪p.1 k, (p.2 : E)⟫} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
    exact h1.inter ((by fun_prop : Measurable fun p : (Fin M → E) × sphere (0 : E) 1 =>
      ⟪e, (p.2 : E)⟫) hI)
  exact measurable_measure_prodMk_left hm

/-- The normalized logarithm of the measure of the solutions, as a function of the overlaps and of
the orthogonal parts of the rows. -/
private theorem measurable_log_uniformSphereMeasure_rows (e : E) (n M : ℕ) (κ : ℝ) {I : Set ℝ}
    (hI : MeasurableSet I) :
    Measurable fun p : (Fin M → ℝ) × (Fin M → (ℝ ∙ e)ᗮ) => ENNReal.log (uniformSphereMeasure E
      {u : sphere (0 : E) 1 | (∀ k, κ ≤ ⟪p.1 k • e + (p.2 k : E), (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ I}) /
        (n : EReal) :=
  (measurable_log_uniformSphereMeasure_hardConstraint e n M κ hI).comp
    (f := fun p : (Fin M → ℝ) × (Fin M → (ℝ ∙ e)ᗮ) => fun k => p.1 k • e + (p.2 k : E))
    (by fun_prop)

/-- The law of the rows as the image of the product of the laws of the overlaps and of the
orthogonal parts. -/
private theorem pi_rows_eq_map (e : E) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (M : ℕ) :
    (Measure.pi fun _ : Fin M => (ρ.prod (stdGaussian (ℝ ∙ e)ᗮ)).map
        fun p => p.1 • e + (p.2 : E)) =
      ((Measure.pi fun _ : Fin M => ρ).prod (Measure.pi fun _ : Fin M => stdGaussian (ℝ ∙ e)ᗮ)).map
        fun p k => p.1 k • e + (p.2 k : E) := by
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ (ℝ ∙ e)ᗮ (Fin M) (fun _ => ρ)
    fun _ => stdGaussian (ℝ ∙ e)ᗮ).map_eq, Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.pi_map_pi (f := fun _ (p : ℝ × (ℝ ∙ e)ᗮ) => p.1 • e + (p.2 : E))
      fun _ => by fun_prop]
  rfl

end Measurability

variable {ι : Type*} {l : Filter ι} {n M : ι → ℕ} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] {e : ∀ i, E i} {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {α : ℝ≥0}

omit [IsProbabilityMeasure ρ] in
/-- An exponential moment of the square gives the second moment. -/
private theorem integrable_sq_of_exp {c : ℝ} (hc : 0 < c)
    (hρ : Integrable (fun s => Real.exp (c * s ^ 2)) ρ) : Integrable (fun s => s ^ 2) ρ := by
  refine (hρ.const_mul c⁻¹).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg s), le_inv_mul_iff₀ hc]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- The assumptions on the measure `α ρ`. -/
private theorem mass_and_moment (hα : α < 1) (hρ : Integrable (fun s => s ^ 2) ρ) :
    (α • ρ).real univ < 1 ∧ Integrable (fun s => s ^ 2) (α • ρ) := by
  refine ⟨?_, hρ.smul_measure_nnreal⟩
  rw [measureReal_nnreal_smul_apply, probReal_univ, mul_one]
  exact_mod_cast hα

/-- **Random rows, exponentially small error probability.** The rows are independent, and each one
has the law of `S e + G`, where `S` has the law `ρ` and `G` is an independent standard Gaussian
vector in the orthogonal complement of `e`. If `exp (c S²)` is integrable for some `c > 0`, the
normalized logarithm of the measure of the solutions with an overlap in `I` converges, outside
events of exponentially small probability. The limit can be `-∞`. -/
theorem tendsto_log_uniformSphereMeasure_exponentiallyLikely
    (hE : ∀ i, Module.finrank ℝ (E i) = n i + 1) (he : ∀ i, ‖e i‖ = 1) (hn : Tendsto n l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / n i) l (𝓝 α)) (hα : α < 1) {c : ℝ} (hc : 0 < c)
    (hρ : Integrable (fun s => Real.exp (c * s ^ 2)) ρ) (κ : ℝ) {I : Set ℝ} (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (hIb : Bornology.IsBounded I) :
    Tendsto (fun z : Σ i, Fin (M i) → E i =>
        ENNReal.log (uniformSphereMeasure (E z.1) {u : sphere (0 : E z.1) 1 |
          (∀ k, κ ≤ ⟪z.2 k, (u : E z.1)⟫) ∧ ⟪e z.1, (u : E z.1)⟫ ∈ I}) / (n z.1 : EReal))
      (exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) =>
        (ρ.prod (stdGaussian (ℝ ∙ e i)ᗮ)).map fun p => p.1 • e i + (p.2 : E i))
      (𝓝 (⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2))) := by
  obtain ⟨h1, h2⟩ := mass_and_moment hα (integrable_sq_of_exp hc hρ)
  have h3 := tendsto_log_uniformSphereMeasure_hardConstraint_overlap
    (l := exponentiallyLikely l n fun i => Measure.pi fun _ : Fin (M i) => ρ)
    (n := fun x => n x.1) (M := fun x => M x.1) (E := fun x => E x.1) (e := fun x => e x.1)
    (S := fun x => x.2) (fun x => hE x.1) (fun x => he x.1)
    (hn.comp tendsto_fst_exponentiallyLikely) h1 h2
    (tendstoWithGrowth_empirical_exponentiallyLikely (fun s => sq_nonneg s) hc hρ hn hM) κ hI hI'
    hIb
  have h4 := tendsto_exponentiallyLikely_prod (l := l) (n := n)
    (P := fun i => Measure.pi fun _ : Fin (M i) => ρ)
    (Q := fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (ℝ ∙ e i)ᗮ)
    (X := fun i (p : (Fin (M i) → ℝ) × (Fin (M i) → (ℝ ∙ e i)ᗮ)) => ENNReal.log
      (uniformSphereMeasure (E i) {u : sphere (0 : E i) 1 |
        (∀ k, κ ≤ ⟪p.1 k • e i + (p.2 k : E i), (u : E i)⟫) ∧ ⟪e i, (u : E i)⟫ ∈ I}) /
          (n i : EReal))
    (fun i => measurable_log_uniformSphereMeasure_rows (e i) (n i) (M i) κ hI.measurableSet) h3
  simp only [pi_rows_eq_map]
  exact tendsto_exponentiallyLikely_map
    (φ := fun i (p : (Fin (M i) → ℝ) × (Fin (M i) → (ℝ ∙ e i)ᗮ)) k => p.1 k • e i + (p.2 k : E i))
    (fun i => by fun_prop) (fun i => measurable_log_uniformSphereMeasure_hardConstraint (e i) (n i)
      (M i) κ hI.measurableSet) h4

/-- **Random rows, error probability that tends to zero.** The same limit as in
`tendsto_log_uniformSphereMeasure_exponentiallyLikely`, if only `S²` is integrable. -/
theorem tendsto_log_uniformSphereMeasure_asymptoticallyLikely
    (hE : ∀ i, Module.finrank ℝ (E i) = n i + 1) (he : ∀ i, ‖e i‖ = 1) (hn : Tendsto n l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / n i) l (𝓝 α)) (hα : α < 1)
    (hρ : Integrable (fun s => s ^ 2) ρ) (κ : ℝ) {I : Set ℝ} (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (hIb : Bornology.IsBounded I) :
    Tendsto (fun z : Σ i, Fin (M i) → E i =>
        ENNReal.log (uniformSphereMeasure (E z.1) {u : sphere (0 : E z.1) 1 |
          (∀ k, κ ≤ ⟪z.2 k, (u : E z.1)⟫) ∧ ⟪e z.1, (u : E z.1)⟫ ∈ I}) / (n z.1 : EReal))
      (asymptoticallyLikely l fun i => Measure.pi fun _ : Fin (M i) =>
        (ρ.prod (stdGaussian (ℝ ∙ e i)ᗮ)).map fun p => p.1 • e i + (p.2 : E i))
      (𝓝 (⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2))) := by
  obtain ⟨h1, h2⟩ := mass_and_moment hα hρ
  have h3 := tendsto_log_uniformSphereMeasure_hardConstraint_overlap
    (l := asymptoticallyLikely l fun i => Measure.pi fun _ : Fin (M i) => ρ)
    (n := fun x => n x.1) (M := fun x => M x.1) (E := fun x => E x.1) (e := fun x => e x.1)
    (S := fun x => x.2) (fun x => hE x.1) (fun x => he x.1)
    (hn.comp tendsto_fst_asymptoticallyLikely) h1 h2
    (tendstoWithGrowth_empirical_asymptoticallyLikely hρ hn hM) κ hI hI' hIb
  have h4 := tendsto_asymptoticallyLikely_prod hn (l := l) (n := n)
    (P := fun i => Measure.pi fun _ : Fin (M i) => ρ)
    (Q := fun i => Measure.pi fun _ : Fin (M i) => stdGaussian (ℝ ∙ e i)ᗮ)
    (X := fun i (p : (Fin (M i) → ℝ) × (Fin (M i) → (ℝ ∙ e i)ᗮ)) => ENNReal.log
      (uniformSphereMeasure (E i) {u : sphere (0 : E i) 1 |
        (∀ k, κ ≤ ⟪p.1 k • e i + (p.2 k : E i), (u : E i)⟫) ∧ ⟪e i, (u : E i)⟫ ∈ I}) /
          (n i : EReal))
    (fun i => measurable_log_uniformSphereMeasure_rows (e i) (n i) (M i) κ hI.measurableSet) h3
  simp only [pi_rows_eq_map]
  exact tendsto_asymptoticallyLikely_map
    (φ := fun i (p : (Fin (M i) → ℝ) × (Fin (M i) → (ℝ ∙ e i)ᗮ)) k => p.1 k • e i + (p.2 k : E i))
    (fun i => by fun_prop) (fun i => measurable_log_uniformSphereMeasure_hardConstraint (e i) (n i)
      (M i) κ hI.measurableSet) h4

/-! ### Overlaps with a finite rate -/

omit [IsProbabilityMeasure ρ] in
/-- **The overlaps with a finite rate.** The rate at `x` is finite if and only if `α 𝔼 (κ - x S -
√(1 - x²) Z)₊² < 1 - x²`, where `S` has the law `ρ` and `Z` is an independent standard Gaussian
variable. -/
theorem thresholdLawHardInf_overlap_ne_bot_iff [IsFiniteMeasure ρ]
    (hρ : Integrable (fun s => s ^ 2) ρ) (κ x : ℝ) :
    thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2) ≠ ⊥ ↔
      α * ∫ ω, max (κ - x * ω.1 - √(1 - x ^ 2) * ω.2) 0 ^ 2 ∂ρ.prod (gaussianReal 0 1) <
        1 - x ^ 2 := by
  have h2 : Integrable (fun s => s ^ 2) (α • ρ) := hρ.smul_measure_nnreal
  rw [thresholdLawHardInf_ne_bot_iff (integrable_sq_map_sub_mul h2 κ x).max_zero_sq]
  have hc : Continuous fun t : ℝ => ∫ z, max (t + √(1 - x ^ 2) * z) 0 ^ 2 ∂gaussianReal 0 1 :=
    continuous_integral_max_add_mul_sq.comp (Continuous.prodMk_left √(1 - x ^ 2))
  have hneg (t : ℝ) : ∫ z, max (t + √(1 - x ^ 2) * z) 0 ^ 2 ∂gaussianReal 0 1 =
      ∫ z, max (t - √(1 - x ^ 2) * z) 0 ^ 2 ∂gaussianReal 0 1 := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    conv_lhs => rw [← h]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [mul_neg, ← sub_eq_add_neg]
  have hS : MemLp (fun ω : ℝ × ℝ => ω.1) 2 (ρ.prod (gaussianReal 0 1)) :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 hρ).comp_fst _
  have hZ : MemLp (fun ω : ℝ × ℝ => ω.2) 2 (ρ.prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal 2).comp_snd _
  have hint : Integrable (fun ω : ℝ × ℝ => max (κ - x * ω.1 - √(1 - x ^ 2) * ω.2) 0 ^ 2)
      (ρ.prod (gaussianReal 0 1)) :=
    (((memLp_const κ).sub (hS.const_mul x)).sub
      (hZ.const_mul √(1 - x ^ 2))).pos_part.integrable_sq
  rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, integral_prod _ hint, hneg]

/-- The supremum of the rate over all overlaps is not `∞`. -/
private theorem biSup_rate_lt_top (hα : α < 1) (hρ : Integrable (fun s => s ^ 2) ρ) (κ : ℝ) :
    ⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2) < ⊤ := by
  obtain ⟨h1, h2⟩ := mass_and_moment hα hρ
  have hc : Continuous fun x : ℝ =>
      thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2) := by
    simpa only [Function.comp_def, one_pow] using
      (continuous_thresholdLawHardInf_overlap h1.le h2).comp
        (by fun_prop : Continuous fun x : ℝ => (κ, x, (1 : ℝ)))
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    hc.continuousOn
  exact (iSup₂_le fun y hy => hx hy).trans_lt (thresholdLawHardInf_lt_top _ _)

/-! ### A random solution -/

/-- The conditional probability of the overlaps in `I`, given the constraints, as a quotient. -/
private theorem cond_uniformSphereMeasure_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
    (he : ‖e‖ = 1) {M : ℕ} (g : Fin M → E) (κ : ℝ) (I : Set ℝ) :
    (uniformSphereMeasure E)[{u : sphere (0 : E) 1 | ⟪e, (u : E)⟫ ∈ I} |
        {u : sphere (0 : E) 1 | ∀ k, κ ≤ ⟪g k, (u : E)⟫}] =
      uniformSphereMeasure E {u : sphere (0 : E) 1 | (∀ k, κ ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ I} /
        uniformSphereMeasure E {u : sphere (0 : E) 1 |
          (∀ k, κ ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ Icc (-1) 1} := by
  have hm : MeasurableSet {u : sphere (0 : E) 1 | ∀ k, κ ≤ ⟪g k, (u : E)⟫} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (by fun_prop)
  have hall : {u : sphere (0 : E) 1 | (∀ k, κ ≤ ⟪g k, (u : E)⟫) ∧ ⟪e, (u : E)⟫ ∈ Icc (-1) 1} =
      {u : sphere (0 : E) 1 | ∀ k, κ ≤ ⟪g k, (u : E)⟫} := by
    refine Set.ext fun u => and_iff_left (abs_le.1 ?_)
    exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul, norm_eq_of_mem_sphere u])
  rw [cond_apply hm, hall, ENNReal.div_eq_inv_mul]
  rfl

/-- **The overlap of a random solution.** If the measure of the solutions with an overlap in `I`,
and the measure of all solutions, have the rates given by the suprema, along any filter, and the
second one is finite, then the conditional probability of `I` has the difference of the rates. -/
theorem tendsto_log_cond_uniformSphereMeasure {F : Filter (Σ i, Fin (M i) → E i)}
    (he : ∀ i, ‖e i‖ = 1) (hα : α < 1) (hρ : Integrable (fun s => s ^ 2) ρ) {κ : ℝ} {I : Set ℝ}
    (hbot : ⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
      (1 - x ^ 2) ≠ ⊥)
    (h : ∀ J : Set ℝ, (J = I ∨ J = Icc (-1) 1) → Tendsto (fun z : Σ i, Fin (M i) → E i =>
      ENNReal.log (uniformSphereMeasure (E z.1) {u : sphere (0 : E z.1) 1 |
        (∀ k, κ ≤ ⟪z.2 k, (u : E z.1)⟫) ∧ ⟪e z.1, (u : E z.1)⟫ ∈ J}) / (n z.1 : EReal)) F
      (𝓝 (⨆ x ∈ J, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2)))) :
    Tendsto (fun z : Σ i, Fin (M i) → E i => ENNReal.log
        ((uniformSphereMeasure (E z.1))[{u : sphere (0 : E z.1) 1 | ⟪e z.1, (u : E z.1)⟫ ∈ I} |
          {u : sphere (0 : E z.1) 1 | ∀ k, κ ≤ ⟪z.2 k, (u : E z.1)⟫}]) / (n z.1 : EReal)) F
      (𝓝 ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2)) -
        ⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
          (1 - x ^ 2))) := by
  have h2 := h _ (Or.inr rfl)
  rw [← EReal.coe_toReal (biSup_rate_lt_top hα hρ κ).ne hbot] at h2 ⊢
  refine (ENNReal.tendsto_log_div_div_natCast (h _ (Or.inl rfl)) h2).congr fun z => ?_
  rw [cond_uniformSphereMeasure_eq (he z.1)]

/-! ### Explicit constants -/

section Explicit

variable {E : ℕ → Type*} [∀ N, NormedAddCommGroup (E N)] [∀ N, InnerProductSpace ℝ (E N)]
  [∀ N, FiniteDimensional ℝ (E N)] [∀ N, MeasurableSpace (E N)] [∀ N, BorelSpace (E N)]
  {e : ∀ N, E N} {M : ℕ → ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {Q : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (Q N)] {r : ∀ N, Ω N → E N}

omit [∀ N, BorelSpace (E N)] in
/-- Limits for the rows give limits for data `Q` from which the rows are computed. -/
private theorem tendsto_exponentiallyLikely_data {Y : Type*} {G : Filter Y}
    (hr : ∀ N, Measurable (r N)) {ϖ : ∀ N, Measure (E N)} (hQ : ∀ N, (Q N).map (r N) = ϖ N)
    {X : (Σ N, Fin (M N) → E N) → Y}
    (h : Tendsto X (exponentiallyLikely atTop id fun N => Measure.pi fun _ : Fin (M N) => ϖ N) G) :
    Tendsto (fun z : Σ N, Fin (M N) → Ω N => X ⟨z.1, fun k => r z.1 (z.2 k)⟩)
      (exponentiallyLikely atTop id fun N => Measure.pi fun _ : Fin (M N) => Q N) G := by
  have h1 := tendsto_map_exponentiallyLikely (l := atTop) (n := id)
    (P := fun N => Measure.pi fun _ : Fin (M N) => Q N) (φ := fun N ω k => r N (ω k))
    fun N => (measurable_pi_iff.2 fun k => (hr N).comp (measurable_pi_apply k)).aemeasurable
  have h2 (N : ℕ) : (Measure.pi fun _ : Fin (M N) => Q N).map (fun ω k => r N (ω k)) =
      Measure.pi fun _ : Fin (M N) => ϖ N := by
    have : IsProbabilityMeasure ((Q N).map (r N)) :=
      (Measure.isProbabilityMeasure_map_iff (hr N).aemeasurable).2 inferInstance
    rw [Measure.pi_map_pi (f := fun _ => r N) fun _ => (hr N).aemeasurable, hQ N]
  simp only [h2] at h1
  exact h.comp h1

variable (hE : ∀ N, Module.finrank ℝ (E N) = N + 1) (he : ∀ N, ‖e N‖ = 1)
  (hM : Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 α)) (hα : α < 1) {c : ℝ} (hc : 0 < c)
  (hρ : Integrable (fun s => Real.exp (c * s ^ 2)) ρ) (hr : ∀ N, Measurable (r N))
  (hQ : ∀ N, (Q N).map (r N) =
    (ρ.prod (stdGaussian (ℝ ∙ e N)ᗮ)).map fun p => p.1 • e N + (p.2 : E N))
  {κ : ℝ} {I : Set ℝ} (hI : I.OrdConnected) (hI' : I.Nontrivial) (hI1 : I ⊆ Icc (-1) 1)

/-- A finite rate at one overlap gives a finite supremum. -/
private theorem coe_toReal_biSup_rate (hα : α < 1) (hρ : Integrable (fun s => s ^ 2) ρ)
    {J : Set ℝ} (hJ : J ⊆ Icc (-1) 1) {x₀ : ℝ} (hx₀ : x₀ ∈ J)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2 ∂ρ.prod (gaussianReal 0 1) <
      1 - x₀ ^ 2) :
    ((⨆ x ∈ J, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2)).toReal : EReal) =
      ⨆ x ∈ J, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2) := by
  refine EReal.coe_toReal ((biSup_mono hJ).trans_lt (biSup_rate_lt_top hα hρ κ)).ne fun hbot => ?_
  exact (thresholdLawHardInf_overlap_ne_bot_iff hρ κ x₀).2 h₀ (le_bot_iff.1
    ((le_iSup₂ (f := fun x _ => thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2))
      x₀ hx₀).trans hbot.le))

include hE he hM hα hc hρ hr hQ hI hI' hI1

/-- **The measure of the solutions, with explicit constants.** The dimension of `E N` is `N + 1`,
the number of the rows is `M N` with `M N / N → α < 1`, and the rows are computed from independent
data with the law `Q N`. Every row has the law of `S e + G`, where `S` has the law `ρ` with an
exponential moment of `S²`, and `G` is an independent standard Gaussian vector in the orthogonal
complement of `e`. Let `I ⊆ [-1, 1]` be an interval with more than one point that contains an
overlap `x₀` with a finite rate. Then for every `ε > 0` there is `K` such that for all `N`, outside
an event of probability `K exp (-N / K)`, the uniform measure of the solutions with an overlap in
`I` is between `exp (N (L - ε))` and `exp (N (L + ε))`, where `L` is the supremum of the rate over
`I`. -/
theorem exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2 ∂ρ.prod (gaussianReal 0 1) <
      1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp (N * ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
            (1 - x ^ 2)).toReal - ε)) ≤
          (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} ∧
        (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
            (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I} ≤
          Real.exp (N * ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
            (1 - x ^ 2)).toReal + ε)))} ≤ K * Real.exp (-N / K) := by
  have h := tendsto_exponentiallyLikely_data (M := M) hr hQ
    (tendsto_log_uniformSphereMeasure_exponentiallyLikely (n := id) hE he tendsto_id hM hα hc hρ κ
      hI hI' ((isBounded_Icc (-1) 1).subset hI1))
  rw [← coe_toReal_biSup_rate hα (integrable_sq_of_exp hc hρ) hI1 hx₀ h₀] at h
  exact exists_forall_measureReal_not_exp_le_toReal_le_exp (v := fun N (ω : Fin (M N) → Ω N) =>
    uniformSphereMeasure (E N) {u : sphere (0 : E N) 1 |
      (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I}) tendsto_id
    (fun N ω => measure_ne_top _ _) h hε

/-- **No solutions with the overlaps of an interval, with explicit constants.** In the setting of
`exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp`, let the rate be `-∞` at every overlap
in `I`. Then for every `B` there is `K` such that for all `N` the measure of the solutions with an
overlap in `I` is at most `exp (-N B)` outside an event of probability `K exp (-N / K)`. -/
theorem exists_measureReal_exp_lt_uniformSphereMeasure
    (h₀ : ∀ x ∈ I, 1 - x ^ 2 ≤ α * ∫ ω, max (κ - x * ω.1 - √(1 - x ^ 2) * ω.2) 0 ^ 2
      ∂ρ.prod (gaussianReal 0 1)) (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      Real.exp (-(N * B)) < (uniformSphereMeasure (E N)).real {u : sphere (0 : E N) 1 |
        (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I}} ≤ K * Real.exp (-N / K) := by
  have h := tendsto_exponentiallyLikely_data (M := M) hr hQ
    (tendsto_log_uniformSphereMeasure_exponentiallyLikely (n := id) hE he tendsto_id hM hα hc hρ κ
      hI hI' ((isBounded_Icc (-1) 1).subset hI1))
  have hbot : ⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2) = ⊥ :=
    le_bot_iff.1 (iSup₂_le fun x hx => (not_not.1 fun hne => (h₀ x hx).not_gt
      ((thresholdLawHardInf_overlap_ne_bot_iff (integrable_sq_of_exp hc hρ) κ x).1 hne)).le)
  rw [hbot] at h
  exact exists_forall_measureReal_exp_neg_lt_toReal (v := fun N (ω : Fin (M N) → Ω N) =>
    uniformSphereMeasure (E N) {u : sphere (0 : E N) 1 |
      (∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫) ∧ ⟪e N, (u : E N)⟫ ∈ I}) tendsto_id
    (fun N ω => measure_ne_top _ _) h B

/-- **The large deviation principle for the overlap of a random solution, with explicit constants.**
In the setting of `exists_measureReal_not_exp_le_uniformSphereMeasure_le_exp`, let `u` be a uniform
random point of the set of the solutions. The conditional probability of an overlap in `I` is
between `exp (N (L - ε))` and `exp (N (L + ε))`, where `L` is the supremum of the rate over `I`
minus the supremum of the rate over `[-1, 1]`. -/
theorem exists_measureReal_not_exp_le_cond_uniformSphereMeasure_le_exp {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (h₀ : α * ∫ ω, max (κ - x₀ * ω.1 - √(1 - x₀ ^ 2) * ω.2) 0 ^ 2 ∂ρ.prod (gaussianReal 0 1) <
      1 - x₀ ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, (Measure.pi fun _ : Fin (M N) => Q N).real {ω |
      ¬(Real.exp (N * ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
              (1 - x ^ 2)).toReal - (⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf
                ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2)).toReal - ε)) ≤
          ((uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
            {u : sphere (0 : E N) 1 | ∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫}]).toReal ∧
        ((uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
            {u : sphere (0 : E N) 1 | ∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫}]).toReal ≤
          Real.exp (N * ((⨆ x ∈ I, thresholdLawHardInf ((α • ρ).map fun s => κ - x * s)
              (1 - x ^ 2)).toReal - (⨆ x ∈ Icc (-1 : ℝ) 1, thresholdLawHardInf
                ((α • ρ).map fun s => κ - x * s) (1 - x ^ 2)).toReal + ε)))} ≤
      K * Real.exp (-N / K) := by
  have hρ2 := integrable_sq_of_exp hc hρ
  have hall := coe_toReal_biSup_rate hα hρ2 subset_rfl (hI1 hx₀) h₀
  have hlim : ∀ J : Set ℝ, (J = I ∨ J = Icc (-1) 1) → _ := fun J hJ =>
    tendsto_log_uniformSphereMeasure_exponentiallyLikely (n := id) (e := e) (I := J) hE he
      tendsto_id hM hα hc hρ κ (hJ.elim (fun h => h ▸ hI) fun h => h ▸ ordConnected_Icc)
      (hJ.elim (fun h => h ▸ hI') fun h => h ▸ ⟨-1, by norm_num, 1, by norm_num, by norm_num⟩)
      (hJ.elim (fun h => h ▸ (isBounded_Icc (-1) 1).subset hI1) fun h => h ▸ isBounded_Icc _ _)
  have h := tendsto_exponentiallyLikely_data (M := M) hr hQ
    (tendsto_log_cond_uniformSphereMeasure he hα hρ2 (hall ▸ EReal.coe_ne_bot _) hlim)
  rw [← hall, ← coe_toReal_biSup_rate hα hρ2 hI1 hx₀ h₀, ← EReal.coe_sub] at h
  exact exists_forall_measureReal_not_exp_le_toReal_le_exp (v := fun N (ω : Fin (M N) → Ω N) =>
    (uniformSphereMeasure (E N))[{u : sphere (0 : E N) 1 | ⟪e N, (u : E N)⟫ ∈ I} |
      {u : sphere (0 : E N) 1 | ∀ k, κ ≤ ⟪r N (ω k), (u : E N)⟫}]) tendsto_id
    (fun N ω => measure_ne_top _ _) h hε

end Explicit

end SpinGlasses
