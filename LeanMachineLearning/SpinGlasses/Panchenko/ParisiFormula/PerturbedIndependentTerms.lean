/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MeanAbsoluteDeviation
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedGibbsMeasures
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import TauCeti.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbationFamily
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeriesLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The Ghirlanda–Guerra identities for energies with independent terms

The perturbation of Panchenko's Section 3.2 gives the Ghirlanda–Guerra identities for every random
energy on a finite set whose free energy is concentrated. For a Gaussian energy the concentration is
the Gaussian Poincaré inequality. Here the energy is a sum `h σ + ∑ a, g a σ (x a)`, where the `x a`
are independent random points. No Gaussian law and no smoothness of `g` is used. The energy of the
Ising perceptron with a measurable activation function has this form; the `x a` are the patterns.

## Main results

* `ProbabilityTheory.integral_abs_log_sum_exp_independent_terms_perturbation_sub_le`: the mean
  absolute deviation of the free energy of such an energy with the perturbation.
* `ProbabilityTheory.exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms`: sets of
  parameters of almost full measure such that every weak limit of the overlap arrays is a
  Ghirlanda–Guerra overlap law (OpenAI, Lemma 6.1).
* `ProbabilityTheory.exists_parameters_forall_ghirlandaGuerra_of_independent_terms`: a choice of the
  parameters such that every weak limit of the overlap arrays is a Ghirlanda–Guerra overlap law.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 4.
-/

@[expose] public section

open MeasureTheory Finset Function Filter Topology
open scoped Matrix

namespace ProbabilityTheory

section Concentration

variable {α : Type*} [Fintype α] [Nonempty α] {κ : Type*} [Fintype κ] {X : κ → Type*}
  [∀ k, MeasurableSpace (X k)] {μ : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (μ k)]
  {g : ∀ k, α → X k → ℝ} {τ : Type*} [Countable τ] {ρ : τ → Type*} [∀ p, Fintype (ρ p)]
  {c : α → ∀ p, ρ p → ℝ} {b : τ → ℝ}

/-- **The free energy of independent energy terms and the perturbation is concentrated.** Let the
points `x k` be independent with `𝔼 exp |g k a (x k)| ≤ C k` for all configurations `a`, and let the
parameters of the perturbation be in `[-K, K]`. Then the free energy `φ` satisfies
`𝔼|φ - 𝔼 φ| ≤ √(K² ∑ b²) + √(∑ C)`. -/
theorem integral_abs_log_sum_exp_independent_terms_perturbation_sub_le
    (hg : ∀ k a, Measurable (g k a))
    (hgi : ∀ k a, Integrable (fun t => Real.exp |g k a t|) (μ k)) {C : κ → ℝ}
    (hC : ∀ k a, ∫ t, Real.exp |g k a t| ∂μ k ≤ C k) (h : α → ℝ) (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1) {y : τ → ℝ} {K : ℝ}
    (hy : ∀ p, |y p| ≤ K) {φ : ((∀ k, X k) × ∀ p, ρ p → ℝ) → ℝ}
    (hφ : ∀ ω, φ ω = Real.log (∑ a, Real.exp
      (h a + ∑ k, g k a (ω.1 k) + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q))) :
    ∫ ω, |φ ω - ∫ ω', φ ω' ∂((Measure.pi μ).prod gaussianField[ρ])|
        ∂((Measure.pi μ).prod gaussianField[ρ]) ≤ √(K ^ 2 * ∑' p, b p ^ 2) + √(∑ k, C k) := by
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc hy
  have hH : ∀ a, MemLp (fun x : ∀ k, X k => h a + ∑ k, g k a (x k)) 2 (Measure.pi μ) := fun a =>
    (memLp_const _).add
      (memLp_finsetSum _ fun k _ => memLp_two_comp_eval_of_integrable_exp_abs hg hgi k a)
  have hφi : Integrable φ ((Measure.pi μ).prod gaussianField[ρ]) := by
    simp only [funext hφ]
    exact integrable_log_sum_exp fun a => (((hH a).integrable one_le_two).comp_fst _).add
      (((hasGaussianLaw_tsum_dotProduct hs).eval a).integrable.comp_snd _)
  refine (integral_abs_sub_integral_prod_le_add hφi).trans (add_le_add ?_ ?_)
  -- the deviation in the Gaussian variables, for fixed points
  · have h1 : ∀ x : ∀ k, X k, ∫ ω, |φ (x, ω) - ∫ ω', φ (x, ω') ∂gaussianField[ρ]|
        ∂gaussianField[ρ] ≤ √(K ^ 2 * ∑' p, b p ^ 2) := fun x => by
      have := integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw
        (hasGaussianLaw_tsum_dotProduct hs) (v := K ^ 2 * ∑' p, b p ^ 2) (fun a => by
          simp only [sq (∑' q, _)]
          rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs a) (hs a)]
          exact tsum_smul_dotProduct_self_le hb hc hy a) fun a => h a + ∑ k, g k a (x k)
      simpa only [hφ, add_comm (∑' q, _)] using this
    simpa using integral_mono_of_nonneg (μ := Measure.pi μ)
      (ae_of_all _ fun x => integral_nonneg fun _ => abs_nonneg _) (integrable_const _)
      (ae_of_all _ h1)
  -- the deviation in the points, for fixed Gaussian variables
  · have h2 : ∀ ω : ∀ p, ρ p → ℝ, ∫ x, |φ (x, ω) - ∫ x', φ (x', ω) ∂Measure.pi μ| ∂Measure.pi μ ≤
        √(∑ k, C k) := fun ω => by
      obtain ⟨h3, h4⟩ := integral_sq_log_sum_exp_sub_le hg hgi hC
        (fun a => h a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω q) (φ := fun x => φ (x, ω)) fun x => by
          simp only [hφ, add_right_comm]
      refine (TauCeti.integral_abs_sub_integral_le_sqrt_variance h3).trans (Real.sqrt_le_sqrt ?_)
      rwa [variance_eq_integral h3.aestronglyMeasurable.aemeasurable]
    simpa using integral_mono_of_nonneg (μ := gaussianField[ρ])
      (ae_of_all _ fun ω => integral_nonneg fun _ => abs_nonneg _) (integrable_const _)
      (ae_of_all _ h2)

end Concentration

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] {X : ∀ i, κ i → Type*} [∀ i k, MeasurableSpace (X i k)]
  {μ : ∀ i k, Measure (X i k)} [∀ i k, IsProbabilityMeasure (μ i k)]
  {g : ∀ i k, α i → X i k → ℝ} {ρ : ι → ℕ → Type*} [∀ i p, Fintype (ρ i p)]
  {c : ∀ i, α i → ∀ p, ρ i p → ℝ} {K : ∀ i, α i → α i → ℝ}

/-- Shared concentration-rate bound for independent energy terms with perturbation weights
`s i * (1 / 2) ^ (p + 1)`. -/
private theorem tendsto_root_independent_terms {S : ι → ℝ} {s : ι → ℝ}
    (hs0 : ∀ i, 0 < s i) (hst : Tendsto s l atTop)
    (hSs : Tendsto (fun i => S i / s i ^ 4) l (𝓝 0)) :
    Tendsto (fun i => √(√(3 ^ 2 * (s i ^ 2 / 3)) + √(S i)) / s i) l (𝓝 0) := by
  have h1 := (((tendsto_inv_atTop_zero.comp hst).const_mul (√3)).add hSs.sqrt).sqrt
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h1
  refine h1.congr fun i => ?_
  have hs := hs0 i
  have e1 : √(3 ^ 2 * (s i ^ 2 / 3)) = √3 * s i := by
    rw [show (3 : ℝ) ^ 2 * (s i ^ 2 / 3) = 3 * s i ^ 2 by ring, Real.sqrt_mul zero_le_three,
      Real.sqrt_sq hs.le]
  have e2 : √(S i / s i ^ 4) = √(S i) / s i ^ 2 := by
    rw [show s i ^ 4 = (s i ^ 2) ^ 2 by ring, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _)]
  have e3 : √3 * (s i)⁻¹ + √(S i / s i ^ 4) = (√3 * s i + √(S i)) / s i ^ 2 := by
    rw [e2]
    field_simp
  simp only [comp_apply]
  rw [e1, e3, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hs.le]

/-- `exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms` if the bounds hold for all
indices, and with the identities only. -/
private theorem exists_good_parameters_of_forall
    (hg : ∀ i k a, Measurable (g i k a))
    (hgi : ∀ i k a, Integrable (fun t => Real.exp |g i k a t|) (μ i k)) {C : ∀ i, κ i → ℝ}
    (hC : ∀ i k a, ∫ t, Real.exp |g i k a t| ∂μ i k ≤ C i k) (h : ∀ i, α i → ℝ) {s : ι → ℝ}
    (hs0 : ∀ i, 0 < s i) (hst : Tendsto s l atTop)
    (hCs : Tendsto (fun i => (∑ k, C i k) / s i ^ 4) l (𝓝 0))
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → ((∀ k, X i k) × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a => h i a + ∑ k, g i k a (ω.1 k) +
      ∑' q, ((s i * (1 / 2) ^ (q + 1) * y q) • c i a q) ⬝ᵥ ω.2 q) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (x : ι → ℕ → ℝ), (∀ᶠ i in l, x i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = (((Measure.pi (μ i)).prod gaussianField[ρ i]).bind fun ω =>
            Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
          GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have := fun i => Fintype.ofFinite (α i)
  have hc1 : ∀ i a p, c i a p ⬝ᵥ c i a p = 1 := fun i a p => by rw [hc, hK, one_pow]
  have hb : ∀ i, Summable fun p => s i * (1 / 2 : ℝ) ^ (p + 1) := fun i =>
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  have hroot := tendsto_root_independent_terms hs0 hst hCs
  refine exists_good_parameters_forall_ghirlandaGuerra
    (H := fun i (ω : ∀ k, X i k) a => h i a + ∑ k, g i k a (ω k))
    (b := fun i p => s i * (1 / 2) ^ (p + 1))
    (v := fun i => √(3 ^ 2 * (s i ^ 2 / 3)) + √(∑ k, C i k))
    (fun i a => measurable_const.add (Finset.measurable_fun_sum _ fun k _ =>
      (hg i k a).comp (measurable_pi_apply k))) (fun i => ?_) hb
    (fun i p => mul_pos (hs0 i) (by positivity)) hc hK hG (fun _ _ _ => rfl) (fun i y hy => ?_)
    (fun p => hst.atTop_mul_const (by positivity)) (fun p => ?_)
  · exact integrable_log_sum_exp fun a => (integrable_const _).add (integrable_finsetSum _
      fun k _ => (memLp_two_comp_eval_of_integrable_exp_abs (hg i) (hgi i) k a).integrable
        one_le_two)
  · have := integral_abs_log_sum_exp_independent_terms_perturbation_sub_le (hg i) (hgi i) (hC i)
      (h i) (hb i) (fun p => mul_nonneg (hs0 i).le (by positivity)) (hc1 i) (y := y) (K := 3)
      (fun p => abs_le.2 ⟨by linarith [(hy p).1], (hy p).2⟩) fun _ => rfl
    rwa [(hasSum_sq_mul_half_pow_succ (s i)).tsum_eq] at this
  · simpa only [div_mul_eq_div_div, zero_div] using hroot.div_const ((1 / 2 : ℝ) ^ (p + 1))

/-- The law of the overlap array of an energy with independent terms and the perturbation is
invariant under permutations and carried by the positive semidefinite arrays with unit diagonal. -/
private theorem gram_array_of_independent_terms {i : ι} (hg : ∀ k a, Measurable (g i k a))
    (h : α i → ℝ) {b : ℕ → ℝ} (hc : ∀ a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1))
    (hK : ∀ a, K i a a = 1) {G : ((∀ k, X i k) × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ ω, G ω = Measure.count.tilted fun a => h a + ∑ k, g i k a (ω.1 k) +
      ∑' q, (b q • c i a q) ⬝ᵥ ω.2 q) {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = (((Measure.pi (μ i)).prod gaussianField[ρ i]).bind fun ω =>
      Measure.infinitePi fun _ : ℕ => G ω).map fun σ k k' => K i (σ k) (σ k')) :
    (∀ᵐ R ∂Λ, (Matrix.of R).PosSemidef ∧ ∀ k, R k k = 1) ∧ ∀ e : ℕ → ℕ, Injective e →
      Λ.map (fun R k k' => R (e k) (e k')) = Λ := by
  have hGm : Measurable G := by
    rw [funext hG]
    exact measurable_count_tilted _ fun a => (measurable_const.add
      (Finset.measurable_fun_sum _ fun k _ => (hg k a).comp (by fun_prop))).add
        ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hGp (ω) : IsProbabilityMeasure (G ω) := hG ω ▸ isProbabilityMeasure_tilted .of_finite
  have hpsd : (Matrix.of (K i)).PosSemidef := by
    simpa [hc] using Matrix.posSemidef_of_const_mul_dotProduct (fun a => c i a 0) zero_le_one
  exact (annealed_gram_array hGm (measurable_of_finite _) hpsd (measurableSet_singleton 1) hK hΛ).2

/-- **Uniform good parameter sets for energies with independent terms** (OpenAI Lemma 6.1,
independent-terms form). This is `exists_good_parameters_forall_ghirlandaGuerra` for the random
energies `h i a + ∑ k, g i k a (x k)` with independent points `x k`, where
`𝔼 exp |g i k a (x k)| ≤ C i k` for all configurations `a`, and for the coefficients
`2^{-(p + 1)} s i` of the perturbation. The points `x k` are in any probability spaces. If
`s i → ∞` and `(∑ k, C i k) / (s i)⁴ → 0`, there exist measurable sets `S i ⊆ [1, 2]^ℕ` with product
uniform measure tending to `1` such that for *every* sequence `x i` eventually lying in `S i`, every
weak limit of the overlap arrays is a Ghirlanda–Guerra overlap law. The bounds and the unit
diagonal of `K i` are needed only for the indices `i` in a set of the filter. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms
    (hg : ∀ i k a, Measurable (g i k a))
    (hgi : ∀ᶠ i in l, ∀ k a, Integrable (fun t => Real.exp |g i k a t|) (μ i k)) {C : ∀ i, κ i → ℝ}
    (hC : ∀ᶠ i in l, ∀ k a, ∫ t, Real.exp |g i k a t| ∂μ i k ≤ C i k) (h : ∀ i, α i → ℝ) {s : ι → ℝ}
    (hst : Tendsto s l atTop) (hCs : Tendsto (fun i => (∑ k, C i k) / s i ^ 4) l (𝓝 0))
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ᶠ i in l, ∀ a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → ((∀ k, X i k) × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a => h i a + ∑ k, g i k a (ω.1 k) +
      ∑' q, ((s i * (1 / 2) ^ (q + 1) * y q) • c i a q) ⬝ᵥ ω.2 q) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (x : ι → ℕ → ℝ), (∀ᶠ i in l, x i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = (((Measure.pi (μ i)).prod gaussianField[ρ i]).bind fun ω =>
            Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
          IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  classical
  -- the indices for which all bounds hold; they are eventually all indices
  let p (i : ι) : Prop := ((∀ k a, Integrable (fun t => Real.exp |g i k a t|) (μ i k)) ∧
    ∀ k a, ∫ t, Real.exp |g i k a t| ∂μ i k ≤ C i k) ∧ 0 < s i ∧ ∀ a, K i a a = 1
  have hev : {i | p i} ∈ l := (hgi.and hC).and ((hst.eventually_gt_atTop 0).and hK)
  have hco : Tendsto ((↑) : {i // p i} → ι) (comap (↑) l) l := tendsto_comap
  obtain ⟨S, hS, hbox, hS1, hGG⟩ := exists_good_parameters_of_forall (ι := {i // p i})
    (g := fun i => g i) (K := fun i => K i) (fun i => hg i) (fun i => i.property.1.1)
    (fun i => i.property.1.2) (fun i => h i) (fun i => i.property.2.1) (hst.comp hco) (hCs.comp hco)
    (fun i => hc i)
    (fun i => i.property.2.2) (G := fun i => G i) fun i => hG i
  refine ⟨fun i => if h : p i then S ⟨i, h⟩ else Set.univ.pi fun _ => Set.Icc 1 2,
    fun i => ?_, fun i y hy q => ?_, ?_, fun y hy {l' _ Λ Λ'} hl hlim hΛ => ?_⟩
  · dsimp only
    split_ifs with h
    · exact hS _
    · exact .univ_pi fun _ => measurableSet_Icc
  · dsimp only at hy
    split_ifs at hy with h
    · exact hbox _ y hy q
    · exact hy q (Set.mem_univ q)
  · refine tendsto_def.2 fun A hA => ?_
    obtain ⟨B, hB, hBA⟩ := mem_comap.1 (hS1 hA)
    filter_upwards [hB, hev] with i hi h
    simpa only [Set.mem_preimage, dite_eq_left h] using hBA (show (⟨i, h⟩ : {i // p i}) ∈ _ from hi)
  · have : (comap ((↑) : {i // p i} → ι) l').NeBot :=
      comap_coe_neBot_of_le_principal (le_principal_iff.2 (hl hev))
    refine (hGG (fun i => y i) ?_ (comap_mono hl) (hlim.comp tendsto_comap) fun i =>
      hΛ i).isGhirlandaGuerraOverlapLaw_of_tendsto hlim ?_
    · filter_upwards [hco.eventually hy] with i hi
      simpa only [dite_eq_left i.property] using hi
    · exact (hK.filter_mono hl).mono fun i hi => (gram_array_of_independent_terms (hg i) (h i)
        (hc i) hi (hG i (y i)) (hΛ i)).imp_right fun h e _ => h e e.injective

/-- **The Ghirlanda–Guerra identities for energies with independent terms.** Under the assumptions
of `exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms` there are parameters `x i`
in `[1, 2]` such that `A i (x i)` is at most the mean of `A i` plus `δ i → 0`, and such that every
weak limit of the overlap arrays of the Gibbs measures with the parameters `x i` is a
Ghirlanda–Guerra overlap law. The parameters are chosen in the good sets, by
`exists_eventually_mem_of_tendsto_measureReal_one`.

For the perceptron with `M = O(N)` patterns the sum of the `C i k` is of the order `N`, so `s = N^γ`
with `γ > 1/4` is allowed. The perturbation changes the mean free energy by a multiple of `s²`,
which is small compared with `N` if `γ < 1/2`. -/
theorem exists_parameters_forall_ghirlandaGuerra_of_independent_terms
    (hg : ∀ i k a, Measurable (g i k a))
    (hgi : ∀ᶠ i in l, ∀ k a, Integrable (fun t => Real.exp |g i k a t|) (μ i k)) {C : ∀ i, κ i → ℝ}
    (hC : ∀ᶠ i in l, ∀ k a, ∫ t, Real.exp |g i k a t| ∂μ i k ≤ C i k) (h : ∀ i, α i → ℝ) {s : ι → ℝ}
    (hst : Tendsto s l atTop) (hCs : Tendsto (fun i => (∑ k, C i k) / s i ^ 4) l (𝓝 0))
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ᶠ i in l, ∀ a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → ((∀ k, X i k) × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a => h i a + ∑ k, g i k a (ω.1 k) +
      ∑' q, ((s i * (1 / 2) ^ (q + 1) * y q) • c i a q) ⬝ᵥ ω.2 q)
    {A : ι → (ℕ → ℝ) → ℝ}
    (hA : ∀ i, Integrable (A i) uniformParameters[ℕ]) {m M : ℝ}
    (hm : ∀ i, ∀ᵐ y ∂uniformParameters[ℕ], m ≤ A i y)
    (hM : ∀ i, ∫ y, A i y ∂uniformParameters[ℕ] ≤ M) :
    ∃ (x : ι → ℕ → ℝ) (δ : ι → ℝ), Tendsto δ l (𝓝 0) ∧
      (∀ i, (∀ p, x i p ∈ Set.Icc 1 2) ∧
        A i (x i) ≤ (∫ y, A i y ∂uniformParameters[ℕ]) + δ i) ∧
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
        (∀ i, (Λ i).toMeasure = (((Measure.pi (μ i)).prod gaussianField[ρ i]).bind fun ω =>
          Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
        IsGhirlandaGuerraOverlapLaw 1 (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨S, hSm, -, hSlim, hGG⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms hg hgi hC h hst hCs hc hK hG
  obtain ⟨x, δ, hδ, hx, hxS⟩ := exists_eventually_mem_of_tendsto_measureReal_one hA hm hM hSm hSlim
    (p := fun _ y => ∀ p, y p ∈ Set.Icc 1 2) fun i =>
      Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
  exact ⟨x, δ, hδ, hx, fun {l' _ Λ Λ'} hl hΛ' hΛ => hGG x hxS hl hΛ' hΛ⟩

end ProbabilityTheory
