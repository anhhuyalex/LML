/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanAbsoluteDeviation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyTerms
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedGibbsMeasures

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
* `ProbabilityTheory.exists_parameters_forall_ghirlandaGuerra_of_independent_terms`: a choice of the
  parameters such that every weak limit of the overlap arrays satisfies the Ghirlanda–Guerra
  identities.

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
      refine (integral_abs_sub_integral_le_sqrt_variance h3).trans (Real.sqrt_le_sqrt ?_)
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
  have e3 : √3 * (s i)⁻¹ + √(S i) / s i ^ 2 = (√3 * s i + √(S i)) / s i ^ 2 := by
    field_simp
  simp only [comp_apply]
  rw [e1, e2, e3, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hs.le]

/-- **The Ghirlanda–Guerra identities for energies with independent terms.** This is
`exists_parameters_forall_ghirlandaGuerra` for the random energies `h i a + ∑ k, g i k a (x k)` with
independent points `x k`, where `𝔼 exp |g i k a (x k)| ≤ C i k` for all configurations `a`, and for
the coefficients `2^{-(p + 1)} s i` of the perturbation. If `s i → ∞` and
`(∑ k, C i k) / (s i)⁴ → 0`, then there are parameters `x i` in `[1, 2]` such that `A i (x i)` is at
most the mean of `A i` plus `δ i → 0`, and such that every weak limit of the overlap arrays of the
Gibbs measures with the parameters `x i` satisfies the Ghirlanda–Guerra identities.

For the perceptron with `M = O(N)` patterns the sum of the `C i k` is of the order `N`, so `s = N^γ`
with `γ > 1/4` is allowed. The perturbation changes the mean free energy by a multiple of `s²`,
which is small compared with `N` if `γ < 1/2`. -/
theorem exists_parameters_forall_ghirlandaGuerra_of_independent_terms
    (hg : ∀ i k a, Measurable (g i k a))
    (hgi : ∀ i k a, Integrable (fun t => Real.exp |g i k a t|) (μ i k)) {C : ∀ i, κ i → ℝ}
    (hC : ∀ i k a, ∫ t, Real.exp |g i k a t| ∂μ i k ≤ C i k) (h : ∀ i, α i → ℝ) {s : ι → ℝ}
    (hs0 : ∀ i, 0 < s i) (hst : Tendsto s l atTop)
    (hCs : Tendsto (fun i => (∑ k, C i k) / s i ^ 4) l (𝓝 0))
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1)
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
        GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have := fun i => Fintype.ofFinite (α i)
  have hc1 : ∀ i a p, c i a p ⬝ᵥ c i a p = 1 := fun i a p => by rw [hc, hK, one_pow]
  have hb : ∀ i, Summable fun p => s i * (1 / 2 : ℝ) ^ (p + 1) := fun i =>
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  have hroot := tendsto_root_independent_terms hs0 hst hCs
  refine exists_parameters_forall_ghirlandaGuerra
    (H := fun i (ω : ∀ k, X i k) a => h i a + ∑ k, g i k a (ω k))
    (b := fun i p => s i * (1 / 2) ^ (p + 1))
    (v := fun i => √(3 ^ 2 * (s i ^ 2 / 3)) + √(∑ k, C i k))
    (fun i a => measurable_const.add (Finset.measurable_fun_sum _ fun k _ =>
      (hg i k a).comp (measurable_pi_apply k))) (fun i => ?_) hb
    (fun i p => mul_pos (hs0 i) (by positivity)) hc hK hG (fun _ _ _ => rfl) (fun i y hy => ?_)
    (fun p => hst.atTop_mul_const (by positivity)) (fun p => ?_) hA hm hM
  · exact integrable_log_sum_exp fun a => (integrable_const _).add (integrable_finsetSum _
      fun k _ => (memLp_two_comp_eval_of_integrable_exp_abs (hg i) (hgi i) k a).integrable
        one_le_two)
  · have := integral_abs_log_sum_exp_independent_terms_perturbation_sub_le (hg i) (hgi i) (hC i)
      (h i) (hb i) (fun p => mul_nonneg (hs0 i).le (by positivity)) (hc1 i) (y := y) (K := 3)
      (fun p => abs_le.2 ⟨by linarith [(hy p).1], (hy p).2⟩) fun _ => rfl
    rwa [(hasSum_sq_mul_half_pow_succ (s i)).tsum_eq] at this
  · simpa only [div_mul_eq_div_div, zero_div] using hroot.div_const ((1 / 2 : ℝ) ^ (p + 1))

/-- **Uniform good parameter sets for energies with independent terms** (OpenAI Lemma 6.1,
independent-terms form). Under the same assumptions as
`exists_parameters_forall_ghirlandaGuerra_of_independent_terms`, there exist measurable sets
`S i ⊆ [1, 2]^ℕ` with product uniform measure tending to `1` such that for *every* sequence `x i`
eventually lying in `S i`, every weak limit of the overlap arrays satisfies the Ghirlanda–Guerra
identities. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_of_independent_terms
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

end ProbabilityTheory
