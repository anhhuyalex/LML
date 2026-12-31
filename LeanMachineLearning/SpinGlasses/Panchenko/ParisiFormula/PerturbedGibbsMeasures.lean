/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbationFamily
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Perturbed Gibbs measures whose limits satisfy the Ghirlanda–Guerra identities

The Ghirlanda–Guerra identities hold on average over the parameters of the perturbation
(`ProbabilityTheory.integral_abs_perturbation_defect_le`). Here the parameters are chosen, one
sequence for every system in a family. The same choice works for all the identities at once, and it
makes a given functional `A` of the parameters almost as small as its mean (Panchenko, Lemma 3.3).
In the proof of the Parisi formula, `A` is the functional of the Aizenman–Sims–Starr scheme. With
`A` equal to minus a probability one obtains Talagrand's positivity principle
(`PositivityPrinciple.lean`).

## Main declarations

* `ProbabilityTheory.exists_parameters_forall_ghirlandaGuerra`: the general statement, for random
  energies with a concentrated free energy.
* `ProbabilityTheory.exists_good_parameters_forall_ghirlandaGuerra`: sets of good parameters whose
  probability tends to `1`.
* `ProbabilityTheory.exists_good_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw`: these sets
  for a Gaussian field plus a deterministic function.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 3.6.
-/

@[expose] public section

open MeasureTheory Finset Function Filter Topology
open scoped Matrix

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {Ω₀ : ι → Type*} [∀ i, MeasurableSpace (Ω₀ i)] {P₀ : ∀ i, Measure (Ω₀ i)}
  [∀ i, IsProbabilityMeasure (P₀ i)] {ρ : ι → ℕ → Type*} [∀ i p, Fintype (ρ i p)]
  {c : ∀ i, α i → ∀ p, ρ i p → ℝ} {b : ι → ℕ → ℝ} {H : ∀ i, Ω₀ i → α i → ℝ}
  {K : ∀ i, α i → α i → ℝ} {v : ι → ℝ}

omit [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)]
  [∀ i, MeasurableSingletonClass (α i)] in
/-- Let `b i → ∞` and `√(v i) / b i → 0`. If the mean of `|D i|` is at most `15 (1 + √(v i)) / b i`
as soon as `1 + √(v i) ≤ b i`, then it converges to `0`. -/
private lemma tendsto_integral_abs_of_le_mul_div {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {D : ι → Y → ℝ} {b : ι → ℝ} (hb : Tendsto b l atTop)
    (hvb : Tendsto (fun i => √(v i) / b i) l (𝓝 0))
    (h : ∀ᶠ i in l, 1 + √(v i) ≤ b i → ∫ y, |D i y| ∂ν ≤ 15 * (1 + √(v i)) / b i) :
    Tendsto (fun i => ∫ y, |D i y| ∂ν) l (𝓝 0) := by
  have hlim : Tendsto (fun i => (1 + √(v i)) / b i) l (𝓝 0) := by
    simpa only [add_div, add_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb).add hvb
  refine squeeze_zero' (.of_forall fun i => integral_nonneg fun _ => abs_nonneg _) ?_
    (by simpa only [mul_div_assoc, mul_zero] using hlim.const_mul 15)
  filter_upwards [hlim.eventually_le_const one_pos, hb.eventually_gt_atTop 0, h] with i hi hbi h
  exact (h ((div_le_one hbi).1 hi)).trans_eq (mul_div_assoc _ _ _)

/-- Common defect family, measurability, integrability, mean convergence, and Ghirlanda–Guerra
implication for perturbed Gibbs measures. -/
private theorem perturbation_defect_ghirlandaGuerra
    (hH : ∀ i a, Measurable fun ω => H i ω a)
    (hZ : ∀ i, Integrable (fun ω => Real.log (∑ a, Real.exp (H i ω a))) (P₀ i))
    (hb : ∀ i, Summable (b i)) (hb0 : ∀ i p, 0 < b i p)
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a =>
      H i ω.1 a + ∑' q, ((b i q * y q) • c i a q) ⬝ᵥ ω.2 q)
    {φ : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → ℝ} (hφ : ∀ i y ω, φ i y ω =
      Real.log (∑ a, Real.exp (H i ω.1 a + ∑' q, ((b i q * y q) • c i a q) ⬝ᵥ ω.2 q)))
    (hv : ∀ i, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Set.Icc 0 3) →
      ∫ ω, |φ i y ω - ∫ ω', φ i y ω' ∂((P₀ i).prod gaussianField[ρ i])|
        ∂((P₀ i).prod gaussianField[ρ i]) ≤ v i)
    (hbt : ∀ p, Tendsto (fun i => b i p) l atTop)
    (hvb : ∀ p, Tendsto (fun i => √(v i) / b i p) l (𝓝 0)) :
    ∃ (J : Type) (_ : Countable J) (D : J → ι → (ℕ → ℝ) → ℝ),
      (∀ j i, Measurable (D j i)) ∧
      (∀ j i, Integrable (D j i) uniformParameters[ℕ]) ∧
      (∀ j, Tendsto (fun i => ∫ y, |D j i y| ∂uniformParameters[ℕ]) l (𝓝 0)) ∧
      ∀ (x : ι → ℕ → ℝ), (∀ j, Tendsto (fun i => D j i (x i)) l (𝓝 0)) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = (((P₀ i).prod gaussianField[ρ i]).bind fun ω =>
            Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
          GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have hGp : ∀ i y ω, IsProbabilityMeasure (G i y ω) := fun i y ω =>
    hG i y ω ▸ isProbabilityMeasure_tilted .of_finite
  have hc1 : ∀ i a p, c i a p ⬝ᵥ c i a p = 1 := fun i a p => by rw [hc, hK, one_pow]
  have hKle : ∀ i a a', |K i a a'| ≤ 1 := fun i =>
    Matrix.abs_le_one_of_dotProduct_eq (c := fun a => c i a 0) (fun a a' => by simp [hc]) (hK i)
  let J := Σ n : ℕ, Fin n × ({p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) × ℕ
  let Φ : ∀ (j : J) (i : ι), (Fin j.1 → α i) → ℝ := fun j i σ =>
    ∏ q, K i (σ q.val.1) (σ q.val.2) ^ j.2.2.1 q
  have hΦ : ∀ j i σ, |Φ j i σ| ≤ 1 := fun j i σ =>
    abs_prod_pow_le_one _ (fun _ _ => hKle i _ _) _
  let D : J → ∀ i : ι, (ℕ → ℝ) → ℝ := fun j i y =>
    (∫ ω, ∫ σ, Φ j i (fun r => σ (some r)) *
        (∑ r ∈ univ.erase j.2.1, c i (σ (some j.2.1)) j.2.2.2 ⬝ᵥ c i (σ (some r)) j.2.2.2 -
          Fintype.card (Fin j.1) * (c i (σ (some j.2.1)) j.2.2.2 ⬝ᵥ c i (σ none) j.2.2.2))
            ∂(Measure.pi fun _ : Option (Fin j.1) => G i y ω) ∂((P₀ i).prod gaussianField[ρ i])) +
      (∫ ω, ∫ σ, Φ j i σ ∂(Measure.pi fun _ : Fin j.1 => G i y ω)
        ∂((P₀ i).prod gaussianField[ρ i])) *
      ∫ ω, ∫ σ, c i (σ 0) j.2.2.2 ⬝ᵥ c i (σ 1) j.2.2.2 ∂(Measure.pi fun _ : Fin 2 => G i y ω)
        ∂((P₀ i).prod gaussianField[ρ i])
  have hDm : ∀ j i, Measurable (D j i) := fun j i => by
    have hHa : ∀ a, AEMeasurable (fun ω => H i ω a) (P₀ i) := fun a => (hH i a).aemeasurable
    exact (measurable_integral_gibbs_perturbation hHa (hG i) _).add
      ((measurable_integral_gibbs_perturbation hHa (hG i) _).mul
        (measurable_integral_gibbs_perturbation hHa (hG i) _))
  have hDi : ∀ j i, Integrable (D j i) uniformParameters[ℕ] := fun j i =>
    integrable_perturbation_defect (fun a => (hH i a).aemeasurable) (hG i) _ _ _ _
  have hlim : ∀ j, Tendsto (fun i => ∫ y, |D j i y| ∂uniformParameters[ℕ]) l (𝓝 0) := fun j =>
    tendsto_integral_abs_of_le_mul_div (hbt j.2.2.2) (hvb j.2.2.2) (.of_forall fun i hi =>
      integral_abs_perturbation_defect_le (hH i) (hZ i) (hb i) (hb0 i) (hc1 i) (hG i) (hφ i)
        (hv i) hi j.2.1 (hΦ j i) fun _ => rfl)
  refine ⟨J, inferInstance, D, hDm, hDi, hlim, fun x hDx {l' _ Λ Λ'} hl hΛ' hΛ => ?_⟩
  have hGm : ∀ i y, Measurable (G i y) := fun i y => by
    simp only [funext (hG i y)]
    exact measurable_count_tilted _ fun a => ((hH i a).comp measurable_fst).add
      ((measurable_tsum_dotProduct _).comp measurable_snd)
  refine ghirlandaGuerra_of_tendsto hΛ' (K := 1) (.of_forall fun i k k' _ => ?_)
    fun n j m p hp => ?_
  · rw [hΛ]
    exact (ae_map_iff (measurable_array_of_uncurry (measurable_of_finite _)).aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)).2 (ae_of_all _ fun σ => hKle i _ _)
  · refine (neg_zero (G := ℝ) ▸ ((hDx ⟨n, j, m, p - 1⟩).mono_left hl).neg).congr fun i => ?_
    have e := integral_pi_ghirlandaGuerra_defect_eq (hGm i (x i))
      (measurable_of_finite (uncurry (K i))) (hΛ i) j
      (f := fun R => ∏ q, R q ^ m q) (ψ := fun r => r ^ p) (by fun_prop) (by fun_prop) (C := 1)
      (D := 1) (hΦ ⟨n, j, m, p⟩ i) fun a a' => by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hKle i _ _)
    simp only [D, Φ, hc, Nat.sub_add_cancel hp, Fintype.card_fin]
    rw [e, neg_neg]

/-- **Uniform good parameter sets for the Ghirlanda–Guerra identities** (OpenAI Lemma 6.1,
general form). Under the same concentration assumptions as
`exists_parameters_forall_ghirlandaGuerra`, there exist measurable sets `S i ⊆ [1, 2]^ℕ` whose
product uniform measure tends to `1` such that for *every* sequence `x i` eventually lying in
`S i`, every weak limit of the overlap arrays satisfies the Ghirlanda–Guerra identities. -/
theorem exists_good_parameters_forall_ghirlandaGuerra
    (hH : ∀ i a, Measurable fun ω => H i ω a)
    (hZ : ∀ i, Integrable (fun ω => Real.log (∑ a, Real.exp (H i ω a))) (P₀ i))
    (hb : ∀ i, Summable (b i)) (hb0 : ∀ i p, 0 < b i p)
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a =>
      H i ω.1 a + ∑' q, ((b i q * y q) • c i a q) ⬝ᵥ ω.2 q)
    {φ : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → ℝ} (hφ : ∀ i y ω, φ i y ω =
      Real.log (∑ a, Real.exp (H i ω.1 a + ∑' q, ((b i q * y q) • c i a q) ⬝ᵥ ω.2 q)))
    (hv : ∀ i, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Set.Icc 0 3) →
      ∫ ω, |φ i y ω - ∫ ω', φ i y ω' ∂((P₀ i).prod gaussianField[ρ i])|
        ∂((P₀ i).prod gaussianField[ρ i]) ≤ v i)
    (hbt : ∀ p, Tendsto (fun i => b i p) l atTop)
    (hvb : ∀ p, Tendsto (fun i => √(v i) / b i p) l (𝓝 0)) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (x : ι → ℕ → ℝ), (∀ᶠ i in l, x i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = (((P₀ i).prod gaussianField[ρ i]).bind fun ω =>
            Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
          GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨J, _, D, hDm, hDi, hlim, hGG⟩ :=
    perturbation_defect_ghirlandaGuerra hH hZ hb hb0 hc hK hG hφ hv hbt hvb
  obtain ⟨S₀, hS₀m, hS₀lim, hS₀good⟩ :=
    exists_measurableSet_tendsto_one_and_forall_tendsto_of_tendsto_integral_abs hDm hDi hlim
  let B : Set (ℕ → ℝ) := {y | ∀ p, y p ∈ Set.Icc 1 2}
  have hBm : MeasurableSet B := by
    have : B = ⋂ p : ℕ, (fun y : ℕ → ℝ => y p) ⁻¹' Set.Icc 1 2 := by
      ext y; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun p => measurableSet_Icc.preimage (measurable_pi_apply p)
  have hBae : ∀ᵐ y ∂uniformParameters[ℕ], y ∈ B :=
    Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
  refine ⟨fun i => S₀ i ∩ B, fun i => (hS₀m i).inter hBm, fun i y hy => hy.2, ?_,
    fun x hx {l' _ Λ Λ'} hl hΛ' hΛ =>
      hGG x (hS₀good x (hx.mono fun _ h => h.1)) hl hΛ' hΛ⟩
  refine hS₀lim.congr fun i => ?_
  have heq : (S₀ i ∩ B : Set (ℕ → ℝ)) =ᵐ[uniformParameters[ℕ]] S₀ i :=
    hBae.mono fun y hy => and_iff_left hy
  exact measureReal_congr heq.symm

/-- **A choice of the parameters of the perturbation** (Panchenko, Section 3.2). For every `i` let
`H i` be a random energy on a finite set `α i`, and let `K i` be a kernel with `K i a a = 1` such
that `K i ^ (p + 1)` is the kernel of the scalar products of the vectors `c i a p`. Let the free
energy of `H i` and the perturbation `∑' q, b i q y q (c i a q ⬝ᵥ ω q)` be concentrated on a scale
`v i`, for all parameters `y` in `[0, 3]`, and let `b i p → ∞` and `√(v i) / b i p → 0` for every
`p`. Let `A i` be functions of the parameters that are bounded below and have bounded means.

Then there are parameters `x i` in `[1, 2]` such that `A i (x i)` exceeds the mean of `A i` by at
most `δ i → 0`, and such that every weak limit of the laws `Λ i` of the arrays `K i (σᵏ) (σᵏ')`, for
a sample `σ` from the Gibbs measure with the parameters `x i`, satisfies the Ghirlanda–Guerra
identities. The parameters do not depend on the subsequence along which the limit is taken. They
are chosen in the sets of `exists_good_parameters_forall_ghirlandaGuerra`, by
`exists_eventually_mem_of_tendsto_measureReal_one`. -/
theorem exists_parameters_forall_ghirlandaGuerra
    (hH : ∀ i a, Measurable fun ω => H i ω a)
    (hZ : ∀ i, Integrable (fun ω => Real.log (∑ a, Real.exp (H i ω a))) (P₀ i))
    (hb : ∀ i, Summable (b i)) (hb0 : ∀ i p, 0 < b i p)
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a =>
      H i ω.1 a + ∑' q, ((b i q * y q) • c i a q) ⬝ᵥ ω.2 q)
    {φ : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → ℝ} (hφ : ∀ i y ω, φ i y ω =
      Real.log (∑ a, Real.exp (H i ω.1 a + ∑' q, ((b i q * y q) • c i a q) ⬝ᵥ ω.2 q)))
    (hv : ∀ i, ∀ y : ℕ → ℝ, (∀ q, y q ∈ Set.Icc 0 3) →
      ∫ ω, |φ i y ω - ∫ ω', φ i y ω' ∂((P₀ i).prod gaussianField[ρ i])|
        ∂((P₀ i).prod gaussianField[ρ i]) ≤ v i)
    (hbt : ∀ p, Tendsto (fun i => b i p) l atTop)
    (hvb : ∀ p, Tendsto (fun i => √(v i) / b i p) l (𝓝 0))
    {A : ι → (ℕ → ℝ) → ℝ}
    (hA : ∀ i, Integrable (A i) uniformParameters[ℕ]) {m M : ℝ}
    (hm : ∀ i, ∀ᵐ y ∂uniformParameters[ℕ], m ≤ A i y)
    (hM : ∀ i, ∫ y, A i y ∂uniformParameters[ℕ] ≤ M) :
    ∃ (x : ι → ℕ → ℝ) (δ : ι → ℝ), Tendsto δ l (𝓝 0) ∧
      (∀ i, (∀ p, x i p ∈ Set.Icc 1 2) ∧
        A i (x i) ≤ (∫ y, A i y ∂uniformParameters[ℕ]) + δ i) ∧
      ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
        {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
        (∀ i, (Λ i).toMeasure = (((P₀ i).prod gaussianField[ρ i]).bind fun ω =>
          Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
        GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  obtain ⟨S, hSm, -, hSlim, hGG⟩ :=
    exists_good_parameters_forall_ghirlandaGuerra hH hZ hb hb0 hc hK hG hφ hv hbt hvb
  obtain ⟨x, δ, hδ, hx, hxS⟩ := exists_eventually_mem_of_tendsto_measureReal_one hA hm hM hSm hSlim
    (p := fun _ y => ∀ p, y p ∈ Set.Icc 1 2) fun i =>
      Measure.ae_forall_infinitePi fun _ => ae_restrict_mem measurableSet_Icc
  exact ⟨x, δ, hδ, hx, fun {l' _ Λ Λ'} hl hΛ' hΛ => hGG x hxS hl hΛ' hΛ⟩

/-- **Good parameters for Gaussian Hamiltonians.** This is
`exists_good_parameters_forall_ghirlandaGuerra` with the coefficients `b i p = 2^{-(p + 1)} s i` of
the book (Panchenko, Eq. (3.18)), for the sum of a Gaussian field `X i` with second moments at most
`V i` and a deterministic function `h i`. It is enough that `s i → ∞` and `V i / (s i)⁴ → 0`. For a
mixed `p`-spin model `V i` is proportional to `N`, and `s = N^γ` with `γ > 1/4` is allowed; for
`X i = 0` only `s i → ∞` is needed. -/
theorem exists_good_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, Nonempty (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {c : ∀ i, α i → ∀ p, ρ i p → ℝ} {K : ∀ i, α i → α i → ℝ}
    {X : ∀ i, Ω₀ i → α i → ℝ} (hX : ∀ i, HasGaussianLaw (X i) (P₀ i))
    (hXm : ∀ i a, Measurable fun ω => X i ω a) {V s : ι → ℝ}
    (hV : ∀ i a, ∫ ω, X i ω a ^ 2 ∂P₀ i ≤ V i) (h : ∀ i, α i → ℝ) (hs0 : ∀ i, 0 < s i)
    (hst : Tendsto s l atTop) (hVs : Tendsto (fun i => V i / s i ^ 4) l (𝓝 0))
    (hc : ∀ i a a' p, c i a p ⬝ᵥ c i a' p = K i a a' ^ (p + 1)) (hK : ∀ i a, K i a a = 1)
    {G : ∀ i, (ℕ → ℝ) → (Ω₀ i × ∀ p, ρ i p → ℝ) → Measure (α i)}
    (hG : ∀ i y ω, G i y ω = Measure.count.tilted fun a =>
      X i ω.1 a + h i a + ∑' q, ((s i * (1 / 2) ^ (q + 1) * y q) • c i a q) ⬝ᵥ ω.2 q) :
    ∃ S : ι → Set (ℕ → ℝ), (∀ i, MeasurableSet (S i)) ∧
      (∀ i, ∀ y ∈ S i, ∀ p, y p ∈ Set.Icc 1 2) ∧
      Tendsto (fun i => uniformParameters[ℕ].real (S i)) l (𝓝 1) ∧
      ∀ (x : ι → ℕ → ℝ), (∀ᶠ i in l, x i ∈ S i) →
        ∀ {l' : Filter ι} [l'.NeBot] {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
          {Λ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}, l' ≤ l → Tendsto Λ l' (𝓝 Λ') →
          (∀ i, (Λ i).toMeasure = (((P₀ i).prod gaussianField[ρ i]).bind fun ω =>
            Measure.infinitePi fun _ : ℕ => G i (x i) ω).map fun σ k k' => K i (σ k) (σ k')) →
          GhirlandaGuerra (Λ' : Measure (ℕ → ℕ → ℝ)) := by
  have := fun i => Fintype.ofFinite (α i)
  have hc1 : ∀ i a p, c i a p ⬝ᵥ c i a p = 1 := fun i a p => by rw [hc, hK, one_pow]
  have hb : ∀ i, Summable fun p => s i * (1 / 2 : ℝ) ^ (p + 1) := fun i =>
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left _
  have hV0 : ∀ i, 0 ≤ V i := fun i =>
    (integral_nonneg fun ω => sq_nonneg _).trans (hV i (Classical.arbitrary _))
  have hvpos : ∀ i, 0 < V i + 3 ^ 2 * (s i ^ 2 / 3) := fun i => by
    have := hV0 i
    have := hs0 i
    positivity
  have hXi : ∀ i, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a + h i a))) (P₀ i) :=
    fun i => integrable_log_sum_exp fun a => ((hX i).eval a).integrable.add (integrable_const _)
  have hroot : Tendsto (fun i => √(√(V i + 3 ^ 2 * (s i ^ 2 / 3))) / s i) l (𝓝 0) := by
    have h1 : Tendsto (fun i => V i / s i ^ 4 + 3 * (s i ^ 2)⁻¹) l (𝓝 0) := by
      simpa using hVs.add (((tendsto_pow_atTop two_ne_zero).comp hst).inv_tendsto_atTop.const_mul 3)
    have h2 := h1.sqrt.sqrt
    rw [Real.sqrt_zero, Real.sqrt_zero] at h2
    refine h2.congr fun i => ?_
    have hs := hs0 i
    have e₀ : V i / s i ^ 4 + 3 * (s i ^ 2)⁻¹ = (V i + 3 ^ 2 * (s i ^ 2 / 3)) / (s i ^ 2) ^ 2 := by
      field_simp
    have e : √(V i / s i ^ 4 + 3 * (s i ^ 2)⁻¹) = √(V i + 3 ^ 2 * (s i ^ 2 / 3)) / s i ^ 2 := by
      rw [e₀, Real.sqrt_div (hvpos i).le, Real.sqrt_sq (sq_nonneg _)]
    rw [e, Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_sq hs.le]
  refine exists_good_parameters_forall_ghirlandaGuerra (H := fun i ω a => X i ω a + h i a)
    (b := fun i p => s i * (1 / 2) ^ (p + 1)) (v := fun i => √(V i + 3 ^ 2 * (s i ^ 2 / 3)))
    (fun i a => (hXm i a).add_const _) hXi hb (fun i p => mul_pos (hs0 i) (by positivity)) hc hK hG
    (fun _ _ _ => rfl) (fun i y hy => ?_) (fun p => hst.atTop_mul_const (by positivity))
    (fun p => ?_)
  · have := integral_abs_log_sum_exp_perturbation_sub_le (hX i) (hV i) (h i) (hb i)
      (fun p => mul_nonneg (hs0 i).le (by positivity)) (hc1 i) (y := y) (K := 3)
      (fun p => abs_le.2 ⟨by linarith [(hy p).1], (hy p).2⟩) fun _ => rfl
    rwa [(hasSum_sq_mul_half_pow_succ (s i)).tsum_eq] at this
  · simpa only [div_mul_eq_div_div, zero_div] using hroot.div_const ((1 / 2 : ℝ) ^ (p + 1))

end ProbabilityTheory
