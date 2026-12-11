/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureStateTheorem
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L1SectionIntegral

/-!
# The diluted SK model: Property `C` for a family of observables (Theorem 6.6.3)

Theorem 6.6.3 extends Theorem 6.2.2 to a family `(f'_ω)` of functions indexed by a probability
space `(Ω, λ)`, each antisymmetric under the replica swap at the site `i`, with the domination
(6.149) `∫ |f'_ω| dλ(ω) ≤ Q f` integrated over the family parameter. A pointwise application of
Property `C` is impossible (the domination fails for individual `ω`); instead the family is the
`L¹(λ)`-valued function `σ ↦ [f'_· σ]` and the norm is carried through the whole proof of
Theorem 6.2.2, which is therefore proved for functions `f'` with values in any real Banach space
(`DilutedBanachPropertyC`, `exists_dilutedBanachPropertyC`). The `L¹(λ)` norm of the Gibbs average
dominates `∫ |⟨f'_ω⟩ / ⟨f⟩| dλ(ω)` (`ForMathlib/MeasureTheory/Function/L1SectionIntegral.lean`).

## Main declarations

* `SpinGlasses.DilutedBanachPropertyC.integral_integral_abs_gibbs_ratio_le`: the family estimate
  (6.150) from Property `C` for `L¹(λ)`-valued functions.
* `SpinGlasses.exists_integral_integral_abs_gibbs_ratio_le`: Theorem 6.6.3.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.6,
  (6.148)-(6.150) and Theorem 6.6.3.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v w w₁ w₂ w₃

/-- **Property `C` for a family of observables** (the reduction in the proof of Theorem 6.6.3).
If Property `C(N, γ₀, B, B*)` holds for functions with values in the Banach space `L¹(λ)`, then for
every jointly measurable family `f'_ω` of functions on the configurations, each with integrable
sections, depending on the sites of `K`, changing sign under the replica swap at `i`, and dominated
on average, `∫ |f'_ω σ| dλ(ω) ≤ Q f σ`, one has
`E ∫ |⟨f'_ω⟩ / ⟨f⟩| dλ(ω) ≤ (|K| B + B*) Q / N`. Separability of `L¹(λ)` (for instance `λ`
countably generated) is used only to make the measurable map `σ ↦ [f'_· σ]` strongly measurable. -/
theorem DilutedBanachPropertyC.integral_integral_abs_gibbs_ratio_le {X T : Type*}
    [MeasurableSpace X] [MeasurableSpace T] {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η]
    {γ₀ B B' : ℝ} {Ω : Type w} [MeasurableSpace Ω] {Λ : Measure Ω} [SFinite Λ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 Λ)]
    {ι : Type u} [Fintype ι] [LinearOrder ι]
    (h : DilutedBanachPropertyC.{u, v, w} (Lp ℝ 1 Λ) p θ ν η (Fintype.card ι) γ₀ B B')
    {κ : Type v} [Fintype κ] [DecidableEq κ] (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀)
    (K : Finset ι) (i : ι) (a b : κ) {f : (ι → κ → X) → ℝ} {f' : Ω → (ι → κ → X) → ℝ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hfm : Measurable f) (hfb : ∃ M, ∀ σ, f σ ≤ M) (hf0 : ∀ σ, 0 ≤ f σ)
    (hf'm : Measurable fun z : Ω × (ι → κ → X) => f' z.1 z.2)
    (hf'int : ∀ σ, Integrable (fun ω => f' ω σ) Λ)
    (hfK : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ')
    (hf'K : ∀ ω σ σ', (∀ j ∈ K, σ j = σ' j) → f' ω σ = f' ω σ')
    (hf'i : ∀ ω σ, f' ω (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' ω σ)
    (hf' : ∀ σ, ∫ ω, |f' ω σ| ∂Λ ≤ Q * f σ) :
    ∫ ω', ∫ ω, |(∫ σ, f' ω σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
        ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
          fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η| ∂Λ
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      (K.card * B + B') * Q / Fintype.card ι := by
  obtain ⟨M, hM⟩ := hfb
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set μ := Measure.pi fun _ : ι => Measure.pi fun _ : κ => η
  have hf'm' : Measurable fun z : (ι → κ → X) × Ω => f' z.2 z.1 := hf'm.comp measurable_swap
  set F' : (ι → κ → X) → Lp ℝ 1 Λ := fun σ => (hf'int σ).toL1 (fun ω => f' ω σ)
  have hF'm : StronglyMeasurable F' :=
    stronglyMeasurable_toL1_section (F := fun z : (ι → κ → X) × Ω => f' z.2 z.1) hf'm' hf'int
  have hF'n : ∀ σ, ‖F' σ‖ ≤ Q * f σ := fun σ => by
    simp only [F']
    rw [L1.norm_of_fun_eq_integral_norm]
    simpa using hf' σ
  have hF'K : ∀ σ σ', (∀ j ∈ K, σ j = σ' j) → F' σ = F' σ' := fun σ σ' hσ => by
    simp only [F']
    rw [Integrable.toL1_eq_toL1_iff]
    exact ae_of_all _ fun ω => hf'K ω σ σ' hσ
  have hF'i : ∀ σ, F' (Function.update σ i (σ i ∘ Equiv.swap a b)) = -F' σ := fun σ => by
    simp only [F']
    rw [← Integrable.toL1_neg _ (hf'int σ), Integrable.toL1_eq_toL1_iff]
    exact ae_of_all _ fun ω => by simp [hf'i ω σ]
  have hCP := h ι rfl κ lam hlam K i a b hQ hfm ⟨M, hM⟩ hf0 hF'm hfK hF'K hF'i hF'n
  have hint : Integrable (fun z : (ι → κ → X) × Ω => f' z.2 z.1) (μ.prod Λ) := by
    refine (integrable_prod_iff hf'm'.aestronglyMeasurable).2 ⟨ae_of_all _ hf'int, ?_⟩
    refine (integrable_const (Q * M)).mono'
      (hf'm'.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all _ fun σ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
    exact (hf' σ).trans' (le_of_eq (by simp)) |>.trans (mul_le_mul_of_nonneg_left (hM σ) hQ)
  refine le_trans ?_ hCP
  refine integral_mono_of_nonneg (ae_of_all _ fun ω' => integral_nonneg fun ω => abs_nonneg _)
    (integrable_norm_gibbs_ratio p hθm _ μ hQ hfm hF'm hF'n) (ae_of_all _ fun ω' => ?_)
  have hw := measurable_exp_sum_dilutedEnergy p hθm' (fun I => (ω' I).1) (fun I => (ω' I).2)
    (κ := κ) (ι := ι)
  have h1 := integral_abs_inv_mul_integral_le_norm_inv_smul_integral_toL1 (μ := μ) (ν := Λ)
    (f' := fun σ ω => f' ω σ) hf'm' hint hf'int hF'm.aestronglyMeasurable hw
    (C := exp (Fintype.card κ * ∑ I, ∑ k ∈ range ((ω' I).1), Sθ ((ω' I).2 k))) (fun σ => by
      rw [abs_of_pos (exp_pos _)]
      exact exp_sum_dilutedEnergy_le p θ _ _ hθ σ)
    (∫ σ, exp (∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2) fun j => σ j l) •
      f σ ∂μ)
  simpa only [smul_eq_mul, div_eq_inv_mul, mul_comm (exp _)] using h1

/-- **Theorem 6.6.3** (Talagrand). There is a constant `K₀`, depending only on `p` and `γ₀`, such
that under the high-temperature condition (6.10) `16 γ₀ p E S e^{4S} ≤ 1`, for every spin space,
law of the random function `θ`, probability (indeed s-finite) space `(Ω, λ)` with separable
`L¹(λ)`, rate `λ binom(N - 1, p - 1) ≤ γ₀`, and family `f'_ω` as in (6.148)-(6.149),
`E ∫ |⟨f'_ω⟩ / ⟨f⟩| dλ(ω) ≤ (|K| K₀ + K₀) Q / N`. -/
theorem exists_integral_integral_abs_gibbs_ratio_le (p : ℕ) (γ₀ : ℝ) :
    ∃ K₀ : ℝ, ∀ {X : Type w₁} {T : Type w₂} {Ω : Type w₃} [MeasurableSpace X] [MeasurableSpace T]
      [MeasurableSpace Ω] {θ : T → (Fin p → X) → ℝ}, Measurable (Function.uncurry θ) →
      ∀ {Sθ : T → ℝ}, Measurable Sθ → (∀ t x, |θ t x| ≤ Sθ t) →
      ∀ (ν : Measure T) [IsProbabilityMeasure ν], Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      ∀ (η : Measure X) [IsProbabilityMeasure η],
      16 * γ₀ * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (Λ : Measure Ω) [SFinite Λ] [TopologicalSpace.SeparableSpace (Lp ℝ 1 Λ)]
        {ι : Type u} [Fintype ι] [LinearOrder ι] {κ : Type v} [Fintype κ] [DecidableEq κ]
        (lam : ℝ≥0), (lam : ℝ) * (Fintype.card ι - 1).choose (p - 1) ≤ γ₀ →
      ∀ (K : Finset ι) (i : ι) (a b : κ) {f : (ι → κ → X) → ℝ} {f' : Ω → (ι → κ → X) → ℝ}
        {Q : ℝ}, 0 ≤ Q → Measurable f → (∃ M, ∀ σ, f σ ≤ M) → (∀ σ, 0 ≤ f σ) →
        (Measurable fun z : Ω × (ι → κ → X) => f' z.1 z.2) →
        (∀ σ, Integrable (fun ω => f' ω σ) Λ) →
        (∀ σ σ', (∀ j ∈ K, σ j = σ' j) → f σ = f σ') →
        (∀ ω σ σ', (∀ j ∈ K, σ j = σ' j) → f' ω σ = f' ω σ') →
        (∀ ω σ, f' ω (Function.update σ i (σ i ∘ Equiv.swap a b)) = -f' ω σ) →
        (∀ σ, ∫ ω, |f' ω σ| ∂Λ ≤ Q * f σ) →
        ∫ ω', ∫ ω, |(∫ σ, f' ω σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω' I).1)
              (fun I => (ω' I).2) fun j => σ j l)
              ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η) /
            ∫ σ, f σ * exp (∑ l, dilutedEnergy p θ (fun I => (ω' I).1) (fun I => (ω' I).2)
              fun j => σ j l) ∂Measure.pi fun _ : ι => Measure.pi fun _ : κ => η| ∂Λ
          ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
          (K.card * K₀ + K₀) * Q / Fintype.card ι := by
  obtain ⟨K₀, hK⟩ := exists_dilutedBanachPropertyC.{u, v, w₁, w₂, w₃} p γ₀
  refine ⟨K₀, ?_⟩
  intro X T Ω _ _ _ θ hθm Sθ hSm hθ ν _ hU η _ h610 Λ _ _ ι _ _ κ _ _ lam hlam K i a b f f' Q hQ hfm
    hfb hf0 hf'm hf'int hfK hf'K hf'i hf'
  exact (hK hθm hSm hθ ν hU η h610 (Lp ℝ 1 Λ) (Fintype.card ι)).integral_integral_abs_gibbs_ratio_le
    hθm hθ lam hlam K i a b hQ hfm hfb hf0 hf'm hf'int hfK hf'K hf'i hf'

end SpinGlasses
