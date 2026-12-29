/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import LeanMachineLearning.ForMathlib.Probability.Distributions.RandomSum
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Mean of a compound Poisson sum (Campbell's formula for several blocks)

For `(n, t) ~ Po(lam) ⊗ ν^{⊗ℕ}` and a `ν`-integrable `b : T → ℝ` (of any sign), the sum
`∑_{k < n} b (t k)` is integrable with mean `lam ∫ b dν`: this is Wald's identity
`integrable_and_integral_sum_range_infinitePi` for the Poisson number of terms, whose mean is
`TauCeti.Probability.integral_natCast_poissonMeasure`. It bounds the cavity energy `E |H|` of
Talagrand's Lemma 6.7.10.
Here it is summed over independent blocks and an independent factor.

## Main declaration

* `ProbabilityTheory.integrable_and_integral_sum_pi_sum_range_add`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

/-- One compound Poisson block with an independent factor: for `(n, t) ~ Po(lam) ⊗ ν^{⊗ℕ}` and an
independent `ω ~ P₀`, `∑_{k < n} (b (t k) + c ω)` is integrable with mean
`lam (∫ b dν + ∫ c dP₀)`. -/
private theorem integrable_and_integral_sum_range_add (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {b : T → ℝ} (hb : Integrable b ν) (lam : ℝ≥0) {c : Ω → ℝ} (hc : Integrable c P₀) :
    Integrable (fun z : (ℕ × (ℕ → T)) × Ω => ∑ k ∈ range z.1.1, (b (z.1.2 k) + c z.2))
        (((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod P₀) ∧
      ∫ z : (ℕ × (ℕ → T)) × Ω, ∑ k ∈ range z.1.1, (b (z.1.2 k) + c z.2)
        ∂((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod P₀ =
      lam * (∫ y, b y ∂ν + ∫ ω, c ω ∂P₀) := by
  have hN := TauCeti.Probability.integrable_natCast_poissonMeasure lam
  obtain ⟨hFi, hFe⟩ := integrable_and_integral_sum_range_infinitePi (ρ := poissonMeasure lam) hb hN
  have hn := hN.comp_fst (Measure.infinitePi fun _ : ℕ => ν)
  have hsplit (z : (ℕ × (ℕ → T)) × Ω) : ∑ k ∈ range z.1.1, (b (z.1.2 k) + c z.2) =
      ∑ k ∈ range z.1.1, b (z.1.2 k) + (z.1.1 : ℝ) * c z.2 := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  simp_rw [hsplit]
  have h1 := integral_fun_fst (μ := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (ν := P₀) fun w : ℕ × (ℕ → T) => ∑ k ∈ range w.1, b (w.2 k)
  have h2 := integral_prod_mul (μ := (poissonMeasure lam).prod
    (Measure.infinitePi fun _ : ℕ => ν)) (ν := P₀) (fun w : ℕ × (ℕ → T) => (w.1 : ℝ)) c
  have h3 := integral_fun_fst (μ := poissonMeasure lam) (ν := Measure.infinitePi fun _ : ℕ => ν)
    fun n : ℕ => (n : ℝ)
  simp only [probReal_univ, smul_eq_mul, one_mul, hFe,
    TauCeti.Probability.integral_natCast_poissonMeasure] at h1 h2 h3
  refine ⟨(hFi.comp_fst P₀).add (hn.mul_prod hc), ?_⟩
  exact (integral_add (hFi.comp_fst P₀) (hn.mul_prod hc)).trans (by
    rw [h1, h2, h3, mul_add])

/-- **Mean of the sum over independent compound Poisson blocks of an affine functional, against an
independent factor.** Let `(n_I, t_I)_{I ∈ J}` be independent with `n_I ~ Po(lam)` and i.i.d.
marks `t_I k ~ ν`, independent of `ω ~ P₀`. For a `ν`-integrable `b` and integrable
`c_I : Ω → ℝ`, `∑_I ∑_{k < n_I} (b (t_I k) + c_I ω)` is integrable with mean
`∑_I lam (∫ b dν + ∫ c_I dP₀)`. For a diluted model, `n_I` is the count of the clause `I`,
`b = |θ (·) 0|` and `c_I = L ∑_{i ∈ I} ⟨|σ_i|⟩`. -/
theorem integrable_and_integral_sum_pi_sum_range_add (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {b : T → ℝ} (hb : Integrable b ν) (lam : ℝ≥0) (c : J → Ω → ℝ)
    (hc : ∀ I, Integrable (c I) P₀) :
    Integrable (fun z : (J → ℕ × (ℕ → T)) × Ω =>
        ∑ I, ∑ k ∈ range (z.1 I).1, (b ((z.1 I).2 k) + c I z.2))
      ((Measure.pi fun _ : J => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        P₀) ∧
      ∫ z : (J → ℕ × (ℕ → T)) × Ω, ∑ I, ∑ k ∈ range (z.1 I).1, (b ((z.1 I).2 k) + c I z.2)
        ∂(Measure.pi fun _ : J => (poissonMeasure lam).prod
          (Measure.infinitePi fun _ : ℕ => ν)).prod P₀ =
      ∑ I, lam * (∫ y, b y ∂ν + ∫ ω, c I ω ∂P₀) := by
  have h (I : J) := integrable_and_integral_sum_range_add ν P₀ hb lam (hc I)
  have hmp (I : J) := (measurePreserving_eval
    (fun _ : J => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) I).prod
      (MeasurePreserving.id P₀)
  have hi (I : J) := (hmp I).integrable_comp_of_integrable (h I).1
  refine ⟨integrable_finsetSum _ fun I _ => hi I, ?_⟩
  exact (integral_finsetSum _ fun I _ => hi I).trans <| sum_congr rfl fun I _ =>
    ((hmp I).integral_comp_of_aestronglyMeasurable (h I).1.aestronglyMeasurable).trans (h I).2

end ProbabilityTheory
