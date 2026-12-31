/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.CDF
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalVariance
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Statistics.Samples.EmpiricalCdf

/-!
# The Wasserstein law of large numbers on the line, with a rate

Let `μₙ` be the empirical measure of `n` pairwise independent real random variables with law `μ`,
and let `F` be the distribution function of `μ`. The Wasserstein distance `W₁` of two laws on `ℝ`
is the area between their distribution functions, and `μₙ (-∞, t]` has variance
`F t (1 - F t) / n`. Hence

`E W₁(μₙ, μ) ≤ n ^ (-1/2) ∫ √(F t (1 - F t)) dt`,

for every law `μ`; the right-hand side may be infinite. If `μ` is carried by an interval `[a, b]`,
the bound is `(b - a) / (2 √n)`.

## Main results

* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le`: any law on `ℝ`.
* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_Icc`: a law on an
  interval.

## References

* R. van Handel, *Probability in High Dimension*, Examples 5.15 and 5.28.
* S. Bobkov, M. Ledoux, *One-dimensional empirical measures, order statistics, and Kantorovich
  transport distances*, Mem. Amer. Math. Soc. 261 (2019).
-/

public section

open ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ] [Nonempty κ] {P : Measure Ω}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : κ → Ω → ℝ}

/-- **The Wasserstein law of large numbers on the line**: the empirical measure `μₙ` of `n` pairwise
independent random variables with law `μ` and distribution function `F` satisfies
`E W₁(μₙ, μ) ≤ ∫ √(F t (1 - F t) / n) dt`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le (hX : ∀ k, HasLaw (X k) μ P)
    (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure ℝ) μ ∂P ≤
      ∫⁻ t, ENNReal.ofReal √(cdf μ t * (1 - cdf μ t) / Fintype.card κ) := by
  have := (hX (Classical.arbitrary κ)).isProbabilityMeasure
  simp_rw [wassersteinEDist_one_eq_lintegral_enorm_cdf_sub, cdf_empiricalFiniteMeasure]
  have hm : AEMeasurable (fun p : Ω × ℝ ↦ ‖empiricalCdf (fun k ↦ X k p.1) p.2 - cdf μ p.2‖ₑ)
      (P.prod volume) := by
    have hp : AEMeasurable (fun p : Ω × ℝ ↦ ((fun k ↦ X k p.1), p.2)) (P.prod volume) :=
      (AEMeasurable.of_eval fun k ↦ (hX k).aemeasurable.comp_fst).prodMk
        measurable_snd.aemeasurable
    exact ((Measure.measurable_uncurry_empiricalCdf_sub_cdf μ).comp_aemeasurable hp).eNorm
  rw [lintegral_lintegral_swap hm]
  refine lintegral_mono fun t ↦ ?_
  simp_rw [empiricalCdf_def, cdf_eq_real]
  exact lintegral_enorm_measureReal_empiricalFiniteMeasure_sub_le hX hind measurableSet_Iic

/-- **The Wasserstein law of large numbers on an interval**: if `μ` is carried by `[a, b]`, the
empirical measure `μₙ` of `n` pairwise independent random variables with law `μ` satisfies
`E W₁(μₙ, μ) ≤ (b - a) / (2 √n)`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_Icc
    (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure ℝ) μ ∂P ≤
      ENNReal.ofReal ((b - a) / (2 * √(Fintype.card κ))) := by
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le hX hind).trans ?_
  have hle (t : ℝ) : ENNReal.ofReal √(cdf μ t * (1 - cdf μ t) / Fintype.card κ) ≤
      (Icc a b).indicator (fun _ ↦ ENNReal.ofReal (2 * √(Fintype.card κ))⁻¹) t := by
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]
      exact ENNReal.ofReal_le_ofReal (Real.sqrt_mul_one_sub_div_le _ (Nat.cast_nonneg _))
    · have h01 : cdf μ t = 0 ∨ cdf μ t = 1 := by
        rw [cdf_eq_real]
        rcases not_and_or.1 ht with h | h
        · left
          rw [measureReal_eq_zero_iff]
          exact measure_eq_zero_iff_ae_notMem.2 (hμ.mono fun x hx hxt ↦ h (hx.1.trans hxt))
        · right
          rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1, ENNReal.toReal_one]
          exact measure_eq_zero_iff_ae_notMem.2
            (hμ.mono fun x hx hxt ↦ hxt (hx.2.trans (not_le.1 h).le))
      rcases h01 with h | h <;> simp [h]
  refine (lintegral_mono hle).trans_eq ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end MeasureTheory
