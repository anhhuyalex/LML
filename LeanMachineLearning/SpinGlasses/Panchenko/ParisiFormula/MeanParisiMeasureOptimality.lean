/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentFamily
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.MeanParisiFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureOptimality
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.FirstOrderCondition
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# The first-order condition for a random terminal function

Let `f θ` be convex terminal functions, where `θ` has the law `ν`, and consider the mean
`∫ θ, 𝓟_{f θ}(μ) ∂ν` of the Parisi functionals as a function of the law `μ` on `[0, 1]`. In a model
with random fields at the sites, the terminal functions are `f h x = log (2 cosh (x + h))`, and `ν`
is the law of the field. The mean `Ψ x = ∫ θ, Ψ_θ x ∂ν` of the potentials of the terminal functions
is the potential of the mean functional: `μ` is a minimizer if and only if `Ψ` is at least its mean
`∫ Ψ dμ` at all points of `[0, 1]`.

## Main results

* `SpinGlasses.integrable_parisiPotential_prod`: the potential is integrable in the terminal
  function and the point.
* `SpinGlasses.tendsto_integral_parisiFunctionalOfLaw_sub_div`: the first variation.
* `SpinGlasses.forall_integral_parisiFunctionalOfLaw_le_iff`: the first-order condition.
* `SpinGlasses.integral_parisiPotential_eq_of_mem_support`: the condition on the support.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ} {Cz Cy : ℝ → ℝ} {D D₂ : ℝ}

variable (hm : Measurable (Function.uncurry f)) (hf : ∀ θ, Differentiable ℝ (f θ))
  (hD : ∀ θ x, |deriv (f θ) x| ≤ D) (hf' : ∀ θ, Differentiable ℝ (deriv (f θ)))
  (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
  (hCy : ContinuousOn Cy (Icc 0 1))
include hm hf hD hf' hD₂ hzm hz0 hCy

/-- **The potential is integrable** in the terminal function and the point of `[0, 1]`. -/
theorem integrable_parisiPotential_prod (μ μ' : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] : Integrable (fun p : Θ × Icc (0 : ℝ) 1 =>
      parisiPotential (f p.1) Cz Cy μ p.2) (ν.prod μ') := by
  have hw := weight_map_variance hzm μ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCy
  obtain ⟨J, hJ, hJe⟩ := exists_measurable_eq_integral_parisiDerivSecondMomentOfWeight hm hf hD hf'
    hD₂ hw.1 hw.2
  have hcz : Measurable fun x : Icc (0 : ℝ) 1 => Cz x :=
    Monotone.measurable fun x y hxy => hzm x.property y.property hxy
  have hcy : Measurable fun x : Icc (0 : ℝ) 1 => Cy x := hCy.domRestrict.measurable
  have hmem (x : Icc (0 : ℝ) 1) : Cz x ∈ Icc 0 (Cz 1) :=
    ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) x.property x.property.1),
      hzm x.property (right_mem_Icc.2 zero_le_one) x.property.2⟩
  refine .of_bound (C := M + D ^ 2 * Cz 1) (Measurable.aestronglyMeasurable ?_)
    (ae_of_all _ fun p => abs_parisiPotential_le hzm hz0 (hf p.1) (hD p.1) (hf' p.1) (hD₂ p.1) hM μ
      p.2)
  have h : Measurable fun p : Θ × Icc (0 : ℝ) 1 => Cy p.2 - J (p.1, Cz p.2) :=
    (hcy.comp measurable_snd).sub
      (hJ.comp (measurable_fst.prodMk (hcz.comp measurable_snd)))
  convert h using 2 with p
  rw [parisiPotential_def, hJe p.1 _ (hmem p.2)]

/-- The mean of the potentials is an integrable function on `[0, 1]`. -/
theorem integrable_integral_parisiPotential (μ μ' : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    Integrable (fun x : Icc (0 : ℝ) 1 => ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν) μ' :=
  (integrable_parisiPotential_prod hm hf hD hf' hD₂ hzm hz0 hCy μ μ').integral_prod_right

/-- The mean of the integrals of the potentials is the integral of the mean potential. -/
theorem integral_integral_parisiPotential_comm (μ μ' : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    ∫ θ, ∫ x, parisiPotential (f θ) Cz Cy μ x ∂μ' ∂ν =
      ∫ x : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν ∂μ' :=
  integral_integral_swap (integrable_parisiPotential_prod hm hf hD hf' hD₂ hzm hz0 hCy μ μ')

/-- If `Cz` is continuous, then the mean of the potentials is continuous. -/
theorem continuous_integral_parisiPotential (hCz : ContinuousOn Cz (Icc 0 1))
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    Continuous fun x : Icc (0 : ℝ) 1 => ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCy
  refine continuous_of_dominated (bound := fun _ => M + D ^ 2 * Cz 1) (fun x => ?_)
    (fun x => ae_of_all _ fun θ => abs_parisiPotential_le hzm hz0 (hf θ) (hD θ) (hf' θ) (hD₂ θ) hM μ
      x) (integrable_const _)
    (ae_of_all _ fun θ => continuous_parisiPotential hzm hz0 (hf θ) (hD θ) (hf' θ) (hD₂ θ) hCy
      hCz μ)
  have h := (integrable_parisiPotential_prod (ν := ν) hm hf hD hf' hD₂ hzm hz0 hCy μ
    (Measure.dirac x)).integral_prod_left.aestronglyMeasurable
  simpa only [integral_dirac] using h

variable (h0 : Integrable (fun θ => f θ 0) ν) (hconv : ∀ θ, ConvexOn ℝ univ (f θ))
include h0 hconv

/-- **The tangent of the mean Parisi functional at a law.** For all laws `μ` and `μ'` on `[0, 1]`,
the value at `μ'` is at least the value at `μ` plus half of `∫ Ψ dμ' - ∫ Ψ dμ`, where `Ψ` is the
mean of the potentials of `μ`. -/
theorem half_integral_integral_parisiPotential_sub_le (μ μ' : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    (∫ x : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν ∂μ' -
        ∫ x : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν ∂μ) / 2 ≤
      ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ' ∂ν -
        ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν := by
  have hint := integrable_parisiFunctionalOfLaw_left hm h0
    (fun θ => (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)) hzm hz0 hCy
  have hP (μ' : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ'] :=
    (integrable_parisiPotential_prod (ν := ν) hm hf hD hf' hD₂ hzm hz0 hCy μ μ').integral_prod_left
  have hdiv : (∫ θ, ∫ x, parisiPotential (f θ) Cz Cy μ x ∂μ' ∂ν -
      ∫ θ, ∫ x, parisiPotential (f θ) Cz Cy μ x ∂μ ∂ν) / 2 =
        ∫ θ, (∫ x, parisiPotential (f θ) Cz Cy μ x ∂μ' -
          ∫ x, parisiPotential (f θ) Cz Cy μ x ∂μ) / 2 ∂ν := by
    rw [integral_div, integral_sub (hP μ') (hP μ)]
  rw [← integral_integral_parisiPotential_comm hm hf hD hf' hD₂ hzm hz0 hCy μ μ',
    ← integral_integral_parisiPotential_comm hm hf hD hf' hD₂ hzm hz0 hCy μ μ,
    hdiv, ← integral_sub (hint μ') (hint μ)]
  exact integral_mono (((hP μ').sub (hP μ)).div_const 2) ((hint μ').sub (hint μ)) fun θ =>
    half_integral_parisiPotential_sub_le hzm hz0 (hf θ) (hD θ) (hf' θ) (hD₂ θ) (hconv θ) hCy μ μ'

/-- **The first variation of the mean Parisi functional.** The derivative at `e = 0` along the laws
`(1 - e) μ + e μ'` is `(∫ Ψ dμ' - ∫ Ψ dμ) / 2`, where `Ψ` is the mean of the potentials of `μ`. -/
theorem tendsto_integral_parisiFunctionalOfLaw_sub_div (μ μ' : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    Tendsto (fun e : ℝ => (∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy
        (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • μ') ∂ν -
          ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν) / e) (𝓝[>] 0)
      (𝓝 ((∫ x : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν ∂μ' -
        ∫ x : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν ∂μ) / 2)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCy
  have hint := integrable_parisiFunctionalOfLaw_left hm h0
    (fun θ => (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)) hzm hz0 hCy
  have hprob {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
      IsProbabilityMeasure (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • μ') :=
    TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul
      he.1.le he.2.le _ _
  have hP (μ' : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ'] :=
    (integrable_parisiPotential_prod (ν := ν) hm hf hD hf' hD₂ hzm hz0 hCy μ μ').integral_prod_left
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
    (fun _ => M + D ^ 2 * Cz 1)
    (F := fun e θ => (parisiFunctionalOfLaw (f θ) Cz Cy
      (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • μ') -
        parisiFunctionalOfLaw (f θ) Cz Cy μ) / e) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      have := hprob he
      exact (((hint _).sub (hint _)).div_const _).aestronglyMeasurable) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      exact ae_of_all _ fun θ => abs_parisiFunctionalOfLaw_sub_div_le hzm hz0 (hf θ) (hD θ)
        (hf' θ) (hD₂ θ) (hconv θ) hCy hM μ μ' he) (integrable_const _)
    (ae_of_all _ fun θ => tendsto_parisiFunctionalOfLaw_sub_div hzm hz0 (hf θ) (hD θ) (hf' θ)
      (hD₂ θ) (hconv θ) hCy μ μ')
  rw [integral_div, integral_sub (hP μ') (hP μ),
    integral_integral_parisiPotential_comm hm hf hD hf' hD₂ hzm hz0 hCy μ μ',
    integral_integral_parisiPotential_comm hm hf hD hf' hD₂ hzm hz0 hCy μ μ] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  have := hprob he
  rw [integral_div, integral_sub (hint _) (hint _)]

/-- **The first-order condition for a random terminal function.** A law `μ` on `[0, 1]` minimizes
the mean of the Parisi functionals if and only if the mean of the potentials of `μ` is at least its
integral over `μ` at every point of `[0, 1]`. -/
theorem forall_integral_parisiFunctionalOfLaw_le_iff (μ : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] :
    (∀ μ' : ProbabilityMeasure (Icc (0 : ℝ) 1), ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν ≤
      ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ' ∂ν) ↔
    ∀ x : Icc (0 : ℝ) 1, ∫ y : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ y ∂ν ∂μ ≤
      ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν := by
  refine forall_le_iff_forall_integral_le_of_tangent
    (F := fun μ => ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν)
    (Ψ := fun x : Icc (0 : ℝ) 1 => ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν) one_half_pos
    (fun μ' _ => integrable_integral_parisiPotential hm hf hD hf' hD₂ hzm hz0 hCy μ μ')
    (fun μ' _ => (half_integral_integral_parisiPotential_sub_le hm hf hD hf' hD₂ hzm hz0 hCy h0
      hconv μ μ').trans_eq' (by ring)) fun x => ?_
  have h := tendsto_integral_parisiFunctionalOfLaw_sub_div hm hf hD hf' hD₂ hzm hz0 hCy h0 hconv μ
    (Measure.dirac x)
  rw [integral_dirac] at h
  exact h.trans_eq (by congr 1; ring)

/-- **The support of a minimizer** of the mean functional consists of minimum points of the mean of
its potentials. -/
theorem integral_parisiPotential_eq_of_mem_support (hCz : ContinuousOn Cz (Icc 0 1))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ μ' : ProbabilityMeasure (Icc (0 : ℝ) 1), ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν ≤
      ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ' ∂ν) {x : Icc (0 : ℝ) 1} (hx : x ∈ μ.support) :
    ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν =
      ∫ y : Icc (0 : ℝ) 1, ∫ θ, parisiPotential (f θ) Cz Cy μ y ∂ν ∂μ :=
  eq_integral_of_mem_support_of_forall_integral_le
    (Ψ := fun x : Icc (0 : ℝ) 1 => ∫ θ, parisiPotential (f θ) Cz Cy μ x ∂ν)
    (continuous_integral_parisiPotential hm hf hD hf' hD₂ hzm hz0 hCy hCz μ)
    (integrable_integral_parisiPotential hm hf hD hf' hD₂ hzm hz0 hCy μ μ)
    ((forall_integral_parisiFunctionalOfLaw_le_iff hm hf hD hf' hD₂ hzm hz0 hCy h0 hconv μ).1 hμ) hx

end SpinGlasses
