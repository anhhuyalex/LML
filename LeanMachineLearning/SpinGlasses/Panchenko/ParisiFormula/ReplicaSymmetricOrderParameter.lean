/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConstantOrderParameter
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfStepWeight
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.MeanParisiMeasureOptimality
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpExpansion
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OneJumpSecondMoment
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureOptimality
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.MeanParisiFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# When is a replica-symmetric order parameter a minimizer?

Let `f θ` be a family of terminal functions, where `θ` has the law `ν`. This file studies the mean
`∫ θ, 𝓟_{f θ}(μ) ∂ν` of the Parisi functionals as a function of the law `μ` on `[0, 1]`. In a model
with an external field with the law `ν`, the terminal functions are
`f h x = log (2 cosh (x + h))`. For one terminal function take a point mass `ν`.

Let `g θ` be the second moment of the derivative along the recursion of the constant path `c`. For
convex terminal functions the point mass at `c` is a minimizer if and only if
`∫ θ, (∫ g θ over [Cz c, Cz v]) ∂ν ≤ Cy v - Cy c` for all `v ∈ [0, 1]`.

For a model with the covariance function `ξ` take `Cz = ξ'` and `Cy x = x ξ'(x) - ξ(x)`. If
`∫ θ, g θ (ξ'(q)) ∂ν = q`, which is the replica-symmetric equation, then the difference of the two
sides is `ξ''(q) (1 - ξ''(q) M) (v - q)² / 2 + o((v - q)²)` for `v → q` from above, where
`M = ∫ θ, 𝔼 F_θ''(√ξ'(q) z)² ∂ν`. So the point mass at `q` is not a minimizer if `ξ''(q) M > 1`.
This is one direction of the condition of de Almeida and Thouless. The other direction is a theorem
for the Sherrington-Kirkpatrick model, and it is false for some mixed `p`-spin models.

## Main results

* `SpinGlasses.parisiPotential_dirac_sub`: the potential of a point mass.
* `SpinGlasses.tendsto_integral_parisiFunctionalOfLaw_mix_sub_div`: the first variation.
* `SpinGlasses.forall_integral_parisiFunctionalOfLaw_dirac_le_iff`: the criterion with one variable.
  `SpinGlasses.forall_parisiFunctionalOfLaw_dirac_le_iff` is the case of one terminal function.
* `SpinGlasses.parisiInfimum_eq_dirac_iff`: the criterion for the infimum without a field.
* `SpinGlasses.tendsto_integral_massTransferSlope_div_sq`: the second-order term.
* `SpinGlasses.exists_eventually_integral_parisiFunctionalOfLaw_mix_lt_dirac`: the instability.

## References

* F. Toninelli, *About the Almeida-Thouless transition line in the Sherrington-Kirkpatrick
  mean-field spin glass model*, Europhys. Lett. 60, 2002.
* [M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II], Section 13.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} {f : Θ → ℝ → ℝ} {Cz Cy ξ ξ' : ℝ → ℝ}
  {D D₂ a : ℝ}

/-- The second-order remainder of the integral of the second moments, for one terminal function. It
is at most `L² (v - c)²`. -/
private theorem abs_integral_oneJumpSecondMoment_sub_le {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hD : ∀ x, |deriv g x| ≤ D) (hg' : Differentiable ℝ (deriv g))
    (hD₂ : ∀ x, |deriv (deriv g) x| ≤ D₂) {T c v : ℝ} (hc : 0 ≤ c) (hcv : c ≤ v) (hv : v ≤ T) :
    |(∫ s in c..v, oneJumpSecondMoment g T c s) - (v - c) * oneJumpSecondMoment g T c c| ≤
      (D₂ + D ^ 2) ^ 2 * (v - c) ^ 2 := by
  have hL := abs_deriv_deriv_parisiRecursion_le_add_sq hg hD hg' hD₂
  have hi : IntervalIntegrable (oneJumpSecondMoment g T c) volume c v :=
    ((continuousOn_oneJumpSecondMoment hg hD hg' hD₂ hL ⟨hc, hcv.trans hv⟩).mono
      (Icc_subset_Icc hc hv)).intervalIntegrable_of_Icc hcv
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := v)
    (f := fun s => oneJumpSecondMoment g T c s - oneJumpSecondMoment g T c c)
    (C := (D₂ + D ^ 2) ^ 2 * (v - c)) fun s hs => by
      rw [uIoc_of_le hcv] at hs
      obtain ⟨h1, h2⟩ := oneJumpSecondMoment_sub_mem_Icc hg hD hg' hD₂ hL ⟨hc, hcv.trans hv⟩ hc
        hs.1.le (hs.2.trans hv)
      rw [Real.norm_of_nonneg h1]
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (sq_nonneg _))
  rwa [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hcv), mul_assoc, ← sq] at h

/-- **The potential of a point mass** at `q` is an integral of the second moments for one jump. -/
theorem parisiPotential_dirac_sub {f : ℝ → ℝ} (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (q v : Icc (0 : ℝ) 1) :
    parisiPotential f Cz Cy (Measure.dirac q) v - parisiPotential f Cz Cy (Measure.dirac q) q =
      Cy v - Cy q - ∫ s in Cz q..Cz v, oneJumpSecondMoment f (Cz 1) (Cz q) s := by
  have hmem (x : Icc (0 : ℝ) 1) : Cz x ∈ Icc 0 (Cz 1) :=
    Icc_subset_Icc_left hz0 (hzm.mapsTo_Icc x.property)
  rcases ((hmem q).1.trans (hmem q).2).eq_or_lt with hz1 | hz1
  · have h (x : Icc (0 : ℝ) 1) : Cz x = 0 := le_antisymm ((hmem x).2.trans_eq hz1.symm) (hmem x).1
    simp [parisiPotential_def, h]
  have h0 : (0 : ℝ) ∈ Icc 0 (Cz 1) := left_mem_Icc.2 hz1.le
  have hw := weight_map_variance hzm (Measure.dirac q)
  have hi {a b : ℝ} (ha : a ∈ Icc 0 (Cz 1)) (hb : b ∈ Icc 0 (Cz 1)) :=
    intervalIntegrable_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2 ha hb
  rw [parisiPotential_def, parisiPotential_def, sub_sub_sub_comm,
    intervalIntegral.integral_interval_sub_left (hi h0 (hmem v)) (hi h0 (hmem q))]
  refine congrArg _ (intervalIntegral.integral_congr fun s hs => ?_)
  have e : (fun t => Measure.real (Measure.map (fun x : Icc (0 : ℝ) 1 => Cz x) (Measure.dirac q))
      (Iic t)) = fun t => if Cz q ≤ t then 1 else 0 := by
    funext t
    rw [Measure.map_dirac' (Monotone.measurable fun (x y : Icc (0 : ℝ) 1) hxy =>
      hzm x.property y.property hxy), measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h : Cz q ≤ t <;> simp [h]
  rw [e]
  exact parisiDerivSecondMomentOfWeight_eq_oneJumpSecondMoment hf hD hf' hD₂ hz1 (hmem q)
    (ordConnected_Icc.uIcc_subset (hmem q) (hmem v) hs)

section Family

variable [IsProbabilityMeasure ν] (hm : Measurable (Function.uncurry f))
  (h0 : Integrable (fun θ => f θ 0) ν)
variable (hf : ∀ θ, Differentiable ℝ (f θ)) (hD : ∀ θ x, |deriv (f θ) x| ≤ D)
  (hf' : ∀ θ, Differentiable ℝ (deriv (f θ))) (hD₂ : ∀ θ x, |deriv (deriv (f θ)) x| ≤ D₂)
include hm h0 hf hD hf' hD₂

/-! ### The first variation -/

omit h0 in
/-- The first variation is an integrable function of the terminal function. -/
theorem integrable_integral_oneJumpSecondMoment (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (c v : Icc (0 : ℝ) 1) :
    Integrable (fun θ => ∫ s in Cz c..Cz v, oneJumpSecondMoment (f θ) (Cz 1) (Cz c) s) ν := by
  have h (x : Icc (0 : ℝ) 1) := (integrable_parisiPotential_prod (ν := ν) (Cy := fun _ => 0) hm hf
    hD hf' hD₂ hzm hz0 continuousOn_const (Measure.dirac c) (Measure.dirac x)).integral_prod_left
  simp only [integral_dirac] at h
  refine ((h c).sub (h v)).congr (ae_of_all _ fun θ => ?_)
  have h1 := parisiPotential_dirac_sub (Cy := fun _ => 0) hzm hz0 (hf θ) (hD θ) (hf' θ) (hD₂ θ) c v
  rw [Pi.sub_apply]
  linarith only [h1]

/-- **The first variation of the mean functional at a point mass.** If the mass `e` is moved from
`c` to `v`, then the derivative at `e = 0` is half of `Cy v - Cy c` minus the mean of the integrals
of the second moments over `[Cz c, Cz v]`. -/
theorem tendsto_integral_parisiFunctionalOfLaw_mix_sub_div (hzm : MonotoneOn Cz (Icc 0 1))
    (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1)) (c v : Icc (0 : ℝ) 1) :
    Tendsto (fun e : ℝ => (∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy
        (ENNReal.ofReal (1 - e) • Measure.dirac c + ENNReal.ofReal e • Measure.dirac v) ∂ν -
          ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy (Measure.dirac c) ∂ν) / e) (𝓝[>] 0)
      (𝓝 ((Cy v - Cy c -
        ∫ θ, (∫ s in Cz c..Cz v, oneJumpSecondMoment (f θ) (Cz 1) (Cz c) s) ∂ν) / 2)) := by
  have hint := integrable_parisiFunctionalOfLaw_left hm h0
    (fun θ => (hf θ).lipschitzWith_of_abs_deriv_le (hD θ)) hzm hz0 hCy
  have hprob {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) : IsProbabilityMeasure
      (ENNReal.ofReal (1 - e) • Measure.dirac c + ENNReal.ofReal e • Measure.dirac v) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_ofReal_smul_add_ofReal_smul
      he.1.le he.2.le _ _
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[>] (0 : ℝ))
    (fun _ => (D ^ 2 * |Cz v - Cz c| + |Cy v - Cy c|) / 2)
    (F := fun e θ => (parisiFunctionalOfLaw (f θ) Cz Cy
        (ENNReal.ofReal (1 - e) • Measure.dirac c + ENNReal.ofReal e • Measure.dirac v) -
          parisiFunctionalOfLaw (f θ) Cz Cy (Measure.dirac c)) / e) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      have := hprob he
      exact (((hint _).sub (hint _)).aemeasurable.div_const _).aestronglyMeasurable) (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
      refine ae_of_all _ fun θ => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos he.1, div_le_iff₀' he.1]
      exact abs_parisiFunctionalOfLaw_mix_sub_le (hf θ) (hD θ) (hf' θ) (hD₂ θ) hzm hz0 hCy c v he)
    (integrable_const _) (ae_of_all _ fun θ =>
      tendsto_parisiFunctionalOfLaw_mix_sub_div (hf θ) (hD θ) (hf' θ) (hD₂ θ) hzm hz0 hCy c v)
  have hconst : ∫ _θ, (Cy v - Cy c) ∂ν = Cy v - Cy c := by simp
  rw [integral_div, integral_sub (integrable_const _) (integrable_integral_oneJumpSecondMoment hm
    hf hD hf' hD₂ hzm hz0 c v), hconst] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  have := hprob he
  rw [integral_div, integral_sub (hint _) (hint _)]

/-! ### The criterion -/

/-- **The criterion for a replica-symmetric minimizer.** For convex terminal functions, the point
mass at `c` minimizes the mean Parisi functional on all laws on `[0, 1]` if and only if the mean of
`∫ g θ over [Cz c, Cz v]` is at most `Cy v - Cy c` for all `v ∈ [0, 1]`. The condition has one
variable. -/
theorem forall_integral_parisiFunctionalOfLaw_dirac_le_iff (hconv : ∀ θ, ConvexOn ℝ univ (f θ))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (c : Icc (0 : ℝ) 1) :
    (∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy (Measure.dirac c) ∂ν ≤
        ∫ θ, parisiFunctionalOfLaw (f θ) Cz Cy μ ∂ν) ↔
    ∀ v ∈ Icc (0 : ℝ) 1,
      ∫ θ, (∫ s in Cz c..Cz v, oneJumpSecondMoment (f θ) (Cz 1) (Cz c) s) ∂ν ≤ Cy v - Cy c := by
  have hI (x : Icc (0 : ℝ) 1) := (integrable_parisiPotential_prod (ν := ν) hm hf hD hf' hD₂ hzm hz0
    hCy (Measure.dirac c) (Measure.dirac x)).integral_prod_left
  simp only [integral_dirac] at hI
  rw [forall_integral_parisiFunctionalOfLaw_le_iff hm hf hD hf' hD₂ hzm hz0 hCy h0 hconv,
    Subtype.forall]
  refine forall₂_congr fun v hv => ?_
  have h := integral_sub (hI ⟨v, hv⟩) (hI c)
  simp only [parisiPotential_dirac_sub hzm hz0 (hf _) (hD _) (hf' _) (hD₂ _) c ⟨v, hv⟩] at h
  rw [integral_sub (integrable_const _) (integrable_integral_oneJumpSecondMoment hm hf hD hf' hD₂
    hzm hz0 c ⟨v, hv⟩), integral_const, probReal_univ, one_smul] at h
  rw [integral_dirac, ← sub_nonneg, ← h, sub_nonneg]

/-! ### The second-order term -/

omit h0 hf' hD₂ in
/-- The value of the second moment at the value of the constant path is an integrable function of
the terminal function. -/
theorem integrable_oneJumpSecondMoment_self (T c : ℝ) :
    Integrable (fun θ => oneJumpSecondMoment (f θ) T c c) ν := by
  refine .of_bound (C := D ^ 2) ?_ (ae_of_all _ fun θ => ?_)
  · have h1 := measurable_uncurry_parisiRecursion hm 1 (fun _ => 1) fun _ => √(T - c)
    simp only [parisiRecursion_one_weight_one] at h1
    have h2 : AEStronglyMeasurable (fun p : Θ × ℝ => deriv (fun x => Real.log (∫ y,
        Real.exp (f p.1 (x + √(T - c) * y)) ∂gaussianReal 0 1)) (√c * p.2))
          (ν.prod (gaussianReal 0 1)) := by
      refine aestronglyMeasurable_of_hasDerivAt_param (x := (0 : ℝ))
        (G := fun p s => Real.log (∫ y, Real.exp (f p.1 (√c * p.2 + s + √(T - c) * y))
          ∂gaussianReal 0 1)) (ae_of_all _ fun p => ?_) fun s => ?_
      · have h3 := (deriv_parisiRecursion (hf p.1) (hD p.1) 1 (fun _ => 1) fun _ => √(T - c)).1
          (√c * p.2 + 0)
        rw [parisiRecursion_one_weight_one] at h3
        simpa only [add_zero] using h3.hasDerivAt.comp_const_add (√c * p.2) 0
      · have h3 : Measurable fun p : Θ × ℝ => (p.1, √c * p.2 + s) := by fun_prop
        exact (h1.comp h3).aestronglyMeasurable
    simp only [oneJumpSecondMoment_self]
    exact (h2.pow 2).integral_prod_right'
  · rw [Real.norm_of_nonneg (oneJumpSecondMoment_nonneg _ _ _ _)]
    exact oneJumpSecondMoment_le (hf θ) (hD θ) _ _ _

omit h0 in
/-- The mean of the second-order remainders of the integrals of the second moments. -/
private theorem tendsto_integral_oneJumpSecondMoment_remainder
    (hf'' : ∀ θ, Continuous (deriv (deriv (f θ))))
    (hzm : MonotoneOn ξ' (Icc 0 1)) (hz0 : 0 ≤ ξ' 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h1 : Tendsto (fun v => (ξ' v - ξ' q) / (v - q)) (𝓝[>] q) (𝓝 a)) :
    Tendsto (fun v => ∫ θ, ((∫ s in ξ' q..ξ' v, oneJumpSecondMoment (f θ) (ξ' 1) (ξ' q) s) -
        (ξ' v - ξ' q) * oneJumpSecondMoment (f θ) (ξ' 1) (ξ' q) (ξ' q)) / (v - q) ^ 2 ∂ν) (𝓝[>] q)
      (𝓝 (a ^ 2 / 2 * ∫ θ, ∫ z, deriv (deriv fun x => Real.log (∫ y,
        Real.exp (f θ (x + √(ξ' 1 - ξ' q) * y)) ∂gaussianReal 0 1)) (√(ξ' q) * z) ^ 2
          ∂gaussianReal 0 1 ∂ν)) := by
  have hqm : q ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
  have hc0 : 0 ≤ ξ' q := hz0.trans (hzm (left_mem_Icc.2 zero_le_one) hqm hq0)
  have hcT : ξ' q ≤ ξ' 1 := hzm hqm (right_mem_Icc.2 zero_le_one) hq1.le
  have hIoo : ∀ᶠ v in 𝓝[>] q, v ∈ Ioo q 1 := Ioo_mem_nhdsGT hq1
  have hv {v : ℝ} (hv : v ∈ Ioo q 1) : ξ' v ∈ Icc (ξ' q) (ξ' 1) :=
    have h : v ∈ Icc (0 : ℝ) 1 := ⟨hq0.trans hv.1.le, hv.2.le⟩
    ⟨hzm hqm h hv.1.le, hzm h (right_mem_Icc.2 zero_le_one) hv.2.le⟩
  have hsub : Tendsto (fun v => v - q) (𝓝[>] q) (𝓝 0) :=
    ((continuous_sub_right q).tendsto' q 0 (sub_self q)).mono_left nhdsWithin_le_nhds
  have hz : Tendsto ξ' (𝓝[>] q) (𝓝[Icc (ξ' q) (ξ' 1)] (ξ' q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hIoo.mono fun v => hv⟩
    refine (((h1.mul hsub).add_const (ξ' q)).congr' (hIoo.mono fun v hv => ?_)).trans_eq (by simp)
    rw [div_mul_cancel₀ _ (sub_pos.2 hv.1).ne', sub_add_cancel]
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => (D₂ + D ^ 2) ^ 2 * (|a| + 1) ^ 2) (hIoo.mono fun v h => ?_) ?_ (integrable_const _)
      (ae_of_all _ fun θ => ?_)
  · exact (((integrable_integral_oneJumpSecondMoment (ν := ν) hm hf hD hf' hD₂ hzm hz0 ⟨q, hqm⟩
      ⟨v, hq0.trans h.1.le, h.2.le⟩).sub ((integrable_oneJumpSecondMoment_self (ν := ν) hm hf hD
        (ξ' 1) (ξ' q)).const_mul _)).aemeasurable.div_const _).aestronglyMeasurable
  · filter_upwards [hIoo, h1.abs.eventually_lt_const (lt_add_one |a|)] with v h h2
    refine ae_of_all _ fun θ => ?_
    have h3 : 0 < v - q := sub_pos.2 h.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h3 2), div_le_iff₀ (pow_pos h3 2)]
    refine (abs_integral_oneJumpSecondMoment_sub_le (hf θ) (hD θ) (hf' θ) (hD₂ θ) hc0 (hv h).1
      (hv h).2).trans ?_
    rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3] at h2
    rw [mul_assoc, ← mul_pow (|a| + 1), ← sq_abs (ξ' v - ξ' q)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2.le 2) (sq_nonneg _)
  · have hne : ∀ᶠ v in 𝓝[>] q, v - q ≠ 0 := hIoo.mono fun v h => (sub_pos.2 h.1).ne'
    have h3 := (((isLittleO_integral_oneJumpSecondMoment_sub (hf θ) (hD θ) (hf' θ) (hD₂ θ) (hf'' θ)
      hc0 hcT).comp_tendsto hz).trans_isBigO ((isBigO_of_div_tendsto_nhds
        (hne.mono fun v h h0 => absurd h0 h) a h1).pow 2)).tendsto_div_nhds_zero
    refine ((h3.add ((h1.pow 2).mul_const (1 / 2 * ∫ z, deriv (deriv fun x => Real.log (∫ y,
      Real.exp (f θ (x + √(ξ' 1 - ξ' q) * y)) ∂gaussianReal 0 1)) (√(ξ' q) * z) ^ 2
        ∂gaussianReal 0 1))).congr' (hne.mono fun v hv => ?_)).trans_eq (by congr 1; ring)
    simp only [Function.comp_apply]
    field

omit h0 in
/-- **The second-order term of the first variation** at a solution `q` of the replica-symmetric
equation `∫ θ, g θ (ξ'(q)) ∂ν = q`. Let `a` be the right derivative of `ξ'` at `q`, and let
`M = ∫ θ, 𝔼 F_θ''(√ξ'(q) z)² ∂ν`. For `η(x) = x ξ'(x) - ξ(x)` and `v → q` from above,
`η(v) - η(q) - ∫ θ, (∫ g θ over [ξ'(q), ξ'(v)]) ∂ν = a (1 - a M) (v - q)² / 2 + o((v - q)²)`. -/
theorem tendsto_integral_massTransferSlope_div_sq (hf'' : ∀ θ, Continuous (deriv (deriv (f θ))))
    (hzm : MonotoneOn ξ' (Icc 0 1)) (hz0 : 0 ≤ ξ' 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hξ : ∀ x ∈ Icc q 1, HasDerivWithinAt ξ (ξ' x) (Icc q 1) x)
    (hξ' : HasDerivWithinAt ξ' a (Icc q 1) q)
    (hfix : ∫ θ, oneJumpSecondMoment (f θ) (ξ' 1) (ξ' q) (ξ' q) ∂ν = q) :
    Tendsto (fun v => ((v * ξ' v - ξ v) - (q * ξ' q - ξ q) -
        ∫ θ, (∫ s in ξ' q..ξ' v, oneJumpSecondMoment (f θ) (ξ' 1) (ξ' q) s) ∂ν) / (v - q) ^ 2)
      (𝓝[>] q) (𝓝 (a * (1 - a * ∫ θ, ∫ z, deriv (deriv fun x => Real.log (∫ y,
        Real.exp (f θ (x + √(ξ' 1 - ξ' q) * y)) ∂gaussianReal 0 1)) (√(ξ' q) * z) ^ 2
          ∂gaussianReal 0 1 ∂ν) / 2)) := by
  have hle : 𝓝[>] q ≤ 𝓝[Icc q 1] q := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hq1]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hqm : q ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
  have hsub : Icc q 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hq0
  -- the slope of `ξ'` and the expansion of `ξ`
  have h1 : Tendsto (fun v => (ξ' v - ξ' q) / (v - q)) (𝓝[>] q) (𝓝 a) :=
    ((hasDerivWithinAt_iff_tendsto_slope.1 (hξ'.mono_of_mem_nhdsWithin (s := Ioi q)
      (hle self_mem_nhdsWithin))).congr fun v => by rw [slope_def_field]).mono_left
        (by rw [sdiff_singleton_eq_self self_notMem_Ioi])
  have h2 := ((isLittleO_sub_taylor_two_of_hasDerivWithinAt (convex_Icc q 1)
    (left_mem_Icc.2 hq1.le) hξ hξ').mono hle).tendsto_div_nhds_zero
  have hmem : ∀ᶠ v in 𝓝[>] q, 0 < v - q ∧ v ∈ Icc q 1 := by
    filter_upwards [Ioo_mem_nhdsGT hq1] with v hv using ⟨sub_pos.2 hv.1, hv.1.le, hv.2.le⟩
  have h3 := tendsto_integral_oneJumpSecondMoment_remainder (ν := ν) hm hf hD hf' hD₂ hf'' hzm hz0
    hq0 hq1 h1
  refine (((h1.sub h2).sub_const (a / 2)).sub h3 |>.congr' ?_).trans_eq (by congr 1; ring)
  filter_upwards [hmem] with v hv
  have h4 := integrable_integral_oneJumpSecondMoment (ν := ν) hm hf hD hf' hD₂ hzm hz0 ⟨q, hqm⟩
    ⟨v, hsub hv.2⟩
  have h5 := integrable_oneJumpSecondMoment_self (ν := ν) hm hf hD (ξ' 1) (ξ' q)
  have hne := hv.1.ne'
  rw [integral_div, integral_sub h4 (h5.const_mul _), integral_const_mul, hfix]
  simp only [smul_eq_mul]
  field

/-- **The instability of a replica-symmetric order parameter.** Let `q < 1` solve the
replica-symmetric equation `∫ θ, 𝔼 F_θ'(√ξ'(q) z)² ∂ν = q`, where
`F_θ x = log 𝔼 exp f_θ(x + √(ξ'(1) - ξ'(q)) y)`. Suppose that `ξ'` has the right derivative `a > 0`
at `q` and that `a ∫ θ, 𝔼 F_θ''(√ξ'(q) z)² ∂ν > 1`. Then there is `v > q` such that every small mass
at `v` in place of `q` lowers the mean Parisi functional. -/
theorem exists_eventually_integral_parisiFunctionalOfLaw_mix_lt_dirac
    (hf'' : ∀ θ, Continuous (deriv (deriv (f θ))))
    (hzm : MonotoneOn ξ' (Icc 0 1)) (hz0 : 0 ≤ ξ' 0)
    (hCy : ContinuousOn (fun x => x * ξ' x - ξ x) (Icc 0 1)) (q : Icc (0 : ℝ) 1) (hq1 : (q : ℝ) < 1)
    (hξ : ∀ x ∈ Icc (q : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc q 1) x) (ha : 0 < a)
    (hξ' : HasDerivWithinAt ξ' a (Icc q 1) q)
    (hfix : ∫ θ, ∫ z, deriv (fun x => Real.log (∫ y, Real.exp (f θ (x + √(ξ' 1 - ξ' q) * y))
      ∂gaussianReal 0 1)) (√(ξ' q) * z) ^ 2 ∂gaussianReal 0 1 ∂ν = q)
    (hAT : 1 < a * ∫ θ, ∫ z, deriv (deriv fun x => Real.log (∫ y,
      Real.exp (f θ (x + √(ξ' 1 - ξ' q) * y)) ∂gaussianReal 0 1)) (√(ξ' q) * z) ^ 2
        ∂gaussianReal 0 1 ∂ν) :
    ∃ v : Icc (0 : ℝ) 1, q < v ∧ ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∫ θ, parisiFunctionalOfLaw (f θ) ξ' (fun x => x * ξ' x - ξ x)
          (ENNReal.ofReal (1 - e) • Measure.dirac q + ENNReal.ofReal e • Measure.dirac v) ∂ν <
        ∫ θ, parisiFunctionalOfLaw (f θ) ξ' (fun x => x * ξ' x - ξ x) (Measure.dirac q) ∂ν := by
  have h := tendsto_integral_massTransferSlope_div_sq hm hf hD hf' hD₂ hf'' hzm hz0 q.property.1
    hq1 hξ hξ' (by simpa only [oneJumpSecondMoment_self] using hfix)
  obtain ⟨v, hv, hqv, hv1⟩ := ((h.eventually_lt_const (u := 0) (by
    nlinarith [mul_pos ha (sub_pos.2 hAT)])).and (Ioo_mem_nhdsGT hq1)).exists
  have hv' := (div_neg_iff.1 hv).resolve_left fun h => absurd h.2 (sq_nonneg _).not_gt
  refine ⟨⟨v, q.property.1.trans hqv.le, hv1.le⟩, hqv, ?_⟩
  have h1 := tendsto_integral_parisiFunctionalOfLaw_mix_sub_div hm h0 hf hD hf' hD₂ hzm hz0 hCy q
    ⟨v, q.property.1.trans hqv.le, hv1.le⟩
  filter_upwards [h1.eventually_lt_const (u := 0) (by linarith [hv'.1]), self_mem_nhdsWithin]
    with e he he0
  exact sub_neg.1 ((div_neg_iff.1 he).resolve_left fun h => absurd h.2 (mem_Ioi.1 he0).not_gt).1

end Family

/-- **The criterion for one terminal function.** -/
theorem forall_parisiFunctionalOfLaw_dirac_le_iff {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hconv : ConvexOn ℝ univ f)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1))
    (c : Icc (0 : ℝ) 1) :
    (∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy (Measure.dirac c) ≤ parisiFunctionalOfLaw f Cz Cy μ) ↔
    ∀ v ∈ Icc (0 : ℝ) 1,
      ∫ s in Cz c..Cz v, oneJumpSecondMoment f (Cz 1) (Cz c) s ≤ Cy v - Cy c := by
  simpa using forall_integral_parisiFunctionalOfLaw_dirac_le_iff (ν := Measure.dirac ())
    (f := fun _ => f) (hf.continuous.measurable.comp measurable_snd) (integrable_const _)
    (fun _ => hf) (fun _ => hD) (fun _ => hf') (fun _ => hD₂) (fun _ => hconv) hzm hz0 hCy c

/-- **Replica symmetry is a condition in one variable.** The Parisi infimum is the value of the
functional at the point mass at `q` if and only if the integral of the second moments for one jump
at `Cz q` over `[Cz q, Cz v]` is at most `Cy v - Cy q` for all `v ∈ [0, 1]`. -/
theorem parisiInfimum_eq_dirac_iff (hzc : ContinuousOn Cz (Icc 0 1))
    (hCy : ContinuousOn Cy (Icc 0 1)) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (q : Icc (0 : ℝ) 1) :
    parisiInfimum Cz Cy =
        parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy (Measure.dirac q) ↔
      ∀ v ∈ Icc (0 : ℝ) 1, ∫ s in Cz q..Cz v,
        oneJumpSecondMoment (fun x => Real.log (2 * Real.cosh x)) (Cz 1) (Cz q) s ≤
          Cy v - Cy q := by
  have h := Real.log_two_mul_cosh_add_derivative_bounds 0
  simp only [add_zero] at h
  obtain ⟨hf, hD, hf', hD₂, hconv⟩ := h
  have hL := isLeast_parisiInfimum hzc hCy hzm hz0
  rw [← forall_parisiFunctionalOfLaw_dirac_le_iff hf hD hf' hD₂ hconv hzm hz0 hCy q]
  refine ⟨fun h μ => h ▸ hL.2 (mem_range_self μ), fun h => le_antisymm
    (hL.2 (mem_range_self (⟨Measure.dirac q, inferInstance⟩ : ProbabilityMeasure (Icc (0 : ℝ) 1))))
    ?_⟩
  obtain ⟨μ, hμ⟩ := hL.1
  exact (h μ).trans_eq hμ

end SpinGlasses
