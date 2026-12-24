/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.DistributionFunctionFubini
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.FirstOrderCondition
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightFunctionTangent

/-!
# The first-order condition for the Parisi measure

Let `F(μ) = V(Cz ∘ q) - (Cy 1 - ∫ Cy dμ) / 2` be the Parisi functional of a law `μ` on `[0, 1]`, for
a convex terminal function `f` with bounded first and second derivatives. Let `G t` be the second
moment of the derivative at the time `t` for the law `μ`. The **potential** of `μ` is the function
`Ψ x = Cy x - ∫ G over [0, Cz x]` on `[0, 1]`. The first variation of `F` at `μ` in the direction of
a law `ν` is `(∫ Ψ dν - ∫ Ψ dμ) / 2`, and `F` is convex. So `μ` minimizes `F` if and only if the
potential is at least its mean `∫ Ψ dμ` at all points of `[0, 1]`. The potential of a minimizer is
equal to its mean on the support of `μ`. So `μ` is a minimizer if and only if its support consists
of minimum points of its potential.

For the Sherrington-Kirkpatrick model and the mixed `p`-spin models, conditions of this kind are due
to Auffinger and Chen and to Jagannath and Tobasco, who use the Parisi equation in continuous time.
Here only recursions with finitely many levels and their limits are used, and `f`, `Cz` and `Cy` are
general.

## Main declarations

* `SpinGlasses.parisiPotential`: the potential of a law.
* `SpinGlasses.half_integral_parisiPotential_sub_le`: the tangent of the functional.
* `SpinGlasses.tendsto_parisiFunctionalOfLaw_sub_div`: the first variation.
* `SpinGlasses.forall_parisiFunctionalOfLaw_le_iff`: the first-order condition.
* `SpinGlasses.ae_parisiPotential_eq_of_forall_le`,
  `SpinGlasses.parisiPotential_eq_of_mem_support`: equality on the support of the minimizer.

## References

* A. Auffinger, W.-K. Chen, *On properties of Parisi measures*, 2015.
* A. Jagannath, I. Tobasco, *A dynamic programming approach to the Parisi functional*, 2016.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f Cz Cy : ℝ → ℝ} {D D₂ : ℝ}

/-- The law of the variance `Cz x` for a point `x` of `[0, 1]` with the law `μ`. -/
local notation "𝓥[" Cz ", " μ "]" => Measure.map (fun x : Icc (0 : ℝ) 1 => Cz x) μ

/-- **The potential of a law** `μ` on `[0, 1]`: the value of `Cy` at `x`, minus the integral over
`[0, Cz x]` of the second moments of the derivative for the law `μ`. -/
noncomputable def parisiPotential (f Cz Cy : ℝ → ℝ) (μ : Measure (Icc (0 : ℝ) 1)) (x : ℝ) : ℝ :=
  Cy x - ∫ t in 0..Cz x, parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t

theorem parisiPotential_def (f Cz Cy : ℝ → ℝ) (μ : Measure (Icc (0 : ℝ) 1)) (x : ℝ) :
    parisiPotential f Cz Cy μ x = Cy x - ∫ t in 0..Cz x,
      parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t := rfl

/-- The law of the path `Cz ∘ q`, where `q` is the quantile function of `μ`. -/
theorem map_comp_quantile_eq_map (hzm : MonotoneOn Cz (Icc 0 1)) (μ : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] : (volume.restrict (Ioo (0 : ℝ) 1)).map
      (fun u => Cz ((μ.map (↑)).quantile u)) = 𝓥[Cz, μ] := by
  obtain ⟨g, hg, hCg⟩ := hzm.exists_monotone_extension
    ⟨Cz 0, forall_mem_image.2 fun x hx => hzm ⟨le_rfl, zero_le_one⟩ hx hx.1⟩
    ⟨Cz 1, forall_mem_image.2 fun x hx => hzm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have hq := isMonotonePath_quantile μ
  calc _ = (volume.restrict (Ioo (0 : ℝ) 1)).map (g ∘ (μ.map (↑)).quantile) :=
        Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
          hCg (hq.mem_Icc u hu))
    _ = (μ.map (↑)).map g := by
        rw [← AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable hq.aemeasurable,
          map_quantile_subtypeVal]
    _ = 𝓥[Cz, μ] := by
        rw [Measure.map_map hg.measurable measurable_subtypeVal]
        exact congrArg (Measure.map · μ) (funext fun x => (hCg x.property).symm)

private theorem measurable_variance (hzm : MonotoneOn Cz (Icc 0 1)) :
    Measurable fun x : Icc (0 : ℝ) 1 => Cz x :=
  Monotone.measurable fun x y hxy => hzm x.property y.property hxy

private theorem isProbabilityMeasure_map_variance (hzm : MonotoneOn Cz (Icc 0 1))
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] : IsProbabilityMeasure 𝓥[Cz, μ] :=
  (Measure.isProbabilityMeasure_map_iff (measurable_variance hzm).aemeasurable).2 inferInstance

/-- The distribution function of the variance is an admissible weight function. -/
theorem weight_map_variance (hzm : MonotoneOn Cz (Icc 0 1))
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    MonotoneOn (fun t => 𝓥[Cz, μ].real (Iic t)) (Icc 0 (Cz 1)) ∧
      MapsTo (fun t => 𝓥[Cz, μ].real (Iic t)) (Icc 0 (Cz 1)) (Icc 0 1) := by
  have := isProbabilityMeasure_map_variance hzm μ
  exact ⟨(monotone_measureReal_Iic _).monotoneOn _,
    fun _ _ => ⟨measureReal_nonneg, measureReal_le_one⟩⟩

section Potential

variable (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
include hzm hz0

private theorem mem_Icc_of_monotoneOn (x : Icc (0 : ℝ) 1) : Cz x ∈ Icc 0 (Cz 1) :=
  ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) x.property x.property.1),
    hzm x.property (right_mem_Icc.2 zero_le_one) x.property.2⟩

variable (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
  (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
include hf hD hf' hD₂

/-- The integral in the potential is a nondecreasing function on `[0, 1]`. -/
private theorem monotone_integral_secondMoment (μ : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] : Monotone fun x : Icc (0 : ℝ) 1 => ∫ t in 0..Cz x,
      parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t := by
  intro x y hxy
  have hw := weight_map_variance hzm μ
  have hx := mem_Icc_of_monotoneOn hzm hz0 x
  have hy := mem_Icc_of_monotoneOn hzm hz0 y
  have h0 : (0 : ℝ) ∈ Icc 0 (Cz 1) := left_mem_Icc.2 (hx.1.trans hx.2)
  refine intervalIntegral.integral_mono_interval le_rfl hx.1 (hzm x.property y.property hxy) ?_
    (intervalIntegrable_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2 h0 hy)
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
    (parisiDerivSecondMomentOfWeight_mem_Icc hf hD hf' hD₂ hw.1 hw.2
      ⟨ht.1.le, ht.2.trans hy.2⟩).1

private theorem integrable_integral_secondMoment (μ ν : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : Integrable (fun x : Icc (0 : ℝ) 1 =>
      ∫ t in 0..Cz x, parisiDerivSecondMomentOfWeight f (Cz 1)
        (fun t => 𝓥[Cz, μ].real (Iic t)) t) ν := by
  have h := monotone_integral_secondMoment hzm hz0 hf hD hf' hD₂ μ
  exact .of_mem_Icc _ _ h.measurable.aemeasurable
    (ae_of_all _ fun x => ⟨h (show ⟨0, by simp⟩ ≤ x from x.property.1),
      h (show x ≤ ⟨1, by simp⟩ from x.property.2)⟩)

/-- The potential is integrable. -/
theorem integrable_parisiPotential (hCy : ContinuousOn Cy (Icc 0 1)) (μ ν : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun x : Icc (0 : ℝ) 1 => parisiPotential f Cz Cy μ x) ν :=
  ((BoundedContinuousFunction.mkOfCompact ⟨_, hCy.domRestrict⟩).integrable ν).sub
    (integrable_integral_secondMoment hzm hz0 hf hD hf' hD₂ μ ν)

/-- If `Cz` is continuous, then the potential is continuous. -/
theorem continuous_parisiPotential (hCy : ContinuousOn Cy (Icc 0 1))
    (hCz : ContinuousOn Cz (Icc 0 1)) (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] :
    Continuous fun x : Icc (0 : ℝ) 1 => parisiPotential f Cz Cy μ x := by
  have hw := weight_map_variance hzm μ
  have hT : 0 ≤ Cz 1 := (mem_Icc_of_monotoneOn hzm hz0 ⟨1, by simp⟩).1
  have h0 : (0 : ℝ) ∈ Icc 0 (Cz 1) := left_mem_Icc.2 hT
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2 h0
      (right_mem_Icc.2 hT)) left_mem_uIcc
  rw [uIcc_of_le hT] at hprim
  exact hCy.domRestrict.sub (hprim.comp_continuous hCz.domRestrict (mem_Icc_of_monotoneOn hzm hz0))

/-- **A bound of the potential** that depends on `f` only through the bound of its derivative. -/
theorem abs_parisiPotential_le {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |Cy x| ≤ M)
    (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] (x : Icc (0 : ℝ) 1) :
    |parisiPotential f Cz Cy μ x| ≤ M + D ^ 2 * Cz 1 := by
  have hw := weight_map_variance hzm μ
  have hx := mem_Icc_of_monotoneOn hzm hz0 x
  rw [parisiPotential_def]
  refine (abs_sub _ _).trans (add_le_add (hM x x.property) ?_)
  have h (t : ℝ) (ht : t ∈ uIoc 0 (Cz x)) : ‖parisiDerivSecondMomentOfWeight f (Cz 1)
      (fun t => 𝓥[Cz, μ].real (Iic t)) t‖ ≤ D ^ 2 := by
    rw [uIoc_of_le hx.1] at ht
    have h := parisiDerivSecondMomentOfWeight_mem_Icc hf hD hf' hD₂ hw.1 hw.2
      ⟨ht.1.le, ht.2.trans hx.2⟩
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
  rw [sub_zero, abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_left hx.2 (sq_nonneg D)

/-- The integral of the distribution function of the variance for a law `ν` against the second
moments for the law `μ`, in terms of the potential of `μ`. -/
private theorem integral_measureReal_Iic_mul_secondMoment (hCy : ContinuousOn Cy (Icc 0 1))
    (μ ν : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ t in 0..Cz 1, 𝓥[Cz, ν].real (Iic t) *
      parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t =
        (∫ t in 0..Cz 1,
          parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t) +
        (∫ x, parisiPotential f Cz Cy μ x ∂ν - ∫ x, Cy x ∂ν) := by
  set G := parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) with hG
  have hw := weight_map_variance hzm μ
  have := isProbabilityMeasure_map_variance hzm ν
  have hmem := mem_Icc_of_monotoneOn hzm hz0
  have hT : 0 ≤ Cz 1 := (hmem ⟨1, by simp⟩).1
  have h0 : (0 : ℝ) ∈ Icc 0 (Cz 1) := left_mem_Icc.2 hT
  have h1 : Cz 1 ∈ Icc 0 (Cz 1) := right_mem_Icc.2 hT
  have hi {a b : ℝ} (ha : a ∈ Icc 0 (Cz 1)) (hb : b ∈ Icc 0 (Cz 1)) :=
    intervalIntegrable_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2 ha hb
  have hcz := measurable_variance hzm
  have hprim : ContinuousOn (fun s => ∫ t in s..Cz 1, G t) (Icc 0 (Cz 1)) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hi h0 h1) left_mem_uIcc
    rw [uIcc_of_le hT] at this
    exact ((continuousOn_const (c := ∫ t in 0..Cz 1, G t)).sub this).congr fun s hs =>
      (intervalIntegral.integral_interval_sub_left (hi h0 h1) (hi h0 hs)).symm
  have hae : ∀ᵐ s ∂𝓥[Cz, ν], s ∈ Icc 0 (Cz 1) :=
    (ae_map_iff hcz.aemeasurable measurableSet_Icc).2 (ae_of_all _ hmem)
  have hsm := hprim.aestronglyMeasurable (μ := 𝓥[Cz, ν]) measurableSet_Icc
  rw [Measure.restrict_eq_self_of_ae_mem hae] at hsm
  rw [integral_measureReal_Iic_mul hT hae (hi h0 h1), integral_map hcz.aemeasurable hsm]
  have e (x : Icc (0 : ℝ) 1) : ∫ t in Cz x..Cz 1, G t =
      (∫ t in 0..Cz 1, G t) - ∫ t in 0..Cz x, G t :=
    (intervalIntegral.integral_interval_sub_left (hi h0 h1) (hi h0 (hmem x))).symm
  have hJ : Integrable (fun x : Icc (0 : ℝ) 1 => ∫ t in 0..Cz x, G t) ν :=
    integrable_integral_secondMoment hzm hz0 hf hD hf' hD₂ μ ν
  have hY : Integrable (fun x : Icc (0 : ℝ) 1 => Cy x) ν :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hCy.domRestrict⟩).integrable ν
  simp only [e, parisiPotential_def, ← hG]
  rw [integral_sub (integrable_const _) hJ, integral_sub hY hJ, integral_const, probReal_univ,
    one_smul]
  ring

/-- **The first variation as an integral of the potential.** The integral of the difference of the
distribution functions of two laws `ν` and `ν'` against the second moments for the law `μ` is a
difference of integrals of the potential of `μ`. -/
theorem integral_measureReal_Iic_sub_mul_eq (hCy : ContinuousOn Cy (Icc 0 1))
    (μ ν ν' : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] :
    ∫ t in 0..Cz 1, (𝓥[Cz, ν'].real (Iic t) - 𝓥[Cz, ν].real (Iic t)) *
      parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t =
        (∫ x, parisiPotential f Cz Cy μ x ∂ν' - ∫ x, Cy x ∂ν') -
          (∫ x, parisiPotential f Cz Cy μ x ∂ν - ∫ x, Cy x ∂ν) := by
  have hw := weight_map_variance hzm μ
  have hu := (uIcc_of_le (mem_Icc_of_monotoneOn hzm hz0 ⟨1, by simp⟩).1).le
  have hi (ν : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] : IntervalIntegrable
      (fun t => 𝓥[Cz, ν].real (Iic t) *
        parisiDerivSecondMomentOfWeight f (Cz 1) (fun t => 𝓥[Cz, μ].real (Iic t)) t)
          volume 0 (Cz 1) :=
    ((weight_map_variance hzm ν).1.mono hu).intervalIntegrable.mul_continuousOn
      ((continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2).mono hu)
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hi ν') (hi ν),
    integral_measureReal_Iic_mul_secondMoment hzm hz0 hf hD hf' hD₂ hCy μ ν,
    integral_measureReal_Iic_mul_secondMoment hzm hz0 hf hD hf' hD₂ hCy μ ν']
  ring

variable (hconv : ConvexOn ℝ univ f) (hCy : ContinuousOn Cy (Icc 0 1))
include hconv hCy

/-- **The tangent of the Parisi functional at a law.** For all laws `μ` and `ν` on `[0, 1]`,
`F(ν) ≥ F(μ) + (∫ Ψ dν - ∫ Ψ dμ) / 2` with the potential `Ψ` of `μ`. -/
theorem half_integral_parisiPotential_sub_le (μ ν : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫ x, parisiPotential f Cz Cy μ x ∂ν - ∫ x, parisiPotential f Cz Cy μ x ∂μ) / 2 ≤
      parisiFunctionalOfLaw f Cz Cy ν - parisiFunctionalOfLaw f Cz Cy μ := by
  have hμ := (isMonotonePath_quantile μ).comp_monotoneOn hzm hz0
  have h := hμ.integral_measureReal_Iic_sub_mul_le
    ((isMonotonePath_quantile ν).comp_monotoneOn hzm hz0) hf hD hf' hD₂ hconv
  rw [map_comp_quantile_eq_map hzm μ, map_comp_quantile_eq_map hzm ν,
    integral_measureReal_Iic_sub_mul_eq hzm hz0 hf hD hf' hD₂ hCy μ μ ν] at h
  rw [parisiFunctionalOfLaw_def, parisiFunctionalOfLaw_def]
  linarith

/-- **The first variation of the Parisi functional.** The derivative at `e = 0` along the laws
`(1 - e) μ + e ν` is `(∫ Ψ dν - ∫ Ψ dμ) / 2` with the potential `Ψ` of `μ`. -/
theorem tendsto_parisiFunctionalOfLaw_sub_div (μ ν : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Tendsto (fun e : ℝ => (parisiFunctionalOfLaw f Cz Cy
      (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • ν) - parisiFunctionalOfLaw f Cz Cy μ) / e)
        (𝓝[>] 0) (𝓝 ((∫ x, parisiPotential f Cz Cy μ x ∂ν -
          ∫ x, parisiPotential f Cz Cy μ x ∂μ) / 2)) := by
  have hprob {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
      IsProbabilityMeasure (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • ν) :=
    ⟨by simp [← ENNReal.ofReal_add (sub_nonneg.2 he.2.le) he.1.le]⟩
  have hcz := measurable_variance hzm
  have hμ := (isMonotonePath_quantile μ).comp_monotoneOn hzm hz0
  have h := hμ.tendsto_monotonePathRecursion_sub_div
    ((isMonotonePath_quantile ν).comp_monotoneOn hzm hz0) hf hD hf' hD₂ hconv
    (Q := fun e u => Cz (((ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • ν).map (↑)).quantile u))
    (fun e he => by
      have := hprob he
      exact (isMonotonePath_quantile _).comp_monotoneOn hzm hz0) fun e he t => by
      have := hprob he
      have := isProbabilityMeasure_map_variance hzm μ
      have := isProbabilityMeasure_map_variance hzm ν
      have := Measure.smul_finite 𝓥[Cz, μ] (ENNReal.ofReal_ne_top (r := 1 - e))
      have := Measure.smul_finite 𝓥[Cz, ν] (ENNReal.ofReal_ne_top (r := e))
      rw [map_comp_quantile_eq_map hzm μ, map_comp_quantile_eq_map hzm ν,
        map_comp_quantile_eq_map hzm, Measure.map_add _ _ hcz, Measure.map_smul _
          hcz.aemeasurable, Measure.map_smul _ hcz.aemeasurable, measureReal_add_apply
            (measure_ne_top _ _) (measure_ne_top _ _), measureReal_ennreal_smul_apply,
        measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sub_nonneg.2 he.2.le),
        ENNReal.toReal_ofReal he.1.le]
  rw [map_comp_quantile_eq_map hzm μ, map_comp_quantile_eq_map hzm ν,
    integral_measureReal_Iic_sub_mul_eq hzm hz0 hf hD hf' hD₂ hCy μ μ ν] at h
  refine ((h.add_const ((∫ x, Cy x ∂ν - ∫ x, Cy x ∂μ) / 2)).congr' ?_).trans_eq
    (by congr 1; ring)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  have hYi (ν : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure ν] :
      Integrable (fun x : Icc (0 : ℝ) 1 => Cy x) ν :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hCy.domRestrict⟩).integrable ν
  rw [parisiFunctionalOfLaw_def, parisiFunctionalOfLaw_def, integral_add_measure
    ((hYi μ).smul_measure ENNReal.ofReal_ne_top) ((hYi ν).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 he.2.le),
    ENNReal.toReal_ofReal he.1.le, smul_eq_mul, smul_eq_mul]
  field [he.1.ne']

/-- The difference quotients of the first variation have a bound that depends on `f` only
through the bound of its derivative. -/
theorem abs_parisiFunctionalOfLaw_sub_div_le {M : ℝ}
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |Cy x| ≤ M) (μ μ' : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] {e : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) :
    |(parisiFunctionalOfLaw f Cz Cy (ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • μ') -
      parisiFunctionalOfLaw f Cz Cy μ) / e| ≤ M + D ^ 2 * Cz 1 := by
  set μe := ENNReal.ofReal (1 - e) • μ + ENNReal.ofReal e • μ'
  have : IsProbabilityMeasure μe :=
    ⟨by simp [μe, ← ENNReal.ofReal_add (sub_nonneg.2 he.2.le) he.1.le]⟩
  have hi (μ₁ μ₂ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :=
    integrable_parisiPotential hzm hz0 hf hD hf' hD₂ hCy μ₁ μ₂
  have hb (μ₁ μ₂ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
      |∫ x, parisiPotential f Cz Cy μ₁ x ∂μ₂| ≤ M + D ^ 2 * Cz 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ₂)
      (f := fun x : Icc (0 : ℝ) 1 => parisiPotential f Cz Cy μ₁ x) (ae_of_all _
      (abs_parisiPotential_le hzm hz0 hf hD hf' hD₂ hM μ₁))
  have hs (μ₁ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ₁] :
      ∫ x, parisiPotential f Cz Cy μ₁ x ∂μe =
        (1 - e) * ∫ x, parisiPotential f Cz Cy μ₁ x ∂μ +
          e * ∫ x, parisiPotential f Cz Cy μ₁ x ∂μ' := by
    rw [integral_add_measure ((hi μ₁ μ).smul_measure ENNReal.ofReal_ne_top)
      ((hi μ₁ μ').smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.2 he.2.le), ENNReal.toReal_ofReal he.1.le, smul_eq_mul,
      smul_eq_mul]
  have htan (μ₁ μ₂ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :=
    half_integral_parisiPotential_sub_le hzm hz0 hf hD hf' hD₂ hconv hCy μ₁ μ₂
  have h1 := htan μ μe
  have h2 := htan μe μ
  rw [hs] at h1 h2
  have b1 := mul_le_mul_of_nonneg_left (abs_le.1 (hb μ μ)).2 he.1.le
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 (hb μ μ')).1 he.1.le
  have b3 := mul_le_mul_of_nonneg_left (abs_le.1 (hb μe μ)).1 he.1.le
  have b4 := mul_le_mul_of_nonneg_left (abs_le.1 (hb μe μ')).2 he.1.le
  rw [abs_div, abs_of_pos he.1, div_le_iff₀ he.1, abs_le]
  constructor <;> linarith

/-- **The first-order condition for the Parisi measure.** Let `f` be convex with bounded first and
second derivatives. A law `μ` on `[0, 1]` minimizes the Parisi functional if and only if the
potential of `μ` is at least its mean at every point of `[0, 1]`. -/
theorem forall_parisiFunctionalOfLaw_le_iff (μ : Measure (Icc (0 : ℝ) 1))
    [IsProbabilityMeasure μ] :
    (∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν) ↔
    ∀ x ∈ Icc (0 : ℝ) 1, ∫ y, parisiPotential f Cz Cy μ y ∂μ ≤ parisiPotential f Cz Cy μ x := by
  rw [forall_le_iff_forall_integral_le_of_tangent one_half_pos
    (fun ν _ => integrable_parisiPotential hzm hz0 hf hD hf' hD₂ hCy μ ν)
    (fun ν _ => (half_integral_parisiPotential_sub_le hzm hz0 hf hD hf' hD₂ hconv hCy μ ν).trans_eq'
      (by ring)) fun x => ?_, Subtype.forall]
  have h := tendsto_parisiFunctionalOfLaw_sub_div hzm hz0 hf hD hf' hD₂ hconv hCy μ
    (Measure.dirac x)
  rw [integral_dirac] at h
  exact h.trans_eq (by congr 1; ring)

/-- **The potential of a minimizer is almost everywhere equal to its mean.** -/
theorem ae_parisiPotential_eq_of_forall_le {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν) :
    ∀ᵐ x : Icc (0 : ℝ) 1 ∂μ,
      parisiPotential f Cz Cy μ x = ∫ y, parisiPotential f Cz Cy μ y ∂μ :=
  ae_eq_integral_of_forall_integral_le (integrable_parisiPotential hzm hz0 hf hD hf' hD₂ hCy
    μ μ) fun x => (forall_parisiFunctionalOfLaw_le_iff hzm hz0 hf hD hf' hD₂ hconv hCy μ).1 hμ x
      x.property

/-- **The support of the minimizer consists of minimum points of its potential.** Here `Cz` is
continuous, so the potential is continuous. -/
theorem parisiPotential_eq_of_mem_support (hCz : ContinuousOn Cz (Icc 0 1))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν) {x : Icc (0 : ℝ) 1}
    (hx : x ∈ μ.support) :
    parisiPotential f Cz Cy μ x = ∫ y, parisiPotential f Cz Cy μ y ∂μ :=
  eq_integral_of_mem_support_of_forall_integral_le
    (continuous_parisiPotential hzm hz0 hf hD hf' hD₂ hCy hCz μ)
      (integrable_parisiPotential hzm hz0 hf hD hf' hD₂ hCy μ μ)
        (fun x => (forall_parisiFunctionalOfLaw_le_iff hzm hz0 hf hD hf' hD₂ hconv hCy μ).1 hμ x
          x.property) hx

end Potential

end SpinGlasses
