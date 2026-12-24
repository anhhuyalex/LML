/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfStepWeight
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureOptimality
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.TerminalSecondMomentBound

/-!
# The support of a Parisi measure

The first-order condition says that the support of a minimizer `μ` of the Parisi functional consists
of minimum points of its potential. In a mixed `p`-spin model `Cz = ξ'` and `Cy' x = x * Cz' x`, so
the derivative of the potential at `x` is `(x - G (Cz x)) * Cz' x`, where `G t` is the second moment
of the derivative at the time `t`. This gives the following statements for the points `x` of the
support with `Cz' x > 0`.

* `G (Cz x) = x` if `x < 1`. For a point mass this is the fixed point equation of the
  replica-symmetric order parameter. In general, every point of the support solves such an equation.
* `x ≤ 1 - exp (-Cz 1) * (1 - tanh² h)` for the terminal function `log (2 cosh (x + h))`. So the
  support does not come close to `1`, and there is an explicit bound.

For a point mass, the potential is an integral of `SpinGlasses.oneJumpSecondMoment`, and the
first-order condition is the known criterion for a replica-symmetric minimizer.

## Main results

* `SpinGlasses.hasDerivWithinAt_parisiPotential`: the derivative of the potential.
* `SpinGlasses.parisiDerivSecondMomentOfWeight_eq_of_mem_support`,
  `SpinGlasses.le_parisiDerivSecondMomentOfWeight_of_mem_support`: the equation on the support.
* `SpinGlasses.le_one_sub_exp_neg_of_mem_support`: the largest point of the support.
* `SpinGlasses.parisiPotential_dirac_sub`: the potential of a point mass.
* `SpinGlasses.parisiInfimum_eq_dirac_iff`: replica symmetry as a condition in one variable.

## References

* A. Auffinger, W.-K. Chen, *On properties of Parisi measures*, 2015.
* A. Jagannath, I. Tobasco, *A dynamic programming approach to the Parisi functional*, 2016.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f Cz Cy : ℝ → ℝ} {D D₂ c c' : ℝ}

/-- The second moment of the derivative at the time `Cz x` for the law `μ`. -/
local notation "𝔾[" f ", " Cz ", " μ "; " x "]" => parisiDerivSecondMomentOfWeight f (Cz 1)
  (fun t => Measure.real (Measure.map (fun x : Icc (0 : ℝ) 1 => Cz x) μ) (Iic t)) (Cz x)

section Support

variable (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hf : Differentiable ℝ f)
  (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
  (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
include hzm hz0 hf hD hf' hD₂

/-- **The derivative of the potential** at `x ∈ [0, 1]` within `[0, 1]`. -/
theorem hasDerivWithinAt_parisiPotential {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hCz : HasDerivWithinAt Cz c (Icc 0 1) x) (hCy : HasDerivWithinAt Cy c' (Icc 0 1) x) :
    HasDerivWithinAt (parisiPotential f Cz Cy μ) (c' - 𝔾[f, Cz, μ; x] * c) (Icc 0 1) x := by
  have hmem : MapsTo Cz (Icc 0 1) (Icc 0 (Cz 1)) := fun x hx =>
    ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) hx hx.1),
      hzm hx (right_mem_Icc.2 zero_le_one) hx.2⟩
  have hw := weight_map_variance hzm μ
  have h0 : (0 : ℝ) ∈ Icc 0 (Cz 1) := left_mem_Icc.2 ((hmem hx).1.trans (hmem hx).2)
  have : Fact (Cz x ∈ Icc 0 (Cz 1)) := ⟨hmem hx⟩
  have hc := continuousOn_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2
  exact hCy.sub ((intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_parisiDerivSecondMomentOfWeight hf hD hf' hD₂ hw.1 hw.2 h0 (hmem hx))
    (t := Icc 0 (Cz 1)) (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc _)
      (hc _ (hmem hx))).comp x hCz hmem)

variable (hconv : ConvexOn ℝ univ f) (hzc : ContinuousOn Cz (Icc 0 1))
  (hCy : ContinuousOn Cy (Icc 0 1)) (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
    parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν)
  {x : Icc (0 : ℝ) 1} (hx : x ∈ μ.support) (hc : 0 < c) (hCzx : HasDerivWithinAt Cz c (Icc 0 1) x)
  (hCyx : HasDerivWithinAt Cy (x * c) (Icc 0 1) x)
include hconv hzc hCy hμ hx hc hCzx hCyx

/-- **A lower bound for the second moment at a point of the support.** -/
theorem le_parisiDerivSecondMomentOfWeight_of_mem_support : (x : ℝ) ≤ 𝔾[f, Cz, μ; x] := by
  have hw := weight_map_variance hzm μ
  rcases x.property.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact (parisiDerivSecondMomentOfWeight_mem_Icc hf hD hf' hD₂ hw.1 hw.2
      ⟨hz0, hzm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one⟩).1
  have hmin := (forall_parisiFunctionalOfLaw_le_iff hzm hz0 hf hD hf' hD₂ hconv hCy μ).1 hμ
  have hd := ((hasDerivWithinAt_parisiPotential hzm hz0 hf hD hf' hD₂ (μ := μ) x.property hCzx
    hCyx).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right x.property.2)) :
      HasDerivWithinAt _ _ (Ioo 0 (x : ℝ)) x)
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp),
    nhdsWithin_Ioo_eq_nhdsLT h0] at hd
  have h1 := le_of_tendsto hd (b := 0) (by
    filter_upwards [Ioo_mem_nhdsLT h0] with y hy
    rw [slope_def_field]
    refine div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ?_) (sub_nonpos.2 hy.2.le)
    rw [parisiPotential_eq_of_mem_support hzm hz0 hf hD hf' hD₂ hconv hCy hzc hμ hx]
    exact hmin y ⟨hy.1.le, hy.2.le.trans x.property.2⟩)
  rw [← sub_mul] at h1
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_left h1 hc)

/-- **The equation at the points of the support.** If `x < 1` is a point of the support of a
minimizer, then the second moment of the derivative at the time `Cz x` is `x`. -/
theorem parisiDerivSecondMomentOfWeight_eq_of_mem_support (hx1 : (x : ℝ) < 1) :
    𝔾[f, Cz, μ; x] = x := by
  refine le_antisymm ?_ (le_parisiDerivSecondMomentOfWeight_of_mem_support hzm hz0 hf hD hf' hD₂
    hconv hzc hCy hμ hx hc hCzx hCyx)
  have hmin := (forall_parisiFunctionalOfLaw_le_iff hzm hz0 hf hD hf' hD₂ hconv hCy μ).1 hμ
  have hd := ((hasDerivWithinAt_parisiPotential hzm hz0 hf hD hf' hD₂ (μ := μ) x.property hCzx
    hCyx).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left x.property.1)) :
      HasDerivWithinAt _ _ (Ioo (x : ℝ) 1) x)
  rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp),
    nhdsWithin_Ioo_eq_nhdsGT hx1] at hd
  have h1 := ge_of_tendsto hd (b := 0) (by
    filter_upwards [Ioo_mem_nhdsGT hx1] with y hy
    rw [slope_def_field]
    refine div_nonneg (sub_nonneg.2 ?_) (sub_nonneg.2 hy.1.le)
    rw [parisiPotential_eq_of_mem_support hzm hz0 hf hD hf' hD₂ hconv hCy hzc hμ hx]
    exact hmin y ⟨x.property.1.trans hy.1.le, hy.2.le⟩)
  rw [← sub_mul] at h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h1 hc)

end Support

/-- **The largest point of the support.** For the terminal function `log (2 cosh (x + h))`, every
point `x` of the support of a minimizer with `Cz' x > 0` is at most
`1 - exp (-Cz 1) * (1 - tanh² h)`. -/
theorem le_one_sub_exp_neg_of_mem_support (h : ℝ) (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hzc : ContinuousOn Cz (Icc 0 1)) (hCy : ContinuousOn Cy (Icc 0 1))
    {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h))) Cz Cy μ ≤
        parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h))) Cz Cy ν)
    {x : Icc (0 : ℝ) 1} (hx : x ∈ μ.support) (hc : 0 < c)
    (hCzx : HasDerivWithinAt Cz c (Icc 0 1) x) (hCyx : HasDerivWithinAt Cy (x * c) (Icc 0 1) x) :
    (x : ℝ) ≤ 1 - Real.exp (-Cz 1) * (1 - Real.tanh h ^ 2) := by
  obtain ⟨hf, hD, hf', hD₂, hconv⟩ := Real.log_two_mul_cosh_add_derivative_bounds h
  have hw := weight_map_variance hzm μ
  have hx1 := hzm x.property (right_mem_Icc.2 zero_le_one) x.property.2
  have hx0 := hzm (left_mem_Icc.2 zero_le_one) x.property x.property.1
  rcases (hz0.trans (hx0.trans hx1)).eq_or_lt with hT | hT
  · -- `Cz` is not constant
    have hconst : EqOn Cz (fun _ => 0) (Icc 0 1) := fun y hy =>
      le_antisymm (hT ▸ hzm hy (right_mem_Icc.2 zero_le_one) hy.2)
        (hz0.trans (hzm (left_mem_Icc.2 zero_le_one) hy hy.1))
    exact absurd ((uniqueDiffOn_Icc_zero_one x x.property).eq_deriv _ hCzx
      ((hasDerivWithinAt_const (x : ℝ) (Icc 0 1) (0 : ℝ)).congr hconst (hconst x.property))) hc.ne'
  · exact (le_parisiDerivSecondMomentOfWeight_of_mem_support hzm hz0 hf hD hf' hD₂ hconv hzc hCy hμ
      hx hc hCzx hCyx).trans (parisiDerivSecondMomentOfWeight_log_cosh_le h hT hw.1 hw.2
        ⟨hz0.trans hx0, hx1⟩)

/-! ### Point masses -/

/-- **The potential of a point mass** at `q` is an integral of the second moments for one jump. -/
theorem parisiPotential_dirac_sub (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hz1 : 0 < Cz 1) (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Differentiable ℝ (deriv f)) (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (q v : Icc (0 : ℝ) 1) :
    parisiPotential f Cz Cy (Measure.dirac q) v - parisiPotential f Cz Cy (Measure.dirac q) q =
      Cy v - Cy q - ∫ s in Cz q..Cz v, oneJumpSecondMoment f (Cz 1) (Cz q) s := by
  have hmem (x : Icc (0 : ℝ) 1) : Cz x ∈ Icc 0 (Cz 1) :=
    ⟨hz0.trans (hzm (left_mem_Icc.2 zero_le_one) x.property x.property.1),
      hzm x.property (right_mem_Icc.2 zero_le_one) x.property.2⟩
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
  rw [← forall_parisiFunctionalOfLaw_dirac_le_iff hf hD hf' hD₂ hconv hzc hzm hz0 hCy q]
  refine ⟨fun h μ => h ▸ hL.2 (mem_range_self μ), fun h => le_antisymm
    (hL.2 (mem_range_self (⟨Measure.dirac q, inferInstance⟩ : ProbabilityMeasure (Icc (0 : ℝ) 1))))
    ?_⟩
  obtain ⟨μ, hμ⟩ := hL.1
  exact (h μ).trans_eq hμ

end SpinGlasses
