/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.DerivSecondMomentOfStepWeight
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConstantPathTangent
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyFirstVariation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldStrongConcavity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathWeights
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricFormula
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint
import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The entropy when mass is moved away from a constant path

Let `c = 𝔼 tanh² (√r Z)`. The Ising entropy `S` of the constant path `c` is attained at the constant
field `r`. Move a small mass `e` of the path from the value `c` to a value `v < 1`, which may be
larger or smaller than `c`. This file proves an upper bound of the entropy to first order in `e`:
`S(path) ≤ S(c) + (e / 2) max over t ≥ 0 of (t v - r c - ∫ γ over [r, t]) + o(e)`,
where `γ = fieldSecondMoment r`. It is stated in the following form. If the entropy of the path is
at least `S(c) + e b(e)` and `b(e)` tends to `A`, then there is a number `t ≥ 0` with
`A ≤ (t v - r c - ∫ γ over [r, t]) / 2`.

This is the first variation of the entropy
(`SpinGlasses.IsMonotonePath.exists_fields_of_add_le_isingEntropy`) for two constant paths. The
optimal field path of the constant path `c` is unique, so it is `r`, and the second field path is
constant because the second path is.

## Main results

* `SpinGlasses.exists_field_of_add_le_isingEntropy_of_map_eq_dirac`: the expansion of the entropy.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped PathLaw

variable {c r v A : ℝ}

/-- The integral over `[0, K]` of a function that is cut off before `a`. -/
private theorem integral_ite_le_mul {a K : ℝ} {g : ℝ → ℝ} (ha : a ∈ Icc 0 K)
    (hg : ContinuousOn g (Icc 0 K)) :
    IntervalIntegrable (fun s => (if a ≤ s then 1 else 0) * g s) volume 0 K ∧
      ∫ s in 0..K, (if a ≤ s then 1 else 0) * g s = ∫ s in a..K, g s := by
  have h1 : EqOn (fun _ => 0) (fun s => (if a ≤ s then 1 else 0) * g s) (Ioo 0 a) := fun s hs => by
    simp [not_le.2 hs.2]
  have h2 : EqOn g (fun s => (if a ≤ s then 1 else 0) * g s) (Ioo a K) := fun s hs => by
    simp [hs.1.le]
  have i1 : IntervalIntegrable (fun s => (if a ≤ s then 1 else 0) * g s) volume 0 a :=
    intervalIntegrable_const.congr_uIoo (by rwa [uIoo_of_le ha.1])
  have i2 : IntervalIntegrable (fun s => (if a ≤ s then 1 else 0) * g s) volume a K :=
    ((hg.mono (Icc_subset_Icc_left ha.1)).intervalIntegrable_of_Icc ha.2).congr_uIoo
      (by rwa [uIoo_of_le ha.2])
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    ← intervalIntegral.integral_congr_uIoo (by rwa [uIoo_of_le ha.1]),
    ← intervalIntegral.integral_congr_uIoo (g := fun s => _ * g s) (by rwa [uIoo_of_le ha.2])]
  simp

/-- The distribution function of a path that is almost everywhere equal to `a`. -/
private theorem measureReal_Iic_of_ae_eq_const {q : ℝ → ℝ} {a : ℝ}
    (h : q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => a) (s : ℝ) :
    𝓛[q].real (Iic s) = if a ≤ s then 1 else 0 := by
  rw [(hasLaw_dirac_of_ae_eq h).map_eq, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases hs : a ≤ s <;> simp [hs]

/-- **The first variation of the field functional for two constant field paths** `r` and `t`. -/
private theorem integral_sub_mul_parisiDerivSecondMomentOfWeight_const {K t : ℝ} (hK : 0 < K)
    (hr : r ∈ Icc 0 K) (ht : t ∈ Icc 0 K) :
    ∫ s in 0..K, ((if t ≤ s then 1 else 0) - if r ≤ s then 1 else 0) *
        parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) K
          (fun s => if r ≤ s then 1 else 0) s = -∫ s in r..t, fieldSecondMoment r s := by
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have hγ := (continuousOn_fieldSecondMoment hr.1).mono fun s (hs : s ∈ Icc 0 K) => hs.1
  have e : ∀ s ∈ uIcc 0 K, ((if t ≤ s then 1 else 0) - if r ≤ s then 1 else 0) *
      parisiDerivSecondMomentOfWeight (fun x => Real.log (Real.cosh x)) K
        (fun s => if r ≤ s then 1 else 0) s = (if t ≤ s then 1 else 0) * fieldSecondMoment r s -
          (if r ≤ s then 1 else 0) * fieldSecondMoment r s := fun s hs => by
    rw [uIcc_of_le hK.le] at hs
    have h5 := oneJumpSecondMoment_log_cosh_sub K r s 0
    simp only [sub_zero] at h5
    rw [parisiDerivSecondMomentOfWeight_eq_oneJumpSecondMoment h1 h2 h3 h4 hK hr hs, h5, sub_mul]
  have hi {a b : ℝ} (ha : a ∈ Icc 0 K) (hb : b ∈ Icc 0 K) :
      IntervalIntegrable (fieldSecondMoment r) volume a b :=
    (hγ.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub
    (integral_ite_le_mul ht hγ).1 (integral_ite_le_mul hr hγ).1, (integral_ite_le_mul ht hγ).2,
    (integral_ite_le_mul hr hγ).2]
  linarith [intervalIntegral.integral_add_adjacent_intervals (hi hr ht)
    (hi ht (right_mem_Icc.2 hK.le))]

/-- **The entropy when mass is moved away from a constant path.** Let `c = 𝔼 tanh² (√r Z)` with
`r ≥ 0`, let `v ∈ [0, 1)`, and let `Q e` be a monotone path that has the value `c` with the mass
`1 - e` and the value `v` with the mass `e`. If the entropy of `Q e` is at least `S(c) + e b(e)` for
small `e`, and `b(e)` tends to `A`, then there is `t ≥ 0` with
`A ≤ (t v - r c - ∫ γ over [r, t]) / 2`. -/
theorem exists_field_of_add_le_isingEntropy_of_map_eq_dirac (hr : 0 ≤ r)
    (hc : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1) (hv : v ∈ Ico (0 : ℝ) 1)
    {Q : ℝ → ℝ → ℝ} {b : ℝ → ℝ} (hQ : ∀ e ∈ Ioo (0 : ℝ) 1, IsMonotonePath (max c v) (Q e))
    (hlaw : ∀ e ∈ Ioo (0 : ℝ) 1, 𝓛[Q e] =
      ENNReal.ofReal (1 - e) • Measure.dirac c + ENNReal.ofReal e • Measure.dirac v)
    (hb : Tendsto b (𝓝[>] 0) (𝓝 A))
    (h : ∀ᶠ e in 𝓝[>] 0, ((isingFieldFunctional 1 (fun p => p) κ[r] + r * c / 2 + e * b e : ℝ) :
      EReal) ≤ isingEntropy (Q e)) :
    ∃ t, 0 ≤ t ∧ A ≤ (t * v - r * c - ∫ s in r..t, fieldSecondMoment r s) / 2 := by
  have hc0 : 0 ≤ c := hc ▸ (integral_tanh_sq_sqrt_mem_Icc r).1
  have hc1 : c < 1 := hc.trans_lt (integral_tanh_sq_sqrt_lt_one hr)
  -- constant paths, as step paths
  have hpath {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
      IsMonotonePath T (stepPath 1 (fun p => p) κ[a]) := (isStepPath_const ha).isMonotonePath haT
  have hval (a : ℝ) : stepPath 1 (fun p => p) κ[a] =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => a :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => stepPath_const _ hu.1.le
  have hint {g g' : ℝ → ℝ} {a a' : ℝ} (hg : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => a)
      (hg' : g' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => a') :
      ∫ u in (0 : ℝ)..1, g u * g' u = a * a' := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact (integral_congr_ae (hg.mul hg')).trans (by simp)
  -- a bound `K` of the field paths
  obtain ⟨R, hR, hRc⟩ := exists_integral_tanh_sq_sqrt_eq (c := max c v)
    ⟨hc0.trans (le_max_left _ _), max_lt hc1 hv.2⟩
  have hR0 : 0 ≤ R := (hc0.trans (le_max_left _ _)).trans hR
  have hK : 0 < max R r + 1 := by positivity
  have hrK : r ≤ max R r + 1 := (le_max_right _ _).trans (lt_add_one _).le
  obtain ⟨g, g', hg, hg', hconst, hS, hA⟩ := (hpath hc0 (le_max_left c v)
    ).exists_fields_of_add_le_isingEntropy hK.le (hRc.symm.trans_le
      (strictMonoOn_integral_tanh_sq_sqrt.monotoneOn (mem_Ici.2 hR0) (mem_Ici.2 hK.le)
        ((le_max_left _ _).trans (lt_add_one _).le))) (hpath hv.1 (le_max_right c v)) hQ
    (fun e he => by rw [hlaw e he, (hasLaw_dirac_of_ae_eq (hval c)).map_eq,
      (hasLaw_dirac_of_ae_eq (hval v)).map_eq]) hb (h.mono fun e he => by
        rwa [isingEntropy_const hr hc, ← EReal.coe_add])
  -- the first field path is `r`, and the second one is constant
  have hgr : g =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => r :=
    ((hpath hc0 (le_max_left c v)).field_ae_eq_of_isingEntropy_eq hg (hpath hr le_rfl) hS (by
      rw [isingEntropy_const hr hc, monotoneFieldFunctional_stepPath (isStepPath_const hr),
        hint (hval r) (hval c)])).trans (hval r)
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hgt : g' =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => g' (1 / 2) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu => hconst u hu _ h2 (by
      rw [stepPath_const _ hu.1.le, stepPath_const _ h2.1.le])
  refine ⟨g' (1 / 2), (hg'.mem_Icc _ h2).1, hA.trans_eq ?_⟩
  simp only [measureReal_Iic_of_ae_eq_const hgr, measureReal_Iic_of_ae_eq_const hgt]
  rw [integral_sub_mul_parisiDerivSecondMomentOfWeight_const hK ⟨hr, hrK⟩ (hg'.mem_Icc _ h2),
    hint hgt (hval v), hint hgr (hval c)]
  ring

end SpinGlasses
