/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import Mathlib.MeasureTheory.Measure.DiracProba
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedSetInterpolation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The Parisi measure is unique

A Parisi measure is a law on `[0, 1]` at which the Parisi functional attains its infimum. The Parisi
functional is continuous on the compact space of all laws on `[0, 1]`, so a Parisi measure exists.
If `ξ'` is strictly increasing on `[0, 1]`, then the functional is strictly convex, so there is only
one Parisi measure.

For a mixed `p`-spin model with the covariance `N ∑ₚ a p R^p` there is exactly one Parisi measure if
and only if `a p > 0` for some `p ≥ 2`. The Sherrington-Kirkpatrick model is the case in which only
`a 2` is not zero. If only `a 1` is not zero, then the functional is constant, and every law on
`[0, 1]` is a minimizer.

For the Sherrington-Kirkpatrick model the uniqueness is a theorem of Auffinger and Chen. Their proof
uses a stochastic control problem in continuous time. The proof here uses only the recursion with
finitely many levels, see `SpinGlasses.monotonePathRecursion_lt_of_map_eq`.

## Main results

* `SpinGlasses.existsUnique_forall_parisiFunctionalOfLaw_le`: uniqueness of the minimizer for a
  general terminal function.
* `SpinGlasses.existsUnique_forall_parisiFunctionalOfLaw_log_cosh_add_le`: uniqueness for the models
  with a field `h`.
* `SpinGlasses.existsUnique_parisiFunctionalOfLaw_eq_parisiInfimum`: uniqueness of the Parisi
  measure for a general covariance function.
* `SpinGlasses.existsUnique_parisiFunctionalOfLaw_eq_parisiInfimum_iff`: the mixed `p`-spin models.

## References

* A. Auffinger, W.-K. Chen, *The Parisi formula has a unique minimizer*, 2015.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {f Cz Cy : ℝ → ℝ}

/-- **The minimizer of the Parisi functional is unique.** Let `Cz` be continuous and strictly
increasing on `[0, 1]`, and let the terminal function `f` have bounded first and second derivatives
such that `f''` is bounded below by a positive number on every bounded interval. Then exactly one
law on `[0, 1]` minimizes the functional. -/
theorem existsUnique_forall_parisiFunctionalOfLaw_le {D D₂ : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (h : ∀ R, ∃ κ > 0, ∀ x, |x| ≤ R → κ ≤ deriv (deriv f) x) (hCz : ContinuousOn Cz (Icc 0 1))
    (hzm : StrictMonoOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1)) :
    ∃! μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν := by
  have hF := continuous_parisiFunctionalOfLaw hf.continuous.measurable
    (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs hCz hCy hzm.monotoneOn hz0
  have : Nonempty (ProbabilityMeasure (Icc (0 : ℝ) 1)) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
  refine ⟨μ, fun ν => hμ (mem_univ ν), fun ν hν => of_not_not fun hne => ?_⟩
  have : IsProbabilityMeasure (ENNReal.ofReal (1 / 2) • (ν : Measure (Icc (0 : ℝ) 1)) +
      ENNReal.ofReal (1 / 2) • (μ : Measure (Icc (0 : ℝ) 1))) :=
    isProbabilityMeasure_ofReal_smul_add one_half_pos.le one_half_pos.le (add_halves 1)
  have h1 := parisiFunctionalOfLaw_lt_of_eq_add hf hD hf' hD₂ h hzm hz0 hCy one_half_pos
    one_half_pos rfl fun heq => hne (ProbabilityMeasure.toMeasure_injective heq)
  have h2 := hν ⟨_, this⟩
  have h3 : parisiFunctionalOfLaw f Cz Cy μ ≤ parisiFunctionalOfLaw f Cz Cy ν := hμ (mem_univ ν)
  rw [ProbabilityMeasure.coe_mk] at h2
  linarith

/-- **The Parisi measure of a model with a field is unique.** Let `h` be a real number, and let `Cz`
be continuous and strictly increasing on `[0, 1]`. Then exactly one law on `[0, 1]` minimizes the
Parisi functional with the terminal function `log (2 cosh (x + h))`. -/
theorem existsUnique_forall_parisiFunctionalOfLaw_log_cosh_add_le (h : ℝ)
    (hCz : ContinuousOn Cz (Icc 0 1)) (hzm : StrictMonoOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hCy : ContinuousOn Cy (Icc 0 1)) :
    ∃! μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h))) Cz Cy μ ≤
        parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h))) Cz Cy ν := by
  obtain ⟨h1, h2, h3, h4, -⟩ := Real.log_two_mul_cosh_add_derivative_bounds h
  refine existsUnique_forall_parisiFunctionalOfLaw_le h1 h2 h3 h4 (fun R => ?_) hCz hzm hz0 hCy
  rw [Real.deriv_deriv_log_two_mul_cosh_comp_add]
  obtain ⟨κ, hκ, hR⟩ := (isCompact_Icc (a := -R) (b := R)).exists_forall_le' (a := 0)
    (f := fun x => 1 - Real.tanh (x + h) ^ 2)
    (by have := Real.continuous_tanh; fun_prop) fun x _ => sub_pos.2 (Real.tanh_sq_lt_one _)
  exact ⟨κ, hκ, fun x hx => hR x (abs_le.1 hx)⟩

/-- **The Parisi measure is unique,** if `Cz` is strictly increasing on `[0, 1]`: the infimum of the
Parisi functional over the discrete order parameters is the value at exactly one law on `[0, 1]`. -/
theorem existsUnique_parisiFunctionalOfLaw_eq_parisiInfimum (hCz : ContinuousOn Cz (Icc 0 1))
    (hzm : StrictMonoOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hCy : ContinuousOn Cy (Icc 0 1)) :
    ∃! μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) Cz Cy μ =
        parisiInfimum Cz Cy := by
  obtain ⟨⟨μ, hμ⟩, hle⟩ := isLeast_parisiInfimum hCz hCy hzm.monotoneOn hz0
  have hmin {ν : ProbabilityMeasure (Icc (0 : ℝ) 1)} (hν : parisiFunctionalOfLaw
      (fun x => Real.log (2 * Real.cosh x)) Cz Cy ν = parisiInfimum Cz Cy)
      (ν' : ProbabilityMeasure (Icc (0 : ℝ) 1)) := hν.trans_le (hle (mem_range_self ν'))
  have hu := existsUnique_forall_parisiFunctionalOfLaw_log_cosh_add_le 0 hCz hzm hz0 hCy
  simp only [add_zero] at hu
  exact ⟨μ, hμ, fun ν hν => hu.unique (hmin hν) (hmin hμ)⟩

/-- **The mixed `p`-spin models with exactly one Parisi measure.** Let `ξ(x) = ∑ₚ a p x^p` with
`a p ≥ 0` and `∑ₚ p a p < ∞`. Exactly one law on `[0, 1]` minimizes the Parisi functional if and
only if `a p > 0` for some `p ≥ 2`. Otherwise `ξ` is affine, and the functional is constant. The
constant term `a 0` has no effect. -/
theorem existsUnique_parisiFunctionalOfLaw_eq_parisiInfimum_iff {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p)
    (hs : Summable fun p : ℕ => p * a p) :
    (∃! μ : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
        (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        (fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) μ =
      parisiInfimum (fun x => ∑' p : ℕ, p * a p * x ^ (p - 1))
        fun x => x * (∑' p : ℕ, p * a p * x ^ (p - 1)) - ∑' p, a p * x ^ p) ↔
    ∃ p ≥ 2, 0 < a p := by
  obtain ⟨hξ, hθ, hξm, -, hξ0⟩ := continuousOn_and_monotoneOn_mixed_pSpin_of_nonneg ha hs
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by simp)
  refine ⟨fun h => ?_, fun ⟨p, hp, hap⟩ => existsUnique_parisiFunctionalOfLaw_eq_parisiInfimum
    (hξ.mono hsub) (fun x hx y hy hxy => ?_) hξ0 (hθ.mono hsub)⟩
  · by_contra! hcon
    have hp (p : ℕ) (h2 : 2 ≤ p) : a p = 0 := (hcon p h2).antisymm (ha p)
    -- the functional is constant, so the point masses at `0` and `1` are minimizers
    have h1 (x : ℝ) : ∑' p : ℕ, p * a p * x ^ (p - 1) = a 1 :=
      (tsum_eq_single 1 fun p h => by
        rcases p with _ | p
        · simp
        · rw [hp _ (by omega), mul_zero, zero_mul]).trans (by simp)
    have h2 (x : ℝ) : ∑' p : ℕ, a p * x ^ p = a 0 + x * a 1 := by
      rw [tsum_eq_sum (s := Finset.range 2) fun p h => by
        rw [hp p (not_lt.1 fun h' => h (Finset.mem_range.2 h')), zero_mul]]
      simp [Finset.sum_range_succ, mul_comm]
    obtain ⟨μ, hμ, hu⟩ := h
    have hconst (ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) : ν = μ :=
      hu ν (Eq.trans (by
        simp only [parisiFunctionalOfLaw_def, h1, h2, sub_add_cancel_right, integral_const,
          probReal_univ, one_smul]) hμ)
    exact zero_ne_one (congrArg Subtype.val (injective_diracProba
      ((hconst (diracProba ⟨0, by simp⟩)).trans (hconst (diracProba ⟨1, by simp⟩)).symm)))
  · have hsum {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Summable fun p : ℕ => p * a p * x ^ (p - 1) :=
      hs.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg p.cast_nonneg (ha p))
        (pow_nonneg hx.1 _)) fun p => mul_le_of_le_one_right (mul_nonneg p.cast_nonneg (ha p))
          (pow_le_one₀ hx.1 hx.2)
    exact Summable.tsum_lt_tsum (i := p) (fun q => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hxy.le _) (mul_nonneg q.cast_nonneg (ha q)))
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by omega))
        (mul_pos (Nat.cast_pos.2 (by omega)) hap)) (hsum hx) (hsum hy)

end SpinGlasses
