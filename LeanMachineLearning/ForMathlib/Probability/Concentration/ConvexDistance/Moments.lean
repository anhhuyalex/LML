/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Median
import LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Centred even moments of a quasiconvex Lipschitz function of independent variables

The concentration around a median
(`ProbabilityTheory.iIndepFun.exists_median_measureReal_abs_sub_ge_le`) gives a bound for the
centred moments of every even order.

* `ProbabilityTheory.iIndepFun.integral_sub_integral_pow_le_of_quasiconvexOn`: for independent
  `X j` in intervals of length at most `w` and `G` quasiconvex and `L`-Lipschitz,
  `E (G X - E G X) ^ (2 k) ≤ (64 w² L² k) ^ k`.
-/

public section

open MeasureTheory Set
open scoped NNReal Nat

namespace ProbabilityTheory.iIndepFun

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω] {P : Measure Ω} {X : J → Ω → ℝ}
  {l r : J → ℝ} {w : ℝ}

/-- **Centred even moments of a quasiconvex Lipschitz function** (the principle behind Lemma 4.5.1
of Talagrand, *Spin Glasses*). Let the `X j` be independent, each almost surely in an interval of
length at most `w`, and let `G` be quasiconvex and `L`-Lipschitz. Then
`E (G X - E G X) ^ (2 k) ≤ (64 w² L² k) ^ k` for every natural number `k`. -/
theorem integral_sub_integral_pow_le_of_quasiconvexOn (hi : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hw : 0 < w) (hwidth : ∀ j, r j - l j ≤ w)
    (hbox : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Icc (l j) (r j)) {G : EuclideanSpace ℝ J → ℝ}
    (hG : QuasiconvexOn ℝ univ G) {L : ℝ≥0} (hL : LipschitzWith L G) (k : ℕ) :
    Integrable (fun ω => (G (WithLp.toLp 2 fun j => X j ω) -
        ∫ ω', G (WithLp.toLp 2 fun j => X j ω') ∂P) ^ (2 * k)) P ∧
      ∫ ω, (G (WithLp.toLp 2 fun j => X j ω) -
          ∫ ω', G (WithLp.toLp 2 fun j => X j ω') ∂P) ^ (2 * k) ∂P ≤
        (64 * w ^ 2 * L ^ 2 * k) ^ k := by
  have := hi.isProbabilityMeasure
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  rcases eq_or_ne L 0 with rfl | hL0
  · have hc : ∀ x, G x = G 0 := fun x => dist_le_zero.1 (by simpa using hL.dist_le_mul x 0)
    simp [hc, hk.ne']
  have hLpos : (0 : ℝ) < L := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hL0)
  obtain ⟨m, hm⟩ := hi.exists_median_measureReal_abs_sub_ge_le hX hw hwidth hbox
    (by simp : NullMeasurableSet {ω | WithLp.toLp 2 (fun j => X j ω) ∈ univ} P) hG
    hL.lipschitzOnWith
  have hGm : AEMeasurable (fun ω => G (WithLp.toLp 2 fun j => X j ω)) P :=
    hL.continuous.measurable.comp_aemeasurable
      ((WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.2 hX))
  obtain ⟨hint, hle⟩ := integral_sub_integral_pow_le_of_measureReal_abs_sub_ge_le hGm m (A := 4)
    (by positivity : 0 < 4 * w ^ 2 * (L : ℝ) ^ 2) (fun u hu => (hm u hu.le).trans_eq (by simp)) hk
  refine ⟨hint, hle.trans ?_⟩
  have hfac : (k ! : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have h4 : (4 : ℝ) ≤ 4 ^ k := le_self_pow₀ (by norm_num) hk.ne'
  calc (4 : ℝ) ^ k * (4 * k ! * (4 * w ^ 2 * L ^ 2) ^ k)
      ≤ 4 ^ k * (4 ^ k * k ^ k * (4 * w ^ 2 * L ^ 2) ^ k) := by gcongr
    _ = (64 * w ^ 2 * L ^ 2 * k) ^ k := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring

end ProbabilityTheory.iIndepFun
