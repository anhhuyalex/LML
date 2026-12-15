/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaSegment
public import Mathlib.Probability.Moments.Variance

/-!
# Reweighting a bounded observable by a concentrated weight

Krzakala--Zdeborová, Appendix 1.C, Lemma 5. Let `ν` be a probability measure, `O` a bounded
observable, and `W ≥ a > 0` a weight. The mean of `O` under the reweighted measure `W ν / ∫ W dν`
is `∫ O W / ∫ W`. If `W` is `L`-Lipschitz, at the mean of a square integrable `X`, in the sense
`|W - c| ≤ L |X - 𝔼 X|`, then reweighting moves the mean of `O` by at most the standard deviation
of `X` times `‖O‖∞ L / a`:

`|∫ O W / ∫ W - ∫ O| ≤ ‖O‖∞ L √Var X / a`.

* `MeasureTheory.abs_integral_mul_div_integral_sub_integral_le`: this bound, from the covariance
  bound `MeasureTheory.abs_integral_mul_sub_integral_mul_integral_le`, applied to `W - c`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-- **Reweighting by a concentrated weight** (Krzakala--Zdeborová, Lemma 5): for `|O| ≤ C`,
`a ≤ W` and `|W - c| ≤ D` with `W` measurable and `D` square integrable (so `W` is too),
`|∫ O W / ∫ W - ∫ O| ≤ C √(∫ D²) / a`. The dominating function `D` is the only place where the
random variable `X` of the book enters (see `abs_integral_mul_div_integral_sub_integral_le`). -/
theorem abs_integral_mul_div_integral_sub_integral_le_sqrt_integral_sq {Ω : Type*}
    [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {O W D : Ω → ℝ} {C a c : ℝ}
    (hO : AEStronglyMeasurable O ν) (hOC : ∀ᵐ ω ∂ν, |O ω| ≤ C)
    (hWm : AEStronglyMeasurable W ν) (hD : MemLp D 2 ν) (ha : 0 < a) (hWa : ∀ᵐ ω ∂ν, a ≤ W ω)
    (hWD : ∀ᵐ ω ∂ν, |W ω - c| ≤ D ω) :
    |(∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν| ≤ C * √(∫ ω, D ω ^ 2 ∂ν) / a := by
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := hOC.exists
    exact (abs_nonneg _).trans hω
  -- square integrability of `W` is a consequence of `|W - c| ≤ D`
  have hW : MemLp W 2 ν := by
    have h1 : MemLp (fun ω => W ω - c) 2 ν := MemLp.of_le hD (hWm.sub aestronglyMeasurable_const)
      (hWD.mono fun ω h => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact h.trans (le_abs_self _))
    refine (h1.add (memLp_const c)).congr_norm hWm ?_
    filter_upwards with ω
    simp
  have hO2 : MemLp O 2 ν := MemLp.of_bound hO C (hOC.mono fun ω h => by simpa using h)
  have hcov := abs_integral_mul_sub_integral_mul_integral_le (ν := ν) (φ := fun _ => C) hO
    (memLp_const C) (hW.sub (memLp_const c)) hOC
  simp only [Pi.sub_apply] at hcov
  have hOW : Integrable (fun ω => O ω * W ω) ν := hO2.integrable_mul hW
  have hint : Integrable (fun ω => O ω) ν := hO2.integrable (by norm_num)
  have hWi : Integrable W ν := hW.integrable (by norm_num)
  -- the left side of the covariance bound does not depend on the centering constant `c`
  have hlhs : (∫ ω, O ω * (W ω - c) ∂ν) - (∫ ω, O ω ∂ν) * ∫ ω, (W ω - c) ∂ν =
      (∫ ω, O ω * W ω ∂ν) - (∫ ω, O ω ∂ν) * ∫ ω, W ω ∂ν := by
    simp_rw [mul_sub]
    rw [integral_sub hOW (hint.mul_const c), integral_sub hWi (integrable_const c),
      integral_mul_const, integral_const]
    simp
    ring
  rw [hlhs] at hcov
  -- the second moment of `W - c` is at most that of `D`
  have hsq : √(∫ ω, (W ω - c) ^ 2 ∂ν) ≤ √(∫ ω, D ω ^ 2 ∂ν) := by
    refine Real.sqrt_le_sqrt (integral_mono_ae (hW.sub (memLp_const c)).integrable_sq
      hD.integrable_sq (hWD.mono fun ω h => ?_))
    calc (W ω - c) ^ 2 = |W ω - c| ^ 2 := (sq_abs _).symm
      _ ≤ D ω ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hmean : a ≤ ∫ ω, W ω ∂ν := by
    have := integral_mono_ae (integrable_const a) hWi hWa
    simpa using this
  have hpos : 0 < ∫ ω, W ω ∂ν := ha.trans_le hmean
  have hnum : |(∫ ω, O ω * W ω ∂ν) - (∫ ω, O ω ∂ν) * ∫ ω, W ω ∂ν| ≤ C * √(∫ ω, D ω ^ 2 ∂ν) := by
    refine hcov.trans ?_
    simp only [integral_const, probReal_univ, one_smul, Real.sqrt_sq hC]
    exact mul_le_mul_of_nonneg_left hsq hC
  have heq : (∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν =
      ((∫ ω, O ω * W ω ∂ν) - (∫ ω, O ω ∂ν) * ∫ ω, W ω ∂ν) / ∫ ω, W ω ∂ν := by
    field_simp
  rw [heq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc _ ≤ C * √(∫ ω, D ω ^ 2 ∂ν) := hnum
    _ = C * √(∫ ω, D ω ^ 2 ∂ν) / a * a := by field_simp
    _ ≤ C * √(∫ ω, D ω ^ 2 ∂ν) / a * ∫ ω, W ω ∂ν :=
        mul_le_mul_of_nonneg_left hmean (by positivity)

/-- **Reweighting by a Lipschitz function of a concentrated variable** (Krzakala--Zdeborová,
Lemma 5, (1.32)): for `|O| ≤ C`, `a ≤ W`, `|W - c| ≤ L |X - 𝔼 X|` and `X`, `W` square integrable,
`|∫ O W / ∫ W - ∫ O| ≤ C L √Var X / a`. -/
theorem abs_integral_mul_div_integral_sub_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {O W X : Ω → ℝ} {C L a c : ℝ}
    (hO : AEStronglyMeasurable O ν) (hOC : ∀ᵐ ω ∂ν, |O ω| ≤ C)
    (hWm : AEStronglyMeasurable W ν) (hX : MemLp X 2 ν) (hL : 0 ≤ L) (ha : 0 < a)
    (hWa : ∀ᵐ ω ∂ν, a ≤ W ω)
    (hWX : ∀ᵐ ω ∂ν, |W ω - c| ≤ L * |X ω - ∫ x, X x ∂ν|) :
    |(∫ ω, O ω * W ω ∂ν) / ∫ ω, W ω ∂ν - ∫ ω, O ω ∂ν| ≤ C * L * √(Var[X; ν]) / a := by
  have hD : MemLp (fun ω => L * |X ω - ∫ x, X x ∂ν|) 2 ν :=
    ((hX.sub (memLp_const _)).abs).const_mul L
  have hint : ∫ ω, (L * |X ω - ∫ x, X x ∂ν|) ^ 2 ∂ν = L ^ 2 * Var[X; ν] := by
    rw [variance_eq_integral hX.aestronglyMeasurable.aemeasurable, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp only [mul_pow, sq_abs])
  have := abs_integral_mul_div_integral_sub_integral_le_sqrt_integral_sq hO hOC hWm hD ha hWa hWX
  rwa [hint, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL, ← mul_assoc] at this

end MeasureTheory
