/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Analysis.Convex.Function
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGroundState
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit

/-!
# The largest energy of the Gaussian Hopfield model as an infimum over step paths

Let `E` be the limit of the largest energy per spin of the Hopfield model with Gaussian patterns and
`M / N → α > 0`. For an inverse temperature `b > 0` and a monotone path `q`, let `V b q` be the
pattern term of the variational formula for the free energy, and let `S q` be the entropy of the
path. Then `E ≤ (α V b q + S q + log 2) / b`, and `E` is the infimum of these numbers, even if only
step paths `q` with finitely many steps are allowed. So every strict upper bound for `E` has a proof
by one step path at one finite inverse temperature.

Each of these bounds is an affine function of `α`. So `E` is a concave function of `α`.

## Main results

* `SpinGlasses.mul_sub_log_two_le_of_tendsto_integral_abs_max_half_mul_sq`: every path gives an
  upper bound.
* `SpinGlasses.lt_iff_exists_isStepPath_of_tendsto_integral_abs_max_half_mul_sq`: `E < y` if and
  only if a step path gives a bound below `y`.
* `SpinGlasses.exists_concaveOn_tendsto_integral_abs_max_half_mul_sq`: `E` is a concave function of
  the load `α`.

## References

The variational formula for the free energy is due to

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618.

No source was found for the two consequences for the largest energy.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {α b y E : ℝ} {M : ℕ → ℕ}

/-- **Every path gives an upper bound for the largest energy of the Gaussian Hopfield model.** Let
`M N / N → α > 0`, and let the largest energy per spin converge in `L¹` to `E`. For every `b > 0`
and every monotone path `p` with a positive denominator, `b E - log 2` is at most the value of the
variational formula for the free energy at `p`. -/
theorem mul_sub_log_two_le_of_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α) (hb : 0 < b)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0))
    {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) (hp0 : 0 < quadraticPathDenom b p 0) :
    ((b * E - Real.log 2 : ℝ) : EReal) ≤
      ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p := by
  obtain ⟨E', -, hP, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
  obtain rfl : E = E' := eq_of_tendsto_integral_norm_sub (E := ℝ)
    (.of_forall fun N => (integrable_max_half_mul_sq (M N) N).const_mul (N : ℝ)⁻¹) hE (hlim M hM)
  obtain ⟨P, q, hq, h0, hqP, hmin⟩ := exists_quadraticPathValue_add_isingEntropy_eq hb.le hα
  have h1 := (hP b hb P q hq h0 hqP fun p hp hp0 => (hmin p hp hp0).1).2
  rw [sub_le_iff_le_add, ← mul_add, le_inv_mul_iff₀ hb] at h1
  exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) (hmin p hp hp0).1

/-- **Step paths are enough.** Let `M N / N → α > 0`, and let the largest energy per spin of the
Gaussian Hopfield model converge in `L¹` to `E`. Then `E < y` if and only if there are `b > 0` and a
step path `p` with a positive denominator and a finite entropy `S` such that
`(α V + S + log 2) / b < y`, where `V` is the pattern term at `p`. -/
theorem lt_iff_exists_isStepPath_of_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    E < y ↔ ∃ b > 0, ∃ (k : ℕ) (ζ p : ℕ → ℝ) (S : ℝ), IsStepPath k ζ p ∧ p k ≤ 1 ∧
      0 < quadraticPathDenom b (stepPath k ζ p) 0 ∧ isingEntropy (stepPath k ζ p) = S ∧
        b⁻¹ * (α * quadraticPathValue b (stepPath k ζ p) + S + Real.log 2) < y := by
  refine ⟨fun hy => ?_, fun ⟨b, hb, k, ζ, p, S, hp, hp1, h0, hS, h⟩ => ?_⟩
  · obtain ⟨E', -, hP, hlim⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
    obtain rfl : E = E' := eq_of_tendsto_integral_norm_sub (E := ℝ)
      (.of_forall fun N => (integrable_max_half_mul_sq (M N) N).const_mul (N : ℝ)⁻¹) hE (hlim M hM)
    obtain ⟨b, hby, hb⟩ : ∃ b : ℝ, b⁻¹ * Real.log 2 < y - E ∧ 0 < b :=
      (((by simpa using tendsto_inv_atTop_zero.mul_const (Real.log 2) :
        Tendsto (fun b : ℝ => b⁻¹ * Real.log 2) atTop (𝓝 0)).eventually_lt_const
          (sub_pos.2 hy)).and (eventually_gt_atTop 0)).exists
    obtain ⟨P, q, hq, h0, hqP, hmin⟩ := exists_quadraticPathValue_add_isingEntropy_eq hb.le hα
    have h1 := (hP b hb P q hq h0 hqP fun p hp hp0 => (hmin p hp hp0).1).1
    obtain ⟨S, hS⟩ : ∃ S : ℝ, isingEntropy q = S := by
      refine ⟨(isingEntropy q).toReal, (EReal.coe_toReal (fun h => ?_) (fun h => ?_)).symm⟩
      · rw [h, EReal.coe_add_top] at hqP
        exact EReal.top_ne_coe P hqP
      · exact absurd (isingEntropy_nonneg q) (by simp [h])
    rw [hS, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hqP
    obtain ⟨ζ, p, -, hp, -, hpq, -⟩ := hq.exists_seq_isStepPath
    have hpm (n : ℕ) := (hp n).1.isMonotonePath (hp n).2.1
    have hV := hq.tendsto_quadraticPathValue hb.le h0 hpm hpq
    have hD : Tendsto (fun n => quadraticPathDenom b (stepPath (n + 1) (ζ n) (p n)) 0) atTop
        (𝓝 (quadraticPathDenom b q 0)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => (hpm n).abs_quadraticPathDenom_sub_le hb.le hq 0)
        (by simpa using hpq.const_mul b))
    have hlim' : Tendsto (fun n => b⁻¹ * (α * quadraticPathValue b
        (stepPath (n + 1) (ζ n) (p n)) + S + Real.log 2)) atTop (𝓝 (b⁻¹ * (P + Real.log 2))) := by
      rw [← hqP]
      exact (((hV.const_mul α).add_const S).add_const _).const_mul _
    obtain ⟨n, hn, hn0⟩ := ((hlim'.eventually_lt_const (u := y) (by
      rw [mul_add]; linarith)).and (hD.eventually_const_lt h0)).exists
    have h2 : isingEntropy (stepPath (n + 1) (ζ n) (p n)) ≤ S :=
      hS ▸ isingEntropy_mono (hpm n).intervalIntegrable hq.intervalIntegrable (hp n).2.2
    have h3 : ((isingEntropy (stepPath (n + 1) (ζ n) (p n))).toReal : EReal) = _ :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top S) h2)
        (ne_bot_of_le_ne_bot EReal.zero_ne_bot (isingEntropy_nonneg _))
    rw [← h3, EReal.coe_le_coe_iff] at h2
    exact ⟨b, hb, n + 1, ζ n, p n, _, (hp n).1, (hp n).2.1, hn0, h3.symm,
      lt_of_le_of_lt (by gcongr) hn⟩
  · have h1 := mul_sub_log_two_le_of_tendsto_integral_abs_max_half_mul_sq hα hb hM hE
      (hp.isMonotonePath hp1) h0
    rw [hS, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact lt_of_le_of_lt ((le_inv_mul_iff₀ hb).2 (by linarith)) h

/-- **The limit of the largest energy is concave in the load.** There is a concave function `e` on
`(0, ∞)` such that for `M N / N → α > 0`, the largest energy per spin of the Gaussian Hopfield model
converges in `L¹` to `e α`. -/
theorem exists_concaveOn_tendsto_integral_abs_max_half_mul_sq :
    ∃ e : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) e ∧ ∀ α > 0, ∀ M : ℕ → ℕ,
      Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ∑ a, patternField[N, σ, x a] ^ 2 / 2) - e α| ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  choose! e he using fun (α : ℝ) (hα : 0 < α) =>
    (exists_tendsto_integral_abs_max_half_mul_sq hα).imp fun _ h => h.2.2
  have hfl (α : ℝ) (hα : 0 < α) := tendsto_natFloor_mul_natCast_div hα.le
  refine ⟨e, ⟨convex_Ioi 0, fun u hu v hv s t hs ht hst => le_of_forall_gt fun y hy => ?_⟩, he⟩
  have hw := convex_Ioi (0 : ℝ) hu hv hs ht hst
  obtain ⟨b, hb, k, ζ, p, S, hp, hp1, h0, hS, h⟩ :=
    (lt_iff_exists_isStepPath_of_tendsto_integral_abs_max_half_mul_sq hw (hfl _ hw)
      (he _ hw _ (hfl _ hw))).1 hy
  have key (a : ℝ) (ha : 0 < a) :
      e a ≤ b⁻¹ * (a * quadraticPathValue b (stepPath k ζ p) + S + Real.log 2) := by
    have h1 := mul_sub_log_two_le_of_tendsto_integral_abs_max_half_mul_sq ha hb (hfl a ha)
      (he a ha _ (hfl a ha)) (hp.isMonotonePath hp1) h0
    rw [hS, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact (le_inv_mul_iff₀ hb).2 (by linarith)
  refine lt_of_le_of_lt ((add_le_add (mul_le_mul_of_nonneg_left (key u hu) hs)
    (mul_le_mul_of_nonneg_left (key v hv) ht)).trans_eq ?_) h
  simp only [smul_eq_mul]
  linear_combination (b⁻¹ * (S + Real.log 2)) * hst

end SpinGlasses
