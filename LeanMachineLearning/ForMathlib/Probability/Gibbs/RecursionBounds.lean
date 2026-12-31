/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The functions of a recursion of Parisi type stay close to the last one

Let `V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i)` with weights in `[0, 1]`,
where the last function is the logarithm of a partition function with a linear energy. By Jensen's
inequality, a step with mean zero does not decrease the function. It increases it by at most the
largest logarithmic exponential moment of the energy of the step. So small additional fields change
the free energy by a small amount, for every choice of the weights.

## Main results

* `ProbabilityTheory.recursion_mem_Icc_of_integral_exp_le`

## References

* [E. Marinari, J.-C. Mourrat, G. Parisi, arXiv:2612.39737], the cost of the additional fields.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)]
  {ν : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)] {A : ∀ i, T i → E} {ζ : ℕ → ℝ}
  {V : ℕ → E → ℝ} {D : ℝ≥0} (hA : ∀ i, Measurable (A i))
  (hexp : ∀ i r, Integrable (fun z => Real.exp (r * ‖A i z‖)) (ν i))
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))

/-- One step with the weight `1` increases the logarithm of a partition function with a linear
energy by at most `s`, if the exponential moments of the energy of the step are at most `exp s`. -/
private theorem log_integral_integral_exp_clm_comp_add_le {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {κ : Measure S}
    [IsProbabilityMeasure κ] {v : Ω → E →L[ℝ] ℝ} (hv : StronglyMeasurable v) (hD : ∀ ω, ‖v ω‖ ≤ D)
    {a : S → E} (ha : Measurable a) (hexp : Integrable (fun z => Real.exp (D * ‖a z‖)) κ) {s : ℝ}
    (hs : ∀ ω, ∫ z, Real.exp (v ω (a z)) ∂κ ≤ Real.exp s) (x : E) :
    Real.log (∫ z, Real.exp (Real.log (∫ ω, Real.exp (v ω (x + a z)) ∂ρ)) ∂κ) ≤
      Real.log (∫ ω, Real.exp (v ω x) ∂ρ) + s := by
  have e (x : E) := integrable_exp_clm_apply hv.aestronglyMeasurable hD x (ρ := ρ)
  have hpos (x : E) : 0 < ∫ ω, Real.exp (v ω x) ∂ρ := integral_exp_pos (e x)
  have hm : StronglyMeasurable fun p : S × Ω => v p.2 (x + a p.1) :=
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hv.comp_measurable measurable_snd).prodMk
        ((ha.comp measurable_fst).const_add x).stronglyMeasurable)
  have hi : Integrable (fun p : S × Ω => Real.exp (v p.2 (x + a p.1))) (κ.prod ρ) := by
    refine ((hexp.const_mul (Real.exp (D * ‖x‖))).comp_fst ρ).mono'
      hm.measurable.exp.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact (le_abs_self _).trans ((ContinuousLinearMap.le_of_opNorm_le _ (hD p.2) _).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) D.coe_nonneg))
  simp only [Real.exp_log (hpos _)]
  rw [integral_integral_swap hi]
  have h1 : ∫ ω, ∫ z, Real.exp (v ω (x + a z)) ∂κ ∂ρ ≤ ∫ ω, Real.exp (v ω x) * Real.exp s ∂ρ := by
    refine integral_mono hi.integral_prod_right ((e x).mul_const _) fun ω => ?_
    simp only [map_add, Real.exp_add, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hs ω) (Real.exp_pos _).le
  have h2 : 0 < ∫ ω, ∫ z, Real.exp (v ω (x + a z)) ∂κ ∂ρ := by
    rw [← integral_integral_swap hi, ← integral_prod _ hi]
    exact integral_exp_pos hi
  rw [integral_mul_const] at h1
  exact (Real.log_le_log h2 h1).trans_eq (by
    rw [Real.log_mul (hpos x).ne' (Real.exp_pos _).ne', Real.log_exp])

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {v : Ω → E →L[ℝ] ℝ} (hv : StronglyMeasurable v) (hD : ∀ ω, ‖v ω‖ ≤ D)
  (hVn : ∀ x, V n x = Real.log (∫ ω, Real.exp (v ω x) ∂ρ)) (hζ : ∀ i < n, ζ i ∈ Set.Icc 0 1)

include hA hexp hV hv hD hVn hζ

/-- **The cost of a recursion of Parisi type.** Let the last function be `x ↦ log ∫ exp (v ω x) dρ`
for linear forms `v ω` of norm at most `D`, and let the weights lie in `[0, 1]`. If the steps from
`k` on have mean zero and `∫ exp (v ω (A i z)) dν i ≤ exp (s i)` for every `ω`, then every function
`V j` with `j ≥ k` lies between `V n` and `V n + ∑ i ≥ j, s i`. -/
theorem recursion_mem_Icc_of_integral_exp_le [CompleteSpace E] {s : ℕ → ℝ} {k : ℕ}
    (h0 : ∀ i : Fin n, k ≤ i → ∫ z, A i z ∂ν i = 0)
    (hs : ∀ i : Fin n, k ≤ i → ∀ ω, ∫ z, Real.exp (v ω (A i z)) ∂ν i ≤ Real.exp (s i))
    {j : ℕ} (hkj : k ≤ j) (hj : j ≤ n) (x : E) :
    V j x ∈ Set.Icc (V n x) (V n x + ∑ i ∈ Finset.Ico j n, s i) := by
  have hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n) := by
    rw [funext hVn]
    exact exists_hasLipschitzHessian_log_integral_exp_clm hv.aestronglyMeasurable hD
  induction hj using Nat.decreasingInduction generalizing x with
  | self => simp
  | of_succ j hj ih =>
    have ih' (y : E) := ih (by omega) y
    obtain ⟨D₂, K, h⟩ := hn
    obtain ⟨D₂', K', h'⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV ⟨D₂, K, h⟩ hj
    have hz0 : Integrable (A ⟨j, hj⟩) (ν ⟨j, hj⟩) :=
      (hexp ⟨j, hj⟩ 1).mono' (hA _).aestronglyMeasurable
        (ae_of_all _ fun z => by linarith [Real.add_one_le_exp (1 * ‖A ⟨j, hj⟩ z‖)])
    have hz : Integrable (fun z => x + A ⟨j, hj⟩ z) (ν ⟨j, hj⟩) :=
      (integrable_const x).add hz0
    have i1 := h.lipschitzWith_self.integrable_comp hz
    have i2 := h'.lipschitzWith_self.integrable_comp hz
    have e1 (t : ℝ) := h.lipschitzWith_self.integrable_exp_mul_comp_add
      (t := t) (hexp ⟨j, hj⟩ _) (hA _).aestronglyMeasurable x
    have e2 (t : ℝ) := h'.lipschitzWith_self.integrable_exp_mul_comp_add
      (t := t) (hexp ⟨j, hj⟩ _) (hA _).aestronglyMeasurable x
    have hlow : V n x ≤ ∫ z, V n (x + A ⟨j, hj⟩ z) ∂ν ⟨j, hj⟩ := by
      have hc : ConvexOn ℝ Set.univ (V n) := by
        rw [funext hVn]
        exact convexOn_log_integral_exp convex_univ
          (fun ω => (v ω).toLinearMap.convexOn convex_univ)
          fun x _ => integrable_exp_clm_apply hv.aestronglyMeasurable hD x
      have h1 := hc.map_integral_le h.differentiable.continuous.continuousOn isClosed_univ
        (ae_of_all _ fun _ => Set.mem_univ _) hz i1
      rwa [integral_add (integrable_const x) hz0, h0 _ (by simpa using by omega),
        integral_const, probReal_univ, one_smul, add_zero] at h1
    have hup : Real.log (∫ z, Real.exp (V n (x + A ⟨j, hj⟩ z)) ∂ν ⟨j, hj⟩) ≤ V n x + s j := by
      simp only [hVn]
      exact log_integral_integral_exp_clm_comp_add_le hv hD (hA _) (hexp ⟨j, hj⟩ _)
        (hs ⟨j, hj⟩ (by simpa using by omega)) x
    rw [hV ⟨j, hj⟩, Finset.sum_eq_sum_Ico_succ_bot hj]
    constructor
    · refine hlow.trans ((integral_le_logMeanExp i1 (by simpa using e1 1) (hζ j hj)).trans ?_)
      exact logMeanExp_le_logMeanExp (fun _ => i1) (e1 _) (fun _ => i2) (e2 _)
        (ae_of_all _ fun z => (ih' _).1)
    · set S := ∑ i ∈ Finset.Ico (j + 1) n, s i
      have i3 : Integrable (fun z => V n (x + A ⟨j, hj⟩ z) + S) (ν ⟨j, hj⟩) :=
        i1.add (integrable_const S)
      have e3 : Integrable (fun z => Real.exp (ζ j * (V n (x + A ⟨j, hj⟩ z) + S))) (ν ⟨j, hj⟩) := by
        simpa only [mul_add, Real.exp_add] using (e1 (ζ j)).mul_const (Real.exp (ζ j * S))
      have h1 := logMeanExp_le_logMeanExp (fun _ => i2) (e2 (ζ j)) (fun _ => i3) e3
        (ae_of_all _ fun z => (ih' _).2)
      rw [logMeanExp_add_const (fun _ => i1) (e1 _)] at h1
      have h2 := logMeanExp_le_log_integral_exp i1 (by simpa using e1 1) (hζ j hj)
      dsimp only at h1 ⊢
      linarith

end ProbabilityTheory
