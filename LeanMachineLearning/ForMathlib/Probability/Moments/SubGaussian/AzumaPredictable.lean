/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Azuma

/-!
# The Azuma-Hoeffding inequality with predictable bounds

Martingale differences `Δ i` with values in an interval `[A i, A i + c i]`, whose lower end `A i`
is known before time `i + 1` and whose width `c i` is deterministic, have a sub-Gaussian sum with
variance proxy `∑ (c i / 2) ^ 2`. No regular conditional distributions, hence no standard Borel
space, are needed.

## Main results

* `MeasureTheory.condExp_exp_mul_le_of_mem_Icc_add`: conditional Hoeffding lemma on a random
  interval.
* `ProbabilityTheory.hasSubgaussianMGF_add_of_predictable_mem_Icc`: one increment.
* `ProbabilityTheory.hasSubgaussianMGF_sum_range_of_predictable_mem_Icc`: the inequality.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 3.9.
-/

open Finset MeasureTheory Real Set
open scoped NNReal

public section

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X A : Ω → ℝ} {c : ℝ}

namespace MeasureTheory

/-- A conditionally centred variable with values in `[A, A + c]`, with `A` known conditionally,
has its lower end `A` in `[-c, 0]`. -/
theorem ae_mem_Icc_neg_zero_of_mem_Icc_add_of_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : Integrable X μ) (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (A ω + c)) : ∀ᵐ ω ∂μ, A ω ∈ Icc (-c) 0 := by
  have hAint : Integrable A μ := by
    refine (hX.norm.add (integrable_const |c|)).mono' (hA.mono hm).aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [hω.2, neg_abs_le (X ω), le_abs_self c],
      by linarith only [hω.1, le_abs_self (X ω), abs_nonneg c]⟩
  have hself : μ[A | m] = A := condExp_of_stronglyMeasurable hm hA hAint
  have h1 := condExp_mono (m := m) hAint hX (hbound.mono fun _ hω => hω.1)
  have h2 := condExp_mono (m := m) hX (hAint.add (integrable_const c))
    (hbound.mono fun _ hω => hω.2)
  have h3 := condExp_add (m := m) hAint (integrable_const c)
  rw [condExp_const hm, hself] at h3
  rw [hself] at h1
  filter_upwards [h1, h2, h3, hmean] with ω h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply] at h2
  rw [h4] at h1
  exact ⟨by simpa [neg_le_iff_add_nonneg] using h2, h1⟩

/-- **Conditional Hoeffding lemma on a random interval:** if `X ∈ [A, A + c]` is conditionally
centred and `A` is known conditionally, then `E[exp (t X) | m] ≤ exp ((c / 2) ^ 2 t ^ 2 / 2)`. -/
theorem condExp_exp_mul_le_of_mem_Icc_add [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hX : Integrable X μ)
    (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (A ω + c)) (t : ℝ) :
    μ[fun ω => exp (t * X ω) | m] ≤ᵐ[μ] fun _ => exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  set K : ℝ := exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) with hK
  set s : Ω → ℝ := fun ω => (exp (t * (A ω + c)) - exp (t * A ω)) / c with hs
  have hAI := ae_mem_Icc_neg_zero_of_mem_Icc_add_of_condExp_eq_zero hm hX hmean hA hbound
  have hsm : StronglyMeasurable[m] s :=
    (((continuous_exp.comp_stronglyMeasurable ((hA.add_const c).const_mul t)).sub
      (continuous_exp.comp_stronglyMeasurable (hA.const_mul t))).div stronglyMeasurable_const)
  have hsb : ∀ᵐ ω ∂μ, ‖s ω‖ ≤ 2 * exp (|t| * |c|) / |c| := by
    filter_upwards [hAI] with ω hω
    have hc : 0 ≤ c := by linarith only [hω.1, hω.2]
    have h (y : ℝ) (hy : |y| ≤ c) : exp (t * y) ≤ exp (|t| * |c|) := by
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_nonneg hc]
      gcongr
    rw [Real.norm_eq_abs, hs, abs_div, two_mul]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg c)
    rw [abs_exp, abs_exp]
    exact add_le_add (h _ (abs_le.2 ⟨by linarith only [hω.1, hc], by linarith only [hω.2]⟩))
      (h _ (abs_le.2 ⟨hω.1, hω.2.trans hc⟩))
  have hXb : ∀ᵐ ω ∂μ, X ω ∈ Icc (-c) c := by
    filter_upwards [hbound, hAI] with ω h1 h2
    exact ⟨h2.1.trans h1.1, h1.2.trans (by linarith only [h2.2])⟩
  have hsX : Integrable (s * X) μ := hX.bdd_mul (hsm.mono hm).aestronglyMeasurable hsb
  have hchord : (fun ω => exp (t * X ω)) ≤ᵐ[μ] (fun _ => K) + s * X := by
    filter_upwards [hbound, hAI] with ω hω hAω
    rcases (show 0 ≤ c by linarith only [hAω.1, hAω.2]).eq_or_lt with hc | hc
    · have hX0 : X ω = 0 := by linarith only [hω.1, hω.2, hAω.1, hAω.2, hc]
      simp [hK, ← hc, hX0]
    have hab : A ω < A ω + c := lt_add_of_pos_right _ hc
    refine (exp_mul_le_add_mul hab hω t).trans (add_le_add ?_ ?_)
    · simpa only [add_sub_cancel_left] using chord_exp_mul_le_exp (A ω) (A ω + c) t
    · simp only [add_sub_cancel_left, hs, Pi.mul_apply, le_refl]
  have hexp := ProbabilityTheory.integrable_exp_mul_of_mem_Icc (t := t) hX.aemeasurable hXb
  have h1 := condExp_mono (m := m) hexp ((integrable_const K).add hsX) hchord
  have h2 := condExp_add (m := m) (integrable_const K) hsX
  have h3 := condExp_mul_of_stronglyMeasurable_left hsm hsX hX
  rw [condExp_const hm] at h2
  filter_upwards [h1, h2, h3, hmean] with ω h1 h2 h3 h4
  refine h1.trans (h2.trans ?_).le
  simp only [Pi.add_apply, h3, Pi.mul_apply, h4, Pi.zero_apply, mul_zero, add_zero]

end MeasureTheory

namespace ProbabilityTheory

/-- A conditionally centred increment on a random interval of width `c` adds `(c / 2) ^ 2` to the
variance proxy of a sub-Gaussian variable that is known conditionally. -/
theorem hasSubgaussianMGF_add_of_predictable_mem_Icc [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {S : Ω → ℝ} {v : ℝ≥0} (hS : HasSubgaussianMGF S v μ) (hSm : AEStronglyMeasurable[m] S μ)
    (hX : Integrable X μ) (hmean : μ[X | m] =ᵐ[μ] 0) (hA : StronglyMeasurable[m] A)
    (hbound : ∀ᵐ ω ∂μ, X ω ∈ Icc (A ω) (A ω + c)) :
    HasSubgaussianMGF (fun ω => S ω + X ω) (v + (‖c‖₊ / 2) ^ 2) μ := by
  have hXb : ∀ᵐ ω ∂μ, X ω ∈ Icc (-c) c := by
    filter_upwards [hbound,
      ae_mem_Icc_neg_zero_of_mem_Icc_add_of_condExp_eq_zero hm hX hmean hA hbound] with ω h1 h2
    exact ⟨h2.1.trans h1.1, h1.2.trans (by linarith only [h2.2])⟩
  have hZ (t : ℝ) : AEStronglyMeasurable[m] (fun ω => exp (t * S ω)) μ :=
    continuous_exp.comp_aestronglyMeasurable (hSm.const_mul t)
  have hWint (t : ℝ) : Integrable (fun ω => exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX.aemeasurable hXb
  have hZW (t : ℝ) : Integrable (fun ω => exp (t * S ω) * exp (t * X ω)) μ := by
    refine (hS.integrable_exp_mul t).mul_bdd (c := exp (|t| * |c|))
      (hWint t).aestronglyMeasurable ?_
    filter_upwards [hXb] with ω hω
    rw [norm_eq_abs, abs_exp, exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_le.2 hω).trans (le_abs_self c)) (abs_nonneg t)
  refine ⟨fun t => by simpa only [mul_add, exp_add] using hZW t, fun t => ?_⟩
  have hmul : mgf (fun ω => S ω + X ω) μ t = ∫ ω, exp (t * S ω) * exp (t * X ω) ∂μ := by
    simp only [mgf, mul_add, exp_add]
  rw [hmul]
  calc _ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) * ∫ ω, exp (t * S ω) ∂μ :=
        TauCeti.MeasureTheory.integral_mul_le_of_condExp_le hm (hZ t)
          (hS.integrable_exp_mul t) (hWint t) (hZW t) <| by
            filter_upwards [condExp_exp_mul_le_of_mem_Icc_add hm hX hmean hA hbound t] with ω hω
            rw [mul_comm _ (exp (t * S ω))]
            exact mul_le_mul_of_nonneg_left hω (exp_pos _).le
    _ ≤ exp ((‖c‖₊ / 2) ^ 2 * t ^ 2 / 2) * exp (v * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (hS.mgf_le t) (exp_pos _).le
    _ = _ := by
      rw [← exp_add]
      push_cast
      ring_nf

/-- **Azuma-Hoeffding inequality with predictable bounds** (van Handel, Corollary 3.9): if
`Δ i` is known at time `i + 1`, has conditional mean zero at time `i` and lies in
`[A i, A i + c i]` with `A i` known at time `i`, then `∑_{i < n} Δ i` is sub-Gaussian with variance
proxy `∑_{i < n} (c i / 2) ^ 2`. -/
theorem hasSubgaussianMGF_sum_range_of_predictable_mem_Icc [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Δ A : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hΔ : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (Δ i)) (hint : ∀ i < n, Integrable (Δ i) μ)
    (hmean : ∀ i < n, μ[Δ i | ℱ i] =ᵐ[μ] 0) (hA : ∀ i < n, StronglyMeasurable[ℱ i] (A i))
    (hbound : ∀ i < n, ∀ᵐ ω ∂μ, Δ i ω ∈ Icc (A i ω) (A i ω + c i)) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ range n, Δ i ω) (∑ i ∈ range n, (‖c i‖₊ / 2) ^ 2) μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS := ih (fun i hi => hΔ i (by lia)) (fun i hi => hint i (by lia))
      (fun i hi => hmean i (by lia)) (fun i hi => hA i (by lia)) fun i hi => hbound i (by lia)
    have hSm : StronglyMeasurable[ℱ n] fun ω => ∑ i ∈ range n, Δ i ω :=
      stronglyMeasurable_fun_sum _ fun i hi =>
        (hΔ i (by grind)).mono (ℱ.mono (by simpa using mem_range.1 hi))
    simp only [sum_range_succ]
    exact hasSubgaussianMGF_add_of_predictable_mem_Icc (ℱ.le n) hS hSm.aestronglyMeasurable
      (hint n n.lt_succ_self) (hmean n n.lt_succ_self) (hA n n.lt_succ_self)
      (hbound n n.lt_succ_self)

end ProbabilityTheory

end
