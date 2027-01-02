/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.PaleyZygmund
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.Order.Basic

/-!
# The Paley--Zygmund inequality and the truncated mean

Talagrand, Proposition A.12.1, (A.80): for `X ≥ 0` (almost everywhere) in `L²`,
`P (X ≥ E X / 2) ≥ (E X)² / (4 E X²)`.
It is stated without division as `(E X)² ≤ 4 E X² P (X ≥ E X / 2)`.
Consequence used for Lemma 4.3.12: if `E X² ≤ C (E X)²` then
`E min d X ≥ min d (E X / 2) / (4 C)` for every `d ≥ 0`.

In the other direction, the variance is at least `P (X = a) (E X - a)²` for every number `a`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **The second moment method**: `(E X)² ≤ P(X ≠ 0) E X²` for `X` in `L²` of a finite measure. -/
theorem sq_integral_le_measureReal_ne_zero_mul_integral_sq [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤ P.real {ω | X ω ≠ 0} * ∫ ω, X ω ^ 2 ∂P := by
  have hS : NullMeasurableSet {ω | X ω ≠ 0} P :=
    (nullMeasurableSet_eq_fun hX.aestronglyMeasurable.aemeasurable aemeasurable_const).compl
  set S := {ω | X ω ≠ 0} with hSdef
  have h1 : MemLp (S.indicator fun _ => (1 : ℝ)) 2 P :=
    (memLp_top_of_bound (aestronglyMeasurable_const.indicator₀ hS) 1
      (.of_forall fun ω => by
        by_cases h : ω ∈ S <;> simp [h])).mono_exponent le_top
  have h := sq_integral_inner_le_integral_norm_sq_mul_integral_norm_sq h1 hX
  have e1 (ω : Ω) : inner ℝ (S.indicator (fun _ => (1 : ℝ)) ω) (X ω) = X ω := by
    by_cases h : X ω = 0 <;> simp [hSdef, h]
  have e2 (ω : Ω) : ‖S.indicator (fun _ => (1 : ℝ)) ω‖ ^ 2 = S.indicator (fun _ => 1) ω := by
    by_cases h : ω ∈ S <;> simp [h]
  simp only [e1, e2] at h
  rw [integral_indicator₀ hS, setIntegral_const, smul_eq_mul, mul_one] at h
  simpa using h

omit [IsProbabilityMeasure P] in
/-- A variable that takes a value `a` far from its mean with positive probability has a large
variance: `P(X = a) (𝔼 X - a)² ≤ Var X`. -/
theorem measureReal_eq_mul_sq_integral_sub_le_variance [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (a : ℝ) :
    P.real {ω | X ω = a} * ((∫ ω, X ω ∂P) - a) ^ 2 ≤ Var[X; P] := by
  rcases eq_or_ne ((∫ ω, X ω ∂P) - a) 0 with h | h
  · simp [h, variance_nonneg X P]
  have h1 : P {ω | X ω = a} ≤ ENNReal.ofReal (Var[X; P] / |(∫ ω, X ω ∂P) - a| ^ 2) := by
    refine (measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ ?_)).trans
      (meas_ge_le_variance_div_sq hX (abs_pos.2 h))
    rw [hω, abs_sub_comm]
  have h2 := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (variance_nonneg X P) (sq_nonneg _)) h1
  rwa [le_div_iff₀ (by positivity), sq_abs] at h2

omit [IsProbabilityMeasure P] in
/-- **Chebyshev lower-tail bound at zero**: for `X` in `L²` of a finite measure with nonzero mean,
`P(X = 0) ≤ Var[X; P] / (𝔼 X)²`. -/
theorem measureReal_eq_zero_le_variance_div_sq [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (hmean : ∫ ω, X ω ∂P ≠ 0) :
    P.real {ω | X ω = 0} ≤ Var[X; P] / (∫ ω, X ω ∂P) ^ 2 := by
  have h := measureReal_eq_mul_sq_integral_sub_le_variance hX 0
  rw [sub_zero] at h
  exact (le_div_iff₀ (sq_pos_of_ne_zero hmean)).2 h

/-- **Second-moment convergence lemma**: if `X n` is eventually in `L²` with nonzero mean and
`Var[X n; P n] / (𝔼 X n)² → 0` along a filter `l`, then `P n (X n = 0) → 0`. -/
theorem tendsto_measureReal_eq_zero_of_tendsto_variance_div_sq {α : Type*} {l : Filter α}
    {Ω : α → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)] {X : ∀ n, Ω n → ℝ}
    (hX : ∀ᶠ n in l, MemLp (X n) 2 (P n))
    (hmean : ∀ᶠ n in l, ∫ ω, X n ω ∂(P n) ≠ 0)
    (hvar : Filter.Tendsto (fun n => Var[X n; P n] / (∫ ω, X n ω ∂(P n)) ^ 2)
      l (nhds 0)) :
    Filter.Tendsto (fun n => (P n).real {ω | X n ω = 0}) l (nhds 0) :=
  squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
    ((hX.and hmean).mono fun _ ⟨h1, h2⟩ => measureReal_eq_zero_le_variance_div_sq h1 h2) hvar

/-- **Paley--Zygmund inequality (Talagrand (A.80)).** For an almost everywhere nonnegative `X`
in `L²`, `(E X)² ≤ 4 E X² P (X ≥ E X / 2)`. -/
theorem integral_sq_le_four_mul_integral_sq_mul_measureReal_ge {X : Ω → ℝ}
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hL2 : MemLp X 2 P) :
    (∫ ω, X ω ∂P) ^ 2 ≤
      4 * (∫ ω, X ω ^ 2 ∂P) * P.real {ω | (∫ ω', X ω' ∂P) / 2 ≤ X ω} := by
  have h := TauCeti.one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt h0 hL2
    (measure_univ (μ := P)).le (θ := 1 / 2) (by norm_num) (by norm_num)
  have hmono : P.real {ω | 1 / 2 * ∫ ω', X ω' ∂P < X ω} ≤
      P.real {ω | (∫ ω', X ω' ∂P) / 2 ≤ X ω} :=
    measureReal_mono fun ω hω => by
      rw [Set.mem_ofPred_eq] at hω ⊢
      linarith
  have h2 := mul_le_mul_of_nonneg_left hmono (integral_nonneg (μ := P) fun ω => sq_nonneg (X ω))
  linarith only [h, h2]

/-- **The Paley-Zygmund inequality for a symmetric random variable**: if `X` and `-X` have the same
law, then `(1 - θ)² (E X²)² ≤ 2 E X⁴ P(X > √(θ E X²))` for `0 ≤ θ ≤ 1`. -/
theorem one_sub_sq_mul_sq_integral_sq_le_of_identDistrib_neg {X : Ω → ℝ} (hX : MemLp X 4 P)
    (hsymm : IdentDistrib X (fun ω => -X ω) P P) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, X ω ^ 2 ∂P) ^ 2 ≤
      2 * (∫ ω, X ω ^ 4 ∂P) * P.real {ω | √(θ * ∫ ω', X ω' ^ 2 ∂P) < X ω} := by
  have hX2 : MemLp (fun ω => X ω ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.pow 2)).2 ?_
    refine (MemLp.integrable_norm_pow (p := 4) hX (by norm_num)).congr (ae_of_all _ fun ω => ?_)
    simp only [Real.norm_eq_abs, Pi.pow_apply, ← pow_mul]
    exact Even.pow_abs (n := 4) (by decide) (X ω)
  have hPZ := TauCeti.one_sub_sq_mul_sq_integral_le_integral_sq_mul_measureReal_lt
    (ae_of_all _ fun ω => sq_nonneg (X ω)) hX2 measure_univ.le hθ0 hθ1
  simp only [← pow_mul] at hPZ
  set m := ∫ ω, X ω ^ 2 ∂P
  have hneg : P.real {ω | √(θ * m) < X ω} = P.real {ω | √(θ * m) < -X ω} :=
    congrArg ENNReal.toReal (hsymm.measure_mem_eq (measurableSet_Ioi (a := √(θ * m))))
  have hsub : {ω | θ * m < X ω ^ 2} ⊆ {ω | √(θ * m) < X ω} ∪ {ω | √(θ * m) < -X ω} :=
    fun ω (hω : θ * m < X ω ^ 2) => by
      have h := Real.sqrt_lt_sqrt (mul_nonneg hθ0 (integral_nonneg fun ω => sq_nonneg _)) hω
      rw [Real.sqrt_sq_eq_abs] at h
      exact lt_abs.1 h
  have h1 := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le _ _)
  rw [← hneg, ← two_mul] at h1
  have h4 : 0 ≤ ∫ ω, X ω ^ 4 ∂P := integral_nonneg fun ω => by positivity
  linarith [mul_le_mul_of_nonneg_left h1 h4]

/-- **Truncated mean from the second moment method.** If `X ∈ L²` is a.e. nonnegative with
`E X² ≤ C (E X)²`, then for every `d ≥ 0`, `E min d X ≥ min d (E X / 2) / (4 C)`. No sign
condition on `C` is needed: for `C ≤ 0` the left side is nonpositive. -/
theorem min_div_le_integral_min_of_integral_sq_le {X : Ω → ℝ}
    (h0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hL2 : MemLp X 2 P) {C d : ℝ} (hd : 0 ≤ d)
    (hCX : ∫ ω, X ω ^ 2 ∂P ≤ C * (∫ ω, X ω ∂P) ^ 2) :
    min d ((∫ ω, X ω ∂P) / 2) / (4 * C) ≤ ∫ ω, min d (X ω) ∂P := by
  set m : ℝ := ∫ ω, X ω ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg_of_ae h0
  have hminint : Integrable (fun ω => min d (X ω)) P :=
    (integrable_const d).mono' (aestronglyMeasurable_const.inf hL2.aestronglyMeasurable)
      (h0.mono fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hd hω)]
        exact min_le_left _ _)
  have hnonneg : 0 ≤ ∫ ω, min d (X ω) ∂P :=
    integral_nonneg_of_ae (h0.mono fun ω hω => le_min hd hω)
  rcases le_or_gt C 0 with hC | hC
  · exact (div_nonpos_of_nonneg_of_nonpos (le_min hd (div_nonneg hm0 two_pos.le))
      (by linarith)).trans hnonneg
  rcases hm0.eq_or_lt with h | hpos
  · rw [← h, zero_div, min_eq_right hd, zero_div]
    exact hnonneg
  set A : Set Ω := {ω | m / 2 ≤ X ω} with hA
  have hAm : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const hL2.aestronglyMeasurable.aemeasurable
  have hPZ := integral_sq_le_four_mul_integral_sq_mul_measureReal_ge h0 hL2
  have hPA : 1 / (4 * C) ≤ P.real A := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : m ^ 2 ≤ 4 * (C * m ^ 2) * P.real A :=
      hPZ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCX (by norm_num)) measureReal_nonneg)
    have h2 : m ^ 2 * 1 ≤ m ^ 2 * (P.real A * (4 * C)) := by nlinarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hlow : min d (m / 2) * P.real A ≤ ∫ ω, min d (X ω) ∂P := by
    have hI : ∫ ω, A.indicator (fun _ => min d (m / 2)) ω ∂P = min d (m / 2) * P.real A := by
      rw [integral_indicator₀ hAm, integral_const, smul_eq_mul]
      rw [mul_comm, measureReal_restrict_apply_univ]
    rw [← hI]
    refine integral_mono_ae ((integrable_const _).indicator₀ hAm) hminint (h0.mono fun ω h0ω => ?_)
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact min_le_min_left d hω
    · rw [Set.indicator_of_notMem hω]
      exact le_min hd h0ω
  calc min d (m / 2) / (4 * C) = min d (m / 2) * (1 / (4 * C)) := by ring
    _ ≤ min d (m / 2) * P.real A :=
        mul_le_mul_of_nonneg_left hPA (le_min hd (by positivity))
    _ ≤ _ := hlow

end ProbabilityTheory
