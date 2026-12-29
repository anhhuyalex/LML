/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintCapacity
import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CapacityUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The number of solutions of the Ising perceptron and its threshold

Let `C` be a measurable set that contains a half-line `[τ, ∞)`. A solution is a configuration
`σ ∈ {-1, 1}^N` with `N^(-1/2) ∑ i, σ i x a i ∈ C` for all Gaussian patterns `x a`, `a < M`. Let
`𝒫_C(α)` be the variational value `perceptronWeightParisiValue` for the indicator function of `C`.
This file shows, for every density `α ≥ 0` and `M / N → α`, that `N⁻¹ log |solutions|` converges in
mean to `max 0 (log 2 + 𝒫_C(α))`, where `log 0 = 0`.

If `C` does not have full Gaussian measure, there is a threshold `α_c ∈ (0, ∞)`: below `α_c`
solutions exist with a probability that tends to one, and above `α_c` this probability is
exponentially small. The threshold is at most `log 2 / (-log γ(C))`. If `C` has full Gaussian
measure, then `𝒫_C(α) = 0` for every `α`, and there is no threshold. No statement on the existence
of solutions is made at the density `α_c` itself.

## Main results

* `SpinGlasses.tendsto_integral_abs_log_ncard_sub`: the number of solutions.
* `SpinGlasses.tendsto_measureReal_exists_patternField_mem_one`: solutions exist if
  `𝒫_C(α) > -log 2`.
* `SpinGlasses.exists_forall_measureReal_exists_patternField_mem_le_of_weight`: there is no
  solution if `𝒫_C(α) < -log 2`.
* `SpinGlasses.exists_threshold_patternField_mem`: the threshold.
* `SpinGlasses.tendsto_integral_abs_log_ncard_sub_of_truncated`,
  `SpinGlasses.exists_threshold_patternField_mem_of_tendsto`: the same for patterns of any laws, if
  the truncated limits are known. For independent entries with a finite third moment, see
  `HardConstraintPatternLaw.lean`.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026,
  Theorems 1.7 and 1.8.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

variable {C : Set ℝ} {M : ℕ → ℕ} {α τ κ : ℝ}

/-- The indicator function of `C ⊇ [τ, ∞)` is a weight between those of `[τ, ∞)` and the line. -/
theorem indicator_weight_properties (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) :
    Measurable (C.indicator (1 : ℝ → ℝ)) ∧ (Ici τ).indicator 1 ≤ C.indicator (1 : ℝ → ℝ) ∧
      C.indicator (1 : ℝ → ℝ) ≤ 1 :=
  ⟨measurable_one.indicator hC, indicator_le_indicator_of_subset hCτ fun _ => zero_le_one,
    indicator_le_self' fun _ _ => zero_le_one⟩

/-- **The truncated fraction of the solutions, at every density:** for `0 ≤ κ < log 2` the logarithm
of the fraction of the solutions, truncated at `-κ N` and divided by `N`, converges in mean to
`max (-κ) 𝒫_C(α)`. -/
theorem tendsto_integral_abs_log_max_ncard_sub (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
      (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue (C.indicator 1) α)).toReal|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := indicator_weight_properties hC hCτ
  simpa only [ncard_patternField_mem_div_eq_integral] using
    tendsto_integral_abs_log_max_weight_sub h1 h2 h3 hκ0 hκ hM

/-- The effect of the truncation level on the logarithm of a number. -/
private theorem abs_log_max_exp_sub_le {b b' p : ℝ} (hb : b' ≤ b) :
    |Real.log (max (Real.exp b) p) - Real.log (max (Real.exp b') p)| ≤ b - b' := by
  have h0 (b : ℝ) : 0 < max (Real.exp b) p := lt_max_of_lt_left (Real.exp_pos b)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (h0 b')
    (max_le_max_right p (Real.exp_le_exp.2 hb)))), sub_le_iff_le_add, ← Real.log_exp (b - b'),
    ← Real.log_mul (Real.exp_pos _).ne' (h0 b').ne']
  refine Real.log_le_log (h0 b) (max_le ?_ ?_)
  · rw [← sub_add_cancel b b', Real.exp_add, add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left (h0 b').le
      (Real.one_le_exp (sub_nonneg.2 hb)))

/-- The logarithm of a number of configurations, with `log 0 = 0`, is a truncated logarithm of the
fraction of the configurations. -/
private theorem log_natCast_eq_add_log_max (n N : ℕ) :
    Real.log n = N * Real.log 2 +
      Real.log (max (Real.exp (-(Real.log 2 * N))) ((n : ℝ) / 2 ^ N)) := by
  have h2 : Real.exp (-(Real.log 2 * N)) = 1 / 2 ^ N := by
    rw [Real.exp_neg, Real.exp_mul, Real.exp_log two_pos]
    rw [Real.rpow_natCast, one_div]
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  rw [h2, max_div_div_right hp.le, Real.log_div (by positivity) hp.ne']
  rw [Real.log_pow, add_sub_cancel]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [max_eq_right (Nat.one_le_cast.2 hn)]

/-- The effect of the truncation level on the limit. -/
private theorem abs_toReal_max_sub_le {P : EReal} (hP : P ≤ 0) (hκ : κ ≤ Real.log 2) :
    |(max ((-κ : ℝ) : EReal) P).toReal + Real.log 2 -
      (max 0 ((Real.log 2 : ℝ) + P)).toReal| ≤ Real.log 2 - κ := by
  induction P with
  | bot =>
    simp only [EReal.add_bot, max_bot_right, EReal.toReal_coe, EReal.toReal_zero, sub_zero]
    rw [neg_add_eq_sub, abs_of_nonneg (sub_nonneg.2 hκ)]
  | top => exact absurd hP (not_le.2 EReal.zero_lt_top)
  | coe p =>
    rw [← EReal.coe_add, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
      ← EReal.coe_strictMono.monotone.map_max]
    rw [EReal.toReal_coe, EReal.toReal_coe, ← max_add_add_right, add_comm p]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero, sub_zero, neg_add_eq_sub]
    rw [abs_of_nonneg (sub_nonneg.2 hκ), max_eq_left (sub_nonneg.2 hκ)]

/-- The distance of the logarithm of a number of configurations to the limit, in terms of the
truncated logarithm of the fraction. -/
private theorem abs_inv_mul_log_natCast_sub_le {N : ℕ} (hN : N ≠ 0) {P : EReal} (hP : P ≤ 0)
    (hκ : κ ≤ Real.log 2) (n : ℕ) :
    |(N : ℝ)⁻¹ * Real.log n - (max 0 ((Real.log 2 : ℝ) + P)).toReal| ≤
      |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) ((n : ℝ) / 2 ^ N)) -
        (max ((-κ : ℝ) : EReal) P).toReal| + 2 * (Real.log 2 - κ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  rw [log_natCast_eq_add_log_max n N]
  generalize (n : ℝ) / 2 ^ N = p
  have h2 := abs_le.1 (abs_toReal_max_sub_le hP hκ)
  have h3 := mul_le_mul_of_nonneg_left (abs_log_max_exp_sub_le (p := p)
    (neg_le_neg (mul_le_mul_of_nonneg_right hκ hN'.le))) (inv_nonneg.2 hN'.le)
  rw [show (N : ℝ)⁻¹ * (-(κ * N) - -(Real.log 2 * N)) = Real.log 2 - κ by field_simp; ring,
    ← abs_of_pos (inv_pos.2 hN'), ← abs_mul, mul_sub] at h3
  have h4 := abs_le.1 h3
  have h5 := abs_le.1 (le_refl |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) p) -
    (max ((-κ : ℝ) : EReal) P).toReal|)
  rw [mul_add, inv_mul_cancel_left₀ hN'.ne', abs_le]
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2, h5.1, h5.2]

/-- The logarithm of the number of solutions is integrable, for any law `Q` of the patterns. -/
theorem integrable_log_ncard_patternField_mem (hC : MeasurableSet C) {N M : ℕ}
    (Q : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure Q] :
    Integrable (fun x => Real.log
      ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ)) Q := by
  simp only [log_natCast_eq_add_log_max _ N]
  exact (integrable_const _).add (integrable_log_max_ncard_patternField_mem
    (neg_nonpos.2 (mul_nonneg (Real.log_nonneg one_le_two) N.cast_nonneg)) hC _)

/-! ### The number of solutions for any law of the patterns

The hypothesis is the limit of the logarithm of the fraction of the solutions, truncated at `-κ N`,
for every `κ < log 2`. The law `Q N` of the patterns is arbitrary. -/

section TruncatedLimit

variable {Q : ∀ N, Measure (Fin (M N) → Fin N → ℝ)} [∀ N, IsProbabilityMeasure (Q N)] {P : EReal}

/-- **The number of solutions, from the truncated limits.** If the logarithm of the fraction of the
solutions, truncated at `-κ N` and divided by `N`, converges in mean to `max (-κ) P` for every
`κ < log 2`, then `N⁻¹ log |solutions|` converges in mean to `max 0 (log 2 + P)`. Here
`log 0 = 0`. -/
theorem tendsto_integral_abs_log_ncard_sub_of_truncated (hC : MeasurableSet C) (hP : P ≤ 0)
    (h : ∀ κ ∈ Ico 0 (Real.log 2), Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      Real.log (max (Real.exp (-(κ * N)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
          (max ((-κ : ℝ) : EReal) P).toReal| ∂Q N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
        ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
      (max 0 ((Real.log 2 : ℝ) + P)).toReal| ∂Q N) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun N =>
    ha.trans_le (integral_nonneg fun x => abs_nonneg _), fun a ha => ?_⟩
  have hlog := Real.log_pos one_lt_two
  -- the truncation level is close to `log 2`
  obtain ⟨κ, hκ, hκ2⟩ := exists_between (max_lt hlog (sub_lt_self (Real.log 2)
    (by linarith [mem_Ioi.1 ha] : 0 < a / 4)))
  obtain ⟨hκ0, hκa⟩ := max_lt_iff.1 hκ
  filter_upwards [(h κ ⟨hκ0.le, hκ2⟩).eventually_lt_const (half_pos ha),
    eventually_ne_atTop 0] with N hN hN0
  have hi := (((integrable_log_max_ncard_patternField_mem
    (neg_nonpos.2 (mul_nonneg hκ0.le N.cast_nonneg)) hC (Q N)).const_mul (N : ℝ)⁻¹).sub
      (integrable_const (max ((-κ : ℝ) : EReal) P).toReal)).abs
  refine (integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
    (hi.add (integrable_const (2 * (Real.log 2 - κ)))) (.of_forall fun x =>
      abs_inv_mul_log_natCast_sub_le hN0 hP hκ2.le _)).trans_lt ?_
  rw [integral_add' hi (integrable_const _), integral_const, probReal_univ, one_smul]
  exact (add_lt_add_left hN _).trans (by linarith)

/-- **Existence of solutions, from the truncated limits.** If the limit `P` is larger than `-log 2`,
then the probability that there is a solution tends to one. -/
theorem tendsto_measureReal_exists_patternField_mem_one_of_truncated (hC : MeasurableSet C)
    (hP : P ≤ 0) (hlt : ((-Real.log 2 : ℝ) : EReal) < P)
    (h : ∀ κ ∈ Ico 0 (Real.log 2), Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
      Real.log (max (Real.exp (-(κ * N)))
        (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
          (max ((-κ : ℝ) : EReal) P).toReal| ∂Q N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (Q N).real {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C})
      atTop (𝓝 1) := by
  have hpos : 0 < (max 0 ((Real.log 2 : ℝ) + P)).toReal := by
    lift P to ℝ using ⟨(hP.trans_lt EReal.zero_lt_top).ne, ((EReal.bot_lt_coe _).trans hlt).ne'⟩
      with p
    rw [← EReal.coe_add, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
      EReal.toReal_coe]
    exact lt_max_of_lt_right (by linarith [EReal.coe_lt_coe_iff.1 hlt])
  have h' := (tendsto_measureReal_le_abs_of_tendsto_integral_abs (.of_forall fun N =>
    ((integrable_log_ncard_patternField_mem hC (Q N)).const_mul (N : ℝ)⁻¹).sub
      (integrable_const _)) (tendsto_integral_abs_log_ncard_sub_of_truncated hC hP h)
        hpos).const_sub 1
  simp only [sub_zero, Pi.sub_apply] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h' tendsto_const_nhds (fun N => ?_)
    fun N => measureReal_le_one
  refine sub_le_iff_le_add.2 ?_
  rw [← probReal_univ (μ := Q N)]
  refine (measureReal_mono fun x _ => ?_).trans (measureReal_union_le _ _)
  by_cases hx : ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C
  · exact .inl hx
  · have h0 : {σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C} = ∅ :=
      eq_empty_of_forall_notMem fun σ hσ => hx ⟨σ, hσ⟩
    refine .inr ?_
    simp only [mem_ofPred_eq, h0, ncard_empty, Nat.cast_zero, Real.log_zero, mul_zero, zero_sub,
      abs_neg]
    exact le_abs_self _

end TruncatedLimit

/-! ### Gaussian patterns -/

/-- **The number of solutions of the Ising perceptron at every density.** Let `C` be a measurable
set that contains a half-line `[τ, ∞)`, and let `M N / N → α ≥ 0`. Then `N⁻¹ log |solutions|`
converges in mean to `max 0 (log 2 + 𝒫_C(α))`. Here `log 0 = 0`, so that `log |solutions|` is the
logarithm of `max 1 |solutions|`, and no other truncation is needed. -/
theorem tendsto_integral_abs_log_ncard_sub (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
        ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
      (max 0 ((Real.log 2 : ℝ) + perceptronWeightParisiValue (C.indicator 1) α)).toReal|
        ∂patternLaw[M N, N]) atTop (𝓝 0) :=
  tendsto_integral_abs_log_ncard_sub_of_truncated hC (perceptronWeightParisiValue_nonpos
    (indicator_nonneg fun _ _ => zero_le_one) (indicator_le_self' fun _ _ => zero_le_one)
      (nonneg_of_tendsto_natCast_div hM))
    fun _ hκ => tendsto_integral_abs_log_max_ncard_sub hC hCτ hκ.1 hκ.2 hM

/-- **The number of solutions, in probability.** The probability that `N⁻¹ log |solutions|` differs
from `max 0 (log 2 + 𝒫_C(α))` by at least `ε` tends to zero. -/
theorem tendsto_measureReal_le_abs_log_ncard_sub (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real {x | ε ≤ |(N : ℝ)⁻¹ * Real.log
        ({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) -
      (max 0 ((Real.log 2 : ℝ) + perceptronWeightParisiValue (C.indicator 1) α)).toReal|})
        atTop (𝓝 0) :=
  tendsto_measureReal_le_abs_of_tendsto_integral_abs (.of_forall fun N =>
    ((integrable_log_ncard_patternField_mem hC patternLaw[M N, N]).const_mul (N : ℝ)⁻¹).sub
      (integrable_const _)) (tendsto_integral_abs_log_ncard_sub hC hCτ hM) hε

/-- **Existence of solutions.** If `𝒫_C(α) > -log 2` and `M N / N → α`, then the probability that
there is a solution tends to one. -/
theorem tendsto_measureReal_exists_patternField_mem_one (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hlt : ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) :
    Tendsto (fun N : ℕ => patternLaw[M N, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1) :=
  tendsto_measureReal_exists_patternField_mem_one_of_truncated hC
    (perceptronWeightParisiValue_nonpos (indicator_nonneg fun _ _ => zero_le_one)
      (indicator_le_self' fun _ _ => zero_le_one)
      (nonneg_of_tendsto_natCast_div hM)) hlt
    fun _ hκ => tendsto_integral_abs_log_max_ncard_sub hC hCτ hκ.1 hκ.2 hM

/-! ### The upper bound -/

/-- **The number of solutions, with an exponential bound, for any laws of the patterns.** Let the
patterns be independent with the laws `ν N b`. Suppose that the mean free energy per spin of the
bounded activations `log (1_C ∨ exp (-n))` has the Gaussian limit at the density `α`. If
`a > log 2 + 𝒫_C(α)`, then the probability that `M ≥ α N` patterns have at least `exp (N a)`
solutions is exponentially small in `N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exp_le_ncard_le_of_weight_of_tendsto {a : ℝ}
    {ν : ∀ N : ℕ, ℕ → Measure (Fin N → ℝ)} [∀ N b, IsProbabilityMeasure (ν N b)]
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hα : 0 ≤ α)
    (hlim : ∀ n : ℕ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
      (fun y => Real.log (max (C.indicator 1 y) (Real.exp (-n)))) x
        ∂(Measure.pi fun b : Fin ⌈α * N⌉₊ => ν N b)) atTop
          (𝓝 (perceptronParisiValue
            (fun y => Real.log (max (C.indicator 1 y) (Real.exp (-n)))) α)))
    (ha : perceptronWeightParisiValue (C.indicator 1) α < ((a - Real.log 2 : ℝ) : EReal)) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → (Measure.pi fun b : Fin M => ν N b).real
      {x | Real.exp (N * a) ≤
        ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ)} ≤
          A * Real.exp (-(N / A)) := by
  obtain ⟨h1, h2, h3⟩ := indicator_weight_properties hC hCτ
  obtain ⟨n, hn⟩ := ((tendsto_perceptronParisiValue_log_max h1 h2 h3 hα).eventually_lt_const
    ha).exists
  have hF := log_max_exp_neg_properties h1 h3 n
  refine exists_forall_measureReal_exp_le_ncard_le_of_tendsto (P := ν) hF.1 hF.2.1
    (fun y hy => ?_) hα
    (by linarith [EReal.coe_lt_coe_iff.1 hn]) (hlim n)
  rw [indicator_of_mem hy]
  exact Real.log_nonneg (le_max_left _ _)

/-- For Gaussian patterns the mean free energy per spin of the activation `log (1_C ∨ exp (-n))`
converges to the variational value. -/
private theorem tendsto_integral_perceptronFreeEnergy_log_max_indicator (hC : MeasurableSet C)
    (hα : 0 ≤ α) (n : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
      (fun y => Real.log (max (C.indicator 1 y) (Real.exp (-n)))) x ∂patternLaw[⌈α * N⌉₊, N]) atTop
        (𝓝 (perceptronParisiValue
          (fun y => Real.log (max (C.indicator 1 y) (Real.exp (-n)))) α)) :=
  have hF := log_max_exp_neg_properties (measurable_one.indicator hC)
    (indicator_le_self' fun _ _ => zero_le_one) n
  tendsto_integral_perceptronFreeEnergy hF.1 (isBigO_one_add_abs_of_forall_abs_le hF.2.1)
    (tendsto_natCeil_mul_natCast_div hα)

/-- **The number of solutions, with an exponential bound.** If `a > log 2 + 𝒫_C(α)`, then the
probability that `M ≥ α N` patterns have at least `exp (N a)` solutions is exponentially small in
`N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exp_le_ncard_patternField_mem_le_of_weight {a : ℝ}
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (hα : 0 ≤ α)
    (ha : perceptronWeightParisiValue (C.indicator 1) α < ((a - Real.log 2 : ℝ) : EReal)) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | Real.exp (N * a) ≤
        ({σ : Fin N → ℤˣ | ∀ b, patternField[N, σ, x b] ∈ C}.ncard : ℝ)} ≤
          A * Real.exp (-(N / A)) :=
  exists_forall_measureReal_exp_le_ncard_le_of_weight_of_tendsto
    (ν := fun N _ => Measure.pi fun _ : Fin N => gaussianReal 0 1) hC hCτ hα
    (tendsto_integral_perceptronFreeEnergy_log_max_indicator hC hα) ha

/-- **No solution.** If `𝒫_C(α) < -log 2`, then the probability that `M ≥ α N` patterns have a
solution is exponentially small in `N`, uniformly in `M`. -/
theorem exists_forall_measureReal_exists_patternField_mem_le_of_weight (hC : MeasurableSet C)
    (hCτ : Ici τ ⊆ C) (hα : 0 ≤ α)
    (hlt : perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) :
    ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
      {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  simp only [exists_patternField_mem_iff]
  exact exists_forall_measureReal_exp_le_ncard_patternField_mem_le_of_weight hC hCτ hα
    (by rwa [zero_sub])

/-! ### The threshold -/

/-- **A lower bound of the variational value at a small density:** it is at least
`-6144 (3 + τ² / 2) α`, if this number is larger than `-1 / 112`. -/
theorem neg_mul_le_perceptronWeightParisiValue (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (hα : 0 ≤ α) (hατ : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112) :
    ((-(6144 * (3 + τ ^ 2 / 2) * α) : ℝ) : EReal) ≤
      perceptronWeightParisiValue (C.indicator 1) α := by
  obtain ⟨h1, h2, h3⟩ := indicator_weight_properties hC hCτ
  refine ge_of_tendsto' (tendsto_perceptronParisiValue_log_max h1 h2 h3 hα) fun n =>
    EReal.coe_le_coe_iff.2 ?_
  have hp (y : ℝ) : 0 < max (C.indicator 1 y) (Real.exp (-n)) :=
    lt_max_of_lt_right (Real.exp_pos _)
  have h0 (y : ℝ) : Real.log (max (C.indicator 1 y) (Real.exp (-n))) ≤ 0 :=
    Real.log_nonpos (hp y).le (max_le (h3 y) (Real.exp_le_one_iff.2 (by simp)))
  refine neg_mul_le_perceptronParisiValue_of_nonpos (h1.max measurable_const).log
    (isBigO_one_add_abs_of_forall_abs_le (C := n) fun y => ?_) h0 (fun y hy => ?_) hα hατ
  · rw [abs_of_nonpos (h0 y), neg_le, Real.le_log_iff_exp_le (hp y)]
    exact le_max_right _ _
  · rw [indicator_of_mem (hCτ hy), Pi.one_apply, max_eq_left (Real.exp_le_one_iff.2 (by simp)),
      Real.log_one]

/-- If `C` has full Gaussian measure, then the variational value is zero at every density. -/
theorem perceptronWeightParisiValue_indicator_eq_zero (hC : MeasurableSet C)
    (h1 : (gaussianReal 0 1).real C = 1) (α : ℝ) :
    perceptronWeightParisiValue (C.indicator 1) α = 0 := by
  rw [← perceptronWeightParisiValue_zero (C.indicator 1), perceptronWeightParisiValue_def,
    perceptronWeightParisiValue_def]
  refine iInf_congr fun k => iInf_congr fun ζ => iInf_congr fun q => iInf_congr fun h =>
    iInf_congr fun hq => ?_
  have hc := (Real.sqrt_pos.2 (sub_pos.2 hq)).ne'
  have h0 : gaussianReal 0 1 Cᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hC, h1, sub_self]
  have e (x : ℝ) : ∫ y, C.indicator 1 (x + √(1 - q k) * y) ∂gaussianReal 0 1 = (1 : ℝ) := by
    have h2 := (measureReal_gaussianReal_add_mul_mem_eq_zero_iff hC.compl x hc).2 h0
    rw [measureReal_eq_zero_iff] at h2
    rw [integral_congr_ae (g := fun _ => 1), integral_const, probReal_univ, one_smul]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy
    exact indicator_of_mem (notMem_compl_iff.1 hy) _
  have hV : stepPathWeightRecursion (C.indicator 1) 1 k ζ q = 0 := by
    rw [stepPathWeightRecursion_def]
    simp only [e, Real.log_one]
    exact abs_nonpos_iff.1 (abs_parisiRecursion_le measurable_const (by simp) _ _ _ _)
  rw [hV, mul_zero, mul_zero]

/-- **The threshold of the variational value.** If `C ⊇ [τ, ∞)` does not have full Gaussian
measure, then there is a density `α_c` with `0 < α_c ≤ log 2 / (-log γ(C))` such that `𝒫_C` is
larger than `-log 2` on `[0, α_c)` and less than `-log 2` on `(α_c, ∞)`. -/
theorem exists_threshold_perceptronWeightParisiValue (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (h1 : (gaussianReal 0 1).real C ≠ 1) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      (∀ α ∈ Ico 0 αc,
        ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
      ∀ α, αc < α →
        perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal) := by
  have hlog := Real.log_pos one_lt_two
  obtain ⟨hm, hτ, hle⟩ := indicator_weight_properties hC hCτ
  have hanti := perceptronWeightParisiValue_anti hm hτ hle
  have hγ : 0 < -Real.log ((gaussianReal 0 1).real C) := by
    refine neg_pos.2 (Real.log_neg ?_ (measureReal_le_one.lt_of_ne h1))
    refine lt_of_lt_of_le ?_ (measureReal_mono hCτ)
    rw [← neg_neg τ, measureReal_gaussianReal_Ici_neg]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  set S : Set ℝ := {α | 0 ≤ α ∧
    ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α}
  have hub : Real.log 2 / -Real.log ((gaussianReal 0 1).real C) ∈ upperBounds S := fun α hα => by
    have h := hα.2.trans_le (perceptronWeightParisiValue_le _ α)
    rw [integral_indicator_one hC, EReal.coe_lt_coe_iff] at h
    rw [le_div_iff₀ hγ]
    linarith
  -- a small positive density
  obtain ⟨α₀, hα₀, hα₀S⟩ : ∃ α₀ > 0, α₀ ∈ S := by
    have hK : 0 < 6144 * (3 + τ ^ 2 / 2) := by positivity
    refine ⟨1 / 224 / (6144 * (3 + τ ^ 2 / 2)), by positivity, by positivity, ?_⟩
    have e : 6144 * (3 + τ ^ 2 / 2) * (1 / 224 / (6144 * (3 + τ ^ 2 / 2))) = 1 / 224 :=
      mul_div_cancel₀ _ hK.ne'
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) (neg_mul_le_perceptronWeightParisiValue hC hCτ
      (by positivity) (by rw [e]; norm_num))
    rw [e]
    linarith [Real.log_two_gt_d9]
  refine ⟨sSup S, ⟨hα₀.trans_le (le_csSup ⟨_, hub⟩ hα₀S), csSup_le ⟨_, hα₀S⟩ hub⟩,
    fun α hα => ?_, fun α hα => ?_⟩
  · obtain ⟨β, hβ, hαβ⟩ := exists_lt_of_lt_csSup ⟨_, hα₀S⟩ hα.2
    exact hβ.2.trans_le (hanti hαβ.le)
  · -- the value at a density below `α` is at most `-log 2`, and the chord from `0` is steeper
    obtain ⟨β, hβ, hβα⟩ := exists_between hα
    have hβ0 : 0 < β := (hα₀.trans_le (le_csSup ⟨_, hub⟩ hα₀S)).trans hβ
    have hα0 := hβ0.trans hβα
    have h2 : perceptronWeightParisiValue (C.indicator 1) β ≤ ((-Real.log 2 : ℝ) : EReal) :=
      not_lt.1 fun h => hβ.not_ge (le_csSup ⟨_, hub⟩ ⟨hβ0.le, h⟩)
    have h3 := (mul_perceptronWeightParisiValue_le (C.indicator 1) α (θ := β / α)
      ⟨by positivity, (div_le_one hα0).2 hβα.le⟩).trans_eq (by rw [div_mul_cancel₀ _ hα0.ne'])
    by_contra hge
    have h4 := (mul_le_mul_of_nonneg_left (not_lt.1 hge)
      (EReal.coe_nonneg.2 (by positivity : 0 ≤ β / α))).trans (h3.trans h2)
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h4
    have := (div_lt_one hα0).2 hβα
    nlinarith

/-- **The threshold for the existence of solutions, for any laws of the patterns.** Let the patterns
be independent with the laws `ν N b`. Suppose that the limits of the truncated logarithm of the
fraction of the solutions, and of the mean free energy of the bounded activations `log (1_C ∨ exp
(-n))`, are the Gaussian ones at every density. If `C ⊇ [τ, ∞)` does not have full Gaussian measure,
then the threshold is the Gaussian one: it is the density `α_c` where `𝒫_C` crosses `-log 2`. -/
theorem exists_threshold_patternField_mem_of_tendsto
    {ν : ∀ N : ℕ, ℕ → Measure (Fin N → ℝ)} [∀ N b, IsProbabilityMeasure (ν N b)]
    (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C) (h1 : (gaussianReal 0 1).real C ≠ 1)
    (htr : ∀ α : ℝ, 0 ≤ α → ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
      ∀ κ ∈ Ico 0 (Real.log 2), Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ *
        Real.log (max (Real.exp (-(κ * N)))
          (({σ : Fin N → ℤˣ | ∀ a, patternField[N, σ, x a] ∈ C}.ncard : ℝ) / 2 ^ N)) -
            (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue (C.indicator 1) α)).toReal|
              ∂(Measure.pi fun b : Fin (M N) => ν N b)) atTop (𝓝 0))
    (hlim : ∀ α : ℝ, 0 ≤ α → ∀ n : ℕ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
      (fun y => Real.log (max (C.indicator 1 y) (Real.exp (-n)))) x
        ∂(Measure.pi fun b : Fin ⌈α * N⌉₊ => ν N b)) atTop
          (𝓝 (perceptronParisiValue
            (fun y => Real.log (max (C.indicator 1 y) (Real.exp (-n)))) α))) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      ((∀ α ∈ Ico 0 αc,
          ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
        ∀ α, αc < α →
          perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ α ∈ Ico 0 αc, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => (Measure.pi fun b : Fin (M N) => ν N b).real
          {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1)) ∧
      ∀ α, αc < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → (Measure.pi fun b : Fin M => ν N b).real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) := by
  obtain ⟨αc, hαc, h2, h3⟩ := exists_threshold_perceptronWeightParisiValue hC hCτ h1
  refine ⟨αc, hαc, ⟨h2, h3⟩, fun α hα M hM =>
    tendsto_measureReal_exists_patternField_mem_one_of_truncated hC
      (perceptronWeightParisiValue_nonpos (indicator_nonneg fun _ _ => zero_le_one)
        (indicator_le_self' fun _ _ => zero_le_one) hα.1) (h2 α hα) (htr α hα.1 M hM),
    fun α hα => ?_⟩
  have hα0 := (hαc.1.trans hα).le
  simp only [exists_patternField_mem_iff]
  exact exists_forall_measureReal_exp_le_ncard_le_of_weight_of_tendsto (ν := ν) hC hCτ hα0
    (hlim α hα0)
    (by rw [zero_sub]; exact h3 α hα)

/-- **The threshold for the existence of solutions.** Let `C` be a measurable set that contains a
half-line `[τ, ∞)` and does not have full Gaussian measure. There is a density `α_c` with
`0 < α_c ≤ log 2 / (-log γ(C))` such that

* `log 2 + 𝒫_C(α)`, which gives the exponential growth of the number of solutions, is positive for
  `0 ≤ α < α_c` and negative for `α > α_c`;
* if `M N / N → α` and `0 ≤ α < α_c`, the probability that a solution exists tends to one;
* if `α > α_c`, the probability that `M ≥ α N` patterns have a solution is exponentially small in
  `N`, uniformly in `M`.

If `C` has full Gaussian measure, then `𝒫_C(α) = 0` for all `α`, see
`perceptronWeightParisiValue_indicator_eq_zero`, and solutions exist at every density. -/
theorem exists_threshold_patternField_mem (hC : MeasurableSet C) (hCτ : Ici τ ⊆ C)
    (h1 : (gaussianReal 0 1).real C ≠ 1) :
    ∃ αc ∈ Ioc 0 (Real.log 2 / -Real.log ((gaussianReal 0 1).real C)),
      ((∀ α ∈ Ico 0 αc,
          ((-Real.log 2 : ℝ) : EReal) < perceptronWeightParisiValue (C.indicator 1) α) ∧
        ∀ α, αc < α →
          perceptronWeightParisiValue (C.indicator 1) α < ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ α ∈ Ico 0 αc, ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => patternLaw[M N, N].real
          {x | ∃ σ : Fin N → ℤˣ, ∀ a, patternField[N, σ, x a] ∈ C}) atTop (𝓝 1)) ∧
      ∀ α, αc < α → ∃ A > 0, ∀ N M : ℕ, α * N ≤ M → patternLaw[M, N].real
        {x | ∃ σ : Fin N → ℤˣ, ∀ b, patternField[N, σ, x b] ∈ C} ≤ A * Real.exp (-(N / A)) :=
  exists_threshold_patternField_mem_of_tendsto
    (ν := fun N _ => Measure.pi fun _ : Fin N => gaussianReal 0 1) hC hCτ h1
    (fun _ _ _ hM _ hκ => tendsto_integral_abs_log_max_ncard_sub hC hCτ hκ.1 hκ.2 hM)
    fun _ hα n => tendsto_integral_perceptronFreeEnergy_log_max_indicator hC hα n

end SpinGlasses
