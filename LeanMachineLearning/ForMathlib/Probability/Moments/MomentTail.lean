/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Exponential tails from moments of Gaussian growth

If the even moments of a random variable `X` satisfy `𝔼 X ^ (2 k) ≤ (K k / n) ^ k` for all
`k ≤ a n`, Markov's inequality for the best `k` gives a tail bound that is exponential in `n`.
It is the converse direction of the bounds in
`LeanMachineLearning.ForMathlib.Probability.Moments.TailMoment`.

## Main results

* `ProbabilityTheory.measureReal_abs_ge_le_exp_of_integral_pow_le`: the tail bound.
* `ProbabilityTheory.measureReal_le_exp_neg_of_exp_one_mul_lpNorm_le`: `P (|X| ≥ e ‖X‖_q) ≤ e^{-q}`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 8.6.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Exponential tail from moments.** If `𝔼 X ^ (2 k) ≤ (K k / n) ^ k` for all natural numbers
`k ≤ a n`, then `P (ε ≤ |X|) ≤ exp (1 - min a (ε² / (e K)) n)`. -/
theorem measureReal_abs_ge_le_exp_of_integral_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K a n ε : ℝ} (hK : 0 < K) (ha : 0 ≤ a)
    (hn : 0 < n) (hε : 0 < ε)
    (h : ∀ k : ℕ, k ≤ a * n → Integrable (fun ω => X ω ^ (2 * k)) P ∧
      ∫ ω, X ω ^ (2 * k) ∂P ≤ (K * k / n) ^ k) :
    P.real {ω | ε ≤ |X ω|} ≤ Real.exp (1 - min a (ε ^ 2 / (Real.exp 1 * K)) * n) := by
  set c : ℝ := min a (ε ^ 2 / (Real.exp 1 * K)) with hc
  have hc0 : 0 ≤ c := le_min ha (by positivity)
  set k : ℕ := ⌊c * n⌋₊ with hk
  have hkc : (k : ℝ) ≤ c * n := Nat.floor_le (by positivity)
  obtain ⟨hint, hmom⟩ := h k (hkc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le))
  have hsub : {ω | ε ≤ |X ω|} ⊆ {ω | ε ^ (2 * k) ≤ X ω ^ (2 * k)} := fun ω hω => by
    have := pow_le_pow_left₀ hε.le hω (2 * k)
    rwa [(even_two_mul k).pow_abs] at this
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => X ω ^ (2 * k))
    (ae_of_all _ fun ω => (even_two_mul k).pow_nonneg _) hint (ε ^ (2 * k))
  have hbase : K * k / n ≤ ε ^ 2 * Real.exp (-1) := by
    rw [div_le_iff₀ hn, Real.exp_neg]
    have h1 : c ≤ ε ^ 2 / (Real.exp 1 * K) := min_le_right _ _
    calc K * k ≤ K * (ε ^ 2 / (Real.exp 1 * K) * n) := mul_le_mul_of_nonneg_left
          (hkc.trans (mul_le_mul_of_nonneg_right h1 hn.le)) hK.le
      _ = ε ^ 2 * (Real.exp 1)⁻¹ * n := by field_simp
  have hεk : 0 < ε ^ (2 * k) := pow_pos hε _
  have hmain : P.real {ω | ε ≤ |X ω|} ≤ Real.exp (-k) := by
    refine (measureReal_mono hsub).trans ((mul_le_mul_iff_of_pos_left hεk).1 ?_)
    refine (hmarkov.trans hmom).trans ((pow_le_pow_left₀ (by positivity) hbase k).trans_eq ?_)
    rw [mul_pow, ← pow_mul, ← Real.exp_natCast_mul, mul_neg_one]
  refine hmain.trans (Real.exp_le_exp.2 ?_)
  linarith only [Nat.lt_floor_add_one (c * n)]

/-- **Markov's inequality for the `q`-th moment**: if `e ‖X‖_q ≤ t`, then `P (t ≤ |X|) ≤ e^{-q}`. -/
theorem measureReal_le_exp_neg_of_exp_one_mul_lpNorm_le {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup F] {μ : Measure Ω} {X : Ω → F} {q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hX : MemLp X (ENNReal.ofReal q) μ) (h : Real.exp 1 * lpNorm X (ENNReal.ofReal q) μ ≤ t) :
    μ.real {x | t ≤ ‖X x‖} ≤ Real.exp (-q) := by
  have h1 := mul_meas_ge_le_pow_eLpNorm' μ (by simpa using hq) ENNReal.ofReal_ne_top (f := X)
    (ENNReal.ofReal t)
  have h2 := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hX.eLpNorm_ne_top) h1
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hq.le,
    ENNReal.toReal_ofReal ht.le, toReal_eLpNorm] at h2
  have h3 : {x | ENNReal.ofReal t ≤ ‖X x‖ₑ} = {x | t ≤ ‖X x‖} := by
    ext x
    simp [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  rw [h3] at h2
  have h4 : lpNorm X (ENNReal.ofReal q) μ ^ q ≤ (Real.exp (-1) * t) ^ q := by
    refine Real.rpow_le_rpow lpNorm_nonneg ?_ hq.le
    rwa [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos 1)]
  rw [Real.mul_rpow (Real.exp_pos _).le ht.le, ← Real.exp_mul, neg_one_mul] at h4
  have h5 : 0 < t ^ q := by positivity
  exact le_of_mul_le_mul_left ((h2.trans h4).trans_eq (mul_comm _ _)) h5

end ProbabilityTheory
