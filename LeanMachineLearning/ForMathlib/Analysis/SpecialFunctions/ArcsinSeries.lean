/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecificLimits.CentralBinomial

/-!
# The power series of the arcsine

The arcsine is the sum of its Maclaurin series on the closed interval `[-1, 1]`. Inside the interval
this is the integral of the binomial series of `(1 - s²)^(-1/2)`. At the endpoints it follows from a
general fact on power series with nonnegative terms.

## Main results

* `Real.hasSum_of_tendsto_nhdsLT_one`: a series of nonnegative terms `c i * x ^ e i` whose sum
  `f x` tends to `L` as `x ↑ 1` has the sum `L` at `x = 1`.
* `Real.hasSum_arcsin`: `arcsin t = ∑ₖ C(2k, k) / (4ᵏ (2k + 1)) t ^ (2k + 1)` for `|t| ≤ 1`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-- **Abel's theorem for nonnegative terms, with its converse.** If the terms `c i` are nonnegative,
`∑ᵢ c i * x ^ e i = f x` for `x` in `(0, 1)`, and `f x → L` as `x ↑ 1`, then `∑ᵢ c i = L`. In
particular the series converges at `1`. -/
theorem hasSum_of_tendsto_nhdsLT_one {ι : Type*} {c : ι → ℝ} {e : ι → ℕ} (hc : ∀ i, 0 ≤ c i)
    {f : ℝ → ℝ} {L : ℝ} (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun i ↦ c i * x ^ e i) (f x))
    (hL : Tendsto f (𝓝[<] 1) (𝓝 L)) : HasSum c L := by
  have hev : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hle (s : Finset ι) : ∑ i ∈ s, c i ≤ L := by
    have hlim : Tendsto (fun x : ℝ ↦ ∑ i ∈ s, c i * x ^ e i) (𝓝[<] 1) (𝓝 (∑ i ∈ s, c i)) := by
      have : Continuous fun x : ℝ ↦ ∑ i ∈ s, c i * x ^ e i := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim hL (hev.mono fun x hx ↦
      sum_le_hasSum s (fun i _ ↦ mul_nonneg (hc i) (pow_nonneg hx.1.le _)) (hf x hx))
  have hs : Summable c := summable_of_sum_le hc hle
  refine hs.hasSum_iff.2 (le_antisymm (hs.tsum_le_of_sum_le hle) ?_)
  exact le_of_tendsto hL (hev.mono fun x hx ↦ hasSum_le
    (fun i ↦ mul_le_of_le_one_right (hc i) (pow_le_one₀ hx.1.le hx.2.le)) (hf x hx) hs.hasSum)

/-- The Maclaurin series of the arcsine inside the interval of convergence. -/
private theorem hasSum_arcsin_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (k.centralBinom : ℝ) / (4 ^ k * (2 * k + 1)) * t ^ (2 * k + 1))
      (arcsin t) := by
  have hq {s : ℝ} (hs : |s| ≤ |t|) : |s ^ 2 / 4| < 1 / 4 := by
    rw [abs_of_nonneg (by positivity), ← sq_abs]
    nlinarith [abs_nonneg s]
  have hmem {s : ℝ} (hs : s ∈ uIoc 0 t) : |s| ≤ |t| := by
    simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := t)
    (μ := MeasureTheory.volume) (F := fun (k : ℕ) s ↦ (k.centralBinom : ℝ) * (s ^ 2 / 4) ^ k)
    (f := fun s ↦ (√(1 - s ^ 2))⁻¹) (fun k _ ↦ (k.centralBinom : ℝ) * (t ^ 2 / 4) ^ k)
    (fun k ↦ by fun_prop)
    (fun k ↦ .of_forall fun s hs ↦ by
      rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
      gcongr 2
      exact div_le_div_of_nonneg_right (sq_le_sq.2 (hmem hs)) (by norm_num))
    (.of_forall fun _ _ ↦ (TauCeti.hasSum_centralBinom_mul_pow (hq le_rfl)).summable)
    (by simp)
    (.of_forall fun s hs ↦ by
      simpa [mul_div_cancel₀] using TauCeti.hasSum_centralBinom_mul_pow (hq (hmem hs)))
  have harc : ∫ s in (0 : ℝ)..t, (√(1 - s ^ 2))⁻¹ = arcsin t := by
    have hderiv (s) (hs : s ∈ uIcc 0 t) : HasDerivAt arcsin (√(1 - s ^ 2))⁻¹ s := by
      have h := abs_lt.1 ((by simpa using abs_sub_left_of_mem_uIcc hs : |s| ≤ |t|).trans_lt ht)
      simpa using hasDerivAt_arcsin h.1.ne' h.2.ne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv, arcsin_zero, sub_zero]
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ContinuousAt.continuousWithinAt ?_
    have h := (by simpa using abs_sub_left_of_mem_uIcc hs : |s| ≤ |t|).trans_lt ht
    refine ContinuousAt.inv₀ (by fun_prop) (sqrt_pos.2 ?_).ne'
    rw [sub_pos, ← sq_abs]
    exact pow_lt_one₀ (abs_nonneg s) h two_ne_zero
  rw [harc] at hint
  refine hint.congr_fun fun k ↦ ?_
  simp only [div_pow, ← pow_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, integral_pow]
  push_cast
  field_simp
  simp

/-- **The Maclaurin series of the arcsine**, on the closed interval `[-1, 1]`. -/
theorem hasSum_arcsin {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun k : ℕ ↦ (k.centralBinom : ℝ) / (4 ^ k * (2 * k + 1)) * t ^ (2 * k + 1))
      (arcsin t) := by
  have hone : HasSum (fun k : ℕ ↦ (k.centralBinom : ℝ) / (4 ^ k * (2 * k + 1))) (arcsin 1) :=
    hasSum_of_tendsto_nhdsLT_one (fun k ↦ by positivity)
      (fun x hx ↦ hasSum_arcsin_of_abs_lt_one (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩))
      (continuous_arcsin.continuousWithinAt.tendsto)
  rcases ht.lt_or_eq with h | h
  · exact hasSum_arcsin_of_abs_lt_one h
  · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · simpa using hone
    · simpa [arcsin_neg, pow_succ, pow_mul] using hone.neg

end Real
