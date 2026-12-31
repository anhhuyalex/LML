/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearInequalities
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzSupremum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate

/-!
# Concentration of the square of a Lipschitz function of a Gaussian vector

Let `f ≥ 0` be a `K`-Lipschitz function of a standard Gaussian vector. Then `f ^ 2` has the
deviations of a chi-square variable about its mean `m = 𝔼 f²`: it exceeds
`m + 2 K √(2 m t) + 2 K² t` with probability at most `exp (-t)`, and it is less than
`m - 2 K √(2 m t)` with probability at most `exp (-t)` if `t ≥ 1 / 2`. The dimension does not
enter. An example is `f(X) = sup_{u ∈ T} ‖X u‖` for a Gaussian matrix `X` and a set `T` of unit
vectors, with `K = 1`.

## Main results

* `LipschitzWith.measureReal_integral_sq_add_lt_sq_stdGaussian_le`: the upper tail.
* `LipschitzWith.measureReal_sq_lt_integral_sq_sub_stdGaussian_le`: the lower tail.

* `LipschitzWith.measureReal_exists_lt_abs_sq_sub_one_le`: a family of Lipschitz functions whose
  largest and smallest squares have means close to `1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 5.9 and 5.10.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {K : ℝ≥0}

private theorem neg_sq_mul_sqrt_div {K t : ℝ} (hK : K ≠ 0) (ht : 0 ≤ t) :
    -(K * √(2 * t)) ^ 2 / (2 * K ^ 2) = -t := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

omit [BorelSpace E] in
/-- A function with the Lipschitz constant `0` is equal to its mean. -/
private theorem integral_stdGaussian_eq_of_lipschitzWith (hf : LipschitzWith K f)
    (hK : (K : ℝ) = 0) (x : E) : ∫ y, f y ∂stdGaussian E = f x := by
  have hconst (y : E) : f y = f x := by
    have := hf.dist_le_mul y x
    rwa [hK, zero_mul, dist_le_zero] at this
  simp only [hconst, integral_const, probReal_univ, one_smul]

/-- **The upper tail of the square of a Lipschitz function.** For a nonnegative `K`-Lipschitz
function `f` of a standard Gaussian vector and `t ≥ 0`, with `m = 𝔼 f²`,
`ℙ(f² > m + 2 K √(2 m t) + 2 K² t) ≤ exp (-t)`. -/
theorem LipschitzWith.measureReal_integral_sq_add_lt_sq_stdGaussian_le (hf : LipschitzWith K f)
    (h0 : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | ∫ y, f y ^ 2 ∂stdGaussian E +
        2 * K * √(2 * (∫ y, f y ^ 2 ∂stdGaussian E) * t) + 2 * K ^ 2 * t < f x ^ 2} ≤
      Real.exp (-t) := by
  have hm := hf.integral_sq_stdGaussian_le
  have hm0 : 0 ≤ ∫ y, f y ∂stdGaussian E := integral_nonneg h0
  set m := ∫ y, f y ^ 2 ∂stdGaussian E
  set a := ∫ y, f y ∂stdGaussian E
  have ham : a ≤ √m := Real.le_sqrt_of_sq_le hm.1
  have hsq : 0 ≤ m := (sq_nonneg a).trans hm.1
  -- the bound is `(√m + K √(2 t))²`
  have hform : m + 2 * K * √(2 * m * t) + 2 * K ^ 2 * t = (√m + K * √(2 * t)) ^ 2 := by
    have h2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    rw [show 2 * m * t = m * (2 * t) by ring, Real.sqrt_mul hsq]
    linear_combination -Real.sq_sqrt hsq - K ^ 2 * h2t
  have hsub (x : E) (hx : m + 2 * K * √(2 * m * t) + 2 * K ^ 2 * t < f x ^ 2) :
      a + K * √(2 * t) < f x := by
    rw [hform] at hx
    exact (add_le_add_left ham _).trans_lt (lt_of_pow_lt_pow_left₀ 2 (h0 x) hx)
  rcases eq_or_ne (K : ℝ) 0 with hK | hK
  · have hempty : {x | m + 2 * K * √(2 * m * t) + 2 * K ^ 2 * t < f x ^ 2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have := hsub x hx
        rw [hK, zero_mul, add_zero, ← integral_stdGaussian_eq_of_lipschitzWith hf hK x] at this
        exact this.false
    rw [hempty, measureReal_empty]
    positivity
  · refine (measureReal_mono fun x hx ↦ ?_).trans
      ((TauCeti.Probability.measureReal_sub_integral_ge_le_of_lipschitzWith_stdGaussian _ hf
        (t := K * √(2 * t)) (by positivity)).trans_eq (by rw [neg_sq_mul_sqrt_div hK ht]))
    exact le_sub_iff_add_le'.2 (hsub x hx).le

/-- **The lower tail of the square of a Lipschitz function.** For a nonnegative `K`-Lipschitz
function `f` of a standard Gaussian vector and `t ≥ 1 / 2`, with `m = 𝔼 f²`,
`ℙ(f² < m - 2 K √(2 m t)) ≤ exp (-t)`. -/
theorem LipschitzWith.measureReal_sq_lt_integral_sq_sub_stdGaussian_le (hf : LipschitzWith K f)
    (h0 : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 1 / 2 ≤ t) :
    (stdGaussian E).real {x | f x ^ 2 < ∫ y, f y ^ 2 ∂stdGaussian E -
        2 * K * √(2 * (∫ y, f y ^ 2 ∂stdGaussian E) * t)} ≤ Real.exp (-t) := by
  have hm := hf.integral_sq_stdGaussian_le
  have hm0 : 0 ≤ ∫ y, f y ∂stdGaussian E := integral_nonneg h0
  set m := ∫ y, f y ^ 2 ∂stdGaussian E
  set a := ∫ y, f y ∂stdGaussian E
  have ht0 : 0 ≤ t := by linarith
  have hsq : 0 ≤ m := (sq_nonneg a).trans hm.1
  have ham : a ≤ √m := Real.le_sqrt_of_sq_le hm.1
  have hroot : √(2 * m * t) = √m * √(2 * t) := by
    rw [show 2 * m * t = m * (2 * t) by ring, Real.sqrt_mul hsq]
  have hsub (x : E) (hx : f x ^ 2 < m - 2 * K * √(2 * m * t)) : f x < a - K * √(2 * t) := by
    -- `m - 2 K √m √(2 t) ≤ a² + K² - 2 K a √(2 t) ≤ (a - K √(2 t))²`
    have h2t : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
    have hle : m - 2 * K * √(2 * m * t) ≤ (a - K * √(2 * t)) ^ 2 := by
      have h1 : (K : ℝ) * √(2 * t) * a ≤ K * √(2 * t) * √m := by gcongr
      have h2 : (K : ℝ) ^ 2 * 1 ≤ K ^ 2 * (2 * t) := by gcongr; linarith
      rw [hroot, sub_sq, mul_pow, h2t]
      linarith [hm.2]
    by_contra! hge
    rcases le_or_gt 0 (a - K * √(2 * t)) with hs | hs
    · exact (hx.trans_le hle).not_ge (pow_le_pow_left₀ hs hge 2)
    · -- then `m ≤ a² + K² ≤ (2 K √(2 t))²`, so the bound for `f²` is not positive
      have h1t : (1 : ℝ) ≤ √(2 * t) := Real.one_le_sqrt.2 (by linarith)
      have hKs : (K : ℝ) ≤ K * √(2 * t) := le_mul_of_one_le_right K.coe_nonneg h1t
      have hmle : √m ≤ 2 * (K * √(2 * t)) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, hm.2.trans ?_⟩
        nlinarith only [hs, hKs, hm0, K.coe_nonneg]
      have hneg : m - 2 * K * √(2 * m * t) ≤ 0 := by
        have h2 := mul_le_mul_of_nonneg_right hmle (Real.sqrt_nonneg m)
        rw [Real.mul_self_sqrt hsq] at h2
        rw [hroot]
        linarith
      exact (hx.trans_le hneg).not_ge (sq_nonneg _)
  rcases eq_or_ne (K : ℝ) 0 with hK | hK
  · have hempty : {x | f x ^ 2 < m - 2 * K * √(2 * m * t)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ by
        have := hsub x hx
        rw [hK, zero_mul, sub_zero, ← integral_stdGaussian_eq_of_lipschitzWith hf hK x] at this
        exact this.false
    rw [hempty, measureReal_empty]
    positivity
  · refine (measureReal_mono fun x hx ↦ ?_).trans
      ((TauCeti.Probability.measureReal_integral_sub_ge_le_of_lipschitzWith_stdGaussian _ hf
        (t := K * √(2 * t)) (by positivity)).trans_eq (by rw [neg_sq_mul_sqrt_div hK ht0]))
    exact le_sub_comm.1 (hsub x hx).le

/-- The numerical condition of Theorem 5.10. -/
private theorem add_two_mul_sqrt_add_two_mul_le {M τ ε : ℝ} (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1) (h : 20 * (M ^ 2 + τ) ≤ ε ^ 2) :
    M + 2 * √(2 * (1 + M) * τ) + 2 * τ ≤ ε := by
  have hM1 : M ≤ 0.2324 := by nlinarith only [h, hτ, hε, hε0]
  have hy := Real.sq_sqrt hτ
  have hy0 := Real.sqrt_nonneg τ
  have h1 : √(2 * (1 + M) * τ) ≤ 1.57 * √τ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hy]
    nlinarith only [mul_le_mul_of_nonneg_right hM1 hτ, hτ]
  have h2 : M + 3.14 * √τ ≤ 0.74 * ε := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith only [sq_nonneg (3.14 * M - √τ), hy, h]
  nlinarith only [h1, h2, h, hε, hε0, sq_nonneg M]

/-- **Families of Lipschitz functions of a Gaussian vector.** Let `f i ≥ 0` be `c`-Lipschitz
functions of a standard Gaussian vector `X`. Suppose that the mean of `sup_i f i(X)²` is at most
`1 + M` and the mean of `inf_i f i(X)²` is at least `1 - M`. If
`20 (M² + c² log (2 / δ)) ≤ ε²` with `0 ≤ ε ≤ 1`, then with probability at least `1 - δ` all `i`
satisfy `|f i(X)² - 1| ≤ ε`. The index set is arbitrary. -/
theorem LipschitzWith.measureReal_exists_lt_abs_sq_sub_one_le {ι : Type*} {f : ι → E → ℝ}
    {c : ℝ≥0} (hf : ∀ i, LipschitzWith c (f i)) (h0 : ∀ i x, 0 ≤ f i x)
    (hbdd : ∀ x, BddAbove (Set.range fun i ↦ f i x)) {ε δ M : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hδ : 0 < δ) (hsup : ∫ x, (⨆ i, f i x) ^ 2 ∂stdGaussian E ≤ 1 + M)
    (hinf : 1 - M ≤ ∫ x, (⨅ i, f i x) ^ 2 ∂stdGaussian E)
    (h : 20 * (M ^ 2 + c ^ 2 * Real.log (2 / δ)) ≤ ε ^ 2) :
    (stdGaussian E).real {x | ∃ i, ε < |f i x ^ 2 - 1|} ≤ δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact measureReal_le_one.trans hδ1
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hδ.le]
  have ht : 1 / 2 ≤ Real.log (2 / δ) := by
    have : Real.log 2 ≤ Real.log (2 / δ) :=
      Real.log_le_log two_pos ((le_div_iff₀ hδ).2 (by linarith))
    linarith [Real.log_two_gt_d9]
  set t := Real.log (2 / δ) with ht_def
  have hbelow (x : E) : BddBelow (Set.range fun i ↦ f i x) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact h0 i x⟩
  have hS := LipschitzWith.iSup_real hf
  have hI := LipschitzWith.iInf_real hf
  have hS0 (x : E) : 0 ≤ ⨆ i, f i x := Real.iSup_nonneg fun i ↦ h0 i x
  have hI0 (x : E) : 0 ≤ ⨅ i, f i x := Real.iInf_nonneg fun i ↦ h0 i x
  have hSU := hS.measureReal_integral_sq_add_lt_sq_stdGaussian_le hS0 (t := t) (by linarith)
  have hIL := hI.measureReal_sq_lt_integral_sq_sub_stdGaussian_le hI0 ht
  have hmem {g : E → ℝ} (hg : LipschitzWith c g) : Integrable (fun x ↦ g x ^ 2) (stdGaussian E) :=
    (hg.comp_memLp_of_isFiniteMeasure IsGaussian.memLp_two_id).integrable_sq
  set mS := ∫ x, (⨆ i, f i x) ^ 2 ∂stdGaussian E
  set mI := ∫ x, (⨅ i, f i x) ^ 2 ∂stdGaussian E
  have hIS : mI ≤ mS := integral_mono (hmem hI) (hmem hS) fun x ↦
    pow_le_pow_left₀ (hI0 x) (ciInf_le_ciSup (hbelow x) (hbdd x)) 2
  -- the error terms of both tails
  have herr {a : ℝ} (ha : a ≤ 1 + M) : 2 * c * √(2 * a * t) ≤ 2 * √(2 * (1 + M) * (c ^ 2 * t)) := by
    rw [mul_assoc, show 2 * (1 + M) * (c ^ 2 * t) = c ^ 2 * (2 * (1 + M) * t) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.coe_nonneg]
    gcongr
  have hnum := add_two_mul_sqrt_add_two_mul_le (M := M) (τ := c ^ 2 * t) (by positivity) hε0 hε h
  have hct : 0 ≤ (c : ℝ) ^ 2 * t := by positivity
  calc (stdGaussian E).real {x | ∃ i, ε < |f i x ^ 2 - 1|}
      ≤ (stdGaussian E).real ({x | mS + 2 * c * √(2 * mS * t) + 2 * c ^ 2 * t < (⨆ i, f i x) ^ 2} ∪
          {x | (⨅ i, f i x) ^ 2 < mI - 2 * c * √(2 * mI * t)}) := by
        refine measureReal_mono fun x ⟨i, hi⟩ ↦ ?_
        rcases lt_abs.1 hi with hi | hi
        · refine .inl (lt_of_lt_of_le ?_ (pow_le_pow_left₀ (h0 i x) (le_ciSup (hbdd x) i) 2))
          linarith [herr hsup]
        · refine .inr ((pow_le_pow_left₀ (hI0 x) (ciInf_le (hbelow x) i) 2).trans_lt ?_)
          linarith [herr (hIS.trans hsup)]
    _ ≤ Real.exp (-t) + Real.exp (-t) := (measureReal_union_le _ _).trans (add_le_add hSU hIL)
    _ = δ := by
        rw [ht_def, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        norm_num
