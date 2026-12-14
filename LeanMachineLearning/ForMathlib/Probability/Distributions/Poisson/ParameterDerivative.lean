/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Differentiating a Poisson average in the means

For independent Poisson counts `r_k ~ Po(λ_k)` indexed by a finite type `K` and a function `F` of
the counts, the derivative of `E F(r)` along an affine path of means `λ_k(s) = a_k + s c_k` is

`d/ds E F(r) = ∑_k c_k E[F(r + e_k) - F(r)]`

(`hasDerivAt_integral_pi_poissonMeasure`; the case of one count is
`hasDerivAt_integral_poissonMeasure`). Differentiating the Poisson weights term by term is
justified by a geometric domination, so the only hypothesis on `F` is that it is integrable for the
Poisson laws with slightly larger means: no growth condition is imposed beyond that. The series form
`hasDerivAt_tsum_prod_poissonWeight` holds for every real `t` with the weights written
`exp (-x) x ^ n / n !` and so also at the boundary `λ_k = 0`.

This is the tool that differentiates the interpolation of the Franz-Leone bound (Talagrand,
Section 6.5) in the Poisson parameters.

## Main declarations

* `ProbabilityTheory.hasDerivAt_tsum_prod_poissonWeight`: the series form of the derivative.
* `ProbabilityTheory.hasDerivAt_integral_pi_poissonMeasure`: the derivative of
  `s ↦ ∫ F d(⊗_k Po(a_k + s c_k))`.
* `ProbabilityTheory.hasDerivAt_integral_poissonMeasure`: `d/dλ E F(Po(λ)) = E[F(r + 1) - F(r)]`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 6.5.
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory



/-- The derivative of the Poisson weight `y ↦ exp (-y) y ^ m / m !`. -/
theorem hasDerivAt_exp_neg_mul_pow_div (m : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => exp (-y) * y ^ m / (m)!)
      (exp (-y) * (m * y ^ (m - 1) / (m)! - y ^ m / (m)!)) y := by
  have h1 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have h2 := (h1.mul (hasDerivAt_pow m y)).div_const ((m)! : ℝ)
  convert h2 using 1
  ring

/-- The Poisson weight at `|y| ≤ ρ ≤ r` is dominated by `exp ρ · r ^ m / m !`. -/
theorem abs_exp_neg_mul_pow_div_le {ρ r : ℝ} (hρr : ρ ≤ r) {y : ℝ} (hy : |y| ≤ ρ)
    (m : ℕ) :
    |exp (-y) * y ^ m / (m)!| ≤ exp ρ * (r ^ m / (m)!) := by
  rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, Real.abs_exp]
  have : exp (-y) ≤ exp ρ := Real.exp_le_exp.2 ((neg_le_abs y).trans hy)
  have h2 : |y| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg _) (hy.trans hρr) m
  rw [← mul_div_assoc]
  gcongr

/-- For `0 < ρ < r`, `m ρ ^ (m - 1)` is bounded by a constant multiple of `r ^ m`. -/
theorem exists_mul_pow_le_mul_pow {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    ∃ C : ℝ, ∀ m : ℕ, m * ρ ^ (m - 1) ≤ C * r ^ m := by
  have hr : 0 < r := hρ.trans hρr
  have hq : ρ / r < 1 := (div_lt_one hr).2 hρr
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ / r)
    (by rwa [Real.norm_of_nonneg (by positivity)])
  obtain ⟨B, hB⟩ := hs.tendsto_atTop_zero.bddAbove_range
  have hB0 : 0 ≤ B := by simpa using hB ⟨0, rfl⟩
  refine ⟨B / ρ, fun m => ?_⟩
  have hm := hB ⟨m, rfl⟩
  simp only [pow_one, div_pow] at hm
  rcases m with _ | m
  · simpa using div_nonneg hB0 hρ.le
  · have : (m + 1 : ℝ) * ρ ^ (m + 1) / r ^ (m + 1) ≤ B := by simpa [mul_div_assoc] using hm
    rw [div_le_iff₀ (by positivity), pow_succ] at this
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [this]



section Shift

variable {K : Type*} [DecidableEq K] {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- The range of the shift `n ↦ n + e_k` is the set of counts with `n k ≠ 0`. -/
theorem range_add_single_one (k : K) :
    Set.range (fun n : K → ℕ => n + Pi.single k 1) = {n | n k ≠ 0} := by
  ext n
  constructor
  · rintro ⟨m, rfl⟩
    simp
  · intro hn
    refine ⟨Function.update n k (n k - 1), ?_⟩
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same]
      have : n j ≠ 0 := hn
      omega
    · simp [hj]

/-- The shift `n ↦ n + e_k` is injective. -/
theorem injective_add_single_one (k : K) :
    Function.Injective (fun n : K → ℕ => n + Pi.single k 1) :=
  fun _ _ h => add_right_cancel h

/-- Shifting the index `n ↦ n + e_k` in a sum over `K → ℕ` of a function vanishing
when `n k = 0`. -/
theorem tsum_add_single_one_eq {G : (K → ℕ) → E} (k : K) (hG : ∀ n, n k = 0 → G n = 0) :
    ∑' n, G (n + (Pi.single k 1 : K → ℕ)) = ∑' n, G n :=
  (injective_add_single_one k).tsum_eq (fun n hn => by
    rw [range_add_single_one]
    exact fun h => hn (hG n h))

/-- Summability is preserved by the shift `n ↦ n + e_k`. -/
theorem summable_add_single_one_iff {G : (K → ℕ) → E} (k : K) (hG : ∀ n, n k = 0 → G n = 0) :
    Summable (fun n => G (n + (Pi.single k 1 : K → ℕ))) ↔ Summable G :=
  (injective_add_single_one k).summable_iff (fun n hn => by
    rw [range_add_single_one] at hn
    exact hG n (by simpa using hn))


end Shift

/-- The derivative of the Poisson weight at `|y| ≤ ρ ≤ r` is dominated by a constant multiple
of `exp ρ · r ^ m / m !`. -/
theorem abs_exp_neg_mul_deriv_le {ρ r C y : ℝ} (hρr : ρ ≤ r) (hy : |y| ≤ ρ)
    (hC : ∀ m : ℕ, m * ρ ^ (m - 1) ≤ C * r ^ m) (m : ℕ) :
    |exp (-y) * (m * y ^ (m - 1) / (m)! - y ^ m / (m)!)| ≤
      exp ρ * ((C + 1) * (r ^ m / (m)!)) := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg y).trans hy
  have hexp : |exp (-y)| ≤ exp ρ := by
    rw [Real.abs_exp]; exact Real.exp_le_exp.2 ((neg_le_abs y).trans hy)
  have h1 : |(m : ℝ) * y ^ (m - 1)| ≤ C * r ^ m := by
    rw [abs_mul, abs_pow, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _)
      (Nat.cast_nonneg m)).trans (hC m)
  have h2 : |y ^ m| ≤ r ^ m := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy.trans hρr) m
  have hf : (0 : ℝ) < (m)! := Nat.cast_pos.2 (Nat.factorial_pos m)
  rw [abs_mul, ← sub_div, abs_div, abs_of_pos hf]
  have h3 : |(m : ℝ) * y ^ (m - 1) - y ^ m| ≤ (C + 1) * r ^ m :=
    (abs_sub _ _).trans (by linarith)
  calc |exp (-y)| * (|(m : ℝ) * y ^ (m - 1) - y ^ m| / (m)!)
      ≤ exp ρ * (((C + 1) * r ^ m) / (m)!) := by gcongr
    _ = exp ρ * ((C + 1) * (r ^ m / (m)!)) := by rw [mul_div_assoc]

section Poisson

variable {K : Type*} [Fintype K] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The mass of a count vector under independent Poisson laws is the product of the weights. -/
theorem real_pi_poissonMeasure_singleton (q : K → ℝ≥0) (n : K → ℕ) :
    (Measure.pi fun k => poissonMeasure (q k)).real {n} =
      ∏ k, exp (-q k) * q k ^ n k / (n k)! := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact prod_congr rfl fun k _ => poissonMeasure_real_singleton (q k) (n k)

omit [NormedSpace ℝ E] in
/-- Integrability against independent Poisson laws is summability against the product weights. -/
theorem integrable_pi_poissonMeasure_iff (q : K → ℝ≥0) (F : (K → ℕ) → E) :
    Integrable F (Measure.pi fun k => poissonMeasure (q k)) ↔
      Summable fun n => (∏ k, exp (-q k) * q k ^ n k / (n k)!) * ‖F n‖ := by
  rw [← Measure.sum_smul_dirac (Measure.pi fun k => poissonMeasure (q k)),
    integrable_sum_dirac_iff (fun n => measure_ne_top _ _)]
  refine summable_congr fun n => ?_
  rw [← real_pi_poissonMeasure_singleton, measureReal_def]

/-- The integral against independent Poisson laws is the series against the product weights. -/
theorem integral_pi_poissonMeasure_eq_tsum [FiniteDimensional ℝ E] (q : K → ℝ≥0)
    (F : (K → ℕ) → E) :
    ∫ n, F n ∂Measure.pi (fun k => poissonMeasure (q k)) =
      ∑' n, (∏ k, exp (-q k) * q k ^ n k / (n k)!) • F n := by
  rw [← Measure.sum_smul_dirac (Measure.pi fun k => poissonMeasure (q k)),
    integral_sum_dirac (fun n => measure_ne_top _ _)]
  refine tsum_congr fun n => ?_
  rw [← real_pi_poissonMeasure_singleton, measureReal_def]


variable [DecidableEq K] [CompleteSpace E]


/-- **Series form of the derivative in the Poisson means.** If `F` is summable against the weights
`∏ r_k ^ n_k / n_k !` for rates `r_k` larger than the rates `|a_k + t c_k|` at `t`, then
`s ↦ ∑ₙ (∏ₖ exp (-x_k) x_k ^ n_k / n_k !) • F n`, with `x_k = a_k + s c_k`, is differentiable at
`t` with derivative `∑_k c_k ∑ₙ (∏ weights) • (F (n + e_k) - F n)`. -/
theorem hasDerivAt_tsum_prod_poissonWeight (F : (K → ℕ) → E) (a c r : K → ℝ) (t : ℝ)
    (hr : ∀ k, |a k + t * c k| < r k)
    (hF : Summable fun n : K → ℕ => ‖F n‖ * ∏ k, r k ^ n k / (n k)!) :
    HasDerivAt
      (fun s : ℝ => ∑' n : K → ℕ,
        (∏ k, exp (-(a k + s * c k)) * (a k + s * c k) ^ n k / (n k)!) • F n)
      (∑ k, c k • ∑' n : K → ℕ,
        (∏ j, exp (-(a j + t * c j)) * (a j + t * c j) ^ n j / (n j)!) •
          (F (n + (Pi.single k 1 : K → ℕ)) - F n)) t := by
  have hrpos : ∀ k, 0 < r k := fun k => (abs_nonneg _).trans_lt (hr k)
  set x : K → ℝ → ℝ := fun k s => a k + s * c k with hx
  set ρ : K → ℝ := fun k => (|x k t| + r k) / 2 with hρ
  have hxρ : ∀ k, |x k t| < ρ k := fun k => by have := hr k; simp only [hρ, hx] at *; linarith
  have hρr : ∀ k, ρ k < r k := fun k => by have := hr k; simp only [hρ, hx] at *; linarith
  have hρpos : ∀ k, 0 < ρ k := fun k => (abs_nonneg _).trans_lt (hxρ k)
  choose C hC using fun k => exists_mul_pow_le_mul_pow (hρpos k) (hρr k)
  -- a neighbourhood of `t` on which all the rates stay below `ρ`
  have hev : ∀ᶠ s in nhds t, ∀ k, |x k s| < ρ k := by
    refine Filter.eventually_all.2 fun k => ?_
    have hcont : Continuous fun s : ℝ => |a k + s * c k| := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (hxρ k))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  -- the weights and their derivatives
  set w : ℝ → ℕ → ℝ := fun y m => exp (-y) * y ^ m / (m)! with hw
  set d : ℝ → ℕ → ℝ := fun y m => exp (-y) * (m * y ^ (m - 1) / (m)! - y ^ m / (m)!) with hd
  set Ω : (K → ℕ) → ℝ := fun n => ∏ k, r k ^ n k / (n k)! with hΩ
  set M : ℝ := (∑ k, |c k| * (C k + 1)) * ∏ k, exp (ρ k) with hM
  have hwle : ∀ s ∈ Metric.ball t δ, ∀ k m, |w (x k s) m| ≤ exp (ρ k) * (r k ^ m / (m)!) :=
    fun s hs k m => abs_exp_neg_mul_pow_div_le (hρr k).le (hball s hs k).le m
  have hdle : ∀ s ∈ Metric.ball t δ, ∀ k m,
      |d (x k s) m| ≤ exp (ρ k) * ((C k + 1) * (r k ^ m / (m)!)) :=
    fun s hs k m => abs_exp_neg_mul_deriv_le (hρr k).le (hball s hs k).le (hC k) m
  set D : K → ℝ → (K → ℕ) → ℝ := fun k s n =>
    d (x k s) (n k) * ∏ j ∈ univ.erase k, w (x j s) (n j) with hD
  have hg : ∀ (n : K → ℕ) (s : ℝ), HasDerivAt (fun s => (∏ k, w (x k s) (n k)) • F n)
      ((∑ k, c k * D k s n) • F n) s := fun n s => by
    have hf : ∀ k ∈ (univ : Finset K),
        HasDerivAt (fun s => w (x k s) (n k)) (d (x k s) (n k) * c k) s := fun k _ => by
      have h1 : HasDerivAt (x k) (c k) s := by
        simpa [hx] using ((hasDerivAt_id s).mul_const (c k)).const_add (a k)
      exact (hasDerivAt_exp_neg_mul_pow_div (n k) (x k s)).comp s h1
    have := (HasDerivAt.fun_finsetProd hf).smul_const (F n)
    convert this using 2
    refine sum_congr rfl fun k _ => ?_
    simp only [hD, smul_eq_mul]
    ring
  have hDle : ∀ s ∈ Metric.ball t δ, ∀ k n,
      |D k s n| ≤ (C k + 1) * (∏ j, exp (ρ j)) * Ω n := fun s hs k n => by
    rw [hD]
    simp only
    rw [abs_mul, Finset.abs_prod]
    calc |d (x k s) (n k)| * ∏ j ∈ univ.erase k, |w (x j s) (n j)|
        ≤ (exp (ρ k) * ((C k + 1) * (r k ^ n k / (n k)!))) *
            ∏ j ∈ univ.erase k, (exp (ρ j) * (r j ^ n j / (n j)!)) :=
          mul_le_mul (hdle s hs k _) (prod_le_prod₀ (fun _ _ => abs_nonneg _)
            fun j _ => hwle s hs j _) (prod_nonneg fun _ _ => abs_nonneg _)
            (by have := hdle s hs k (n k); exact (abs_nonneg _).trans this)
      _ = (C k + 1) * (exp (ρ k) * ∏ j ∈ univ.erase k, exp (ρ j)) *
            ((r k ^ n k / (n k)!) * ∏ j ∈ univ.erase k, (r j ^ n j / (n j)!)) := by
          rw [prod_mul_distrib]; ring
      _ = (C k + 1) * (∏ j, exp (ρ j)) * Ω n := by
          rw [mul_prod_erase univ (fun j => exp (ρ j)) (mem_univ k),
            hΩ, mul_prod_erase univ (fun j => r j ^ n j / (n j)!) (mem_univ k)]
  have hWle : ∀ s ∈ Metric.ball t δ, ∀ n, |∏ k, w (x k s) (n k)| ≤ (∏ j, exp (ρ j)) * Ω n :=
    fun s hs n => by
    rw [Finset.abs_prod, hΩ, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hwle s hs j _
  have hFΩ : Summable fun n => ‖F n‖ * Ω n := hF
  have hu : Summable fun n => M * (‖F n‖ * Ω n) := hFΩ.mul_left M
  have hb : ∀ (n : K → ℕ) (s : ℝ), s ∈ Metric.ball t δ →
      ‖(∑ k, c k * D k s n) • F n‖ ≤ M * (‖F n‖ * Ω n) := fun n s hs => by
    rw [norm_smul, Real.norm_eq_abs]
    have h : |∑ k, c k * D k s n| ≤ M * Ω n :=
      calc |∑ k, c k * D k s n| ≤ ∑ k, |c k * D k s n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, |c k| * ((C k + 1) * (∏ j, exp (ρ j)) * Ω n) :=
          sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hDle s hs k n) (abs_nonneg _)
        _ = M * Ω n := by
          rw [hM, sum_mul, sum_mul]
          exact sum_congr rfl fun k _ => by ring
    calc |∑ k, c k * D k s n| * ‖F n‖ ≤ (M * Ω n) * ‖F n‖ :=
          mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = M * (‖F n‖ * Ω n) := by ring
  have htmem : t ∈ Metric.ball t δ := Metric.mem_ball_self hδ
  have hsumW : Summable fun n : K → ℕ => (∏ k, w (x k t) (n k)) • F n :=
    Summable.of_norm_bounded (hFΩ.mul_left (∏ j, exp (ρ j))) fun n => by
      rw [norm_smul, Real.norm_eq_abs]
      calc |∏ k, w (x k t) (n k)| * ‖F n‖ ≤ ((∏ j, exp (ρ j)) * Ω n) * ‖F n‖ :=
            mul_le_mul_of_nonneg_right (hWle t htmem n) (norm_nonneg _)
        _ = (∏ j, exp (ρ j)) * (‖F n‖ * Ω n) := by ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : K → ℕ) (s : ℝ) => (∏ k, w (x k s) (n k)) • F n)
    (g' := fun (n : K → ℕ) (s : ℝ) => (∑ k, c k * D k s n) • F n) hu Metric.isOpen_ball
    (convex_ball t δ).isPreconnected (fun n y _ => hg n y) (fun n y hy => hb n y hy)
    htmem hsumW htmem
  convert hderiv using 1
  have hsumD : ∀ k, Summable fun n : K → ℕ => D k t n • F n := fun k =>
    Summable.of_norm_bounded (hFΩ.mul_left ((C k + 1) * ∏ j, exp (ρ j))) fun n => by
      rw [norm_smul, Real.norm_eq_abs]
      calc |D k t n| * ‖F n‖ ≤ ((C k + 1) * (∏ j, exp (ρ j)) * Ω n) * ‖F n‖ :=
            mul_le_mul_of_nonneg_right (hDle t htmem k n) (norm_nonneg _)
        _ = ((C k + 1) * ∏ j, exp (ρ j)) * (‖F n‖ * Ω n) := by ring
  set A : K → (K → ℕ) → ℝ := fun k n => exp (-(x k t)) * ((n k : ℝ) * x k t ^ (n k - 1) / (n k)!) *
    ∏ j ∈ univ.erase k, w (x j t) (n j) with hA
  have hDA : ∀ k n, D k t n = A k n - ∏ j, w (x j t) (n j) := fun k n => by
    have hprod : ∏ j, w (x j t) (n j) = w (x k t) (n k) * ∏ j ∈ univ.erase k, w (x j t) (n j) :=
      (mul_prod_erase univ (fun j => w (x j t) (n j)) (mem_univ k)).symm
    rw [hprod]
    simp only [hD, hd, hA, hw]
    ring
  have hAsh : ∀ k n, A k (n + (Pi.single k 1 : K → ℕ)) = ∏ j, w (x j t) (n j) := fun k n => by
    have hprod : ∏ j, w (x j t) (n j) = w (x k t) (n k) * ∏ j ∈ univ.erase k, w (x j t) (n j) :=
      (mul_prod_erase univ (fun j => w (x j t) (n j)) (mem_univ k)).symm
    rw [hprod, hA]
    simp only [hw, Pi.add_apply, Pi.single_eq_same, Nat.add_sub_cancel]
    congr 1
    · rw [Nat.factorial_succ]
      push_cast
      field_simp
    · refine prod_congr rfl fun j hj => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hA0 : ∀ k n, n k = 0 → A k n • F n = 0 := fun k n h => by simp [hA, h]
  have hsumA : ∀ k, Summable fun n : K → ℕ => A k n • F n := fun k => by
    refine ((hsumD k).add hsumW).congr fun n => ?_
    simp only [hDA, sub_smul, sub_add_cancel]
  have hshift : ∀ k, ∑' n : K → ℕ, A k n • F n =
      ∑' n : K → ℕ, (∏ j, w (x j t) (n j)) • F (n + (Pi.single k 1 : K → ℕ)) := fun k => by
    have := tsum_add_single_one_eq (G := fun n : K → ℕ => A k n • F n) k (hA0 k)
    simp only [hAsh] at this
    exact this.symm
  have hsumS : ∀ k, Summable fun n : K → ℕ =>
      (∏ j, w (x j t) (n j)) • F (n + (Pi.single k 1 : K → ℕ)) := fun k => by
    have := (summable_add_single_one_iff (G := fun n : K → ℕ => A k n • F n) k (hA0 k)).2
      (hsumA k)
    simpa only [hAsh] using this
  have hsplit : ∀ n : K → ℕ, (∑ k, c k * D k t n) • F n = ∑ k, c k • (D k t n • F n) :=
    fun n => by rw [Finset.sum_smul]; simp only [mul_smul]
  simp_rw [hsplit]
  rw [Summable.tsum_finsetSum fun k _ => (hsumD k).const_smul (c k)]
  refine sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_const_smul _ (hsumD k)]
  congr 1
  simp only [hDA, sub_smul]
  rw [Summable.tsum_sub (hsumA k) hsumW, hshift k, ← Summable.tsum_sub (hsumS k) hsumW]
  simp only [smul_sub]
  rfl


omit [DecidableEq K] [CompleteSpace E] in
/-- The integral against independent Poisson laws with nonnegative real means `x_k` is the series
against the weights `∏ exp (-x_k) x_k ^ n_k / n_k !`. -/
theorem integral_pi_poissonMeasure_toNNReal_eq_tsum [FiniteDimensional ℝ E] (x : K → ℝ)
    (hx : ∀ k, 0 ≤ x k) (F : (K → ℕ) → E) :
    ∫ n, F n ∂Measure.pi (fun k => poissonMeasure (x k).toNNReal) =
      ∑' n, (∏ k, exp (-x k) * x k ^ n k / (n k)!) • F n := by
  rw [integral_pi_poissonMeasure_eq_tsum]
  simp only [Real.coe_toNNReal _ (hx _)]

/-- **Derivative of a Poisson average in the means, series form with nonnegative means.**
For independent Poisson counts with means `x_k(s) = a_k + s c_k`, the average
`s ↦ ∑ₙ (∏ₖ exp (-x_k) x_k ^ n_k / n_k !) • F n` (which is `E F(r)` as long as all means are
nonnegative) is differentiable at every `t` with nonnegative means, with derivative
`∑_k c_k E[F(r + e_k) - F(r)]`, provided `F` is integrable for the Poisson laws with means
`r_k` larger than the means at `t`. In particular the boundary means `x_k = 0` are allowed. -/
theorem hasDerivAt_tsum_pi_poissonMeasure [FiniteDimensional ℝ E] (F : (K → ℕ) → E)
    (a c : K → ℝ) (t : ℝ) (r : K → ℝ≥0) (ha : ∀ k, 0 ≤ a k + t * c k)
    (hr : ∀ k, a k + t * c k < r k)
    (hF : Integrable F (Measure.pi fun k => poissonMeasure (r k))) :
    HasDerivAt
      (fun s : ℝ => ∑' n : K → ℕ,
        (∏ k, exp (-(a k + s * c k)) * (a k + s * c k) ^ n k / (n k)!) • F n)
      (∑ k, c k • ∫ n, (F (n + (Pi.single k 1 : K → ℕ)) - F n)
        ∂Measure.pi fun j => poissonMeasure (a j + t * c j).toNNReal) t := by
  have hsum : Summable fun n : K → ℕ => ‖F n‖ * ∏ k, (r k : ℝ) ^ n k / (n k)! := by
    have := ((integrable_pi_poissonMeasure_iff r F).1 hF).mul_left (∏ k, exp (r k))
    refine this.congr fun n => ?_
    rw [← mul_assoc, ← prod_mul_distrib, mul_comm]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    rw [← mul_div_assoc, ← mul_assoc, ← exp_add]
    simp
  have h := hasDerivAt_tsum_prod_poissonWeight F a c (fun k => (r k : ℝ)) t
    (fun k => by rw [abs_of_nonneg (ha k)]; exact hr k) hsum
  refine h.congr_deriv (sum_congr rfl fun k _ => ?_)
  rw [integral_pi_poissonMeasure_toNNReal_eq_tsum (fun j => a j + t * c j) ha]

/-- **Derivative of a Poisson average in the means.** For independent Poisson counts with means
`a_k + s c_k`, `d/ds E F(r) = ∑_k c_k E[F(r + e_k) - F(r)]` at every `t` where the means are
positive, provided `F` is integrable for the Poisson laws with means `r_k` larger than the means at
`t`. -/
theorem hasDerivAt_integral_pi_poissonMeasure [FiniteDimensional ℝ E] (F : (K → ℕ) → E)
    (a c : K → ℝ) (t : ℝ) (r : K → ℝ≥0) (ha : ∀ k, 0 < a k + t * c k)
    (hr : ∀ k, a k + t * c k < r k)
    (hF : Integrable F (Measure.pi fun k => poissonMeasure (r k))) :
    HasDerivAt
      (fun s : ℝ => ∫ n, F n ∂Measure.pi fun k => poissonMeasure (a k + s * c k).toNNReal)
      (∑ k, c k • ∫ n, (F (n + (Pi.single k 1 : K → ℕ)) - F n)
        ∂Measure.pi fun j => poissonMeasure (a j + t * c j).toNNReal) t := by
  have hpos : ∀ᶠ s in nhds t, ∀ k, 0 < a k + s * c k := by
    refine Filter.eventually_all.2 fun k => ?_
    have hcont : Continuous fun s : ℝ => a k + s * c k := by fun_prop
    exact hcont.continuousAt.eventually (lt_mem_nhds (ha k))
  refine (hasDerivAt_tsum_pi_poissonMeasure F a c t r (fun k => (ha k).le) hr
    hF).congr_of_eventuallyEq ?_
  filter_upwards [hpos] with s hs
  exact integral_pi_poissonMeasure_toNNReal_eq_tsum _ (fun k => (hs k).le) F

end Poisson

/-- **The derivative of a Poisson average in the mean:** `d/dλ E F(Po(λ)) = E[F(r + 1) - F(r)]` for
`λ > 0`, if `F` is integrable for some `Po(r)` with `r > λ`. -/
theorem hasDerivAt_integral_poissonMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (F : ℕ → E) {t : ℝ} (ht : 0 < t) {r : ℝ≥0}
    (htr : t < r) (hF : Integrable F (poissonMeasure r)) :
    HasDerivAt (fun s : ℝ => ∫ n, F n ∂poissonMeasure s.toNNReal)
      (∫ n, (F (n + 1) - F n) ∂poissonMeasure t.toNNReal) t := by
  have key : ∀ (G : ℕ → E) (x : ℝ), ∑' n : Unit → ℕ,
      (∏ k : Unit, exp (-(0 + x * 1)) * (0 + x * 1) ^ n k / (n k)!) • G (n ()) =
        ∑' m : ℕ, (exp (-x) * x ^ m / m !) • G m := fun G x => by
    rw [← (Equiv.funUnique Unit ℕ).symm.tsum_eq]
    simp
  have hsum : Summable fun n : Unit → ℕ => ‖F (n ())‖ *
      ∏ k, (fun _ : Unit => (r : ℝ)) k ^ n k / (n k)! := by
    rw [← (Equiv.funUnique Unit ℕ).symm.summable_iff]
    have := (integrable_poissonMeasure_iff.1 hF).mul_left (exp r)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Fintype.prod_unique]
    change _ = ‖F n‖ * ((r : ℝ) ^ n / n !)
    have h1 : exp (-(r : ℝ)) * exp r = 1 := by rw [← exp_add]; simp
    calc exp (r : ℝ) * (exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! * ‖F n‖)
        = (exp (-(r : ℝ)) * exp r) * (‖F n‖ * ((r : ℝ) ^ n / n !)) := by ring
      _ = _ := by rw [h1, one_mul]
  have h := hasDerivAt_tsum_prod_poissonWeight (K := Unit) (fun n => F (n ())) (fun _ => 0)
    (fun _ => 1) (fun _ => (r : ℝ)) t (fun _ => by simpa [abs_of_pos ht] using htr) hsum
  rw [Fintype.sum_unique, one_smul] at h
  have h2 : ∀ x : ℝ, ∑' n : Unit → ℕ,
      (∏ k : Unit, exp (-(0 + x * 1)) * (0 + x * 1) ^ n k / (n k)!) •
        (F ((n + (Pi.single () 1 : Unit → ℕ)) ()) - F (n ())) =
      ∑' m : ℕ, (exp (-x) * x ^ m / m !) • (F (m + 1) - F m) := fun x => by
    rw [← (Equiv.funUnique Unit ℕ).symm.tsum_eq]
    simp
  have hpos : ∀ᶠ s in nhds t, 0 < s := lt_mem_nhds ht
  have heq : ∀ s : ℝ, 0 < s → ∀ G : ℕ → E, ∫ n, G n ∂poissonMeasure s.toNNReal =
      ∑' m : ℕ, (exp (-s) * s ^ m / m !) • G m := fun s hs G => by
    rw [integral_poissonMeasure]
    simp only [Real.coe_toNNReal _ hs.le]
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hpos] with s hs
    rw [heq s hs F, ← key F s]
  · rw [heq t ht, ← h2 t]

end ProbabilityTheory

