/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.TruncatedNorm
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.PowSum
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Symmetrization
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Concentration of the squared norm and of inner products

Let `G` be a probability measure on a normed space for which

* one Gaussian exponential moment is finite: `∫ exp (κ ‖x‖² / 2) ≤ exp (K B)`, and
* Lipschitz functions concentrate: `∫ (f - ∫ f) ^ (2 k) ≤ 4 (8 k A² / κ) ^ k` for every
  `A`-Lipschitz `f`.

Then `‖x‖²` and, for two independent points, `⟪x, y⟫` concentrate, although neither is a
Lipschitz function: the central moments of order `2 k` are at most `(C k B) ^ k` for `k ≤ B`, with
`C` depending only on `κ` and `K`. For the squared norm, the proof truncates the norm at a radius
of order `√B`. The truncated function is Lipschitz, and the remainder is negligible because of the
exponential moment.

The first hypothesis holds, with `B` of the order of the dimension, for uniformly log-concave
measures, and the second is then Maurey's inequality.

## Main statements

* `ProbabilityTheory.integrable_and_integral_exp_mul_le_of_le`: monotonicity of the exponential
  moments of a nonnegative function.
* `ProbabilityTheory.integral_norm_pow_two_mul_le_of_integral_exp_le`: moments of the norm.
* `ProbabilityTheory.measureReal_le_norm_le_of_integral_exp_le`: tail of the norm.
* `ProbabilityTheory.integral_norm_sq_sub_integral_pow_le`: concentration of `s ‖x‖²`.
* `ProbabilityTheory.integral_inner_sub_integral_pow_le`: concentration of `s ⟪x, y⟫`.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- **Smaller exponential moments.** For `X ≥ 0` almost everywhere and `s ≤ t`, integrability of
`exp (t X)` gives that of `exp (s X)`, and `∫ exp (s X) ≤ ∫ exp (t X)`. -/
theorem integrable_and_integral_exp_mul_le_of_le {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} (hXm : AEMeasurable X μ) (hX : 0 ≤ᵐ[μ] X) {s t : ℝ}
    (hst : s ≤ t) (hexp : Integrable (fun ω => Real.exp (t * X ω)) μ) :
    Integrable (fun ω => Real.exp (s * X ω)) μ ∧
      ∫ ω, Real.exp (s * X ω) ∂μ ≤ ∫ ω, Real.exp (t * X ω) ∂μ := by
  have h : ∀ᵐ ω ∂μ, Real.exp (s * X ω) ≤ Real.exp (t * X ω) := hX.mono fun ω hω =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hst hω)
  have hi : Integrable (fun ω => Real.exp (s * X ω)) μ :=
    hexp.mono' (by fun_prop) (h.mono fun ω hω => by
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  exact ⟨hi, integral_mono_ae hi hexp h⟩

/-- The recombination `2^{2k-1} (4 x^k + (4 y)^k) ≤ (8 x + 16 y)^k` of the truncated part and
the tail. -/
private theorem two_pow_mul_four_mul_pow_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ}
    (hk : k ≠ 0) : (2 : ℝ) ^ (2 * k - 1) * (4 * x ^ k + (4 * y) ^ k) ≤ (8 * x + 16 * y) ^ k := by
  have h8 : (2 : ℝ) ^ (2 * k - 1) * (4 * x ^ k) ≤ (8 * x) ^ k := by
    have h4 : (2 : ℝ) ^ (2 * k - 1) * 4 = 4 ^ k * 2 := by
      have : (2 : ℝ) ^ (2 * k - 1) * 2 = 4 ^ k := by
        rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega, pow_mul]
        norm_num
      linear_combination 2 * this
    have h2 : (2 : ℝ) ≤ 2 ^ k := le_self_pow₀ (by norm_num) hk
    rw [← mul_assoc, h4, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx _)
    calc (4 : ℝ) ^ k * 2 ≤ 4 ^ k * 2 ^ k := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 ^ k := by rw [← mul_pow]; norm_num
  have h16 : (2 : ℝ) ^ (2 * k - 1) * (4 * y) ^ k ≤ (16 * y) ^ k := by
    have h2 : (2 : ℝ) ^ (2 * k - 1) ≤ 4 ^ k := by
      rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
      exact pow_le_pow_right₀ one_le_two (by omega)
    refine (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring
  rw [mul_add]
  exact (add_le_add h8 h16).trans (pow_add_pow_le (by linarith) (by linarith) hk)

section Norm

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {G : Measure E} [IsProbabilityMeasure G] {κ K B : ℝ}

omit [OpensMeasurableSpace E] in
/-- Moments of the norm from one Gaussian exponential moment. -/
theorem integral_norm_pow_two_mul_le_of_integral_exp_le (hκ : 0 < κ) (hK : 0 ≤ K)
    (hexp : Integrable (fun x : E => Real.exp (κ / 2 * ‖x‖ ^ 2)) G)
    (hle : ∫ x, Real.exp (κ / 2 * ‖x‖ ^ 2) ∂G ≤ Real.exp (K * B)) {k : ℕ} (hk : k ≤ 4 * B) :
    Integrable (fun x : E => ‖x‖ ^ (2 * k)) G ∧
      ∫ x, ‖x‖ ^ (2 * k) ∂G ≤ (4 / κ * (4 + K) * B) ^ k := by
  have hB : 0 ≤ B := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hmom := integral_pow_le_of_integral_exp_le
    (ae_of_all G fun x : E => by positivity : 0 ≤ᵐ[G] fun x : E => κ / 2 * ‖x‖ ^ 2) hexp hle k
  have hpow (x : E) : ‖x‖ ^ (2 * k) = (2 / κ) ^ k * (κ / 2 * ‖x‖ ^ 2) ^ k := by
    rw [← mul_pow, pow_mul]
    congr 1
    field_simp
  simp_rw [hpow]
  refine ⟨hmom.1.const_mul _, ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hmom.2 (by positivity)).trans ?_
  have h2 : (k : ℝ) ^ k + (K * B) ^ k ≤ ((4 + K) * B) ^ k := by
    rw [add_mul]
    exact (add_le_add (pow_le_pow_left₀ k.cast_nonneg hk k) le_rfl).trans
      (pow_add_pow_le (by positivity) (by positivity) hk0)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
    (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, ← mul_pow]
  congr 1
  ring

omit [OpensMeasurableSpace E] in
/-- The tail of the norm from one Gaussian exponential moment. -/
theorem measureReal_le_norm_le_of_integral_exp_le (hκ : 0 < κ)
    (hexp : Integrable (fun x : E => Real.exp (κ / 2 * ‖x‖ ^ 2)) G)
    (hle : ∫ x, Real.exp (κ / 2 * ‖x‖ ^ 2) ∂G ≤ Real.exp (K * B)) {a : ℝ} (ha : 0 ≤ a) :
    G.real {x | a ≤ ‖x‖} ≤ Real.exp (K * B - κ / 2 * a ^ 2) := by
  have h2 := (mul_meas_ge_le_integral_of_nonneg (ae_of_all G fun x : E => (Real.exp_pos _).le)
    hexp (Real.exp (κ / 2 * a ^ 2))).trans hle
  have h1 : G.real {x | a ≤ ‖x‖} ≤
      G.real {x | Real.exp (κ / 2 * a ^ 2) ≤ Real.exp (κ / 2 * ‖x‖ ^ 2)} :=
    measureReal_mono fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha hx 2) (by positivity))
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2

/-- The part of `‖x‖²` above the level `a²` has small moments. -/
theorem integral_norm_sq_sub_min_pow_le {R a : ℝ} {k : ℕ} (hk : k ≠ 0) (hR : 0 ≤ R) (hB : 0 < B)
    (ha : 0 ≤ a) (hmom : Integrable (fun x : E => ‖x‖ ^ (2 * (4 * k))) G)
    (hle : ∫ x, ‖x‖ ^ (2 * (4 * k)) ∂G ≤ (R * B) ^ (4 * k))
    (htail : G.real {x | a ≤ ‖x‖} ≤ Real.exp (-(2 * B))) :
    Integrable (fun x : E => (‖x‖ ^ 2 - min ‖x‖ a ^ 2) ^ (2 * k)) G ∧
      ∫ x, (‖x‖ ^ 2 - min ‖x‖ a ^ 2) ^ (2 * k) ∂G ≤ (R ^ 2 * k * B) ^ k := by
  have hSm : MeasurableSet {x : E | a ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have h0 (x : E) : 0 ≤ ‖x‖ ^ 2 - min ‖x‖ a ^ 2 := sub_nonneg.2
    (pow_le_pow_left₀ (le_min (norm_nonneg _) ha) (min_le_left _ _) 2)
  have hpt (x : E) : (‖x‖ ^ 2 - min ‖x‖ a ^ 2) ^ (2 * k) ≤
      {x : E | a ≤ ‖x‖}.indicator (fun x => (‖x‖ ^ 2) ^ (2 * k)) x := by
    by_cases hx : a ≤ ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : E | a ≤ ‖x‖} from hx)]
      exact pow_le_pow_left₀ (h0 x) (sub_le_self _ (sq_nonneg _)) _
    · rw [Set.indicator_of_notMem (show x ∉ {x : E | a ≤ ‖x‖} from hx),
        min_eq_left (le_of_not_ge hx), sub_self, zero_pow (by omega)]
  have eQ (x : E) : ((‖x‖ ^ 2) ^ (2 * k)) ^ 2 = ‖x‖ ^ (2 * (4 * k)) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have hQ : MemLp (fun x : E => (‖x‖ ^ 2) ^ (2 * k)) 2 G :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by simpa only [eQ] using hmom)
  have hQi := (hQ.integrable one_le_two).indicator hSm
  have hi : Integrable (fun x : E => (‖x‖ ^ 2 - min ‖x‖ a ^ 2) ^ (2 * k)) G :=
    hQi.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg (h0 x) _)]
      exact hpt x)
  refine ⟨hi, (integral_mono hi hQi hpt).trans ?_⟩
  rw [integral_indicator hSm]
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_mul_of_integral_sq_le hSm
    (measure_ne_top _ _) hQ (Real.exp_pos (-B)).le (pow_nonneg (mul_nonneg hR hB.le) (2 * k))
    (htail.trans_eq ?_) ?_).trans ((Real.exp_neg_mul_pow_two_mul_le hB (R * B) k).trans_eq ?_))
  · rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · simp only [Real.norm_eq_abs, sq_abs, eQ]
    exact hle.trans_eq (by rw [← pow_mul]; congr 1; ring)
  · congr 1
    field_simp

omit [OpensMeasurableSpace E] in
/-- The tail of the norm above the radius `√(2 (K + 2) B / κ)`. -/
private theorem measureReal_sqrt_le_norm_le (hκ : 0 < κ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hexp : Integrable (fun x : E => Real.exp (κ / 2 * ‖x‖ ^ 2)) G)
    (hle : ∫ x, Real.exp (κ / 2 * ‖x‖ ^ 2) ∂G ≤ Real.exp (K * B)) :
    G.real {x | √(2 * (K + 2) * B / κ) ≤ ‖x‖} ≤ Real.exp (-(2 * B)) := by
  refine (measureReal_le_norm_le_of_integral_exp_le hκ hexp hle (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  field_simp
  ring

/-- **Concentration of the squared norm** under a measure for which Lipschitz functions
concentrate, with a Gaussian exponential moment of the norm. -/
theorem integral_norm_sq_sub_integral_pow_le (hκ : 0 < κ) (hK : 0 ≤ K) {k : ℕ} (hk : k ≤ B)
    (hexp : Integrable (fun x : E => Real.exp (κ / 2 * ‖x‖ ^ 2)) G)
    (hle : ∫ x, Real.exp (κ / 2 * ‖x‖ ^ 2) ∂G ≤ Real.exp (K * B))
    (hlip : ∀ {f : E → ℝ} {A : ℝ}, 0 ≤ A → (∀ x y, |f x - f y| ≤ A * ‖x - y‖) →
      Integrable (fun x => (f x - ∫ y, f y ∂G) ^ (2 * k)) G ∧
        ∫ x, (f x - ∫ y, f y ∂G) ^ (2 * k) ∂G ≤ 4 * (8 * k * A ^ 2 / κ) ^ k) (s : ℝ) :
    Integrable (fun x : E => (s * ‖x‖ ^ 2 - ∫ y, s * ‖y‖ ^ 2 ∂G) ^ (2 * k)) G ∧
      ∫ x, (s * ‖x‖ ^ 2 - ∫ y, s * ‖y‖ ^ 2 ∂G) ^ (2 * k) ∂G ≤
        ((512 * (K + 2) / κ ^ 2 + 16 * (4 / κ * (4 + K)) ^ 2) * k * B * s ^ 2) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hB : 0 < B := by linarith
  set R := 4 / κ * (4 + K) with hR
  have hR0 : 0 ≤ R := by positivity
  set a := √(2 * (K + 2) * B / κ)
  have ha2 : a ^ 2 = 2 * (K + 2) * B / κ := Real.sq_sqrt (by positivity)
  have h4 := integral_norm_pow_two_mul_le_of_integral_exp_le hκ hK hexp hle (k := 4 * k)
    (by push_cast; linarith)
  have hsq : Integrable (fun x : E => ‖x‖ ^ 2) G := by
    simpa using (integral_norm_pow_two_mul_le_of_integral_exp_le hκ hK hexp hle (k := 1)
      (by push_cast; linarith)).1
  obtain ⟨h1, h2⟩ := integral_norm_sq_sub_min_pow_le hk0 hR0 hB (Real.sqrt_nonneg _) h4.1 h4.2
    (measureReal_sqrt_le_norm_le hκ hK hB.le hexp hle)
  obtain ⟨h3, h5⟩ := hlip (f := fun x => min ‖x‖ a ^ 2) (A := 2 * a) (by positivity)
    fun x y => abs_min_norm_sq_sub_le (Real.sqrt_nonneg _) x y
  have hfi : Integrable (fun x : E => min ‖x‖ a ^ 2) G :=
    hsq.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_min (norm_nonneg _) (Real.sqrt_nonneg _)) (min_le_left _ _) 2)
  obtain ⟨h6, h7⟩ := integral_sub_integral_pow_two_mul_le (μ := G) (m := 0) (k := k)
    (f := fun x : E => ‖x‖ ^ 2 - min ‖x‖ a ^ 2) (by fun_prop) (by simpa only [sub_zero] using h1)
  simp only [sub_zero] at h7
  obtain ⟨h8, h9⟩ := integral_add_pow_two_mul_le (by fun_prop) (by fun_prop) h3 h6
  have e (x : E) : (s * ‖x‖ ^ 2 - ∫ y, s * ‖y‖ ^ 2 ∂G) ^ (2 * k) = (s ^ 2) ^ k *
      ((min ‖x‖ a ^ 2 - ∫ y, min ‖y‖ a ^ 2 ∂G) + (‖x‖ ^ 2 - min ‖x‖ a ^ 2 -
        ∫ y, (‖y‖ ^ 2 - min ‖y‖ a ^ 2) ∂G)) ^ (2 * k) := by
    rw [integral_const_mul, integral_sub hsq hfi, ← pow_mul, ← mul_pow]
    congr 1
    ring
  simp only [e]
  refine ⟨h8.const_mul _, ?_⟩
  rw [integral_const_mul, mul_pow _ (s ^ 2), mul_comm]
  refine mul_le_mul_of_nonneg_right (h9.trans ?_) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add h5 (h7.trans (mul_le_mul_of_nonneg_left h2
    (by positivity)))) (by positivity)).trans ?_
  rw [pow_mul (2 : ℝ), ← mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  refine (two_pow_mul_four_mul_pow_add_le (by positivity) (by positivity)
    hk0).trans_eq ?_
  congr 1
  rw [mul_pow, ha2]
  field_simp
  ring

end Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {G : Measure E} [IsProbabilityMeasure G] {κ K B : ℝ}

/-- **Concentration of the inner product of two independent points** under the same
hypotheses. -/
theorem integral_inner_sub_integral_pow_le (hκ : 0 < κ) (hK : 0 ≤ K) {k : ℕ} (hk : k ≤ B)
    (hexp : Integrable (fun x : E => Real.exp (κ / 2 * ‖x‖ ^ 2)) G)
    (hle : ∫ x, Real.exp (κ / 2 * ‖x‖ ^ 2) ∂G ≤ Real.exp (K * B))
    (hlip : ∀ {f : E → ℝ} {A : ℝ}, 0 ≤ A → (∀ x y, |f x - f y| ≤ A * ‖x - y‖) →
      Integrable (fun x => (f x - ∫ y, f y ∂G) ^ (2 * k)) G ∧
        ∫ x, (f x - ∫ y, f y ∂G) ^ (2 * k) ∂G ≤ 4 * (8 * k * A ^ 2 / κ) ^ k) (s : ℝ) :
    Integrable (fun p : E × E =>
        (s * ⟪p.1, p.2⟫ - ∫ q, s * ⟪q.1, q.2⟫ ∂(G.prod G)) ^ (2 * k)) (G.prod G) ∧
      ∫ p, (s * ⟪p.1, p.2⟫ - ∫ q, s * ⟪q.1, q.2⟫ ∂(G.prod G)) ^ (2 * k) ∂(G.prod G) ≤
        (128 * (4 / κ * (4 + K)) / κ * k * B * s ^ 2) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hB : 0 < B := by linarith
  have hmom {j : ℕ} (hj : j ≤ 4 * B) :=
    integral_norm_pow_two_mul_le_of_integral_exp_le hκ hK hexp hle hj
  have hid : Integrable (fun x : E => x) G := by
    refine ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_).integrable one_le_two
    simpa using (hmom (j := 1) (by push_cast; linarith)).1
  obtain ⟨h1, h2⟩ := integral_prod_inner_sub_mean_pow_le G s hk0
    (A := 4 * (8 * k * s ^ 2 / κ) ^ k) (by positivity) (hmom (j := k) (by linarith)).1
    (hmom (j := k) (by linarith)).2 fun a => by
      obtain ⟨h1, h2⟩ := hlip (f := fun x => s * ⟪a, x⟫) (A := |s| * ‖a‖) (by positivity)
        fun x y => by
          rw [← mul_sub, ← inner_sub_right, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg s)
      rw [integral_const_mul, integral_inner hid] at h1 h2
      refine ⟨h1, h2.trans_eq ?_⟩
      have h : 8 * k * (|s| * ‖a‖) ^ 2 / κ = 8 * k * s ^ 2 / κ * ‖a‖ ^ 2 := by
        rw [← sq_abs s]
        ring
      rw [h, mul_pow, pow_mul ‖a‖]
      ring
  refine ⟨h1, h2.trans ?_⟩
  calc (4 : ℝ) ^ k * (4 * (8 * k * s ^ 2 / κ) ^ k * (4 / κ * (4 + K) * B) ^ k)
      ≤ 4 ^ k * (4 ^ k * (8 * k * s ^ 2 / κ) ^ k * (4 / κ * (4 + K) * B) ^ k) := by
        gcongr
        exact le_self_pow₀ (by norm_num) hk0
    _ = _ := by
        simp only [← mul_pow]
        congr 1
        ring

end ProbabilityTheory
