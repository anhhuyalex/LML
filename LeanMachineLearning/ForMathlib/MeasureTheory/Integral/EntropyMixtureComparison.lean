/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulLogHolder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqrtCauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.ParametrizedL2
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The entropy of a mixture of product densities

Observations `y k`, `k ∈ κ`, are independent given a hidden variable `ξ` with the law `μ`, and the
density of `y k` with respect to a finite measure `ν` is `a k · ξ`. The density of all observations
is the mixture `G y = ∫ ∏ k, a k (y k) ξ ∂μ`. This file compares the integrals of `G * log G` for
two families of densities `a` and `b`. If all densities are at most `K`, the difference is at most
a constant times the sum over `k` of the square root of the mean distance of `a k` and `b k` in
`L¹`. The constant depends only on `K` and on the mass of `ν`. So the integral of `G * log G` is
continuous in the densities with an error that grows only linearly with the number of observations.
The law `μ` of the hidden variable can be any finite measure in the last of the main results.

The densities are replaced one at a time. The density of the other observations is not changed by
this, and the conditional density of one observation is at most `K`. So the bound follows from the
Hölder continuity of `x * log x` on `[0, K]`.

## Main results

* `MeasureTheory.abs_integral_mixture_mul_log_sub_le`: one density is replaced.
* `MeasureTheory.abs_integral_mixture_mul_log_sub_le_of_le`: there is only one observation.
* `MeasureTheory.abs_integral_pi_mixture_mul_log_sub_le`: all densities are replaced.
-/

public section

open Real Set

namespace MeasureTheory

variable {Y Z Ξ : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace Ξ]
  {ν : Measure Y} [IsFiniteMeasure ν] {τ : Measure Z} [IsFiniteMeasure τ] {μ : Measure Ξ}
  [IsProbabilityMeasure μ]

/-- A mixture of two bounded densities is measurable and bounded, and it is at most `K` times the
mixture of the second densities. -/
private theorem mixture_properties {a : Y → Ξ → ℝ} {R : Z → Ξ → ℝ} {K K' : ℝ}
    (ham : Measurable (Function.uncurry a)) (hRm : Measurable (Function.uncurry R))
    (ha : ∀ y ξ, a y ξ ∈ Icc 0 K) (hR : ∀ z ξ, R z ξ ∈ Icc 0 K')
    (ha1 : ∀ ξ, ∫ y, a y ξ ∂ν = 1) :
    (Measurable fun p : Y × Z => ∫ ξ, a p.1 ξ * R p.2 ξ ∂μ) ∧
      (∀ y z, 0 ≤ ∫ ξ, a y ξ * R z ξ ∂μ ∧
        ∫ ξ, a y ξ * R z ξ ∂μ ≤ K * ∫ ξ, R z ξ ∂μ) ∧
      ∀ z, ∫ y, ∫ ξ, a y ξ * R z ξ ∂μ ∂ν = ∫ ξ, R z ξ ∂μ := by
  have hi (y : Y) (z : Z) : Integrable (fun ξ => a y ξ * R z ξ) μ :=
    .of_bound (ham.of_uncurry_left.mul hRm.of_uncurry_left).aestronglyMeasurable (K * K')
      (.of_forall fun ξ => by
        rw [norm_mul, norm_of_nonneg (ha y ξ).1, norm_of_nonneg (hR z ξ).1]
        exact mul_le_mul (ha y ξ).2 (hR z ξ).2 (hR z ξ).1 ((ha y ξ).1.trans (ha y ξ).2))
  have hRi (z : Z) : Integrable (R z) μ :=
    .of_bound hRm.of_uncurry_left.aestronglyMeasurable K' (.of_forall fun ξ =>
      (norm_of_nonneg (hR z ξ).1).trans_le (hR z ξ).2)
  refine ⟨((ham.comp (f := fun q : (Y × Z) × Ξ => (q.1.1, q.2)) (by fun_prop)).mul
    (hRm.comp (f := fun q : (Y × Z) × Ξ => (q.1.2, q.2)) (by fun_prop))).integral_prod_right',
    fun y z => ⟨integral_nonneg fun ξ => mul_nonneg (ha y ξ).1 (hR z ξ).1, ?_⟩, fun z => ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hi y z) ((hRi z).const_mul K) fun ξ =>
      mul_le_mul_of_nonneg_right (ha y ξ).2 (hR z ξ).1
  · have h : Integrable (Function.uncurry fun y ξ => a y ξ * R z ξ) (ν.prod μ) :=
      .of_bound (ham.mul (hRm.comp (f := fun q : Y × Ξ => (z, q.2))
        (by fun_prop))).aestronglyMeasurable (K * K') (.of_forall fun q => by
          rw [Function.uncurry_def, norm_mul, norm_of_nonneg (ha _ _).1, norm_of_nonneg (hR _ _).1]
          exact mul_le_mul (ha _ _).2 (hR _ _).2 (hR _ _).1 ((ha q.1 q.2).1.trans (ha _ _).2))
    rw [integral_integral_swap h]
    simp only [integral_mul_const, ha1, one_mul]

/-- The Hölder bound for the difference of two values of `x * log x`, relative to `s`. -/
private theorem abs_mul_log_sub_sub_log_mul_le {K s x y : ℝ} (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hx : x ∈ Icc 0 (K * s)) (hy : y ∈ Icc 0 (K * s)) :
    |x * log x - y * log y - log s * (x - y)| ≤
      (1 + √K * (1 + log K)) * √|x - y| * √s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [mul_zero, Icc_self, mem_singleton_iff] at hx hy
    simp [hx, hy]
  have hxs : x / s ∈ Icc 0 K := ⟨div_nonneg hx.1 hs.le, (div_le_iff₀ hs).2 hx.2⟩
  have hys : y / s ∈ Icc 0 K := ⟨div_nonneg hy.1 hs.le, (div_le_iff₀ hs).2 hy.2⟩
  have h := mul_le_mul_of_nonneg_left (abs_mul_log_sub_mul_log_le hK hxs hys) hs.le
  have h1 {t : ℝ} (ht : 0 ≤ t) : s * (t / s * log (t / s)) = t * log t - log s * t := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    · rw [log_div ht.ne' hs.ne']
      field_simp
  have h5 : s * |x / s * log (x / s) - y / s * log (y / s)| =
      |x * log x - y * log y - log s * (x - y)| := by
    nth_rw 1 [← abs_of_pos hs]
    rw [← abs_mul, mul_sub, h1 hx.1, h1 hy.1]
    congr 1
    ring
  rw [h5, ← sub_div] at h
  rw [abs_div, abs_of_pos hs, sqrt_div (abs_nonneg _)] at h
  have h2 : s * ((1 + √K * (1 + log K)) * (√|x - y| / √s)) =
      (1 + √K * (1 + log K)) * √|x - y| * √s := by
    have h3 := mul_self_sqrt hs.le
    have h4 := (sqrt_pos.2 hs).ne'
    nth_rw 1 [← h3]
    field_simp
  exact h.trans_eq h2

/-- A density on a product space with the marginal `S`, which is at most `K * S`, is integrable, and
so are its products with its own logarithm and with the logarithm of `S`. -/
private theorem integrable_of_le_mul_marginal {A : Y × Z → ℝ} {S : Z → ℝ} {K K' : ℝ} (hK0 : 0 ≤ K)
    (hAm : Measurable A) (hSm : Measurable S) (hA : ∀ y z, 0 ≤ A (y, z) ∧ A (y, z) ≤ K * S z)
    (hS0 : ∀ z, 0 ≤ S z) (hSK : ∀ z, S z ≤ K') :
    Integrable A (ν.prod τ) ∧ Integrable (fun p => A p * log (A p)) (ν.prod τ) ∧
      Integrable (fun p => log (S p.2) * A p) (ν.prod τ) := by
  have hle (p : Y × Z) : A p ≤ K * K' :=
    (hA p.1 p.2).2.trans (mul_le_mul_of_nonneg_left (hSK _) hK0)
  refine ⟨.of_bound hAm.aestronglyMeasurable (K * K') (.of_forall fun p =>
      (norm_of_nonneg (hA p.1 p.2).1).trans_le (hle p)),
    .of_bound (hAm.mul hAm.log).aestronglyMeasurable (1 + (K * K') ^ 2) (.of_forall fun p =>
      (abs_mul_log_le_one_add_sq _).trans (add_le_add_right
        (pow_le_pow_left₀ (hA p.1 p.2).1 (hle p) 2) _)),
    .of_bound ((hSm.comp measurable_snd).log.mul hAm).aestronglyMeasurable
      (K * (1 + K' ^ 2)) (.of_forall fun p => ?_)⟩
  rw [norm_mul, norm_eq_abs, norm_of_nonneg (hA p.1 p.2).1]
  refine (mul_le_mul_of_nonneg_left (hA p.1 p.2).2 (abs_nonneg _)).trans ?_
  have h := (abs_mul_log_le_one_add_sq (S p.2)).trans (add_le_add_right
    (pow_le_pow_left₀ (hS0 p.2) (hSK p.2) 2) 1)
  rw [abs_mul, abs_of_nonneg (hS0 _)] at h
  exact (mul_le_mul_of_nonneg_left h hK0).trans_eq' (by ring)

/-- The comparison of two densities `A` and `B` on a product space with the same marginal `S`. Both
are at most `K * S`. -/
private theorem abs_integral_mul_log_sub_le_of_integral_eq {A B : Y × Z → ℝ} {S : Z → ℝ}
    {K K' D : ℝ} (hK : 1 ≤ K) (hAm : Measurable A) (hBm : Measurable B) (hSm : Measurable S)
    (hA : ∀ y z, 0 ≤ A (y, z) ∧ A (y, z) ≤ K * S z) (hB : ∀ y z, 0 ≤ B (y, z) ∧ B (y, z) ≤ K * S z)
    (hA1 : ∀ z, ∫ y, A (y, z) ∂ν = S z) (hB1 : ∀ z, ∫ y, B (y, z) ∂ν = S z) (hS0 : ∀ z, 0 ≤ S z)
    (hSK : ∀ z, S z ≤ K') (hS1 : ∫ z, S z ∂τ = 1) (hD : ∫ p, |A p - B p| ∂ν.prod τ ≤ D) :
    |∫ p, A p * log (A p) ∂ν.prod τ - ∫ p, B p * log (B p) ∂ν.prod τ| ≤
      (1 + √K * (1 + log K)) * √(ν.real univ) * √D := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hc : 0 ≤ 1 + √K * (1 + log K) := by
    have := log_nonneg hK
    positivity
  obtain ⟨iA, iA', iA''⟩ := integrable_of_le_mul_marginal (ν := ν) (τ := τ) hK0 hAm hSm hA hS0 hSK
  obtain ⟨iB, iB', iB''⟩ := integrable_of_le_mul_marginal (ν := ν) (τ := τ) hK0 hBm hSm hB hS0 hSK
  have h0 {E : Y × Z → ℝ} (hE : Integrable (fun p => log (S p.2) * E p) (ν.prod τ))
      (hE1 : ∀ z, ∫ y, E (y, z) ∂ν = S z) :
      ∫ p, log (S p.2) * E p ∂ν.prod τ = ∫ z, log (S z) * S z ∂τ := by
    rw [integral_prod_symm _ hE]
    simp only [integral_const_mul, hE1]
  have h1 : ∫ p, A p * log (A p) ∂ν.prod τ - ∫ p, B p * log (B p) ∂ν.prod τ =
      ∫ p, (A p * log (A p) - B p * log (B p) - (log (S p.2) * A p - log (S p.2) * B p))
        ∂ν.prod τ := by
    have j1 : Integrable (fun p => A p * log (A p) - B p * log (B p)) (ν.prod τ) :=
      iA'.sub iB'
    have j2 : Integrable (fun p => log (S p.2) * A p - log (S p.2) * B p) (ν.prod τ) :=
      iA''.sub iB''
    rw [integral_sub j1 j2, integral_sub iA' iB', integral_sub iA'' iB'']
    rw [h0 iA'' hA1, h0 iB'' hB1]
    ring
  have iS : Integrable (fun p : Y × Z => S p.2) (ν.prod τ) :=
    .of_bound (hSm.comp measurable_snd).aestronglyMeasurable K' (.of_forall fun p =>
      (norm_of_nonneg (hS0 p.2)).trans_le (hSK p.2))
  have h2 : ∫ p : Y × Z, S p.2 ∂ν.prod τ = ν.real univ := by
    rw [integral_fun_snd, hS1, smul_eq_mul, mul_one]
  have iD : Integrable (fun p => |A p - B p|) (ν.prod τ) := (iA.sub iB).abs
  rw [h1, mul_assoc, ← norm_eq_abs]
  have j0 : Integrable (fun p : Y × Z => √(S p.2) * √|A p - B p|) (ν.prod τ) :=
    (memLp_two_sqrt_of_integrable iS (.of_forall fun p => hS0 p.2)).integrable_mul
      (memLp_two_sqrt_of_integrable iD (.of_forall fun p => abs_nonneg _))
  refine (norm_integral_le_of_norm_le (j0.const_mul (1 + √K * (1 + log K)))
    (.of_forall fun p => ?_)).trans ?_
  · rw [norm_eq_abs, ← mul_sub, mul_comm √(S p.2), ← mul_assoc]
    exact abs_mul_log_sub_sub_log_mul_le hK (hS0 p.2) (hA p.1 p.2) (hB p.1 p.2)
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ((integral_sqrt_mul_sqrt_le_of_integrable iS iD
      (.of_forall fun p => hS0 p.2) (.of_forall fun p => abs_nonneg _)).trans ?_) hc
    rw [h2]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hD) (sqrt_nonneg _)

/-- The distance of two mixtures in `L¹` is at most the mean distance of the densities. -/
private theorem integral_abs_mixture_sub_le {a b : Y → Ξ → ℝ} {R : Z → Ξ → ℝ} {K K' : ℝ}
    (ham : Measurable (Function.uncurry a)) (hbm : Measurable (Function.uncurry b))
    (hRm : Measurable (Function.uncurry R)) (ha : ∀ y ξ, a y ξ ∈ Icc 0 K)
    (hb : ∀ y ξ, b y ξ ∈ Icc 0 K) (hR : ∀ z ξ, R z ξ ∈ Icc 0 K') (hR1 : ∀ ξ, ∫ z, R z ξ ∂τ = 1) :
    ∫ p : Y × Z, |(∫ ξ, a p.1 ξ * R p.2 ξ ∂μ) - ∫ ξ, b p.1 ξ * R p.2 ξ ∂μ| ∂ν.prod τ ≤
      ∫ ξ, ∫ y, |a y ξ - b y ξ| ∂ν ∂μ := by
  have hab (y : Y) (ξ : Ξ) : |a y ξ - b y ξ| ≤ K :=
    abs_sub_le_of_nonneg_of_le (ha y ξ).1 (ha y ξ).2 (hb y ξ).1 (hb y ξ).2
  have hR' : Measurable fun q : (Y × Z) × Ξ => R q.1.2 q.2 :=
    hRm.comp (f := fun q : (Y × Z) × Ξ => (q.1.2, q.2)) (by fun_prop)
  have hi {c : Y → Ξ → ℝ} (hcm : Measurable (Function.uncurry c)) (hc : ∀ y ξ, |c y ξ| ≤ K) :
      Integrable (fun q : (Y × Z) × Ξ => c q.1.1 q.2 * R q.1.2 q.2) ((ν.prod τ).prod μ) :=
    .of_bound ((hcm.comp (f := fun q : (Y × Z) × Ξ => (q.1.1, q.2)) (by fun_prop)).mul
      hR').aestronglyMeasurable (K * K') (.of_forall fun q => by
        rw [norm_mul, norm_of_nonneg (hR _ _).1]
        exact mul_le_mul (hc _ _) (hR _ _).2 (hR _ _).1 ((abs_nonneg _).trans (hc q.1.1 q.2)))
  have hia := hi ham fun y ξ => (abs_of_nonneg (ha y ξ).1).trans_le (ha y ξ).2
  have hib := hi hbm fun y ξ => (abs_of_nonneg (hb y ξ).1).trans_le (hb y ξ).2
  have hid := hi (c := fun y ξ => |a y ξ - b y ξ|) (continuous_abs.measurable.comp (ham.sub hbm))
    fun y ξ => (abs_abs _).trans_le (hab y ξ)
  calc ∫ p : Y × Z, |(∫ ξ, a p.1 ξ * R p.2 ξ ∂μ) - ∫ ξ, b p.1 ξ * R p.2 ξ ∂μ| ∂ν.prod τ
      ≤ ∫ p : Y × Z, ∫ ξ, |a p.1 ξ - b p.1 ξ| * R p.2 ξ ∂μ ∂ν.prod τ := by
        refine integral_mono_ae (hia.integral_prod_left.sub hib.integral_prod_left).abs
          hid.integral_prod_left ?_
        filter_upwards [hia.prod_right_ae, hib.prod_right_ae] with p h1 h2
        rw [← integral_sub h1 h2]
        refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (.of_forall fun ξ => ?_))
        beta_reduce
        rw [← sub_mul, abs_mul, abs_of_nonneg (hR p.2 ξ).1]
    _ = ∫ ξ, ∫ p : Y × Z, |a p.1 ξ - b p.1 ξ| * R p.2 ξ ∂ν.prod τ ∂μ := integral_integral_swap hid
    _ = ∫ ξ, ∫ y, |a y ξ - b y ξ| ∂ν ∂μ := by
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        beta_reduce
        rw [integral_prod_mul (fun y => |a y ξ - b y ξ|) fun z => R z ξ, hR1, mul_one]

/-- **Replacing the density of one observation.** The observations `y` and `z` are independent given
the hidden variable `ξ`. Their densities are `a · ξ ≤ K` and `R · ξ`. If `a` is replaced by another
density `b ≤ K`, then the integral of `G * log G` for the mixture `G` changes by at most a constant
times the square root of the mean distance of `a` and `b` in `L¹`. The bound does not depend on
`R`. -/
theorem abs_integral_mixture_mul_log_sub_le {a b : Y → Ξ → ℝ} {R : Z → Ξ → ℝ} {K K' : ℝ}
    (hK : 1 ≤ K) (ham : Measurable (Function.uncurry a)) (hbm : Measurable (Function.uncurry b))
    (hRm : Measurable (Function.uncurry R)) (ha : ∀ y ξ, a y ξ ∈ Icc 0 K)
    (hb : ∀ y ξ, b y ξ ∈ Icc 0 K) (hR : ∀ z ξ, R z ξ ∈ Icc 0 K') (ha1 : ∀ ξ, ∫ y, a y ξ ∂ν = 1)
    (hb1 : ∀ ξ, ∫ y, b y ξ ∂ν = 1) (hR1 : ∀ ξ, ∫ z, R z ξ ∂τ = 1) :
    |∫ p : Y × Z, (∫ ξ, a p.1 ξ * R p.2 ξ ∂μ) * log (∫ ξ, a p.1 ξ * R p.2 ξ ∂μ) ∂ν.prod τ -
        ∫ p : Y × Z, (∫ ξ, b p.1 ξ * R p.2 ξ ∂μ) * log (∫ ξ, b p.1 ξ * R p.2 ξ ∂μ) ∂ν.prod τ| ≤
      (1 + √K * (1 + log K)) * √(ν.real univ) * √(∫ ξ, ∫ y, |a y ξ - b y ξ| ∂ν ∂μ) := by
  obtain ⟨hAm, hA, hA1⟩ := mixture_properties (ν := ν) (μ := μ) ham hRm ha hR ha1
  obtain ⟨hBm, hB, hB1⟩ := mixture_properties (ν := ν) (μ := μ) hbm hRm hb hR hb1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hSm : Measurable fun z => ∫ ξ, R z ξ ∂μ := hRm.integral_prod_right'
  have hS0 (z : Z) : 0 ≤ ∫ ξ, R z ξ ∂μ := integral_nonneg fun ξ => (hR z ξ).1
  have hSK (z : Z) : ∫ ξ, R z ξ ∂μ ≤ K' := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := R z) (C := K')
      (.of_forall fun ξ => (norm_of_nonneg (hR z ξ).1).trans_le (hR z ξ).2)
    rw [probReal_univ, mul_one] at h
    exact (le_abs_self _).trans h
  have hRi : Integrable (Function.uncurry R) (τ.prod μ) :=
    .of_bound hRm.aestronglyMeasurable K' (.of_forall fun q =>
      (norm_of_nonneg (hR q.1 q.2).1).trans_le (hR q.1 q.2).2)
  have hS1 : ∫ z, ∫ ξ, R z ξ ∂μ ∂τ = 1 := by
    rw [integral_integral_swap hRi]
    simp [hR1]
  exact abs_integral_mul_log_sub_le_of_integral_eq hK hAm hBm hSm hA hB hA1 hB1 hS0 hSK hS1
    (integral_abs_mixture_sub_le ham hbm hRm ha hb hR hR1)

/-- **The entropy of a mixture of bounded densities is continuous in the densities.** This is
`MeasureTheory.abs_integral_mixture_mul_log_sub_le` without other observations. -/
theorem abs_integral_mixture_mul_log_sub_le_of_le {a b : Y → Ξ → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (ham : Measurable (Function.uncurry a)) (hbm : Measurable (Function.uncurry b))
    (ha : ∀ y ξ, a y ξ ∈ Icc 0 K) (hb : ∀ y ξ, b y ξ ∈ Icc 0 K) (ha1 : ∀ ξ, ∫ y, a y ξ ∂ν = 1)
    (hb1 : ∀ ξ, ∫ y, b y ξ ∂ν = 1) :
    |∫ y, (∫ ξ, a y ξ ∂μ) * log (∫ ξ, a y ξ ∂μ) ∂ν -
        ∫ y, (∫ ξ, b y ξ ∂μ) * log (∫ ξ, b y ξ ∂μ) ∂ν| ≤
      (1 + √K * (1 + log K)) * √(ν.real univ) * √(∫ ξ, ∫ y, |a y ξ - b y ξ| ∂ν ∂μ) := by
  have h := abs_integral_mixture_mul_log_sub_le (τ := Measure.dirac ()) (μ := μ)
    (R := fun _ _ => 1) (K' := 1) hK ham hbm measurable_const ha hb (fun _ _ => by simp) ha1 hb1
    (fun _ => by simp)
  simp only [mul_one] at h
  rwa [integral_fun_fst (fun y => (∫ ξ, a y ξ ∂μ) * log (∫ ξ, a y ξ ∂μ)),
    integral_fun_fst (fun y => (∫ ξ, b y ξ ∂μ) * log (∫ ξ, b y ξ ∂μ)), probReal_univ, one_smul,
    one_smul] at h

variable {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ k, MeasurableSpace (E k)]
  {ρ : ∀ k, Measure (E k)} [∀ k, IsFiniteMeasure (ρ k)]

/-- **Replacing one of the densities in a mixture of product densities.** -/
private theorem abs_integral_pi_mixture_update_le [DecidableEq κ] {a : ∀ k, E k → Ξ → ℝ}
    {i : κ} {b : E i → Ξ → ℝ} {K : ℝ} (hK : 1 ≤ K) (ham : ∀ k, Measurable (Function.uncurry (a k)))
    (hbm : Measurable (Function.uncurry b)) (ha : ∀ k y ξ, a k y ξ ∈ Icc 0 K)
    (hb : ∀ y ξ, b y ξ ∈ Icc 0 K) (ha1 : ∀ k ξ, ∫ y, a k y ξ ∂ρ k = 1)
    (hb1 : ∀ ξ, ∫ y, b y ξ ∂ρ i = 1) :
    |∫ y : (∀ k, E k), (∫ ξ, ∏ k, a k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, a k (y k) ξ ∂μ)
          ∂Measure.pi ρ -
        ∫ y : (∀ k, E k), (∫ ξ, ∏ k, Function.update a i b k (y k) ξ ∂μ) *
          log (∫ ξ, ∏ k, Function.update a i b k (y k) ξ ∂μ) ∂Measure.pi ρ| ≤
      (1 + √K * (1 + log K)) * √((ρ i).real univ) * √(∫ ξ, ∫ y, |a i y ξ - b y ξ| ∂ρ i ∂μ) := by
  have hT := TauCeti.measurePreserving_piSplitAt ρ i
  have key (c : E i → Ξ → ℝ) : ∫ y : (∀ k, E k), (∫ ξ, ∏ k, Function.update a i c k (y k) ξ ∂μ) *
        log (∫ ξ, ∏ k, Function.update a i c k (y k) ξ ∂μ) ∂Measure.pi ρ =
      ∫ p : E i × (∀ k : {k // k ≠ i}, E k), (∫ ξ, c p.1 ξ * ∏ k : {k // k ≠ i}, a k (p.2 k) ξ ∂μ) *
        log (∫ ξ, c p.1 ξ * ∏ k : {k // k ≠ i}, a k (p.2 k) ξ ∂μ)
          ∂(ρ i).prod (Measure.pi fun k : {k // k ≠ i} => ρ k) := by
    rw [← hT.integral_comp']
    refine integral_congr_ae (.of_forall fun y => ?_)
    have h (ξ : Ξ) : ∏ k, Function.update a i c k (y k) ξ =
        c (y i) ξ * ∏ k : {k // k ≠ i}, a k (y k) ξ := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun k _ => by rw [Function.update_of_ne k.property])
    simp only [h, MeasurableEquiv.piSplitAt_apply]
  have h1 := key (a i)
  rw [Function.update_eq_self] at h1
  rw [h1, key b]
  clear h1 key hT
  have hRm : Measurable (Function.uncurry fun (z : ∀ k : {k // k ≠ i}, E k) ξ =>
      ∏ k : {k // k ≠ i}, a k (z k) ξ) := by
    refine Finset.measurable_fun_prod _ fun k _ => ?_
    have h : Measurable fun w : (∀ k : {k // k ≠ i}, E k) × Ξ => (w.1 k, w.2) := by fun_prop
    exact (ham k).comp h
  have hR (z : ∀ k : {k // k ≠ i}, E k) (ξ : Ξ) :
      ∏ k : {k // k ≠ i}, a k (z k) ξ ∈ Icc 0 (K ^ Fintype.card {k // k ≠ i}) :=
    ⟨Finset.prod_nonneg fun k _ => (ha _ _ _).1, (Finset.prod_le_prod₀
      (fun k _ => (ha _ _ _).1) fun k _ => (ha _ _ _).2).trans_eq (by simp)⟩
  have hR1 (ξ : Ξ) : ∫ z : (∀ k : {k // k ≠ i}, E k), ∏ k : {k // k ≠ i}, a k (z k) ξ
      ∂Measure.pi (fun k : {k // k ≠ i} => ρ k) = 1 := by
    rw [integral_fintype_prod_eq_prod (fun (k : {k // k ≠ i}) y => a k y ξ)]
    simp [ha1]
  exact abs_integral_mixture_mul_log_sub_le hK (ham i) hbm hRm (ha i) hb hR (ha1 i) hb1 hR1

/-- The comparison of two mixtures of product densities if the hidden variable has a probability
law. -/
private theorem abs_integral_pi_mixture_mul_log_sub_le_of_prob {a b : ∀ k, E k → Ξ → ℝ} {K : ℝ}
    (hK : 1 ≤ K)
    (ham : ∀ k, Measurable (Function.uncurry (a k)))
    (hbm : ∀ k, Measurable (Function.uncurry (b k))) (ha : ∀ k y ξ, a k y ξ ∈ Icc 0 K)
    (hb : ∀ k y ξ, b k y ξ ∈ Icc 0 K) (ha1 : ∀ k ξ, ∫ y, a k y ξ ∂ρ k = 1)
    (hb1 : ∀ k ξ, ∫ y, b k y ξ ∂ρ k = 1) :
    |∫ y : (∀ k, E k), (∫ ξ, ∏ k, a k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, a k (y k) ξ ∂μ)
          ∂Measure.pi ρ -
        ∫ y : (∀ k, E k), (∫ ξ, ∏ k, b k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, b k (y k) ξ ∂μ)
          ∂Measure.pi ρ| ≤
      (1 + √K * (1 + log K)) *
        ∑ k, √((ρ k).real univ) * √(∫ ξ, ∫ y, |a k y ξ - b k y ξ| ∂ρ k ∂μ) := by
  classical
  obtain ⟨H, hH⟩ : ∃ H : (∀ k, E k → Ξ → ℝ) → ℝ, ∀ c, ∫ y : (∀ k, E k), (∫ ξ, ∏ k, c k (y k) ξ ∂μ) *
      log (∫ ξ, ∏ k, c k (y k) ξ ∂μ) ∂Measure.pi ρ = H c := ⟨_, fun _ => rfl⟩
  have key (s : Finset κ) : |H a - H (s.piecewise b a)| ≤ (1 + √K * (1 + log K)) *
      ∑ k ∈ s, √((ρ k).real univ) * √(∫ ξ, ∫ y, |a k y ξ - b k y ξ| ∂ρ k ∂μ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hP (P : ∀ k, (E k → Ξ → ℝ) → Prop) (h1 : ∀ k, P k (a k)) (h2 : ∀ k, P k (b k))
          (k : κ) : P k (s.piecewise b a k) := by
        by_cases hk : k ∈ s
        · simpa only [Finset.piecewise_eq_of_mem _ _ _ hk] using h2 k
        · simpa only [Finset.piecewise_eq_of_notMem _ _ _ hk] using h1 k
      have h := abs_integral_pi_mixture_update_le (ρ := ρ) (μ := μ) hK
        (hP (fun _ c => Measurable (Function.uncurry c)) ham hbm) (hbm i)
        (hP (fun _ c => ∀ y ξ, c y ξ ∈ Icc 0 K) ha hb) (hb i)
        (hP (fun k c => ∀ ξ, ∫ y, c y ξ ∂ρ k = 1) ha1 hb1) (hb1 i)
      rw [hH, hH, ← Finset.piecewise_insert, Finset.piecewise_eq_of_notMem _ _ _ hi] at h
      rw [Finset.sum_insert hi, mul_add, add_comm, ← mul_assoc]
      exact (abs_sub_le _ _ _).trans (add_le_add ih h)
  simpa only [hH, Finset.piecewise_univ] using key Finset.univ

omit [IsProbabilityMeasure μ] in
/-- The mixture of product densities is measurable and bounded, and its integral is the mass of the
law of the hidden variable. -/
private theorem pi_mixture_properties [IsFiniteMeasure μ]
    {a : ∀ k, E k → Ξ → ℝ} {K : ℝ} (ham : ∀ k, Measurable (Function.uncurry (a k)))
    (ha : ∀ k y ξ, a k y ξ ∈ Icc 0 K) (ha1 : ∀ k ξ, ∫ y, a k y ξ ∂ρ k = 1) :
    (Measurable fun y : (∀ k, E k) => ∫ ξ, ∏ k, a k (y k) ξ ∂μ) ∧
      (∀ y : (∀ k, E k), |∫ ξ, ∏ k, a k (y k) ξ ∂μ| ≤ K ^ Fintype.card κ * μ.real univ) ∧
      ∫ y : (∀ k, E k), ∫ ξ, ∏ k, a k (y k) ξ ∂μ ∂Measure.pi ρ = μ.real univ := by
  have hm : Measurable fun q : (∀ k, E k) × Ξ => ∏ k, a k (q.1 k) q.2 :=
    Finset.measurable_fun_prod _ fun k _ =>
      (ham k).comp (f := fun q : (∀ k, E k) × Ξ => (q.1 k, q.2)) (by fun_prop)
  have hb (y : ∀ k, E k) (ξ : Ξ) : ‖∏ k, a k (y k) ξ‖ ≤ K ^ Fintype.card κ := by
    rw [norm_of_nonneg (Finset.prod_nonneg fun k _ => (ha _ _ _).1)]
    exact (Finset.prod_le_prod₀ (fun k _ => (ha _ _ _).1) fun k _ => (ha _ _ _).2).trans_eq
      (by simp)
  refine ⟨hm.integral_prod_right', fun y => norm_integral_le_of_norm_le_const
    (.of_forall (hb y)), ?_⟩
  rw [integral_integral_swap (.of_bound hm.aestronglyMeasurable _ (.of_forall fun q => hb _ _))]
  have h (ξ : Ξ) : ∫ y : (∀ k, E k), ∏ k, a k (y k) ξ ∂Measure.pi ρ = 1 := by
    rw [integral_fintype_prod_eq_prod fun k y => a k y ξ]
    simp [ha1]
  simp [h]

omit [IsProbabilityMeasure μ] in
/-- **The entropy of a mixture of product densities is continuous in the densities.** Given the
hidden variable `ξ`, the observations `y k` are independent with densities `a k · ξ ≤ K`. If these
are replaced by densities `b k · ξ ≤ K`, then the integral of `G * log G` for the mixture `G`
changes by at most a constant times the sum over `k` of the square roots of the mean distances of
`a k` and `b k` in `L¹`. The observations can have values in different spaces `E k`, and `ρ k` is
the reference measure on `E k`. The law `μ` of the hidden variable is a finite measure, for example
a probability measure with a weight; the bound contains the square root of its mass. -/
theorem abs_integral_pi_mixture_mul_log_sub_le [IsFiniteMeasure μ] {a b : ∀ k, E k → Ξ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (ham : ∀ k, Measurable (Function.uncurry (a k)))
    (hbm : ∀ k, Measurable (Function.uncurry (b k))) (ha : ∀ k y ξ, a k y ξ ∈ Icc 0 K)
    (hb : ∀ k y ξ, b k y ξ ∈ Icc 0 K) (ha1 : ∀ k ξ, ∫ y, a k y ξ ∂ρ k = 1)
    (hb1 : ∀ k ξ, ∫ y, b k y ξ ∂ρ k = 1) :
    |∫ y : (∀ k, E k), (∫ ξ, ∏ k, a k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, a k (y k) ξ ∂μ)
          ∂Measure.pi ρ -
        ∫ y : (∀ k, E k), (∫ ξ, ∏ k, b k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, b k (y k) ξ ∂μ)
          ∂Measure.pi ρ| ≤
      (1 + √K * (1 + log K)) * ∑ k, √((ρ k).real univ) *
        (√(μ.real univ) * √(∫ ξ, ∫ y, |a k y ξ - b k y ξ| ∂ρ k ∂μ)) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have hs : 0 < μ.real univ := measureReal_univ_pos
  obtain ⟨s, hs0, hsμ⟩ : ∃ s : ℝ, 0 < s ∧ μ.real univ = s := ⟨_, hs, rfl⟩
  have hP : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := isProbabilityMeasureSMul
  obtain ⟨P, hPμ⟩ : ∃ P, P = (μ univ)⁻¹ • μ := ⟨_, rfl⟩
  rw [← hPμ] at hP
  have hint (F : Ξ → ℝ) : ∫ ξ, F ξ ∂μ = s * ∫ ξ, F ξ ∂P := by
    rw [hPμ, ← hsμ]
    exact (measure_smul_average μ F).symm
  have key {c : ∀ k, E k → Ξ → ℝ} (hcm : ∀ k, Measurable (Function.uncurry (c k)))
      (hc : ∀ k y ξ, c k y ξ ∈ Icc 0 K) (hc1 : ∀ k ξ, ∫ y, c k y ξ ∂ρ k = 1) :
      ∫ y : (∀ k, E k), (∫ ξ, ∏ k, c k (y k) ξ ∂μ) * log (∫ ξ, ∏ k, c k (y k) ξ ∂μ)
          ∂Measure.pi ρ = s * ∫ y : (∀ k, E k), (∫ ξ, ∏ k, c k (y k) ξ ∂P) *
            log (∫ ξ, ∏ k, c k (y k) ξ ∂P) ∂Measure.pi ρ + s * log s := by
    obtain ⟨hm, hle, h1⟩ := pi_mixture_properties (μ := P) hcm hc hc1
    have i1 : Integrable (fun y : (∀ k, E k) => ∫ ξ, ∏ k, c k (y k) ξ ∂P) (Measure.pi ρ) :=
      .of_bound hm.aestronglyMeasurable _ (.of_forall hle)
    have i2 : Integrable (fun y : (∀ k, E k) => (∫ ξ, ∏ k, c k (y k) ξ ∂P) *
        log (∫ ξ, ∏ k, c k (y k) ξ ∂P)) (Measure.pi ρ) :=
      .of_bound (hm.mul hm.log).aestronglyMeasurable _ (.of_forall fun y =>
        (abs_mul_log_le_one_add_sq _).trans (add_le_add_right (sq_le_sq' (abs_le.1 (hle y)).1
          (abs_le.1 (hle y)).2) 1))
    simp only [hint, mul_log_mul]
    rw [integral_add (i2.const_mul s) (i1.const_mul _)]
    simp only [integral_const_mul, h1, probReal_univ, mul_one]
  have h := mul_le_mul_of_nonneg_left (abs_integral_pi_mixture_mul_log_sub_le_of_prob
    (ρ := ρ) (μ := P) hK ham hbm ha hb ha1 hb1) hs0.le
  rw [key ham ha ha1, key hbm hb hb1, add_sub_add_right_eq_sub]
  rw [← mul_sub, abs_mul, abs_of_pos hs0]
  refine h.trans_eq ?_
  rw [mul_left_comm, Finset.mul_sum, hsμ]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [hint, sqrt_mul hs0.le, ← mul_assoc √s]
  rw [mul_self_sqrt hs0.le, mul_left_comm]

end MeasureTheory
