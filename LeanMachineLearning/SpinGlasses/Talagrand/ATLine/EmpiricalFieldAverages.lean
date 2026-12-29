/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.BoundaryApproximation
public import TauCeti.Statistics.Samples.Concentration
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Averages over a random sample of the external fields

Let `ν` be the law of the external field at one site, and let `w` be the size of an independent
Gaussian field. The hypotheses of the de Almeida–Thouless condition for fields `η i` at the sites
are about the averages over the sites of three functions of the field:

* `𝔼 tanh² (w Z + η)`, the overlap of independent spins;
* `𝔼 (1 - tanh² (w Z + η))²`, the de Almeida–Thouless number;
* `(𝔼 tanh (w Z + η))²`, the square of the magnetization.

These functions have values in `[0, 1]`. So for independent fields with the law `ν` the averages are
close to their means up to an exponentially small probability, and no moment of `ν` is needed. If
the averages are close to values that satisfy the strict condition, then they satisfy it themselves,
with uniform constants.

## Main results

* `SpinGlasses.integral_sq_integral_tanh_pos`: the mean square of the magnetization is positive if
  `ν` is not the point mass at `0`.
* `SpinGlasses.measureReal_site_averages_ge_le`: the exponential bound for the three averages.
* `SpinGlasses.exists_pos_forall_abs_sub_le_almeidaThouless`: the strict condition is stable, with
  uniform constants.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

/-! ### The law of one field -/

section Law

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} {C : ℝ}

/-- The mean over the field and the Gaussian variable, as an iterated integral. -/
theorem integral_comp_mul_add_prod_eq (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (w : ℝ) :
    ∫ p : ℝ × ℝ, f (w * p.2 + p.1) ∂(ν.prod (gaussianReal 0 1)) =
      ∫ y, ∫ z, f (w * z + y) ∂gaussianReal 0 1 ∂ν :=
  integral_prod (fun p : ℝ × ℝ => f (w * p.2 + p.1))
    (.of_bound (hf.comp (by fun_prop)).aestronglyMeasurable C (.of_forall fun _ => hC _))

/-- The square of the magnetization `𝔼 tanh (w Z + y)` is in `[0, 1]`. -/
theorem sq_integral_tanh_mem_Icc (w y : ℝ) :
    (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2 ∈ Icc (0 : ℝ) 1 := by
  have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
    (f := fun z => Real.tanh (w * z + y)) (C := 1) (.of_forall fun z => (Real.abs_tanh_lt_one _).le)
  rw [probReal_univ, mul_one] at this
  exact ⟨sq_nonneg _, sq_abs (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ▸
    pow_le_one₀ (abs_nonneg _) this⟩

/-- The square of the magnetization is an integrable function of the field. -/
theorem integrable_sq_integral_tanh (w : ℝ) :
    Integrable (fun y => (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2) ν :=
  .of_bound ((integrable_integral_comp_of_bound (F := Real.tanh)
    (Measurable.stronglyMeasurable (by fun_prop)) (fun x => (Real.abs_tanh_lt_one x).le)
    (g := fun y z => w * z + y) (by fun_prop)).aestronglyMeasurable.pow 2) 1 (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_integral_tanh_mem_Icc w y).2)

/-- **The mean square of the magnetization is positive** if the law of the field is not the point
mass at `0`. -/
theorem integral_sq_integral_tanh_pos (hν : ¬ ∀ᵐ y ∂ν, y = 0) (w : ℝ) :
    0 < ∫ y, (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2 ∂ν := by
  refine (integral_nonneg fun y => sq_nonneg _).lt_of_ne' fun h => hν ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)
    (integrable_sq_integral_tanh w)).1 h] with y hy
  by_contra hy0
  exact integral_tanh_ne_zero hy0 w (pow_eq_zero_iff two_ne_zero |>.1 hy)

/-- **The three averages over the sites are close to their means** up to an exponentially small
probability, for independent fields with the law `ν`. This is Hoeffding's inequality for three
functions with values in `[0, 1]`. -/
theorem measureReal_site_averages_ge_le (w : ℝ) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin N => ν).real {η |
      s ≤ |(N : ℝ)⁻¹ * ∑ i, ∫ z, Real.tanh (w * z + η i) ^ 2 ∂gaussianReal 0 1 -
        ∫ y, ∫ z, Real.tanh (w * z + y) ^ 2 ∂gaussianReal 0 1 ∂ν| ∨
      s ≤ |(N : ℝ)⁻¹ * ∑ i, ∫ z, (1 - Real.tanh (w * z + η i) ^ 2) ^ 2 ∂gaussianReal 0 1 -
        ∫ y, ∫ z, (1 - Real.tanh (w * z + y) ^ 2) ^ 2 ∂gaussianReal 0 1 ∂ν| ∨
      s ≤ |(N : ℝ)⁻¹ * ∑ i, (∫ z, Real.tanh (w * z + η i) ∂gaussianReal 0 1) ^ 2 -
        ∫ y, (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2 ∂ν|} ≤
      6 * Real.exp (-(2 * N * s ^ 2)) := by
  have h1 {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) (hf : ∀ x, |f x| ≤ 1) (y : ℝ) :
      ∫ z, f (w * z + y) ∂gaussianReal 0 1 ∈ Icc (0 : ℝ) 1 := by
    have := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun z => f (w * z + y)) (C := 1) (.of_forall fun z => hf _)
    rw [probReal_univ, mul_one] at this
    exact ⟨integral_nonneg fun _ => h0 _, (le_abs_self _).trans this⟩
  have key := TauCeti.measureReal_exists_abs_empiricalMean_sub_integral_ge_le (P := ν) (n := N)
    (g := ![fun y => ∫ z, Real.tanh (w * z + y) ^ 2 ∂gaussianReal 0 1,
      fun y => ∫ z, (1 - Real.tanh (w * z + y) ^ 2) ^ 2 ∂gaussianReal 0 1,
      fun y => (∫ z, Real.tanh (w * z + y) ∂gaussianReal 0 1) ^ 2])
    (Fin.forall_fin_succ.2 ⟨(integrable_integral_comp_of_bound (F := fun x => Real.tanh x ^ 2)
        (Measurable.stronglyMeasurable (by fun_prop)) Real.abs_tanh_sq_le_one
        (g := fun y z => w * z + y) (by fun_prop)).aemeasurable,
      Fin.forall_fin_two.2 ⟨(integrable_integral_comp_of_bound
        (F := fun x => (1 - Real.tanh x ^ 2) ^ 2) (Measurable.stronglyMeasurable (by fun_prop))
          Real.abs_one_sub_tanh_sq_sq_le (g := fun y z => w * z + y) (by fun_prop)).aemeasurable,
        (integrable_sq_integral_tanh w).aemeasurable⟩⟩)
    (Fin.forall_fin_succ.2 ⟨.of_forall (h1 (f := fun x => Real.tanh x ^ 2) (fun _ => sq_nonneg _)
        Real.abs_tanh_sq_le_one),
      Fin.forall_fin_two.2 ⟨.of_forall (h1 (f := fun x => (1 - Real.tanh x ^ 2) ^ 2)
        (fun _ => sq_nonneg _) Real.abs_one_sub_tanh_sq_sq_le),
        .of_forall (sq_integral_tanh_mem_Icc w)⟩⟩) hs
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, TauCeti.empiricalMean_def,
    div_eq_inv_mul, Fintype.card_fin] at key
  refine key.trans_eq ?_
  norm_num

/-- A solution `q` of the fixed point equation is positive if the law of the field is not the point
mass at `0`. -/
theorem fixedPoint_pos_of_not_ae_eq_zero {β q : ℝ} (hν : ¬ ∀ᵐ y ∂ν, y = 0)
    (hfix : ∫ p : ℝ × ℝ, Real.tanh (β * √q * p.2 + p.1) ^ 2 ∂(ν.prod (gaussianReal 0 1)) = q) :
    0 < q := by
  refine (hfix ▸ integral_nonneg fun _ => sq_nonneg _ : 0 ≤ q).lt_of_ne' fun h => hν ?_
  subst h
  simp only [Real.sqrt_zero, mul_zero, zero_mul, zero_add] at hfix
  rw [integral_fun_fst (fun y => Real.tanh y ^ 2), probReal_univ, one_smul] at hfix
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)
    (integrable_tanh_sq _ (by fun_prop))).1 hfix] with y hy
  exact Real.tanh_strictMono.injective ((pow_eq_zero_iff two_ne_zero |>.1 hy).trans
    Real.tanh_zero.symm)

end Law

/-! ### Stability of the condition -/

variable {w q : ℝ}

/-- The change of the squared inverse temperature `c / q` when the overlap changes from `q` to
`x ≥ q / 2`. -/
theorem abs_div_sub_div_le_mul_abs_sub {c x : ℝ} (hc : 0 ≤ c) (hq : 0 < q) (hx : q / 2 ≤ x) :
    |c / q - c / x| ≤ c * (2 / q ^ 2 * |x - q|) := by
  have hx0 : 0 < x := (half_pos hq).trans_le hx
  have e : c / q - c / x = c * ((x - q) / (q * x)) := by field_simp
  rw [e, abs_mul, abs_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [abs_div, abs_of_pos (mul_pos hq hx0), div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * |x - q| * q)
  linarith

/-- **The strict de Almeida–Thouless condition is stable.** Let `w² a < q` and `m > 0`. If `x`, `y`,
`v` are close to `q`, `a`, `m`, then `w² ≤ K x`, `x ≥ q / 2`, `w² y ≤ (1 - δ) x` and `v ≥ m / 2`,
with constants `K` and `δ > 0` that do not depend on `x`, `y`, `v`. -/
theorem exists_pos_forall_abs_sub_le_almeidaThouless (hq : 0 < q) {a m : ℝ} (ha : w ^ 2 * a < q)
    (hm : 0 < m) :
    ∃ r > 0, ∃ δ > 0, ∀ {x y v : ℝ}, |x - q| ≤ r → |y - a| ≤ r → |v - m| ≤ r →
      w ^ 2 ≤ 2 * w ^ 2 / q * x ∧ q / 2 ≤ x ∧ w ^ 2 * y ≤ (1 - δ) * x ∧ m / 2 ≤ v := by
  obtain ⟨r, hr, h1, h2, h3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ q / 2 ∧ r ≤ m / 2 ∧
      (w ^ 2 + 1) * r ≤ (q - w ^ 2 * a) / 2 :=
    ⟨min (min (q / 2) (m / 2)) ((q - w ^ 2 * a) / 2 / (w ^ 2 + 1)),
      lt_min (by positivity) (div_pos (by linarith) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀' (by positivity)).1 (min_le_right _ _)⟩
  have hδ : 0 < (q - w ^ 2 * a) / (4 * q) := div_pos (by linarith) (by positivity)
  refine ⟨r, hr, _, hδ, fun {x y v} hx hy hv => ?_⟩
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hxq : q / 2 ≤ x := by linarith
  refine ⟨?_, hxq, ?_, by linarith [(abs_le.1 hv).1]⟩
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hxq (by positivity : 0 ≤ 2 * w ^ 2 / q))
    field_simp
  · have h4 : (q - w ^ 2 * a) / (4 * q) * x ≤ (q - w ^ 2 * a) / 2 := by
      refine (mul_le_mul_of_nonneg_left (by linarith : x ≤ 2 * q) hδ.le).trans_eq ?_
      field_simp
      ring
    have h5 := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hy).2] : y ≤ a + r) (sq_nonneg w)
    linarith

end SpinGlasses
