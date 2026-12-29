/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivBoundOfSecondDeriv
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpIntegrable
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LogMeanExpTilted
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionTerminalVariation
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightContinuity
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightConvexity
import Mathlib.Analysis.Convex.Deriv

/-!
# The second moments of the derivative are continuous in the weights

The second moment `𝔼 (U p' (Z p))²` of the derivative along the Parisi recursion is a continuous
function of the weights. This file proves a bound that does not depend on the number of the levels,
so it passes to recursions with infinitely many levels.

The functions `U p` are Lipschitz in the weights, and their second derivatives are bounded, so the
derivatives `U p'` are Hölder continuous in the weights. The tilted mean of a function `A` is the
derivative of the recursion in the terminal function in the direction `A`. The recursion is convex
in this direction, and it is at most a parabola above its tangent, so the derivative is also
continuous in the weights.

## Main results

* `SpinGlasses.parisiRecursion_add_mul_sub_mem_Icc`: the second-order bound for the first variation
  in the terminal function.
* `SpinGlasses.parisiRecursionMean_sub_le_of_abs_sub_le`: the continuity of the tilted means.
* `SpinGlasses.exists_forall_abs_parisiDerivSecondMoment_sub_weight_le`: the continuity of the
  second moments.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {f A B : ℝ → ℝ} {C : ℝ}

/-- The tilted mean of a constant. -/
@[simp]
theorem parisiRecursionMean_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) (c : ℝ) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ), parisiRecursionMean f (fun _ => c) r ζ δ x = c
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    have := isProbabilityMeasure_tilted_parisiRecursion hf hO r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    simp [parisiRecursionMean_succ, parisiRecursionMean_const hf hO c r]

/-- A lower bound of a bounded function is a lower bound of its tilted mean. -/
theorem le_parisiRecursionMean {c : ℝ} (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) (hc : ∀ x, c ≤ A x) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    c ≤ parisiRecursionMean f A r ζ δ x :=
  (parisiRecursionMean_const hf hO c r ζ δ x).symm.trans_le
    (parisiRecursionMean_mono hf hO measurable_const (fun _ => le_rfl) hA hC hc r ζ δ x)

/-- The tilted mean of `exp B` is at least `exp (-C)` if `|B| ≤ C`. -/
theorem exp_neg_le_parisiRecursionMean_exp (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hB : Measurable B) (hC : ∀ x, |B x| ≤ C) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    Real.exp (-C) ≤ parisiRecursionMean f (fun x => Real.exp (B x)) r ζ δ x :=
  le_parisiRecursionMean hf hO hB.exp (C := Real.exp C)
    (fun x => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x)))
    (fun x => Real.exp_le_exp.2 (abs_le.1 (hC x)).1) r ζ δ x

/-- The change of the recursion under a bounded change `B` of the terminal function is at most the
logarithm of the tilted mean of `exp B`, for weights in `[0, 1]`. -/
theorem parisiRecursion_add_sub_le_log_parisiRecursionMean_exp (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (hB : Measurable B) (hC : ∀ x, |B x| ≤ C) :
    ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x,
      parisiRecursion (fun x => f x + B x) r ζ δ x - parisiRecursion f r ζ δ x ≤
        Real.log (parisiRecursionMean f (fun x => Real.exp (B x)) r ζ δ x)
  | 0, _, _, _, x => by simp [parisiRecursion_zero, parisiRecursionMean_zero]
  | r + 1, ζ, δ, hζ, x => by
    have hg : Measurable fun x => f x + B x := hf.add hB
    have hgO := hO.add (isBigO_one_add_abs_of_forall_abs_le hC)
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hU := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hm' := measurable_parisiRecursion hg r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hU' := isBigO_parisiRecursion hg hgO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hE (x : ℝ) : |Real.exp (B x)| ≤ Real.exp C := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))
    have hEm : Measurable fun x => Real.exp (B x) := by fun_prop
    have := isProbabilityMeasure_tilted_parisiRecursion hf hO r (fun p => ζ (p + 1))
      (fun p => δ (p + 1)) (ζ 0) x (δ 0)
    have hb (y : ℝ) := abs_parisiRecursion_sub_le (C := C) hg hgO hf hO
      (fun x => by simpa using hC x) r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) y
    have hd : Measurable fun y => parisiRecursion (fun x => f x + B x) r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y) - parisiRecursion f r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (x + δ 0 * y) := by fun_prop
    have hdi := Integrable.of_bound (μ := (gaussianReal 0 1).tilted fun y =>
      ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
      hd.aestronglyMeasurable C (ae_of_all _ fun y => hb _)
    have hde := Integrable.of_bound (μ := (gaussianReal 0 1).tilted fun y =>
      ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
      hd.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hb _)))
    have hpos (y : ℝ) : 0 < parisiRecursionMean f (fun x => Real.exp (B x)) r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) y :=
      (Real.exp_pos (-C)).trans_le (exp_neg_le_parisiRecursionMean_exp hf hO hB hC r _ _ y)
    rw [parisiRecursion_succ, parisiRecursion_succ, logMeanExp_sub_logMeanExp_eq_tilted
      (fun _ => integrable_comp_gaussianReal_of_isBigO hm' hU' x _)
      (fun _ => integrable_comp_gaussianReal_of_isBigO hm hU x _)
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hm hU _ x _)
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hm' hU' _ x _), parisiRecursionMean_succ]
    refine (logMeanExp_le_log_integral_exp hdi hde (hζ 0 r.succ_pos)).trans
      (Real.log_le_log (integral_exp_pos hde) (integral_mono hde
        (integrable_parisiRecursionMean hf hO hEm hE r _ _ _ _ _) fun y => ?_))
    exact (Real.le_log_iff_exp_le (hpos _)).1
      (parisiRecursion_add_sub_le_log_parisiRecursionMean_exp hf hO hB hC (fun p => δ (p + 1))
        (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _)

/-- The recursion of `f + ε A` is a convex function of `ε`, for nonnegative weights. -/
theorem convexOn_parisiRecursion_add_mul (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, 0 ≤ ζ p) (x : ℝ) :
    ConvexOn ℝ univ fun ε => parisiRecursion (fun x => f x + ε * A x) r ζ δ x := by
  have h := (convexOn_parisiRecursion_left δ x hζ).comp_affineMap (AffineMap.lineMap f (f + A))
  refine (h.subset (fun ε _ => ?_) convex_univ).congr fun ε _ => ?_
  · have hfm : f ∈ measurableLinearGrowth := ⟨hf, hO⟩
    have hAm : A ∈ measurableLinearGrowth := ⟨hA, isBigO_one_add_abs_of_forall_abs_le hC⟩
    simpa [AffineMap.lineMap_apply] using
      Submodule.add_mem _ (Submodule.smul_mem _ ε hAm) hfm
  · simp only [Function.comp_apply]
    congr 1
    funext y
    simp [AffineMap.lineMap_apply]
    ring

/-- **The second-order bound for the first variation in the terminal function,** for weights in
`[0, 1]`: if `|A| ≤ C`, `0 ≤ ε` and `ε C ≤ 1`, then the recursion of `f + ε A` is between
`U + ε M` and `U + ε M + (ε C)²`, where `U` is the recursion of `f` and `M` is the tilted mean of
`A`. The number of the levels has no effect on the bound. -/
theorem parisiRecursion_add_mul_sub_mem_Icc (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Measurable A) (hC : ∀ x, |A x| ≤ C) {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε * C ≤ 1)
    (x : ℝ) :
    parisiRecursion (fun x => f x + ε * A x) r ζ δ x - parisiRecursion f r ζ δ x -
      ε * parisiRecursionMean f A r ζ δ x ∈ Icc 0 ((ε * C) ^ 2) := by
  have hεA (x : ℝ) : |ε * A x| ≤ ε * C := by
    rw [abs_mul, abs_of_nonneg hε0]; exact mul_le_mul_of_nonneg_left (hC x) hε0
  have hεm : Measurable fun x => ε * A x := by fun_prop
  constructor
  · have hconv := convexOn_parisiRecursion_add_mul hf hO hA hC δ (fun p hp => (hζ p hp).1) x
    have hd := hasDerivAt_parisiRecursion_add_mul hf hO hA hC r ζ δ 0 x
    simp only [zero_mul, add_zero] at hd
    rcases hε0.eq_or_lt with rfl | hε0
    · simp
    · have h := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ ε) hε0 hd
      rw [slope_def_field, sub_zero, le_div_iff₀ hε0] at h
      simp only [zero_mul, add_zero] at h
      linarith
  · have h1 := parisiRecursion_add_sub_le_log_parisiRecursionMean_exp hf hO hεm hεA δ hζ x
    have hsq (x : ℝ) : (ε * A x) ^ 2 ≤ (ε * C) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hεA x) 2
    have h2 := parisiRecursionMean_mono hf hO (A := fun x => Real.exp (ε * A x))
      (C := Real.exp (ε * C)) (B := fun x => (1 + (ε * C) ^ 2) + ε * A x)
      (D := (1 + (ε * C) ^ 2) + ε * C) (by fun_prop)
      (fun x => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hεA x))) (by fun_prop)
      (fun x => (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (by positivity)).le (hεA x)))
      (fun x => by
        have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ((hεA x).trans hε))).2
        linarith [hsq x]) r ζ δ x
    rw [parisiRecursionMean_add_const_mul hf hO measurable_const (fun _ => le_rfl) hA hC,
      parisiRecursionMean_const hf hO] at h2
    have h3 : 0 < parisiRecursionMean f (fun x => Real.exp (ε * A x)) r ζ δ x :=
      (Real.exp_pos _).trans_le (exp_neg_le_parisiRecursionMean_exp hf hO hεm hεA r ζ δ x)
    linarith [Real.log_le_sub_one_of_pos h3]

/-- **The tilted means depend continuously on the weights and on the terminal function,** uniformly
in the number of the levels. -/
theorem parisiRecursionMean_sub_le_of_abs_sub_le {g A' : ℝ → ℝ} {K : ℝ≥0} {a b ε : ℝ}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) (hA : Measurable A) (hC : ∀ x, |A x| ≤ C)
    (hA' : Measurable A') (hC' : ∀ x, |A' x| ≤ C) (hfg : ∀ x, |g x - f x| ≤ a)
    (hAA : ∀ x, |A' x - A x| ≤ b) (hε : 0 < ε) (hεC : ε * C ≤ 1)
    (hfA : LipschitzWith K fun x => f x + ε * A x) {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (hζ' : ∀ p < r, ζ' p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    parisiRecursionMean g A' r ζ' δ x - parisiRecursionMean f A r ζ δ x ≤
      (2 * a + K ^ 2 * ∑ p ∈ Finset.range r, δ p ^ 2 * |ζ p - ζ' p|) / ε + b + ε * C ^ 2 := by
  have hfm := hf.continuous.measurable
  have hfO := hf.isBigO_one_add_abs
  have hgm := hg.continuous.measurable
  have hgO := hg.isBigO_one_add_abs
  have hO' {h B : ℝ → ℝ} (hh : h =O[⊤] fun x => 1 + |x|) (hB : ∀ x, |B x| ≤ C) :
      (fun x => h x + ε * B x) =O[⊤] fun x => 1 + |x| :=
    hh.add ((isBigO_one_add_abs_of_forall_abs_le hB).const_mul_left ε)
  have h1 := (parisiRecursion_add_mul_sub_mem_Icc hgm hgO hA' hC' δ hζ' hε.le hεC x).1
  have h2 := (parisiRecursion_add_mul_sub_mem_Icc hfm hfO hA hC δ hζ hε.le hεC x).2
  have h3 := (abs_le.1 (abs_parisiRecursion_sub_le hgm hgO hfm hfO hfg r ζ' δ x)).1
  have h4 := (abs_le.1 (abs_parisiRecursion_sub_le (f := fun x => g x + ε * A' x)
    (g := fun x => f x + ε * A x) (C := a + ε * b) (by fun_prop) (hO' hgO hC') (by fun_prop)
      (hO' hfO hC) (fun x => by
        rw [add_sub_add_comm, ← mul_sub]
        refine (abs_add_le _ _).trans (add_le_add (hfg x) ?_)
        rw [abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (hAA x) hε.le) r ζ' δ x)).2
  have h5 := (abs_le.1 (abs_parisiRecursion_sub_weight_le hf δ (fun p hp => (hζ p hp).1)
    (fun p hp => (hζ' p hp).1) x)).2
  have h6 := (abs_le.1 (abs_parisiRecursion_sub_weight_le hfA δ (fun p hp => (hζ p hp).1)
    (fun p hp => (hζ' p hp).1) x)).1
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hε]
  linarith

/-- Two functions of the recursion that differ only in the weights have close derivatives. -/
private theorem abs_deriv_parisiRecursion_sub_weight_le {D D₂ : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ)
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (hζ' : ∀ p < r, ζ' p ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s)
    (h : ∑ p ∈ Finset.range r, δ p ^ 2 * |ζ p - ζ' p| ≤ s ^ 2) (x : ℝ) :
    |parisiRecursion f r ζ' δ x - parisiRecursion f r ζ δ x| ≤ D ^ 2 / 2 * s ^ 2 ∧
      |deriv (parisiRecursion f r ζ' δ) x - deriv (parisiRecursion f r ζ δ) x| ≤
        (D ^ 2 + 2 * (D₂ + D ^ 2)) * s := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨h1, -, h2, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ δ
  obtain ⟨h3, -, h4, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ r ζ' δ
  have ha (x : ℝ) : |parisiRecursion f r ζ' δ x - parisiRecursion f r ζ δ x| ≤
      D ^ 2 / 2 * s ^ 2 := by
    rw [abs_sub_comm]
    refine (abs_parisiRecursion_sub_weight_le (hf.lipschitzWith_of_abs_deriv_le hD) δ
      (fun p hp => (hζ p hp).1) (fun p hp => (hζ' p hp).1) x).trans ?_
    rw [Real.coe_toNNReal D hD0]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hd : deriv (fun x => parisiRecursion f r ζ' δ x - parisiRecursion f r ζ δ x) =
      fun x => deriv (parisiRecursion f r ζ' δ) x - deriv (parisiRecursion f r ζ δ) x :=
    funext fun x => deriv_fun_sub (h3 x) (h1 x)
  have key := abs_deriv_le_div_add_mul (h3.fun_sub h1) (by rw [hd]; exact h4.fun_sub h2) ha
    (M := 2 * (D₂ + D ^ 2)) (fun x => by
      rw [hd, deriv_fun_sub (h4 x) (h2 x)]
      refine (abs_sub _ _).trans ?_
      linarith [abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂ r ζ δ hζ x,
        abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂ r ζ' δ hζ' x]) hs x
  rw [hd] at key
  refine ⟨ha x, key.trans_eq ?_⟩
  field_simp

private theorem sum_range_le_and_sum_range_add_le {p r : ℕ} (hp : p ≤ r) {F : ℕ → ℝ}
    (hF : ∀ q, 0 ≤ F q) : ∑ q ∈ Finset.range p, F q ≤ ∑ q ∈ Finset.range r, F q ∧
      ∑ q ∈ Finset.range (r - p), F (p + q) ≤ ∑ q ∈ Finset.range r, F q := by
  have e := Finset.sum_range_add F p (r - p)
  rw [Nat.add_sub_cancel' hp] at e
  have h1 := Finset.sum_nonneg fun q (_ : q ∈ Finset.range p) => hF q
  have h2 := Finset.sum_nonneg fun q (_ : q ∈ Finset.range (r - p)) => hF (p + q)
  constructor <;> linarith

/-- If `|U'| ≤ D` and `|U''| ≤ L`, then `U + s U'²` has the Lipschitz constant `D + 2 D L` for
`0 ≤ s ≤ 1`. -/
private theorem lipschitzWith_add_mul_deriv_sq {U : ℝ → ℝ} {D L s : ℝ} (h1 : Differentiable ℝ U)
    (h2 : ∀ x, |deriv U x| ≤ D) (h3 : Differentiable ℝ (deriv U))
    (h4 : ∀ x, |deriv (deriv U) x| ≤ L) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    LipschitzWith (D + 2 * D * L).toNNReal fun x => U x + s * deriv U x ^ 2 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (h2 0)
  refine Differentiable.lipschitzWith_of_abs_deriv_le (h1.fun_add ((h3.fun_pow 2).const_mul s))
    fun x => ?_
  have hd : HasDerivAt (fun x => U x + s * deriv U x ^ 2)
      (deriv U x + s * (2 * deriv U x * deriv (deriv U) x)) x := by
    refine ((h1 x).hasDerivAt.fun_add (((h3 x).hasDerivAt.fun_pow 2).const_mul s)).congr_deriv ?_
    simp
  rw [hd.deriv]
  refine (abs_add_le _ _).trans (add_le_add (h2 x) ?_)
  simp only [abs_mul, abs_of_nonneg hs, abs_two]
  calc _ ≤ 1 * (2 * D * L) := by
        gcongr
        exacts [h2 x, h4 x]
    _ = _ := one_mul _

/-- The continuity of the second moments with a parameter `s` in place of the root of the distance
of the weights. -/
private theorem parisiDerivSecondMoment_sub_weight_le_mul {D D₂ L : ℝ} (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) (hL : L = D₂ + D ^ 2) {r p : ℕ} (hp : p ≤ r)
    {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ) (hζ : ∀ q < r, ζ q ∈ Icc (0 : ℝ) 1)
    (hζ' : ∀ q < r, ζ' q ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 < s)
    (h : ∑ q ∈ Finset.range r, δ q ^ 2 * |ζ q - ζ' q| ≤ s ^ 2) (x : ℝ) :
    parisiDerivSecondMoment f r ζ' δ p x - parisiDerivSecondMoment f r ζ δ p x ≤
      (D ^ 2 + (D + 2 * D * L) ^ 2 + 2 * D * (D ^ 2 + 2 * L) + (D ^ 2) ^ 2) * s := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hL0 : 0 ≤ L := hL ▸ add_nonneg ((abs_nonneg _).trans (hD₂ 0)) (sq_nonneg D)
  by_cases hsD : 1 < s ∨ 1 < s * D ^ 2
  · -- a large distance
    have h1 := parisiDerivSecondMoment_le hf hD r ζ' δ p x
    have h2 := parisiDerivSecondMoment_nonneg f r ζ δ p x
    have h3 : D ^ 2 ≤ (D ^ 2 + (D ^ 2) ^ 2) * s := by
      rcases hsD with h3 | h3 <;>
        nlinarith [mul_le_mul_of_nonneg_left h3.le (sq_nonneg D), mul_nonneg (sq_nonneg D) hs.le,
          mul_nonneg (sq_nonneg (D ^ 2)) hs.le]
    have h4 : 0 ≤ ((D + 2 * D * L) ^ 2 + 2 * D * (D ^ 2 + 2 * L)) * s := by positivity
    linarith
  rw [not_or, not_lt, not_lt] at hsD
  obtain ⟨hs1, hs2⟩ := sum_range_le_and_sum_range_add_le hp
    (F := fun q => δ q ^ 2 * |ζ q - ζ' q|) fun q => by positivity
  have hU := abs_deriv_parisiRecursion_sub_weight_le hf hD hf' hD₂ (r := r - p)
    (fun q => δ (p + q)) (fun q hq => hζ (p + q) (by omega)) (fun q hq => hζ' (p + q) (by omega))
    hs (hs2.trans h)
  obtain ⟨h1, h2, h3, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ (r - p)
    (fun q => ζ (p + q)) fun q => δ (p + q)
  obtain ⟨h1', h2', -, -⟩ := parisiRecursion_derivative_bounds hf hD hf' hD₂ (r - p)
    (fun q => ζ' (p + q)) fun q => δ (p + q)
  have h4 := abs_deriv_deriv_parisiRecursion_le_add_sq hf hD hf' hD₂ (r - p)
    (fun q => ζ (p + q)) (fun q => δ (p + q)) fun q hq => hζ (p + q) (by omega)
  rw [parisiDerivSecondMoment_def, parisiDerivSecondMoment_def]
  set U := parisiRecursion f (r - p) (fun q => ζ (p + q)) fun q => δ (p + q)
  set U' := parisiRecursion f (r - p) (fun q => ζ' (p + q)) fun q => δ (p + q)
  have hK : (0 : ℝ) ≤ D + 2 * D * L := by positivity
  have hDK : D.toNNReal ≤ (D + 2 * D * L).toNNReal :=
    Real.toNNReal_le_toNNReal (le_add_of_nonneg_right (by positivity))
  have hsq {y : ℝ} (hy : |y| ≤ D) := (abs_pow y 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) hy 2)
  have hUA : LipschitzWith (D + 2 * D * L).toNNReal fun x => U x + s * deriv U x ^ 2 :=
    lipschitzWith_add_mul_deriv_sq h1 h2 h3 (fun x => hL ▸ h4 x) hs.le hsD.1
  have key := parisiRecursionMean_sub_le_of_abs_sub_le (A := fun x => deriv U x ^ 2)
    (A' := fun x => deriv U' x ^ 2) (C := D ^ 2) (ε := s) (a := D ^ 2 / 2 * s ^ 2)
    (b := 2 * D * ((D ^ 2 + 2 * L) * s)) ((h1.lipschitzWith_of_abs_deriv_le h2).weaken hDK)
    ((h1'.lipschitzWith_of_abs_deriv_le h2').weaken hDK) ((measurable_deriv U).pow_const 2)
    (fun x => hsq (h2 x)) ((measurable_deriv U').pow_const 2) (fun x => hsq (h2' x))
    (fun x => (hU x).1) (fun x => ?_) hs hsD.2 hUA (r := p) δ (fun q hq => hζ q (by omega))
    (fun q hq => hζ' q (by omega)) x
  · refine key.trans ?_
    rw [Real.coe_toNNReal _ hK]
    have h5 : (2 * (D ^ 2 / 2 * s ^ 2) + (D + 2 * D * L) ^ 2 *
        ∑ q ∈ Finset.range p, δ q ^ 2 * |ζ q - ζ' q|) / s ≤ (D ^ 2 + (D + 2 * D * L) ^ 2) * s := by
      rw [div_le_iff₀ hs]
      linarith [mul_le_mul_of_nonneg_left (hs1.trans h) (sq_nonneg (D + 2 * D * L))]
    linarith
  · rw [sq_sub_sq, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (hL ▸ (hU x).2) (abs_nonneg _) (by positivity)
    linarith [h2 x, h2' x]

/-- **The second moments of the derivative depend continuously on the weights,** uniformly in the
number of the levels, in the variances and in the starting point. If `d = ∑ p, δ p² |ζ p - ζ' p|`
is the distance of the weights in `L¹`, then the difference is at most a constant times `√d`. The
constant depends only on the terminal function. -/
theorem exists_forall_abs_parisiDerivSecondMoment_sub_weight_le {D D₂ : ℝ}
    (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂) :
    ∃ C, 0 ≤ C ∧ ∀ {r p : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ), p ≤ r → (∀ q < r, ζ q ∈ Icc (0 : ℝ) 1) →
      (∀ q < r, ζ' q ∈ Icc (0 : ℝ) 1) → ∀ x,
        |parisiDerivSecondMoment f r ζ' δ p x - parisiDerivSecondMoment f r ζ δ p x| ≤
          C * √(∑ q ∈ Finset.range r, δ q ^ 2 * |ζ q - ζ' q|) := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hD₂0 : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ 0)
  obtain ⟨L, hL⟩ : ∃ L, L = D₂ + D ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ add_nonneg hD₂0 (sq_nonneg D)
  obtain ⟨C, hC⟩ : ∃ C, C = D ^ 2 + (D + 2 * D * L) ^ 2 + 2 * D * (D ^ 2 + 2 * L) + (D ^ 2) ^ 2 :=
    ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ by positivity
  refine ⟨C + 1, by linarith, fun {r p ζ ζ'} δ hp hζ hζ' x => le_of_forall_gt_imp_ge_of_dense
    fun c hc => ?_⟩
  have hC1 : 0 < C + 1 := by linarith
  have hs : √(∑ q ∈ Finset.range r, δ q ^ 2 * |ζ q - ζ' q|) < c / (C + 1) := by
    rwa [lt_div_iff₀ hC1, mul_comm]
  have hs0 := (Real.sqrt_nonneg _).trans_lt hs
  have hd := (Real.sqrt_le_left hs0.le).1 hs.le
  have hc' : C * (c / (C + 1)) ≤ c := by
    calc C * (c / (C + 1)) ≤ (C + 1) * (c / (C + 1)) := by gcongr; linarith
      _ = c := mul_div_cancel₀ c hC1.ne'
  rw [abs_sub_le_iff]
  constructor
  · exact (parisiDerivSecondMoment_sub_weight_le_mul hf hD hf' hD₂ hL hp δ hζ hζ' hs0 hd x).trans
      (hC ▸ hc')
  · refine (parisiDerivSecondMoment_sub_weight_le_mul hf hD hf' hD₂ hL hp δ hζ' hζ hs0 ?_ x).trans
      (hC ▸ hc')
    simpa only [abs_sub_comm] using hd

end SpinGlasses
