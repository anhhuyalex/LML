/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.GaussianStepConvexity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedAverageContinuity
import LeanMachineLearning.ForMathlib.Analysis.Calculus.RelativeConvexity
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionFirstVariation
public import Mathlib.Analysis.Convex.Continuous
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDerivativeIncrement
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.SecondMomentContinuity
import TauCeti.Topology.Order.IntermediateValue
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth

/-!
# Second moments along the Parisi recursion are convex functions of the slope

Let `U p` be the function at level `p` of the Parisi recursion and let `Z 0 = x, Z 1, …, Z r` be its
tilted Markov chain. The derivatives `U p'(Z p)` are a martingale, so their mean is the slope
`U 0'(x)`. If `f` is convex, then the slope is nondecreasing in `x`. This file proves that the mean
of `φ (U p'(Z p))` is then a convex function of the slope if `φ` is convex. For `φ y = y ^ 2` this
is a statement about the second moments, which are the derivatives of the recursion in the weights.

"`F` is a convex function of the slope `m`" is stated without the inverse function of `m`, by
`(m c - m b) * (F b - F a) ≤ (m b - m a) * (F c - F b)` for `a < b < c`.

The terminal function need not be even, and the weights may be negative and need not be monotone.

## Main results

* `SpinGlasses.strictMono_parisiRecursionMean`: the mean of a strictly increasing function is
  strictly increasing in the starting point.
* `SpinGlasses.monotone_parisiRecursionMean`: the same for nondecreasing functions.
* `SpinGlasses.parisiRecursionMean_slope_le`: if `B` is a convex function of `A`, then the mean of
  `B` is a convex function of the mean of `A`.
* `SpinGlasses.tendsto_parisiRecursionMean`: the mean of a function has the same limits at `±∞` as
  the function.
* `SpinGlasses.range_deriv_parisiRecursion`: the recursion does not change the set of slopes.
* `SpinGlasses.parisiRecursionMean_comp_deriv_slope_le`: the mean of a convex function of the
  derivative is a convex function of the slope.
* `SpinGlasses.parisiDerivSecondMoment_slope_le`: the case of the second moments.
* `SpinGlasses.le_parisiRecursionMean_of_slope_le`: Jensen's inequality for a convex function of
  another function.
* `SpinGlasses.parisiRecursionMean_comp_deriv_le_add_of_deriv_eq`: new first levels increase the
  means of convex functions of the derivative at a fixed slope.
* `SpinGlasses.parisiRecursionMean_comp_deriv_le_of_first_variance`,
  `SpinGlasses.parisiDerivSecondMoment_le_of_first_variance_of_deriv_eq`: a larger variance of the
  first level does the same.

## References

* S. Karlin, *Total Positivity*, Stanford University Press, 1968, for variation-diminishing kernels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Set Filter Topology
open scoped NNReal

namespace SpinGlasses

variable {f A B φ : ℝ → ℝ} {C C' D a b c : ℝ}

/-- The function at level `p` of the recursion with `r` levels. -/
local notation "U(" f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursion f (r - p) (fun q => ζ (p + q)) (fun q => δ (p + q))

/-- The mean of `φ (U p'(Z p))` over the first `p` levels, as a function of the starting point. -/
local notation "M(" φ ", " f ", " r ", " ζ ", " δ "; " p ")" =>
  parisiRecursionMean U(f, r, ζ, δ; p) (fun z => φ (deriv U(f, r, ζ, δ; p) z)) p ζ δ

/-- **The mean of a strictly increasing function** along the recursion is strictly increasing in the
starting point. -/
theorem strictMono_parisiRecursionMean (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : StrictMono A) (hC : ∀ x, |A x| ≤ C) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), StrictMono (parisiRecursionMean f A r ζ δ)
  | 0, _, _ => hA
  | r + 1, ζ, δ => by
    have hU := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hU
      (isBigO_parisiRecursion hf hO r _ _) (ζ 0) x (δ 0)
    have h := strictMono_integral_tilted_comp_add_mul_gaussianReal (hU.const_mul (ζ 0))
      (strictMono_parisiRecursionMean hf hO hA hC r _ _) hi fun x =>
        integrable_parisiRecursionMean hf hO hA.monotone.measurable hC r _ _ (ζ 0) x (δ 0)
    simpa only [← parisiRecursionMean_succ] using h

/-- **The mean of a nondecreasing function** along the recursion is nondecreasing in the starting
point. -/
theorem monotone_parisiRecursionMean (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Monotone A) (hC : ∀ x, |A x| ≤ C) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), Monotone (parisiRecursionMean f A r ζ δ)
  | 0, _, _ => hA
  | r + 1, ζ, δ => by
    have hU := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hU
      (isBigO_parisiRecursion hf hO r _ _) (ζ 0) x (δ 0)
    have h := monotone_integral_tilted_comp_add_mul_gaussianReal (hU.const_mul (ζ 0))
      (monotone_parisiRecursionMean hf hO hA hC r _ _) hi fun x =>
        integrable_parisiRecursionMean hf hO hA.measurable hC r _ _ (ζ 0) x (δ 0)
    simpa only [← parisiRecursionMean_succ] using h

/-- **The recursion preserves convexity in terms of another function.** If `B` is a convex function
of `A`, in the form of the inequality of the slopes, then the mean of `B` is a convex function of
the mean of `A`, as the starting point varies. -/
theorem parisiRecursionMean_slope_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : Monotone A) (hC : ∀ x, |A x| ≤ C) (hB : Measurable B) (hC' : ∀ x, |B x| ≤ C')
    (hAB : ∀ a b c, a < b → b < c → (A c - A b) * (B b - B a) ≤ (A b - A a) * (B c - B b)) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (a b c : ℝ), a < b → b < c →
      (parisiRecursionMean f A r ζ δ c - parisiRecursionMean f A r ζ δ b) *
          (parisiRecursionMean f B r ζ δ b - parisiRecursionMean f B r ζ δ a) ≤
        (parisiRecursionMean f A r ζ δ b - parisiRecursionMean f A r ζ δ a) *
          (parisiRecursionMean f B r ζ δ c - parisiRecursionMean f B r ζ δ b)
  | 0, _, _, _, _, _, hab, hbc => hAB _ _ _ hab hbc
  | r + 1, ζ, δ, a, b, c, hab, hbc => by
    have hU := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := fun x => integrable_exp_mul_comp_gaussianReal_of_isBigO hU
      (isBigO_parisiRecursion hf hO r _ _) (ζ 0) x (δ 0)
    have h := integral_tilted_comp_add_mul_gaussianReal_slope_le (hU.const_mul (ζ 0))
      (monotone_parisiRecursionMean hf hO hA hC r _ _)
      (parisiRecursionMean_slope_le hf hO hA hC hB hC' hAB r _ _) hi
      (fun x => integrable_parisiRecursionMean hf hO hB hC' r _ _ (ζ 0) x (δ 0))
      (fun x => integrable_parisiRecursionMean hf hO hA.measurable hC r _ _ (ζ 0) x (δ 0))
      hab hbc
    simpa only [← parisiRecursionMean_succ] using h

/-- **Jensen's inequality for a convex function `B` of `A`.** If the mean of `A` is `A x`, then the
mean of `B` is at least `B x`. -/
theorem le_parisiRecursionMean_of_slope_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : StrictMono A) (hC : ∀ x, |A x| ≤ C) (hB : Measurable B) (hC' : ∀ x, |B x| ≤ C')
    (hAB : ∀ a b c, a < b → b < c → (A c - A b) * (B b - B a) ≤ (A b - A a) * (B c - B b))
    (r : ℕ) (ζ δ : ℕ → ℝ) {x y : ℝ} (hxy : parisiRecursionMean f A r ζ δ y = A x) :
    B x ≤ parisiRecursionMean f B r ζ δ y := by
  obtain ⟨-, β, hβ⟩ := exists_supporting_slope_of_slope_le hA.monotone hAB rfl
    (hA (sub_one_lt x)) (hA (lt_add_one x))
  have hAm := hA.monotone.measurable
  have hb (z : ℝ) : |B z + -β * A z| ≤ C' + |(-β)| * C := (abs_add_le _ _).trans (add_le_add (hC' z)
    ((abs_mul (-β) _).trans_le (mul_le_mul_of_nonneg_left (hC z) (abs_nonneg (-β)))))
  have h := le_parisiRecursionMean (A := fun z => B z + -β * A z) (c := B x + -β * A x) hf hO
    (hB.add (hAm.const_mul (-β))) hb (fun z => by linarith only [hβ z]) r ζ δ y
  rw [parisiRecursionMean_add_const_mul hf hO hB hC' hAm hC, hxy] at h
  linarith only [h]

/-- **A larger variance of one step increases the mean of `B` at a fixed mean of `A`** if `B` is a
convex function of `A`. The larger variance is a second step with the same weight. -/
theorem parisiRecursionMean_one_le_of_sq_le (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hA : StrictMono A) (hC : ∀ x, |A x| ≤ C) (hB : Measurable B) (hC' : ∀ x, |B x| ≤ C')
    (hAB : ∀ a b c, a < b → b < c → (A c - A b) * (B b - B a) ≤ (A b - A a) * (B c - B b))
    (ζ : ℕ → ℝ) {δ δ' : ℕ → ℝ} (hδ : δ 0 ^ 2 ≤ δ' 0 ^ 2) {x y : ℝ}
    (hxy : parisiRecursionMean f A 1 ζ δ x = parisiRecursionMean f A 1 ζ δ' y) :
    parisiRecursionMean f B 1 ζ δ x ≤ parisiRecursionMean f B 1 ζ δ' y := by
  have e {F : ℝ → ℝ} {K : ℝ} (hF : Measurable F) (hK : ∀ x, |F x| ≤ K) :
      parisiRecursionMean f F 1 ζ δ' = parisiRecursionMean (parisiRecursion f 1 ζ δ)
        (parisiRecursionMean f F 1 ζ δ) 1 ζ fun _ => √(δ' 0 ^ 2 - δ 0 ^ 2) := by
    have h := parisiRecursionMean_add_levels f F 1 1 (fun _ => ζ 0)
      fun q => if q = 0 then √(δ' 0 ^ 2 - δ 0 ^ 2) else δ 0
    have h1 (p : ℕ) (hp : p < 1) : ζ 0 = ζ p := by rw [Nat.lt_one_iff.1 hp]
    have h2 (p : ℕ) (hp : p < 1) : (if 1 + p = 0 then √(δ' 0 ^ 2 - δ 0 ^ 2) else δ 0) = δ p := by
      simp [Nat.lt_one_iff.1 hp]
    rw [parisiRecursion_congr f h1 h2, parisiRecursionMean_congr f F h1 h2,
      parisiRecursionMean_congr _ _ h1 (δ' := fun _ => √(δ' 0 ^ 2 - δ 0 ^ 2))
        fun p hp => by simp [Nat.lt_one_iff.1 hp]] at h
    rw [← h]
    refine parisiRecursionMean_eq_of_sum_sq_eq hf hO hF hK (t := ζ 0) (fun p hp => (h1 p hp).symm)
      (fun _ _ => rfl) ?_
    simp [Finset.sum_range_succ, Real.sq_sqrt (sub_nonneg.2 hδ)]
  rw [e hA.monotone.measurable hC] at hxy
  rw [e hB hC']
  exact le_parisiRecursionMean_of_slope_le (measurable_parisiRecursion hf _ _ _)
    (isBigO_parisiRecursion hf hO _ _ _) (strictMono_parisiRecursionMean hf hO hA hC 1 ζ δ)
    (abs_parisiRecursionMean_le f hC 1 ζ δ) (measurable_parisiRecursionMean hf hB 1 ζ δ)
    (abs_parisiRecursionMean_le f hC' 1 ζ δ)
    (parisiRecursionMean_slope_le hf hO hA.monotone hC hB hC' hAB 1 ζ δ) 1 ζ _ hxy.symm

/-- **The slope of the recursion is strictly increasing** if the slope of the terminal function
is. -/
theorem strictMono_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : StrictMono (deriv f)) (r : ℕ) (ζ δ : ℕ → ℝ) :
    StrictMono (deriv (parisiRecursion f r ζ δ)) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  rw [(deriv_parisiRecursion hf hD r ζ δ).2.2]
  exact strictMono_parisiRecursionMean hL.continuous.measurable hL.isBigO_one_add_abs hf' hD r ζ δ

/-- **The slope of the recursion is nondecreasing** if the slope of the terminal function is. -/
theorem monotone_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Monotone (deriv f)) (r : ℕ) (ζ δ : ℕ → ℝ) :
    Monotone (deriv (parisiRecursion f r ζ δ)) := by
  have hL := hf.lipschitzWith_of_abs_deriv_le hD
  rw [(deriv_parisiRecursion hf hD r ζ δ).2.2]
  exact monotone_parisiRecursionMean hL.continuous.measurable hL.isBigO_one_add_abs hf' hD r ζ δ

/-- **The mean along the recursion of a function with a limit.** If `A` has the limit `a` along a
filter that is invariant under translations, for instance at `∞` or at `-∞`, then the mean of `A`
has the same limit in the starting point. -/
theorem tendsto_parisiRecursionMean {K : ℝ≥0} (hf : LipschitzWith K f) (hA : Measurable A)
    (hC : ∀ x, |A x| ≤ C) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : ∀ c, Tendsto (fun x => x + c) l l) (ha : Tendsto A l (𝓝 a)) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), Tendsto (parisiRecursionMean f A r ζ δ) l (𝓝 a)
  | 0, _, _ => ha
  | r + 1, ζ, δ => by
    have hU := lipschitzWith_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hm := measurable_parisiRecursionMean hf.continuous.measurable hA r (fun p => ζ (p + 1))
      fun p => δ (p + 1)
    have hs (x : ℝ) : Measurable fun y => x + δ 0 * y := by fun_prop
    refine Tendsto.congr (fun x => (parisiRecursionMean_succ f A r ζ δ x).symm) ?_
    refine tendsto_integral_tilted_of_tendsto_const (C := C)
      (c := fun x => ζ 0 * parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) x)
      (k := fun y => |ζ 0| * (K * |δ 0|) * |y|)
      (.of_forall fun x => ((hU.continuous.measurable.comp (hs x)).const_mul _).aemeasurable)
      (.of_forall fun x => (hm.comp (hs x)).aestronglyMeasurable)
      (integrable_exp_mul_abs_gaussianReal _) (.of_forall fun x => .of_forall fun y => ?_)
      (.of_forall fun x => .of_forall fun y => abs_parisiRecursionMean_le _ hC _ _ _ _)
      (.of_forall fun y => (tendsto_parisiRecursionMean hf hA hC hl ha r _ _).comp (hl _))
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hU.dist_le_mul (x + δ 0 * y) x).trans_eq ?_) (abs_nonneg _)
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, mul_assoc]

/-- **The recursion does not change the set of slopes** if the slope of the terminal function is
continuous and strictly increasing. It does not depend on the number of levels, on the weights or on
the variances. -/
theorem range_deriv_parisiRecursion (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : StrictMono (deriv f)) (hfc : Continuous (deriv f)) (r : ℕ) (ζ δ : ℕ → ℝ) :
    range (deriv (parisiRecursion f r ζ δ)) = range (deriv f) := by
  have hK := hf.lipschitzWith_of_abs_deriv_le hD
  have ht := tendsto_atTop_ciSup hf'.monotone ⟨D, forall_mem_range.2 fun x => (abs_le.1 (hD x)).2⟩
  have hb := tendsto_atBot_ciInf hf'.monotone ⟨-D, forall_mem_range.2 fun x => (abs_le.1 (hD x)).1⟩
  have hc : Continuous (parisiRecursionMean f (deriv f) r ζ δ) := by
    have h := continuous_parisiRecursionMean (F := fun _ : ℝ => f) (G := fun _ => deriv f)
      (hK.continuous.comp continuous_snd) (fun _ => hK) (hfc.comp continuous_snd) (fun _ => hD) r
        ζ (δ := fun _ => δ) continuous_const
    simpa only [Function.comp_def] using h.comp (by fun_prop : Continuous fun x : ℝ => (x, x))
  have hm := strictMono_deriv_parisiRecursion hf hD hf' r ζ δ
  rw [(deriv_parisiRecursion hf hD r ζ δ).2.2] at hm ⊢
  have ht' := tendsto_parisiRecursionMean hK (measurable_deriv f) hD
    (fun c => tendsto_atTop_add_const_right _ c tendsto_id) ht r ζ δ
  have hb' := tendsto_parisiRecursionMean hK (measurable_deriv f) hD
    (fun c => tendsto_atBot_add_const_right _ c tendsto_id) hb r ζ δ
  rw [hm.range_eq_Ioo_of_tendsto hc hb' ht', hf'.range_eq_Ioo_of_tendsto hfc hb ht]

/-- **The mean of a convex function of the derivative at level `p` is a convex function of the
slope** at the starting point. -/
theorem parisiRecursionMean_comp_deriv_slope_le (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Monotone (deriv f)) (hφ : ConvexOn ℝ univ φ) {r p : ℕ}
    (hp : p ≤ r) (ζ δ : ℕ → ℝ) (hab : a < b) (hbc : b < c) :
    (deriv (parisiRecursion f r ζ δ) c - deriv (parisiRecursion f r ζ δ) b) *
        (M(φ, f, r, ζ, δ; p) b - M(φ, f, r, ζ, δ; p) a) ≤
      (deriv (parisiRecursion f r ζ δ) b - deriv (parisiRecursion f r ζ δ) a) *
        (M(φ, f, r, ζ, δ; p) c - M(φ, f, r, ζ, δ; p) b) := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  have h3 := monotone_deriv_parisiRecursion hf hD hf' (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  have hL := h1.lipschitzWith_of_abs_deriv_le h2
  have hφc : Continuous φ := hφ.locallyLipschitz.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-D) D) hφc.continuousOn
  have e : deriv (parisiRecursion f r ζ δ) =
      parisiRecursionMean U(f, r, ζ, δ; p) (deriv U(f, r, ζ, δ; p)) p ζ δ := by
    rw [← (deriv_parisiRecursion h1 h2 p ζ δ).2.2, ← parisiRecursion_add_levels,
      Nat.add_sub_cancel' hp]
  rw [e]
  refine parisiRecursionMean_slope_le hL.continuous.measurable hL.isBigO_one_add_abs h3 h2
    (hφc.measurable.comp (measurable_deriv _)) (fun x => hC _ (abs_le.1 (h2 x)))
    (fun u v w huv hvw => ?_) p ζ δ a b c hab hbc
  simp only [Function.comp_apply]
  rcases (h3 huv.le).eq_or_lt with h5 | h5
  · simp [h5]
  rcases (h3 hvw.le).eq_or_lt with h6 | h6
  · simp [h6]
  have h4 := hφ.slope_mono_adjacent (mem_univ _) (mem_univ _) h5 h6
  rw [div_le_div_iff₀ (sub_pos.2 h5) (sub_pos.2 h6)] at h4
  linarith only [h4]

/-- **The second moment of the derivative at level `p` is a convex function of the slope** at the
starting point. -/
theorem parisiDerivSecondMoment_slope_le (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hf' : Monotone (deriv f)) {r p : ℕ} (hp : p ≤ r) (ζ δ : ℕ → ℝ) (hab : a < b) (hbc : b < c) :
    (deriv (parisiRecursion f r ζ δ) c - deriv (parisiRecursion f r ζ δ) b) *
        (parisiDerivSecondMoment f r ζ δ p b - parisiDerivSecondMoment f r ζ δ p a) ≤
      (deriv (parisiRecursion f r ζ δ) b - deriv (parisiRecursion f r ζ δ) a) *
        (parisiDerivSecondMoment f r ζ δ p c - parisiDerivSecondMoment f r ζ δ p b) := by
  simpa only [parisiDerivSecondMoment_def] using
    parisiRecursionMean_comp_deriv_slope_le hf hD hf' even_two.convexOn_pow hp ζ δ hab hbc

/-- The mean at the level `m + p` is the mean, over the first `m` levels, of the mean at the level
`p` of the remaining recursion. -/
private theorem mean_comp_deriv_add_levels (φ f : ℝ → ℝ) (m : ℕ) {r p : ℕ} (hp : p ≤ r)
    (ζ δ : ℕ → ℝ) : M(φ, f, m + r, ζ, δ; m + p) =
      parisiRecursionMean (parisiRecursion f r (fun q => ζ (m + q)) fun q => δ (m + q))
        M(φ, f, r, (fun q => ζ (m + q)), (fun q => δ (m + q)); p) m ζ δ := by
  have h := parisiRecursion_add_levels f (r - p) p (fun q => ζ (m + q)) fun q => δ (m + q)
  rw [Nat.add_sub_cancel' hp] at h
  rw [parisiRecursionMean_add_levels, h]
  simp only [Nat.add_sub_add_left, add_assoc]

/-- The mean of a convex function of the derivative is bounded and measurable. -/
private theorem mean_comp_deriv_bound (hf : Differentiable ℝ f) (hD : ∀ x, |deriv f x| ≤ D)
    (hφ : ConvexOn ℝ univ φ) (r p : ℕ) (ζ δ : ℕ → ℝ) :
    Measurable M(φ, f, r, ζ, δ; p) ∧ ∃ C, ∀ x, |M(φ, f, r, ζ, δ; p) x| ≤ C := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD (r - p) (fun q => ζ (p + q))
    fun q => δ (p + q)
  have hφc : Continuous φ := hφ.locallyLipschitz.continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-D) D) hφc.continuousOn
  exact ⟨measurable_parisiRecursionMean h1.continuous.measurable
    (hφc.measurable.comp (measurable_deriv _)) p ζ δ, C,
      abs_parisiRecursionMean_le _ (fun x => hC _ (abs_le.1 (h2 x))) p ζ δ⟩

/-- **New first levels increase the means of convex functions of the derivative at a fixed slope.**
The first `m` levels have any weights and any variances. The slope and the mean are the means of the
slope and of the mean for the other levels under one probability measure, so this is Jensen's
inequality for a convex function of the slope. -/
theorem parisiRecursionMean_comp_deriv_le_add_of_deriv_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : StrictMono (deriv f)) (hφ : ConvexOn ℝ univ φ) (m : ℕ)
    {r p : ℕ} (hp : p ≤ r) (ζ δ : ℕ → ℝ) {x y : ℝ}
    (hxy : deriv (parisiRecursion f (m + r) ζ δ) y =
      deriv (parisiRecursion f r (fun q => ζ (m + q)) fun q => δ (m + q)) x) :
    M(φ, f, r, (fun q => ζ (m + q)), (fun q => δ (m + q)); p) x ≤
      M(φ, f, m + r, ζ, δ; m + p) y := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD r (fun q => ζ (m + q)) fun q => δ (m + q)
  have hK := h1.lipschitzWith_of_abs_deriv_le h2
  have hS := strictMono_deriv_parisiRecursion hf hD hf' r (fun q => ζ (m + q)) fun q => δ (m + q)
  obtain ⟨hm, C, hC⟩ := mean_comp_deriv_bound hf hD hφ r p (fun q => ζ (m + q)) fun q => δ (m + q)
  rw [parisiRecursion_add_levels, (deriv_parisiRecursion h1 h2 m ζ δ).2.2] at hxy
  rw [mean_comp_deriv_add_levels φ f m hp]
  exact le_parisiRecursionMean_of_slope_le hK.continuous.measurable hK.isBigO_one_add_abs hS h2 hm
    hC
    (fun a b c hab hbc => parisiRecursionMean_comp_deriv_slope_le hf hD hf'.monotone hφ hp
      (fun q => ζ (m + q)) (fun q => δ (m + q)) hab hbc) m ζ δ hxy

/-- **A larger variance of the first level increases the means of convex functions of the derivative
at a fixed slope,** at all levels after the first one. The first weight is any number. -/
theorem parisiRecursionMean_comp_deriv_le_of_first_variance (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : StrictMono (deriv f)) (hφ : ConvexOn ℝ univ φ) {r p : ℕ}
    (hp : p ≤ r) (ζ : ℕ → ℝ) {δ δ' : ℕ → ℝ} (hδ0 : δ 0 ^ 2 ≤ δ' 0 ^ 2)
    (hδ : ∀ q < r, δ (1 + q) = δ' (1 + q)) {x y : ℝ}
    (hxy : deriv (parisiRecursion f (1 + r) ζ δ) x = deriv (parisiRecursion f (1 + r) ζ δ') y) :
    M(φ, f, 1 + r, ζ, δ; 1 + p) x ≤ M(φ, f, 1 + r, ζ, δ'; 1 + p) y := by
  obtain ⟨h1, h2, -⟩ := deriv_parisiRecursion hf hD r (fun q => ζ (1 + q)) fun q => δ (1 + q)
  have hK := h1.lipschitzWith_of_abs_deriv_le h2
  obtain ⟨hm, C, hC⟩ := mean_comp_deriv_bound hf hD hφ r p (fun q => ζ (1 + q)) fun q => δ (1 + q)
  have hV := parisiRecursion_congr f (ζ := fun q => ζ (1 + q)) (fun _ _ => rfl) hδ
  have hU := parisiRecursion_congr f (r := r - p) (ζ := fun q => ζ (1 + (p + q)))
    (fun _ _ => rfl) fun q hq => hδ (p + q) (by omega)
  rw [parisiRecursion_add_levels, parisiRecursion_add_levels, ← hV] at hxy
  rw [(deriv_parisiRecursion h1 h2 1 ζ δ).2.2, (deriv_parisiRecursion h1 h2 1 ζ δ').2.2] at hxy
  rw [mean_comp_deriv_add_levels φ f 1 hp, mean_comp_deriv_add_levels φ f 1 hp]
  rw [← hV, ← hU, ← parisiRecursionMean_congr _ _ (r := p) (ζ := fun q => ζ (1 + q))
    (fun _ _ => rfl) fun q hq => hδ q (by omega)]
  exact parisiRecursionMean_one_le_of_sq_le hK.continuous.measurable hK.isBigO_one_add_abs
    (strictMono_deriv_parisiRecursion hf hD hf' r _ _) h2 hm hC
    (fun a b c hab hbc => parisiRecursionMean_comp_deriv_slope_le hf hD hf'.monotone hφ hp
      (fun q => ζ (1 + q)) (fun q => δ (1 + q)) hab hbc) ζ hδ0 hxy

/-- **A larger variance of the first level increases the second moments at a fixed slope.** Compare
`parisiDerivSecondMoment_le_of_first_variance`, where the starting point is fixed, the first weight
is `0` and the terminal function is even. -/
theorem parisiDerivSecondMoment_le_of_first_variance_of_deriv_eq (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : StrictMono (deriv f)) {r p : ℕ} (hp : p ≤ r) (ζ : ℕ → ℝ)
    {δ δ' : ℕ → ℝ} (hδ0 : δ 0 ^ 2 ≤ δ' 0 ^ 2) (hδ : ∀ q < r, δ (1 + q) = δ' (1 + q)) {x y : ℝ}
    (hxy : deriv (parisiRecursion f (1 + r) ζ δ) x = deriv (parisiRecursion f (1 + r) ζ δ') y) :
    parisiDerivSecondMoment f (1 + r) ζ δ (1 + p) x ≤
      parisiDerivSecondMoment f (1 + r) ζ δ' (1 + p) y := by
  simpa only [parisiDerivSecondMoment_def] using
    parisiRecursionMean_comp_deriv_le_of_first_variance hf hD hf' even_two.convexOn_pow hp ζ hδ0
      hδ hxy

end SpinGlasses
