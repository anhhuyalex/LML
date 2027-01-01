/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Concentration.EntropyMethod.SelfBounding
public import TauCeti.Probability.Quantile
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Moments.VarianceLevelSets
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import LeanMachineLearning.ForMathlib.Probability.QuantileLevels

/-!
# Distances between quantiles from the Efron–Stein inequality

Let `f` be a function of independent variables, and let `a < b`. Cut `f` off at the levels `a` and
`b`. The variance of the new function is at least `ℙ (f ≤ a) ℙ (f ≥ b) (b - a)²`. The new function
drops only at the points with `f > a`, so by the Efron–Stein inequality its variance is at most
`v ℙ (f > a)` if `v` bounds the sum of the squared drops of `f`. For two quantiles `a` and `b` this
bounds the distance `b - a`. No integrability of `f` is needed.

## Main results

* `ProbabilityTheory.quantile_sub_quantile_le_sqrt_of_sum_sq_max_le`: bounded squared drops.
* `ProbabilityTheory.quantile_sub_quantile_le_add_sqrt_of_sum_sq_rise_le`: bounded squared rises.
* `ProbabilityTheory.sqrt_quantile_sub_sqrt_quantile_le` and
  `ProbabilityTheory.measureReal_sqrt_median_add_lt_sqrt_le`: self-bounding functions.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 3.6 and Exercises 3.17 and 3.18.
-/

public section

open Function MeasureTheory Set

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ} {a b v : ℝ}

/-- The common step: `f`, cut off at the levels `a` and `b`, has no drops outside `S`. -/
private theorem measureReal_mul_measureReal_mul_sq_sub_le_of_drop (hf : Measurable f)
    (hab : a < b) {S : Set (∀ i, α i)} (hS : MeasurableSet S) (hfS : ∀ x ∉ S, ∀ i y,
      max (min (f x) b) a ≤ max (min (f (update x i y)) b) a)
    (hv : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) :
    (Measure.pi P).real {x | f x ≤ a} * (Measure.pi P).real {x | b ≤ f x} * (b - a) ^ 2 ≤
      v * (Measure.pi P).real S := by
  refine (measureReal_mul_measureReal_mul_sq_sub_le_variance_max_min hf.aemeasurable hab).trans ?_
  have hm : Measurable fun x ↦ max (min (f x) b) a := (hf.min measurable_const).max measurable_const
  refine (memLp_and_variance_pi_le_integral_of_sum_sq_max_le hm
    (V := S.indicator fun _ ↦ v) ((integrable_const v).indicator hS) ?_).2.trans_eq ?_
  · filter_upwards [hv] with x hx
    filter_upwards [hx] with y hy
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      exact (Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (le_max_right _ _) (max_max_min_sub_max_min_zero_le b a _ _) 2).trans hy
    · simp [hxS, fun i ↦ max_eq_right (sub_nonpos.2 (hfS x hxS i (y i)))]
  · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Two levels of a function with bounded squared drops** (Boucheron, Lugosi and Massart, proof of
the inequality (3.4)). If the sum of the squared drops of `f` under a change of single coordinates
is at most `v`, then `ℙ (f ≤ a) ℙ (f ≥ b) (b - a)² ≤ v ℙ (f > a)` for `a < b`. -/
theorem measureReal_mul_measureReal_mul_sq_sub_le_of_sum_sq_max_le (hf : Measurable f) (hab : a < b)
    (hv : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v) :
    (Measure.pi P).real {x | f x ≤ a} * (Measure.pi P).real {x | b ≤ f x} * (b - a) ^ 2 ≤
      v * (Measure.pi P).real {x | a < f x} :=
  measureReal_mul_measureReal_mul_sq_sub_le_of_drop hf hab
    (measurableSet_lt measurable_const hf) (fun _ hx _ _ ↦
    (max_le ((min_le_left _ _).trans (not_lt.1 hx)) le_rfl).trans (le_max_right _ _)) hv

/-- **Two levels of a function with bounded squared rises.** If a change of one coordinate raises
`f` by at most `B`, and the sum of the squared rises is at most `v`, then
`ℙ (f ≤ a) ℙ (f ≥ b) (b - a)² ≤ v ℙ (f > a - B)` for `a < b`. -/
theorem measureReal_mul_measureReal_mul_sq_sub_le_of_sum_sq_rise_le (hf : Measurable f)
    (hab : a < b) {B : ℝ}
    (hB : ∀ x i y, f (update x i y) ≤ f x + B)
    (hv : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f (update x i (y i)) - f x) 0 ^ 2 ≤ v) :
    (Measure.pi P).real {x | f x ≤ a} * (Measure.pi P).real {x | b ≤ f x} * (b - a) ^ 2 ≤
      v * (Measure.pi P).real {x | a - B < f x} := by
  have h := measureReal_mul_measureReal_mul_sq_sub_le_of_drop (P := P) (f := fun x ↦ -f x)
    hf.neg (neg_lt_neg hab)
    (measurableSet_lt (measurable_const (a := a - B)) hf) (fun x hx i y ↦ ?_)
    (by simpa only [neg_sub_neg] using hv)
  · simp only [neg_le_neg_iff, neg_sub_neg] at h
    rwa [mul_comm ((Measure.pi P).real {x | b ≤ f x})] at h
  · have h1 : f (update x i y) ≤ a := by linarith [hB x i y, not_lt.1 (show ¬ a - B < f x from hx)]
    refine (max_le (min_le_right _ _) (neg_le_neg hab.le)).trans ?_
    exact (le_min (neg_le_neg h1) le_rfl).trans (le_max_left _ _)

/-- The step from two levels to two quantiles, for a level `a` above the lower quantile. -/
private theorem quantile_sub_le_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : AEMeasurable g μ) {γ δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 2) (ha : (μ.map g).quantile (1 - γ) ≤ a) (hv : 0 ≤ v)
    (h : μ.real {ω | g ω ≤ a} * μ.real {ω | (μ.map g).quantile (1 - δ) ≤ g ω} *
      ((μ.map g).quantile (1 - δ) - a) ^ 2 ≤ v * μ.real {ω | (μ.map g).quantile (1 - γ) < g ω}) :
    (μ.map g).quantile (1 - δ) - a ≤ √(2 * v * γ / δ) := by
  have hp := le_measureReal_le_of_quantile_map_le hg (sub_lt_self 1 hγ0) ha
  have hq := one_sub_le_measureReal_quantile_map_le hg (sub_pos.2 hδ1)
  have hr := measureReal_quantile_map_lt_le hg (sub_lt_self 1 hγ0)
  rw [sub_sub_cancel] at hq hr
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hδ).2 ?_)
  have h1 : 1 / 2 * δ ≤ μ.real {ω | g ω ≤ a} * μ.real {ω | (μ.map g).quantile (1 - δ) ≤ g ω} :=
    mul_le_mul (by linarith) hq hδ.le (by linarith)
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ((μ.map g).quantile (1 - δ) - a))
  have h3 := mul_le_mul_of_nonneg_left hr hv
  linarith

omit [DecidableEq ι] in
private theorem nonneg_of_ae_sum_sq_le {F : ι → (∀ i, α i) → (∀ i, α i) → ℝ}
    (hv : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P, ∑ i, F i x y ^ 2 ≤ v) : 0 ≤ v := by
  obtain ⟨x, hx⟩ := hv.exists
  obtain ⟨y, hy⟩ := hx.exists
  exact (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hy

/-- **The distance between two quantiles** (Boucheron, Lugosi and Massart, the inequality (3.4),
there with the constant `8`). If the sum of the squared drops of `f` is at most `v`, then the
quantiles of the levels `1 - δ` and `1 - γ` with `γ ≤ 1 / 2` differ by at most `√(2 v γ / δ)`. -/
theorem quantile_sub_quantile_le_sqrt_of_sum_sq_max_le (hf : Measurable f)
    (hv : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ v)
    {γ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2) :
    ((Measure.pi P).map f).quantile (1 - δ) - ((Measure.pi P).map f).quantile (1 - γ) ≤
      √(2 * v * γ / δ) := by
  rcases le_or_gt (((Measure.pi P).map f).quantile (1 - δ))
    (((Measure.pi P).map f).quantile (1 - γ)) with hab | hab
  · exact (sub_nonpos.2 hab).trans (Real.sqrt_nonneg _)
  exact quantile_sub_le_sqrt hf.aemeasurable hδ hδ1 hγ hγ2 le_rfl (nonneg_of_ae_sum_sq_le hv)
    (measureReal_mul_measureReal_mul_sq_sub_le_of_sum_sq_max_le hf hab hv)

/-- **The distance between two quantiles under a bound for the rises** (Boucheron, Lugosi and
Massart, Exercise 3.17). If a change of one coordinate raises `f` by at most `B`, and the sum of the
squared rises is at most `v`, then the quantiles of the levels `1 - δ` and `1 - γ` with `γ ≤ 1 / 2`
differ by at most `B + √(2 v γ / δ)`. -/
theorem quantile_sub_quantile_le_add_sqrt_of_sum_sq_rise_le (hf : Measurable f) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x i y, f (update x i y) ≤ f x + B)
    (hv : ∀ᵐ x ∂Measure.pi P, ∀ᵐ y ∂Measure.pi P,
      ∑ i, max (f (update x i (y i)) - f x) 0 ^ 2 ≤ v)
    {γ δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2) :
    ((Measure.pi P).map f).quantile (1 - δ) - ((Measure.pi P).map f).quantile (1 - γ) ≤
      B + √(2 * v * γ / δ) := by
  rcases le_or_gt (((Measure.pi P).map f).quantile (1 - δ))
    (((Measure.pi P).map f).quantile (1 - γ) + B) with hab | hab
  · linarith [Real.sqrt_nonneg (2 * v * γ / δ)]
  have h := measureReal_mul_measureReal_mul_sq_sub_le_of_sum_sq_rise_le (P := P) hf hab hB hv
  rw [add_sub_cancel_right] at h
  rw [← sub_le_iff_le_add', sub_sub]
  exact quantile_sub_le_sqrt hf.aemeasurable hδ hδ1 hγ hγ2 (le_add_of_nonneg_right hB0)
    (nonneg_of_ae_sum_sq_le hv) h

/-- **Two levels of a self-bounding function:**
`ℙ (f ≤ a) ℙ (f ≥ b) (b - a)² ≤ (b + 1) ℙ (f > a)` for `a < b` and `0 ≤ b`. -/
theorem measureReal_mul_measureReal_mul_sq_sub_le_of_isSelfBounding {g : ι → (∀ i, α i) → ℝ}
    (h : TauCeti.IsSelfBounding f g) (hf : Measurable f) (hg : ∀ i, Measurable (g i)) (hab : a < b)
    (hb : 0 ≤ b) :
    (Measure.pi P).real {x | f x ≤ a} * (Measure.pi P).real {x | b ≤ f x} * (b - a) ^ 2 ≤
      (b + 1) * (Measure.pi P).real {x | a < f x} := by
  obtain ⟨hgi, hfg, hsum⟩ := TauCeti.isSelfBounding_def.1 h
  refine (measureReal_mul_measureReal_mul_sq_sub_le_variance_max_min hf.aemeasurable hab).trans ?_
  have hm {u : (∀ i, α i) → ℝ} (hu : Measurable u) : Measurable fun x ↦ max (min (u x) b) a :=
    (hu.min measurable_const).max measurable_const
  have hS : MeasurableSet {x | a < f x} := measurableSet_lt measurable_const hf
  refine (memLp_and_variance_pi_le_integral_of_sum_sq_sub_le (hm hf)
    (V := {x | a < f x}.indicator fun _ ↦ b + 1) ((integrable_const (b + 1)).indicator hS)
    (fun i ↦ hm (hg i)) (fun i x y ↦ by rw [hgi]) (ae_of_all _ fun x ↦ ?_)).2.trans_eq ?_
  · by_cases hx : a < f x
    · rw [indicator_of_mem (show x ∈ {x | a < f x} from hx)]
      rcases le_or_gt (b + 1) (f x) with hxb | hxb
      · refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans_le (by linarith)
        rw [min_eq_right (by linarith), min_eq_right (by linarith [(hfg i x).2]), sub_self,
          zero_pow two_ne_zero]
      · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ((hsum x).trans hxb.le)
        refine (sq_le_sq' ?_ (abs_le.1 (abs_max_min_sub_max_min_le b a (f x) (g i x))).2).trans ?_
        · exact (neg_nonpos.2 (abs_nonneg _)).trans (sub_nonneg.2
            (max_le_max_right a (min_le_min_right b (by linarith [(hfg i x).1]))))
        · rw [sq_abs]
          nlinarith [hfg i x]
    · rw [indicator_of_notMem (show x ∉ {x | a < f x} from hx)]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).le
      rw [max_eq_right ((min_le_left _ _).trans (not_lt.1 hx)),
        max_eq_right ((min_le_left _ _).trans
        (by linarith [(hfg i x).1, not_lt.1 hx])), sub_self, zero_pow two_ne_zero]
  · rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- **The distance between the square roots of two quantiles of a self-bounding function** is at
most `2 √(γ / δ)` for the levels `1 - δ ≥ 1 - γ ≥ 1 / 2`. -/
theorem sqrt_quantile_sub_sqrt_quantile_le {g : ι → (∀ i, α i) → ℝ}
    (h : TauCeti.IsSelfBounding f g) (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    {γ δ : ℝ} (hδ : 0 < δ) (hδγ : δ ≤ γ) (hγ2 : γ ≤ 1 / 2) :
    √(((Measure.pi P).map f).quantile (1 - δ)) - √(((Measure.pi P).map f).quantile (1 - γ)) ≤
      2 * √(γ / δ) := by
  set a := ((Measure.pi P).map f).quantile (1 - γ)
  set b := ((Measure.pi P).map f).quantile (1 - δ)
  have hr : 1 ≤ γ / δ := (one_le_div hδ).2 hδγ
  have hr1 : 1 ≤ √(γ / δ) := Real.one_le_sqrt.2 hr
  rcases le_or_gt b 1 with hb1 | hb1
  · linarith [Real.sqrt_nonneg a, Real.sqrt_le_one.2 hb1]
  rcases le_or_gt b a with hab | hab
  · linarith [Real.sqrt_le_sqrt hab]
  have ha0 : 0 ≤ a := by
    by_contra! ha
    have h1 := le_measureReal_le_of_quantile_map_le (μ := Measure.pi P) (c := a) hf.aemeasurable
      (by linarith : 1 - γ < 1) le_rfl
    have h2 : {x | f x ≤ a} = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (ha.trans_le (h.nonneg x)).not_ge hx
    rw [h2, measureReal_empty] at h1
    linarith
  have h1 := quantile_sub_le_sqrt hf.aemeasurable hδ (by linarith) (hδ.trans_le hδγ) hγ2 le_rfl
    (by linarith)
    (measureReal_mul_measureReal_mul_sq_sub_le_of_isSelfBounding (P := P) h hf hg hab
      (by linarith))
  have hγ0 := hδ.trans_le hδγ
  have h2 := (Real.le_sqrt (sub_nonneg.2 hab.le) (by positivity)).1 h1
  have h3 : (√b - √a) ^ 2 * b ≤ (b - a) ^ 2 := by
    have := Real.sq_sqrt_sub_le (one_pos.trans hb1) (Real.sqrt_nonneg a)
    rwa [Real.sq_sqrt ha0, le_div_iff₀ (one_pos.trans hb1)] at this
  have h4 : (√b - √a) ^ 2 ≤ 4 * (γ / δ) := by
    refine le_of_mul_le_mul_right (h3.trans (h2.trans ?_)) (one_pos.trans hb1)
    rw [mul_div_assoc]
    nlinarith [one_pos.trans_le hr]
  calc √b - √a ≤ √(4 * (γ / δ)) := Real.le_sqrt_of_sq_le h4
    _ = 2 * √(γ / δ) := by
      rw [Real.sqrt_mul (by norm_num), (by norm_num : (4 : ℝ) = 2 ^ 2), Real.sqrt_sq two_pos.le]

/-- **A self-bounding function above its median** (corrected form of Boucheron, Lugosi and Massart,
Exercise 3.18): with the median `M`, `ℙ (√f > √M + 3 k) ≤ 2⁻⁽ᵏ⁺¹⁾`. The bound printed there,
exponential in `√t` for `ℙ (f > M + t)` with a universal constant, is false for binomial variables.
-/
theorem measureReal_sqrt_median_add_lt_sqrt_le {g : ι → (∀ i, α i) → ℝ}
    (h : TauCeti.IsSelfBounding f g) (hf : Measurable f) (hg : ∀ i, Measurable (g i)) (k : ℕ) :
    (Measure.pi P).real {x | √(((Measure.pi P).map f).quantile (1 / 2)) + 3 * k < √(f x)} ≤
      (1 / 2) ^ (k + 1) := by
  have h1 : √(((Measure.pi P).map f).quantile (1 - (1 / 2) ^ (k + 1))) ≤
      √(((Measure.pi P).map f).quantile (1 / 2)) + 3 * k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
      have h2 := sqrt_quantile_sub_sqrt_quantile_le (P := P) h hf hg
        (γ := (1 / 2) ^ (k + 1)) (δ := (1 / 2) ^ (k + 1 + 1)) (by positivity)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _))
        (pow_le_of_le_one (by norm_num) (by norm_num) k.succ_ne_zero)
      have h3 : (1 / 2 : ℝ) ^ (k + 1) / (1 / 2) ^ (k + 1 + 1) = 2 := by
        rw [pow_succ _ (k + 1)]
        field_simp
      have h4 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      rw [h3] at h2
      push_cast
      linarith
  have h5 := measureReal_quantile_map_lt_le (μ := Measure.pi P) hf.aemeasurable
    (sub_lt_self 1 (by positivity) : 1 - (1 / 2 : ℝ) ^ (k + 1) < 1)
  rw [sub_sub_cancel] at h5
  refine (measureReal_mono fun x hx ↦ ?_).trans h5
  exact lt_of_not_ge fun h6 ↦ (h1.trans_lt hx).not_ge (Real.sqrt_le_sqrt h6)

end ProbabilityTheory
