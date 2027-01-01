/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.BennettVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Exponential moments of functions with one-sided increments

Let `f` and `F` be bounded functions of independent variables `x i`, with
`f x ≤ F y + ∑ i, r i x (y i)` for all points `x` and `y`. Let the increments satisfy `r i x y ≤ b`
and `r i x (x i) ≤ 0`. Then for `l ≥ 0`

  `l ∫ f + log ∫ exp (-l F) ≤ (exp (b l) - b l - 1) / b² ∫ ∑ i, ∫ (r i x y)₊² dP i(y) dP(x)`.

For `f = F` this bounds the exponential moments of the lower tail of `f`. No coordinate is singled
out in the hypothesis, as it would be for bounded differences: the point `y` replaces all
coordinates of `x`, and the increments depend on `x` only through the sum. This is the situation of
a supremum `f x = ⨆ s, ∑ i, X s i (x i)`, where `r i x y = X s i (x i) - X s i y` for a maximizer
`s` at the point `x`; see `SupremumLowerTail.lean`.

## Main results

* `ProbabilityTheory.mul_integral_add_log_integral_exp_neg_le_integral_sq_max`: one variable.
* `ProbabilityTheory.mul_integral_add_log_integral_exp_neg_pi_le`: independent variables.

## Implementation notes

The inequality for one variable is Bennett's inequality for a truncation of `F`, and the induction
over the variables uses only Jensen's and Fubini's theorems. P.-M. Samson derives the bound for
suprema from an inequality for infimum-convolutions with a sharper cost, in which the increments
need no common bound `b`.

## References

* P.-M. Samson, *Infimum-convolution description of concentration properties of product probability
  measures, with applications*, Ann. Inst. H. Poincaré Probab. Statist. 43 (2007), 321–338.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 12.11.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

section OneVariable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f F G : Ω → ℝ} {b C l : ℝ}

/-- Bennett's inequality for the lower tail, with the variance. -/
private lemma mul_integral_add_log_integral_exp_neg_le (hG : Measurable G) (hGC : ∀ x, |G x| ≤ C)
    (hb : 0 < b) (hl : 0 ≤ l) (hGb : ∀ x y, G x - G y ≤ b) :
    l * ∫ x, G x ∂μ + log (∫ x, exp (-l * G x) ∂μ) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 * Var[G; μ] := by
  have hL : MemLp G 2 μ := .of_bound hG.aestronglyMeasurable C (.of_forall hGC)
  have hi := hL.integrable one_le_two
  set m := ∫ x, G x ∂μ with hm
  have hY : MemLp (fun x ↦ m - G x) 2 μ := (memLp_const m).sub hL
  have h := mgf_le_one_add_mul_of_le hY (by
    rw [integral_sub (integrable_const _) hi]
    simp [hm]) hb.ne' hl (.of_forall fun y ↦ by
      have h1 := integral_mono (hi.sub (integrable_const (G y))) (integrable_const b)
        fun x ↦ hGb x y
      simpa [integral_sub hi (integrable_const _)] using h1)
  rw [variance_const_sub hL.aestronglyMeasurable m] at h
  have h1 : mgf (fun x ↦ m - G x) μ l = exp (l * m) * ∫ x, exp (-l * G x) ∂μ := by
    rw [mgf, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [← exp_add]
    ring_nf
  have hpos : 0 < ∫ x, exp (-l * G x) ∂μ := integral_exp_pos (by
    exact integrable_exp_mul_of_mem_Icc hG.aemeasurable (.of_forall fun x ↦ abs_le.1 (hGC x)))
  rw [h1] at h
  have h2 := log_le_log (by positivity) (h.trans ((add_comm _ _).trans_le (add_one_le_exp _)))
  rw [log_mul (exp_pos _).ne' hpos.ne', log_exp, log_exp] at h2
  exact h2.trans_eq (by ring)

private lemma convexOn_sq_max_sub (a : ℝ) : ConvexOn ℝ univ fun c : ℝ ↦ max (c - a) 0 ^ 2 :=
  (((convexOn_id convex_univ).sub (concaveOn_const a convex_univ)).sup
    (convexOn_const 0 convex_univ)).pow (fun _ _ ↦ le_max_right _ _) 2

/-- A concave function of the level `c`, for a bounded function `F`. -/
private lemma concaveOn_mul_sub_integral_sq_max (hF : Measurable F) (hFC : ∀ x, |F x| ≤ C)
    {k : ℝ} (hk : 0 ≤ k) :
    ConcaveOn ℝ univ fun c ↦ l * c - k * ∫ y, max (c - F y) 0 ^ 2 ∂μ := by
  have hi (c : ℝ) : Integrable (fun y ↦ max (c - F y) 0 ^ 2) μ := by
    refine .of_bound (C := (|c| + C) ^ 2) (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2
    · linarith [le_abs_self c, (abs_le.1 (hFC y)).1]
    · linarith [abs_nonneg c, (abs_nonneg _).trans (hFC y)]
  have h2 : ConvexOn ℝ univ fun c ↦ ∫ y, max (c - F y) 0 ^ 2 ∂μ := by
    refine ⟨convex_univ, fun c _ d _ p q hp hq hpq ↦ ?_⟩
    simp only [smul_eq_mul, ← integral_const_mul]
    rw [← integral_add ((hi c).const_mul p) ((hi d).const_mul q)]
    exact integral_mono (hi _) (((hi c).const_mul p).add ((hi d).const_mul q)) fun y ↦
      (convexOn_sq_max_sub (F y)).2 (mem_univ c) (mem_univ d) hp hq hpq
  exact ((LinearMap.mulLeft ℝ l).concaveOn convex_univ).sub (h2.smul hk)

omit mΩ in
/-- **Truncation at the maximum of a concave function.** Let `f ≤ F`, and let `f` have its values in
a compact interval. For the point `t` of this interval at which the concave function `u` is largest,
`u (f x) ≤ u (min (F x) t)` for every `x`. -/
private lemma exists_forall_le_comp_min {u : ℝ → ℝ} (hu : ConcaveOn ℝ univ u) {a d : ℝ}
    (had : a ≤ d) (hf : ∀ x, f x ∈ Icc a d) (hle : ∀ x, f x ≤ F x) :
    ∃ t ∈ Icc a d, ∀ x, u (f x) ≤ u (min (F x) t) := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 had)
    ((hu.continuousOn isOpen_univ).mono (subset_univ _))
  refine ⟨t, ht, fun x ↦ ?_⟩
  rcases le_total (F x) t with h | h
  · have h1 := hu.min_le_of_mem_Icc (mem_univ (f x)) (mem_univ t) ⟨hle x, h⟩
    rwa [min_eq_left (hmax (hf x)), ← min_eq_left h] at h1
  · rw [min_eq_right h]
    exact hmax (hf x)

/-- The mean squared positive part of a difference is an integrable function of the first point. -/
private lemma integrable_integral_sq_max_sub {h : Ω → ℝ} (hh : Measurable h) (hF : Measurable F)
    (hhC : ∀ x, |h x| ≤ C) (hFC : ∀ x, |F x| ≤ C) :
    Integrable (fun x ↦ ∫ y, max (h x - F y) 0 ^ 2 ∂μ) μ := by
  have hm : Measurable fun z : Ω × Ω ↦ max (h z.1 - F z.2) 0 ^ 2 := by fun_prop
  refine (Integrable.of_bound (μ := μ.prod μ) (C := (C + C) ^ 2) hm.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)).integral_prod_left
  rw [norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2
  · linarith [(abs_le.1 (hhC z.1)).2, (abs_le.1 (hFC z.2)).1]
  · linarith [(abs_nonneg _).trans (hFC z.2)]

/-- **One-sided increments, one variable.** Let `f ≤ F` and `f x - F y ≤ b` for all `x` and `y`.
Then `l ∫ f + log ∫ exp (-l F)` is at most `(exp (b l) - b l - 1) / b²` times the mean of
`(f x - F y)₊²` for independent `x` and `y`. For `f = F` this is Bennett's inequality. -/
theorem mul_integral_add_log_integral_exp_neg_le_integral_sq_max (hf : Measurable f)
    (hF : Measurable F) (hfC : ∀ x, |f x| ≤ C) (hFC : ∀ x, |F x| ≤ C) (hle : ∀ x, f x ≤ F x)
    (hb : 0 < b) (hl : 0 ≤ l) (hfF : ∀ x y, f x - F y ≤ b) :
    l * ∫ x, f x ∂μ + log (∫ x, exp (-l * F x) ∂μ) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 * ∫ x, ∫ y, max (f x - F y) 0 ^ 2 ∂μ ∂μ := by
  have hk : 0 ≤ (exp (b * l) - b * l - 1) / b ^ 2 :=
    div_nonneg (by linarith [add_one_le_exp (b * l)]) (sq_nonneg b)
  set k := (exp (b * l) - b * l - 1) / b ^ 2 with hkdef
  set u : ℝ → ℝ := fun c ↦ l * c - k * ∫ y, max (c - F y) 0 ^ 2 ∂μ with hu
  have hcon : ConcaveOn ℝ univ u := concaveOn_mul_sub_integral_sq_max hF hFC hk
  have := nonempty_of_isProbabilityMeasure μ
  have hbdd : BddAbove (range f) := ⟨C, forall_mem_range.2 fun x ↦ (abs_le.1 (hfC x)).2⟩
  have x₀ := Classical.arbitrary Ω
  obtain ⟨t, ht, hup⟩ := exists_forall_le_comp_min hcon
    ((abs_le.1 (hfC x₀)).1.trans (le_ciSup hbdd x₀))
    (fun x ↦ ⟨(abs_le.1 (hfC x)).1, le_ciSup hbdd x⟩) hle
  set G : Ω → ℝ := fun x ↦ min (F x) t with hG
  have hGm : Measurable G := hF.min measurable_const
  have htC : |t| ≤ C := abs_le.2 ⟨ht.1, ht.2.trans (ciSup_le fun x ↦ (abs_le.1 (hfC x)).2)⟩
  have hGC (x : Ω) : |G x| ≤ C := abs_le.2
    ⟨le_min (abs_le.1 (hFC x)).1 ht.1, (min_le_left _ _).trans (abs_le.1 (hFC x)).2⟩
  have hGb (x y : Ω) : G x - G y ≤ b := by
    have h1 : t ≤ F y + b := ht.2.trans (ciSup_le fun x ↦ by linarith [hfF x y])
    have h2 : G x ≤ t := min_le_right _ _
    rcases min_choice (F y) t with h | h <;> simp only [hG] at h2 ⊢ <;> rw [h] <;> linarith
  have hGF (x y : Ω) : max (G x - F y) 0 = max (G x - G y) 0 := by
    rcases le_total (F y) t with h | h
    · simp only [hG, min_eq_left h]
    · have h2 : G x ≤ t := min_le_right _ _
      have h3 : G y = t := min_eq_right h
      rw [h3, max_eq_right (by linarith), max_eq_right (by linarith)]
  have hint {h : Ω → ℝ} (hh : Measurable h) (hhC : ∀ x, |h x| ≤ C) :
      Integrable (fun x ↦ u (h x)) μ ∧ ∫ x, u (h x) ∂μ =
        l * ∫ x, h x ∂μ - k * ∫ x, ∫ y, max (h x - F y) 0 ^ 2 ∂μ ∂μ := by
    have h1 : Integrable h μ := .of_bound hh.aestronglyMeasurable C (.of_forall hhC)
    have h2 := integrable_integral_sq_max_sub (μ := μ) hh hF hhC hFC
    refine ⟨(h1.const_mul l).sub (h2.const_mul k), ?_⟩
    simp only [hu]
    rw [integral_sub (h1.const_mul l) (h2.const_mul k), integral_const_mul, integral_const_mul]
  have h1 := integral_mono (hint hf hfC).1 (hint hGm hGC).1 hup
  rw [(hint hf hfC).2, (hint hGm hGC).2] at h1
  simp only [hGF] at h1
  rw [integral_integral_sq_max_sub_eq_variance
    (.of_bound hGm.aestronglyMeasurable C (.of_forall hGC))] at h1
  have h2 := mul_integral_add_log_integral_exp_neg_le (μ := μ) hGm hGC hb hl hGb
  have hexp {h : Ω → ℝ} (hh : Measurable h) (hhC : ∀ x, |h x| ≤ C) :
      Integrable (fun x ↦ exp (-l * h x)) μ :=
    integrable_exp_mul_of_mem_Icc hh.aemeasurable (.of_forall fun x ↦ abs_le.1 (hhC x))
  have h3 := log_le_log (integral_exp_pos (hexp hF hFC)) (integral_mono (hexp hF hFC) (hexp hGm hGC)
    fun x ↦ exp_le_exp.2 (mul_le_mul_of_nonpos_left (min_le_left (F x) t) (neg_nonpos.2 hl)))
  linarith

end OneVariable

section Product

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {ν : Measure A} {μ : Measure Ω}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {b B C l : ℝ}

omit [IsProbabilityMeasure ν] in
private lemma integrable_of_abs_le [IsFiniteMeasure ν] {φ : A → ℝ} (hφ : Measurable φ)
    (hφC : ∀ a, |φ a| ≤ C) : Integrable φ ν :=
  .of_bound hφ.aestronglyMeasurable C (.of_forall hφC)

private lemma abs_integral_le {φ : A → ℝ} (hφC : ∀ a, |φ a| ≤ C) : |∫ a, φ a ∂ν| ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := φ) (.of_forall hφC)

omit [IsProbabilityMeasure ν] [MeasurableSpace A] in
private lemma abs_sq_max_le {φ : A → ℝ} (hφC : ∀ a, |φ a| ≤ C) (a : A) :
    |max (φ a) 0 ^ 2| ≤ C ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (abs_le.1 (hφC a)).2
    ((abs_nonneg _).trans (hφC a))) 2

private lemma abs_neg_log_integral_exp_div_le {φ : A → ℝ} (hφ : Measurable φ)
    (hφC : ∀ a, |φ a| ≤ C) (hl : 0 < l) : |-(log (∫ a, exp (-l * φ a) ∂ν) / l)| ≤ C := by
  rw [abs_neg, abs_div, abs_of_pos hl]
  refine (div_le_iff₀' hl).2 ?_
  refine MeasureTheory.abs_log_integral_exp_le_of_ae_abs_le (hφ.const_mul _).aemeasurable
    (.of_forall fun a ↦ ?_)
  rw [abs_mul, abs_neg, abs_of_pos hl]
  exact mul_le_mul_of_nonneg_left (hφC a) hl.le

/-- Jensen's inequality for the squared positive part. -/
private lemma sq_max_le_integral_of_le {φ : A → ℝ} (hφ : Measurable φ) (hφC : ∀ a, |φ a| ≤ C)
    {u : ℝ} (hu : u ≤ ∫ a, φ a ∂ν) : max u 0 ^ 2 ≤ ∫ a, max (φ a) 0 ^ 2 ∂ν := by
  have h := (convexOn_sq_max_sub 0).map_integral_le (μ := ν) (f := φ) (by fun_prop) isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) (integrable_of_abs_le hφ hφC)
    (by simpa [Function.comp_def] using integrable_of_abs_le (by fun_prop) (abs_sq_max_le hφC))
  simp only [sub_zero] at h
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hu) 2).trans h

/-- The increments of the functions of the last variable are averages of the increments `r`. -/
private lemma integral_integral_sq_max_le_of_sub_le {r : A × Ω → Ω → ℝ} {g H : Ω → ℝ}
    (hr : Measurable fun z : (A × Ω) × Ω ↦ r z.1 z.2) (hrC : ∀ p y, |r p y| ≤ C)
    (hg : Measurable g) (hH : Measurable H) (hgB : ∀ x, |g x| ≤ B) (hHB : ∀ y, |H y| ≤ B)
    (h : ∀ x y, g x - H y ≤ ∫ a, r (a, x) y ∂ν) :
    ∫ x, ∫ y, max (g x - H y) 0 ^ 2 ∂μ ∂μ ≤ ∫ p, ∫ y, max (r p y) 0 ^ 2 ∂μ ∂ν.prod μ := by
  have hS : Integrable (fun z : (A × Ω) × Ω ↦ max (r z.1 z.2) 0 ^ 2) ((ν.prod μ).prod μ) :=
    integrable_of_abs_le (by fun_prop) fun z ↦ abs_sq_max_le (hrC z.1) z.2
  rw [integral_prod_symm _ hS.integral_prod_left]
  refine integral_mono (integrable_integral_sq_max_sub hg hH hgB hHB)
    hS.integral_prod_left.integral_prod_right fun x ↦ ?_
  have h1 : Integrable (Function.uncurry fun a y ↦ max (r (a, x) y) 0 ^ 2) (ν.prod μ) :=
    integrable_of_abs_le (by fun_prop) fun z ↦ abs_sq_max_le (hrC (z.1, x)) z.2
  simp only
  rw [integral_integral_swap h1]
  refine integral_mono (integrable_of_abs_le (C := (B + B) ^ 2) (by fun_prop)
    (abs_sq_max_le fun y ↦ (abs_sub _ _).trans (add_le_add (hgB x) (hHB y))))
    h1.integral_prod_right fun y ↦ ?_
  exact sq_max_le_integral_of_le (by fun_prop) (fun a ↦ hrC (a, x) y) (h x y)

private lemma integral_exp_neg_mul_neg_log_div {F : A × Ω → ℝ} (hF : Measurable F)
    (hFC : ∀ p, |F p| ≤ C) (hl : 0 < l) :
    ∫ y, exp (-l * -(log (∫ a, exp (-l * F (a, y)) ∂ν) / l)) ∂μ =
      ∫ p, exp (-l * F p) ∂ν.prod μ := by
  rw [integral_prod_symm _ (integrable_exp_mul_of_mem_Icc hF.aemeasurable
    (.of_forall fun p ↦ abs_le.1 (hFC p)))]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have h1 (u : ℝ) : -l * -(u / l) = u := by field_simp
  simp only [h1]
  exact exp_log (integral_exp_pos (integrable_exp_mul_of_mem_Icc
    (Measurable.aemeasurable (by fun_prop)) (.of_forall fun a ↦ abs_le.1 (hFC (a, y)))))

/-- **One-sided increments, one step of the induction.** The functions `f` and `F` depend on two
variables. For fixed values `x` and `y` of the second variable of `f` and of `F`, the hypothesis is
the inequality for the first variable, where the increment `r (·, x) y` is subtracted from `f`. -/
private lemma mul_integral_add_log_integral_exp_neg_prod_le {f F W : A × Ω → ℝ}
    {r : A × Ω → Ω → ℝ} (hf : Measurable f) (hF : Measurable F) (hW : Measurable W)
    (hr : Measurable fun z : (A × Ω) × Ω ↦ r z.1 z.2) (hfC : ∀ p, |f p| ≤ C)
    (hFC : ∀ p, |F p| ≤ C) (hWC : ∀ p, |W p| ≤ C) (hrC : ∀ p y, |r p y| ≤ C)
    (hr0 : ∀ p, r p p.2 ≤ 0) (hrb : ∀ p y, r p y ≤ b) (hb : 0 < b) (hl : 0 < l)
    (h : ∀ x y, l * ∫ a, (f (a, x) - r (a, x) y) ∂ν + log (∫ a, exp (-l * F (a, y)) ∂ν) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 * ∫ a, W (a, x) ∂ν) :
    l * ∫ p, f p ∂ν.prod μ + log (∫ p, exp (-l * F p) ∂ν.prod μ) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 *
        (∫ p, W p ∂ν.prod μ + ∫ p, ∫ y, max (r p y) 0 ^ 2 ∂μ ∂ν.prod μ) := by
  have hk : 0 ≤ (exp (b * l) - b * l - 1) / b ^ 2 :=
    div_nonneg (by linarith [add_one_le_exp (b * l)]) (sq_nonneg b)
  set k := (exp (b * l) - b * l - 1) / b ^ 2
  set g : Ω → ℝ := fun x ↦ ∫ a, f (a, x) ∂ν - k / l * ∫ a, W (a, x) ∂ν with hg
  set H : Ω → ℝ := fun y ↦ -(log (∫ a, exp (-l * F (a, y)) ∂ν) / l) with hH
  have hgm : Measurable g := hf.stronglyMeasurable.integral_prod_left'.measurable.sub
    (hW.stronglyMeasurable.integral_prod_left'.measurable.const_mul _)
  have hHm : Measurable H := ((Measurable.stronglyMeasurable (by fun_prop :
    Measurable fun p : A × Ω ↦ exp (-l * F p))).integral_prod_left'.measurable.log.div_const l).neg
  have hkl : 0 ≤ k / l := div_nonneg hk hl.le
  have hgC (x : Ω) : |g x| ≤ C + k / l * C := by
    refine (abs_sub _ _).trans (add_le_add (abs_integral_le fun a ↦ hfC (a, x)) ?_)
    rw [abs_mul, abs_of_nonneg hkl]
    exact mul_le_mul_of_nonneg_left (abs_integral_le fun a ↦ hWC (a, x)) hkl
  have hHC (y : Ω) : |H y| ≤ C + k / l * C :=
    (abs_neg_log_integral_exp_div_le (by fun_prop) (fun a ↦ hFC (a, y)) hl).trans
      (le_add_of_nonneg_right (mul_nonneg hkl ((abs_nonneg _).trans (abs_integral_le (ν := ν)
        fun a ↦ hWC (a, y)))))
  have hgH (x y : Ω) : g x - H y ≤ ∫ a, r (a, x) y ∂ν := by
    have h1 := h x y
    rw [integral_sub (integrable_of_abs_le (by fun_prop) fun a ↦ hfC (a, x))
      (integrable_of_abs_le (by fun_prop) fun a ↦ hrC (a, x) y)] at h1
    have h2 (u w L : ℝ) : l * (u - k / l * w - -(L / l)) = l * u - k * w + L := by
      field_simp
      ring
    exact le_of_mul_le_mul_left ((h2 _ _ _).trans_le (by linarith)) hl
  have hrm (x y : Ω) : ∫ a, r (a, x) y ∂ν ≤ b := by
    have h1 := integral_mono (μ := ν) (integrable_of_abs_le (by fun_prop) fun a ↦ hrC (a, x) y)
      (integrable_const b) fun a ↦ hrb (a, x) y
    simpa using h1
  have key := mul_integral_add_log_integral_exp_neg_le_integral_sq_max (μ := μ) hgm hHm hgC hHC
    (fun x ↦ sub_nonpos.1 ((hgH x x).trans (integral_nonpos fun a ↦ hr0 (a, x)))) hb hl.le
    fun x y ↦ (hgH x y).trans (hrm x y)
  rw [integral_exp_neg_mul_neg_log_div hF hFC hl] at key
  have h1 : l * ∫ x, g x ∂μ + k * ∫ p, W p ∂ν.prod μ = l * ∫ p, f p ∂ν.prod μ := by
    have hfi := integrable_of_abs_le (ν := ν.prod μ) hf hfC
    have hWi := integrable_of_abs_le (ν := ν.prod μ) hW hWC
    rw [integral_prod_symm _ hfi, integral_prod_symm _ hWi, hg]
    rw [integral_sub hfi.integral_prod_right (hWi.integral_prod_right.const_mul _),
      integral_const_mul]
    field_simp
    ring
  have h2 := mul_le_mul_of_nonneg_left
    (integral_integral_sq_max_le_of_sub_le (μ := μ) hr hrC hgm hHm hgC hHC hgH) hk
  linarith

end Product

section Pi

variable {b C l : ℝ}

/-- The step of the induction for a product over `Option I`. -/
private lemma mul_integral_add_log_integral_exp_neg_pi_option_le {I : Type*} [Fintype I]
    {β : Option I → Type*} [∀ i, MeasurableSpace (β i)] {P : ∀ i, Measure (β i)}
    [∀ i, IsProbabilityMeasure (P i)] {f F : (∀ i, β i) → ℝ} {r : ∀ i, (∀ j, β j) → β i → ℝ}
    (hb : 0 < b) (hl : 0 < l) (hf : Measurable f) (hF : Measurable F)
    (hr : ∀ i, Measurable fun z : (∀ j, β j) × β i ↦ r i z.1 z.2) (hfC : ∀ x, |f x| ≤ C)
    (hFC : ∀ x, |F x| ≤ C) (hrC : ∀ i x y, |r i x y| ≤ C) (hr0 : ∀ i x, r i x (x i) ≤ 0)
    (hrb : ∀ i x y, r i x y ≤ b)
    (h : let e := (MeasurableEquiv.piOptionEquivProd β).symm
      ∀ x y, l * ∫ a, (f (e (a, x)) - r none (e (a, x)) y) ∂Measure.pi (fun i ↦ P (some i)) +
          log (∫ a, exp (-l * F (e (a, y))) ∂Measure.pi fun i ↦ P (some i)) ≤
        (exp (b * l) - b * l - 1) / b ^ 2 * ∫ a, ∑ i : I, ∫ z, max (r (some i) (e (a, x)) z) 0 ^ 2
          ∂P (some i) ∂Measure.pi fun i ↦ P (some i)) :
    l * ∫ x, f x ∂Measure.pi P + log (∫ x, exp (-l * F x) ∂Measure.pi P) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 *
        ∫ x, ∑ i, ∫ y, max (r i x y) 0 ^ 2 ∂P i ∂Measure.pi P := by
  set e := (MeasurableEquiv.piOptionEquivProd β).symm
  have hp := measurePreserving_piOptionEquivProd_symm P
  have hrm (i : Option I) : Measurable fun z : ((∀ i : I, β (some i)) × β none) × β i ↦
      r i (e z.1) z.2 := (hr i).comp ((e.measurable.comp measurable_fst).prodMk measurable_snd)
  have hS (i : Option I) : Measurable fun p ↦ ∫ y, max (r i (e p) y) 0 ^ 2 ∂P i :=
    (((hrm i).max measurable_const).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hSC (i : Option I) (p) : |∫ y, max (r i (e p) y) 0 ^ 2 ∂P i| ≤ C ^ 2 :=
    abs_integral_le fun y ↦ abs_sq_max_le (hrC i (e p)) y
  have hCD : C ≤ |C| + Fintype.card I * C ^ 2 :=
    (le_abs_self C).trans (le_add_of_nonneg_right (by positivity))
  have hWD (p) : |∑ i : I, ∫ y, max (r (some i) (e p) y) 0 ^ 2 ∂P (some i)| ≤
      |C| + Fintype.card I * C ^ 2 := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hSC (some i) p).trans (by simp))
  have hWm : Measurable fun p ↦ ∑ i : I, ∫ y, max (r (some i) (e p) y) 0 ^ 2 ∂P (some i) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hS (some i)
  have hstep := mul_integral_add_log_integral_exp_neg_prod_le (ν := Measure.pi fun i ↦ P (some i))
    (μ := P none) (r := fun p y ↦ r none (e p) y) (hf.comp e.measurable) (hF.comp e.measurable)
    hWm (hrm none) (fun p ↦ (hfC _).trans hCD) (fun p ↦ (hFC _).trans hCD) hWD
    (fun p y ↦ (hrC _ _ _).trans hCD) (fun p ↦ hr0 none (e p)) (fun p y ↦ hrb _ _ _) hb hl h
  rw [← hp.integral_comp', ← hp.integral_comp', ← hp.integral_comp']
  refine hstep.trans_eq ?_
  rw [← integral_add (integrable_of_abs_le hWm hWD) (integrable_of_abs_le (hS none) (hSC none))]
  simp only [Fintype.sum_option, add_comm, e]

/-- The case `0 < l` of `mul_integral_add_log_integral_exp_neg_pi_le`. -/
private lemma mul_integral_add_log_integral_exp_neg_pi_le_of_pos {ι : Type*} [fi : Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f F : (∀ i, α i) → ℝ}
    {r : ∀ i, (∀ j, α j) → α i → ℝ} (hb : 0 < b) (hl : 0 < l)
    (hf : Measurable f) (hF : Measurable F)
    (hr : ∀ i, Measurable fun z : (∀ j, α j) × α i ↦ r i z.1 z.2)
    (hfC : ∀ x, |f x| ≤ C) (hFC : ∀ x, |F x| ≤ C) (hrC : ∀ i x y, |r i x y| ≤ C)
    (hr0 : ∀ i x, r i x (x i) ≤ 0) (hrb : ∀ i x y, r i x y ≤ b)
    (h : ∀ x y, f x ≤ F y + ∑ i, r i x (y i)) :
    l * ∫ x, f x ∂Measure.pi P + log (∫ x, exp (-l * F x) ∂Measure.pi P) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 *
        ∫ x, ∑ i, ∫ y, max (r i x y) 0 ^ 2 ∂P i ∂Measure.pi P := by
  revert α C
  -- Make the family explicit so elaboration does not introduce it before induction.
  change ∀ (C : ℝ) (β : ι → Type _), _
  refine Fintype.induction_empty_option ?_ ?_ ?_ ι (h_fintype := fi)
  · intro I J _ g ih C β _ P _ f F r hf hF hr hfC hFC hrC hr0 hrb h
    let := Fintype.ofEquiv J g.symm
    let e := MeasurableEquiv.piCongrLeft β g
    have hp := measurePreserving_piCongrLeft P g
    have he (x : ∀ i, β (g i)) (i : I) : e x (g i) = x i := Equiv.piCongrLeft_apply_apply β g x i
    have hrec := ih C (fun i ↦ β (g i)) (P := fun i ↦ P (g i)) (f := fun x ↦ f (e x))
      (F := fun x ↦ F (e x)) (r := fun i x y ↦ r (g i) (e x) y)
      (hf.comp e.measurable) (hF.comp e.measurable)
      (fun i ↦ (hr (g i)).comp ((e.measurable.comp measurable_fst).prodMk measurable_snd))
      (fun x ↦ hfC _) (fun x ↦ hFC _) (fun i x y ↦ hrC _ _ _)
      (fun i x ↦ by simpa only [he] using hr0 (g i) (e x)) (fun i x y ↦ hrb _ _ _)
      fun x y ↦ (h (e x) (e y)).trans_eq (by
        rw [← Equiv.sum_comp g]
        simp only [he])
    rw [← hp.integral_comp', ← hp.integral_comp', ← hp.integral_comp']
    simpa only [← Equiv.sum_comp g] using hrec
  · intro C β _ P _ f F r _ _ _ _ _ _ _ _ h
    have h1 := mul_le_mul_of_nonneg_left (h default default) hl.le
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    simpa [integral_unique] using h1
  · intro I _ ih C β _ P _ f F r hf hF hr hfC hFC hrC hr0 hrb h
    let e := (MeasurableEquiv.piOptionEquivProd β).symm
    have hx (x : β none) : Measurable fun a : ∀ i : I, β (some i) ↦ e (a, x) :=
      e.measurable.comp (by fun_prop)
    have hC (x) : C ≤ C + C := le_add_of_nonneg_left ((abs_nonneg _).trans (hFC x))
    refine mul_integral_add_log_integral_exp_neg_pi_option_le hb hl hf hF hr hfC hFC hrC hr0 hrb
      fun x y ↦ ?_
    refine ih (C + C) (fun i ↦ β (some i)) (P := fun i ↦ P (some i))
      (f := fun a ↦ f (e (a, x)) - r none (e (a, x)) y)
      (F := fun a ↦ F (e (a, y))) (r := fun i a z ↦ r (some i) (e (a, x)) z)
      ((hf.comp (hx x)).sub ((hr none).comp ((hx x).prodMk measurable_const))) (hF.comp (hx y))
      (fun i ↦ (hr (some i)).comp (((hx x).comp measurable_fst).prodMk measurable_snd))
      (fun a ↦ (abs_sub _ _).trans (add_le_add (hfC _) (hrC _ _ _)))
      (fun a ↦ (hFC _).trans (hC (e (a, y)))) (fun i a z ↦ (hrC _ _ _).trans (hC (e (a, x))))
      (fun i a ↦ hr0 (some i) (e (a, x))) (fun i a z ↦ hrb _ _ _) fun a a' ↦ ?_
    have h1 := h (e (a, x)) (e (a', y))
    rw [Fintype.sum_option] at h1
    have h2 : e (a', y) none = y := rfl
    have h3 (i : I) : e (a', y) (some i) = a' i := rfl
    simp only [h2, h3] at h1
    linarith

/-- **Exponential moments of functions with one-sided increments.** Let `f` and `F` be bounded
functions of independent variables with `f x ≤ F y + ∑ i, r i x (y i)` for all `x` and `y`, where
the increments satisfy `r i x y ≤ b` and `r i x (x i) ≤ 0`. Then `l ∫ f + log ∫ exp (-l F)` is at
most `(exp (b l) - b l - 1) / b²` times the mean of `∑ i, ∫ (r i x y)₊² ∂P i`, for `l ≥ 0`. The
bound `C` does not enter. -/
theorem mul_integral_add_log_integral_exp_neg_pi_le {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]
    {f F : (∀ i, α i) → ℝ} {r : ∀ i, (∀ j, α j) → α i → ℝ} (hb : 0 < b) (hl : 0 ≤ l)
    (hf : Measurable f) (hF : Measurable F)
    (hr : ∀ i, Measurable fun z : (∀ j, α j) × α i ↦ r i z.1 z.2) (hfC : ∀ x, |f x| ≤ C)
    (hFC : ∀ x, |F x| ≤ C) (hrC : ∀ i x y, |r i x y| ≤ C) (hr0 : ∀ i x, r i x (x i) ≤ 0)
    (hrb : ∀ i x y, r i x y ≤ b) (h : ∀ x y, f x ≤ F y + ∑ i, r i x (y i)) :
    l * ∫ x, f x ∂Measure.pi P + log (∫ x, exp (-l * F x) ∂Measure.pi P) ≤
      (exp (b * l) - b * l - 1) / b ^ 2 *
        ∫ x, ∑ i, ∫ y, max (r i x y) 0 ^ 2 ∂P i ∂Measure.pi P := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  · exact mul_integral_add_log_integral_exp_neg_pi_le_of_pos hb hl hf hF hr hfC hFC hrC hr0 hrb h

end Pi

end ProbabilityTheory

end
