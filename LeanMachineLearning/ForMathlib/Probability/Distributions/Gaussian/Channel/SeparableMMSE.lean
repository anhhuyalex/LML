/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannelEndpoints
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalChannel

/-!
# Monotonicity of the minimum mean square error in the signal strength

For a separable Gaussian channel `Y_k = a_k u_k(ξ) + z_k`, the minimum mean square error of any
bounded function of the signal does not increase when the strengths `a_k` increase. The proof
realises the weaker channel as a degraded version of two independent observations whose sufficient
statistic is the stronger channel; no derivative is used. Consequently the free entropy is convex
in the signal-to-noise ratio.

## Main results

* `ProbabilityTheory.integral_sq_sub_separablePosterior_le`: the posterior mean is the best
  estimator.
* `ProbabilityTheory.integral_sq_separableMean_mono`: the second moment of a posterior mean
  increases with the signal strengths.
* `ProbabilityTheory.integral_sq_sub_separableMean_eq`: the error of the posterior means.
* `ProbabilityTheory.hasDerivAt_separableFreeEntropy_sqrt` and
  `ProbabilityTheory.convexOn_separableFreeEntropy_sqrt`.

## References

* D. Guo, S. Shamai and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory 51 (2005).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

namespace ProbabilityTheory

variable {α K : Type*} [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [Fintype K]
  {ν : Measure α} [IsProbabilityMeasure ν] {u : K → α → ℝ} {g : α → ℝ} {Bg : ℝ}

/-- The posterior average of a function of the sample, as a function of the observation. -/
private def postAvg (ν : Measure α) (a : K → ℝ) (u : K → α → ℝ) (g : α → ℝ) (y : K → ℝ) : ℝ :=
  ∫ x, g x ∂ν.tilted (fun x => ∑ k, (y k * (a k * u k x) - (a k * u k x) ^ 2 / 2))

omit [StandardBorelSpace α] [Nonempty α] [IsProbabilityMeasure ν] in
private theorem measurable_postAvg (hu : ∀ k, Measurable (u k)) (a : K → ℝ)
    (hg : Measurable g) : Measurable (postAvg ν a u g) := by
  refine measurable_integral_tilted (μ := ν) (e := fun (y : K → ℝ) x =>
    ∑ k, (y k * (a k * u k x) - (a k * u k x) ^ 2 / 2)) ?_ hg
  refine Finset.measurable_sum _ fun k _ => ?_
  have h1 : Measurable fun q : (K → ℝ) × α => a k * u k q.2 :=
    ((hu k).comp measurable_snd).const_mul _
  exact (((measurable_pi_apply k).comp measurable_fst).mul h1).sub ((h1.pow_const 2).div_const 2)

omit [StandardBorelSpace α] [Nonempty α] in
private theorem abs_postAvg_le (hu : ∀ k, Measurable (u k)) (a : K → ℝ)
    (hgb : ∀ x, |g x| ≤ Bg) (y : K → ℝ) : |postAvg ν a u g y| ≤ Bg := by
  have := isProbabilityMeasure_tilted_gaussianSignalEnergy (ν := ν)
    (measurable_separableSignal hu a) y
  exact abs_integral_le_of_forall_abs_le _ hgb

omit [StandardBorelSpace α] [Nonempty α] [IsProbabilityMeasure ν] in
private theorem separableMean_eq_postAvg (a : K → ℝ) (ξ : α) (z : K → ℝ) :
    ∫ x, g x ∂separablePosterior ν a u ξ z = postAvg ν a u g (fun k => a k * u k ξ + z k) := by
  rw [separablePosterior_def]
  rfl

/-- **The posterior mean is the best estimator**: the mean square error of any bounded measurable
function `h` of the observation is at least that of the posterior mean. -/
theorem integral_sq_sub_separablePosterior_le (hu : ∀ k, Measurable (u k)) (a : K → ℝ)
    (hg : Measurable g) (hgb : ∀ x, |g x| ≤ Bg) {h : (K → ℝ) → ℝ} (hh : Measurable h) {C : ℝ}
    (hhb : ∀ y, |h y| ≤ C) :
    ∫ p, (g p.1 - ∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) ≤
      ∫ p, (g p.1 - h (fun k => a k * u k p.1 + p.2 k)) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  set P := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) with hP
  have hs := measurable_separableSignal (u := u) hu a
  have hm := measurable_postAvg (ν := ν) hu a hg
  have hmb := abs_postAvg_le (ν := ν) (g := g) hu a hgb
  have key {f : (K → ℝ) → ℝ} (hf : Measurable f) {D : ℝ} (hfb : ∀ y, |f y| ≤ D) :
      ∫ p, (g p.1 - f (fun k => a k * u k p.1 + p.2 k)) ^ 2 ∂P =
        ∫ p, (∫ x, (g x - f (fun k => a k * u k p.1 + p.2 k)) ^ 2
          ∂separablePosterior ν a u p.1 p.2) ∂P := by
    simp_rw [separablePosterior_def]
    refine integral_tilted_gaussianSignal_eq (g := fun x k => a k * u k x) hs
      (F := fun x y => (g x - f y) ^ 2) (((hg.comp measurable_fst).sub
        (hf.comp measurable_snd)).pow_const 2) (B := (Bg + D) ^ 2) fun x y => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hgb x) (hfb y))) 2
  simp_rw [separableMean_eq_postAvg]
  rw [key hm hmb, key hh hhb]
  have hint : Integrable (fun p : α × (K → ℝ) => ∫ x,
      (g x - h (fun k => a k * u k p.1 + p.2 k)) ^ 2 ∂separablePosterior ν a u p.1 p.2) P := by
    refine integrable_of_measurable_bound (measurable_integral_separablePosterior_joint hu a
      (G := fun p x => (g x - h (fun k => a k * u k p.1 + p.2 k)) ^ 2)
      (((hg.comp measurable_snd).sub ((hh.comp (measurable_signal_add_noise hs)).comp
        measurable_fst)).pow_const 2)) (M := (Bg + C) ^ 2) fun p => ?_
    have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
    refine abs_integral_le_of_forall_abs_le _ fun x => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hgb x) (hhb _))) 2
  refine integral_mono_of_nonneg (ae_of_all _ fun p => integral_nonneg fun _ => sq_nonneg _)
    hint (ae_of_all _ fun p => ?_)
  have := isProbabilityMeasure_separablePosterior (ν := ν) hu a p.1 p.2
  have hL : MemLp g 2 (separablePosterior ν a u p.1 p.2) :=
    .of_bound hg.aestronglyMeasurable Bg (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans
      (hgb x))
  have e : postAvg ν a u g (fun k => a k * u k p.1 + p.2 k) =
      ∫ x, g x ∂separablePosterior ν a u p.1 p.2 := (separableMean_eq_postAvg a p.1 p.2).symm
  dsimp only
  rw [e, ← variance_eq_integral hg.aemeasurable]
  exact variance_le_integral_sub_const_sq hL.aestronglyMeasurable _

/-! ### Degradation -/

/-- The sufficient statistic `(a z₁ + b z₂) / c` of two observations, `c = √(a² + b²)`. -/
private def combine (a b c : ℝ) (z : ℝ × ℝ) : ℝ := if c = 0 then z.1 else (a * z.1 + b * z.2) / c

private theorem measurePreserving_combine {a b c : ℝ} (h : c ^ 2 = a ^ 2 + b ^ 2) :
    MeasurePreserving (combine a b c) ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (gaussianReal 0 1) := by
  by_cases hc : c = 0
  · have e : combine a b c = Prod.fst := by funext z; simp [combine, hc]
    rw [e]
    exact measurePreserving_fst
  have e : combine a b c = (c⁻¹ * ·) ∘ fun z : ℝ × ℝ => a * z.1 + b * z.2 := by
    funext z; simp [combine, hc, div_eq_inv_mul]
  rw [e]
  refine ⟨by fun_prop, ?_⟩
  rw [← Measure.map_map (by fun_prop) (by fun_prop), map_mul_add_mul_prod_gaussianReal h,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have : (c⁻¹ * ·) ∘ (c * ·) = (id : ℝ → ℝ) := by
    funext x; simp [hc]
  rw [this, Measure.map_id]

private theorem measurePreserving_combine_pi {a b c : K → ℝ}
    (h : ∀ k, c k ^ 2 = a k ^ 2 + b k ^ 2) :
    MeasurePreserving (fun z : K ⊕ K → ℝ => fun k => combine (a k) (b k) (c k)
        (z (.inl k), z (.inr k))) (Measure.pi fun _ : K ⊕ K => gaussianReal 0 1)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have h1 := measurePreserving_sumPiEquivProdPi (X := fun _ : K ⊕ K => ℝ)
    fun _ => gaussianReal 0 1
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ K (fun _ => gaussianReal 0 1)
    fun _ => gaussianReal 0 1).symm
  have h3 := measurePreserving_pi (fun _ : K => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (fun _ => gaussianReal 0 1) fun k => measurePreserving_combine (h k)
  exact h3.comp (h2.comp h1)

omit [StandardBorelSpace α] [Nonempty α] [IsProbabilityMeasure ν] in
/-- Two observations with strengths `a` and `b` give the posterior of a single observation with
strength `√(a² + b²)`, at the combined noise. -/
private theorem separablePosterior_sumElim {a b c : K → ℝ} (h : ∀ k, c k ^ 2 = a k ^ 2 + b k ^ 2)
    (ξ : α) (z : K ⊕ K → ℝ) :
    separablePosterior ν (Sum.elim a b) (Sum.elim u u) ξ z = separablePosterior ν c u ξ
      (fun k => combine (a k) (b k) (c k) (z (.inl k), z (.inr k))) := by
  rw [separablePosterior_def, separablePosterior_def]
  congr 1
  funext x
  dsimp only
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  by_cases hc : c k = 0
  · have h0 : a k ^ 2 + b k ^ 2 = 0 := by rw [← h k, hc]; ring
    have ha : a k = 0 := by nlinarith [sq_nonneg (a k), sq_nonneg (b k)]
    have hb : b k = 0 := by nlinarith [sq_nonneg (a k), sq_nonneg (b k)]
    simp [ha, hb, hc]
  have e : c k * (combine (a k) (b k) (c k) (z (.inl k), z (.inr k))) =
      a k * z (.inl k) + b k * z (.inr k) := by
    simp only [combine, ite_eq_right hc]
    field_simp
  linear_combination (-(u k x)) * e - (u k ξ * u k x - u k x ^ 2 / 2) * h k

/-- **The minimum mean square error is nonincreasing in the signal strengths.** -/
theorem integral_sq_sub_separablePosterior_anti (hu : ∀ k, Measurable (u k)) {a c : K → ℝ}
    (hac : ∀ k, |a k| ≤ c k) (hg : Measurable g) (hgb : ∀ x, |g x| ≤ Bg) :
    ∫ p, (g p.1 - ∫ x, g x ∂separablePosterior ν c u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) ≤
      ∫ p, (g p.1 - ∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  set b := fun k => √(c k ^ 2 - a k ^ 2) with hb
  have h (k : K) : c k ^ 2 = a k ^ 2 + b k ^ 2 := by
    have h0 : 0 ≤ c k ^ 2 - a k ^ 2 :=
      sub_nonneg.2 (sq_le_sq.2 ((hac k).trans (le_abs_self _)))
    rw [hb, Real.sq_sqrt h0]
    ring
  set P := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) with hP
  set P2 := ν.prod (Measure.pi fun _ : K ⊕ K => gaussianReal 0 1) with hP2
  have hu2 : ∀ k, Measurable (Sum.elim u u k) := by rintro (k | k) <;> exact hu k
  have hT := (MeasurePreserving.id ν).prod (measurePreserving_combine_pi h)
  have hF := (MeasurePreserving.id ν).prod (measurePreserving_sumPiEquivProdPi
    (X := fun _ : K ⊕ K => ℝ) fun _ => gaussianReal 0 1)
  have hF1 : MeasurePreserving (fun q : α × (K ⊕ K → ℝ) => (q.1, fun k => q.2 (.inl k))) P2 P :=
    ((MeasurePreserving.id ν).prod measurePreserving_fst).comp hF
  have hm (d : K → ℝ) : Measurable fun p : α × (K → ℝ) =>
      (g p.1 - ∫ x, g x ∂separablePosterior ν d u p.1 p.2) ^ 2 :=
    ((hg.comp measurable_fst).sub (measurable_integral_separablePosterior_joint hu d
      (G := fun _ x => g x) (hg.comp measurable_snd))).pow_const 2
  have e1 : ∫ p, (g p.1 - ∫ x, g x ∂separablePosterior ν c u p.1 p.2) ^ 2 ∂P =
      ∫ q, (g q.1 - ∫ x, g x ∂separablePosterior ν (Sum.elim a b) (Sum.elim u u) q.1 q.2) ^ 2
        ∂P2 := by
    have hmap := integral_map (μ := P2) hT.measurable.aemeasurable
      (f := fun p => (g p.1 - ∫ x, g x ∂separablePosterior ν c u p.1 p.2) ^ 2)
      (hm c).aestronglyMeasurable
    rw [hT.map_eq] at hmap
    rw [hmap]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only [Prod.map, id]
    rw [separablePosterior_sumElim h]
  have e2 : ∫ p, (g p.1 - ∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2 ∂P =
      ∫ q, (g q.1 - postAvg ν a u g (fun k => a k * u k q.1 + q.2 (.inl k))) ^ 2 ∂P2 := by
    have h := integral_map (μ := P2) hF1.measurable.aemeasurable
      (f := fun p => (g p.1 - ∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2)
      (hm a).aestronglyMeasurable
    rw [hF1.map_eq] at h
    rw [h]
    exact integral_congr_ae (ae_of_all _ fun q => by simp_rw [separableMean_eq_postAvg])
  rw [e1, e2]
  have hpm : Measurable fun y : K ⊕ K → ℝ => postAvg ν a u g (fun k => y (.inl k)) :=
    (measurable_postAvg hu a hg).comp (Measurable.of_eval fun k => measurable_pi_apply _)
  exact integral_sq_sub_separablePosterior_le hu2 (Sum.elim a b) hg hgb hpm
    fun y => abs_postAvg_le hu a hgb _

/-- The error of the posterior mean is `E g² - E ⟨g⟩²`. -/
theorem integral_sq_sub_separablePosterior_eq (hu : ∀ k, Measurable (u k)) (a : K → ℝ)
    (hg : Measurable g) (hgb : ∀ x, |g x| ≤ Bg) :
    ∫ p, (g p.1 - ∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) =
      (∫ x, g x ^ 2 ∂ν) - ∫ p, (∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  set P := ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) with hP
  set m := fun p : α × (K → ℝ) => ∫ x, g x ∂separablePosterior ν a u p.1 p.2 with hmdef
  have hmm : Measurable m := measurable_integral_separablePosterior_joint hu a
    (G := fun _ x => g x) (hg.comp measurable_snd)
  have hBg : 0 ≤ Bg := (abs_nonneg _).trans (hgb (Classical.arbitrary α))
  have hmb (p : α × (K → ℝ)) : |m p| ≤ Bg := by
    rw [hmdef]
    dsimp only
    rw [separableMean_eq_postAvg]
    exact abs_postAvg_le hu a hgb _
  have hcross : ∫ p, g p.1 * m p ∂P = ∫ p, m p ^ 2 ∂P := by
    have hpm := measurable_postAvg (ν := ν) hu a hg
    have h := integral_tilted_gaussianSignal_eq (ν := ν) (g := fun x k => a k * u k x)
      (measurable_separableSignal hu a) (F := fun x y => g x * postAvg ν a u g y)
      ((hg.comp measurable_fst).mul (hpm.comp measurable_snd)) (B := Bg * Bg) fun x y =>
        abs_mul_le_mul_of_abs_le (hgb x) (abs_postAvg_le hu a hgb y)
    simp only [hmdef, separableMean_eq_postAvg]
    refine h.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
    dsimp only
    rw [integral_mul_const, sq]
    rfl
  have h1 : Integrable (fun p => g p.1 ^ 2) P := by
    refine integrable_of_measurable_bound ((hg.comp measurable_fst).pow_const 2) (M := Bg ^ 2)
      fun p => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb _) 2
  have h2 : Integrable (fun p => g p.1 * m p) P := by
    refine integrable_of_measurable_bound ((hg.comp measurable_fst).mul hmm) (M := Bg * Bg)
      fun p => ?_
    exact abs_mul_le_mul_of_abs_le (hgb _) (hmb p)
  have h3 : Integrable (fun p => m p ^ 2) P := by
    refine integrable_of_measurable_bound (hmm.pow_const 2) (M := Bg ^ 2) fun p => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmb p) 2
  have e : (fun p => (g p.1 - m p) ^ 2) = fun p => g p.1 ^ 2 - 2 * (g p.1 * m p) + m p ^ 2 := by
    funext p; ring
  have h4 : Integrable (fun p => g p.1 ^ 2 - 2 * (g p.1 * m p)) P := h1.sub (h2.const_mul 2)
  change ∫ p, (g p.1 - m p) ^ 2 ∂P = (∫ x, g x ^ 2 ∂ν) - ∫ p, m p ^ 2 ∂P
  rw [e, integral_add h4 h3, integral_sub h1 (h2.const_mul 2), integral_const_mul, hcross,
    integral_fun_fst (fun x => g x ^ 2), probReal_univ, one_smul]
  ring

/-- **The second moment of the posterior mean is nondecreasing in the signal strengths.** -/
theorem integral_sq_separableMean_mono (hu : ∀ k, Measurable (u k)) {a c : K → ℝ}
    (hac : ∀ k, |a k| ≤ c k) (hg : Measurable g) (hgb : ∀ x, |g x| ≤ Bg) :
    ∫ p, (∫ x, g x ∂separablePosterior ν a u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) ≤
      ∫ p, (∫ x, g x ∂separablePosterior ν c u p.1 p.2) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have h := integral_sq_sub_separablePosterior_anti (ν := ν) hu hac hg hgb
  rw [integral_sq_sub_separablePosterior_eq hu c hg hgb,
    integral_sq_sub_separablePosterior_eq hu a hg hgb] at h
  linarith only [h]

/-! ### The free entropy as a function of the signal-to-noise ratio -/

/-- For small `δ > 0` the numbers `s k + δ * sin r * s' k` stay between `s k / 2` and `2 * s k`. -/
private theorem exists_forall_add_mul_sin_mem_Ioo {K : Type*} [Finite K] {s s' : K → ℝ}
    (hs : ∀ k, s' k ≠ 0 → 0 < s k) :
    ∃ δ > 0, ∀ k, s' k ≠ 0 → ∀ r, s k / 2 < s k + δ * sin r * s' k ∧
      s k + δ * sin r * s' k < 2 * s k := by
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ k, s' k ≠ 0 → δ * |s' k| < s k / 2 := by
    have h : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), ∀ k, s' k ≠ 0 → δ * |s' k| < s k / 2 := by
      refine Filter.eventually_all.2 fun k => ?_
      by_cases hk : s' k = 0
      · exact .of_forall fun _ h => absurd hk h
      · have h0 : Filter.Tendsto (fun δ : ℝ => δ * |s' k|) (nhds 0) (nhds 0) := by
          simpa using (Filter.tendsto_id (α := ℝ) (x := nhds 0)).mul_const |s' k|
        filter_upwards [(h0.eventually_lt_const (half_pos (hs k hk))).filter_mono
          nhdsWithin_le_nhds] with δ h _ using h
    obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, h2, h1⟩
  refine ⟨δ, hδ, fun k hk r => ?_⟩
  have h1 : |δ * sin r * s' k| ≤ δ * |s' k| := by
    rw [abs_mul, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ.le (abs_sin_le_one r))
      (abs_nonneg _)
  have h2 := abs_lt.1 (h1.trans_lt (hδs k hk))
  constructor <;> linarith [h2.1, h2.2, hs k hk]

omit [StandardBorelSpace α] [Nonempty α] [Fintype K] [IsProbabilityMeasure ν] in
/-- Features that are bounded almost everywhere agree almost everywhere with bounded features. -/
private theorem exists_measurable_abs_le_eq_ae (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ᵐ x ∂ν, ∀ k, |u k x| ≤ B) : ∃ v : K → α → ℝ, (∀ k, Measurable (v k)) ∧
      (∀ k x, |v k x| ≤ max B 0) ∧ ∀ᵐ x ∂ν, ∀ k, u k x = v k x :=
  ⟨fun k x => max (-max B 0) (min (max B 0) (u k x)),
    fun k => measurable_const.max (measurable_const.min (hu k)),
    fun _ _ => abs_max_neg_min_left_le (le_max_right _ _) _,
    hub.mono fun _ h k => (TauCeti.max_neg_min_eq_self_of_abs_le
      ((h k).trans (le_max_left _ _))).symm⟩

/-- **I-MMSE for a separable channel, along a line of signal-to-noise ratios.** At the strengths
`√(s k + h * s' k) * c k` the derivative in `h` of the free entropy at `h = 0` is
`∑ k, s' k * c k ^ 2 / 2 * E ⟨u k⟩ ^ 2`. The ratios that move have to be positive. -/
theorem hasDerivAt_separableFreeEntropy_sqrt_add_mul (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hB : 0 ≤ B) (hub : ∀ k x, |u k x| ≤ B) (c : K → ℝ) {s s' : K → ℝ}
    (hs : ∀ k, s' k ≠ 0 → 0 < s k) :
    HasDerivAt (fun h => separableFreeEntropy ν (fun k => √(s k + h * s' k) * c k) u)
      (∑ k, s' k * c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √(s k) * c k) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) 0 := by
  -- `h = δ * sin r` gives a path which is defined for all `r` and has bounded derivatives
  obtain ⟨δ, hδ, hsin⟩ := exists_forall_add_mul_sin_mem_Ioo hs
  have hsum {f : K → ℝ} (hf : ∀ k, 0 ≤ f k) (k : K) : f k ≤ ∑ k, f k :=
    Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ k)
  have h := hasDerivAt_separableFreeEntropy (ν := ν) (u := u) hu hB hub
    (a := fun k r => √(s k + δ * sin r * s' k) * c k)
    (a' := fun k r => δ * cos r * s' k / (2 * √(s k + δ * sin r * s' k)) * c k)
    (fun k r => by
      by_cases hk : s' k = 0
      · simpa [hk] using hasDerivAt_const r (√(s k) * c k)
      · exact ((((hasDerivAt_sin r).const_mul δ).mul_const (s' k)).const_add (s k)).sqrt
          ((half_pos (hs k hk)).trans (hsin k hk r).1).ne' |>.mul_const (c k))
    (A := ∑ k, √(2 * |s k|) * |c k|) (C := ∑ k, δ * |s' k| / (2 * √(s k / 2)) * |c k|)
    (fun k r => by
      refine le_trans ?_ (hsum (fun k => by positivity) k)
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (abs_nonneg _)
      by_cases hk : s' k = 0
      · rw [hk, mul_zero, add_zero]
        linarith [le_abs_self (s k), abs_nonneg (s k)]
      · linarith [(hsin k hk r).2, le_abs_self (s k)])
    (fun k r => by
      refine le_trans ?_ (hsum (fun k => by positivity) k)
      by_cases hk : s' k = 0
      · simp [hk]
      · have h1 : 0 < √(s k / 2) := Real.sqrt_pos.2 (half_pos (hs k hk))
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hδ,
          abs_of_nonneg (by positivity : 0 ≤ 2 * √(s k + δ * sin r * s' k))]
        gcongr
        · exact mul_le_of_le_one_right hδ.le (abs_cos_le_one r)
        · exact (hsin k hk r).1.le) 0
  have h0 : arcsin (0 / δ) = 0 := by simp
  have hθ : HasDerivAt (fun h => arcsin (h / δ)) (1 / δ) 0 :=
    (HasDerivAt.comp_of_eq (h₂ := arcsin) 0 (Real.hasDerivAt_arcsin (x := 0) (by simp) (by simp))
      ((hasDerivAt_id' (0 : ℝ)).div_const δ) (zero_div δ).symm).congr_deriv (by simp)
  refine ((h.comp_of_eq 0 hθ h0.symm).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with h hh
    have h1 : -1 ≤ h / δ := by rw [le_div_iff₀ hδ]; linarith [hh.1]
    simp only [Function.comp_apply, sin_arcsin h1 ((div_le_one hδ).2 hh.2.le),
      mul_div_cancel₀ _ hδ.ne']
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sin_zero, cos_zero, mul_zero, zero_mul, add_zero, mul_one]
    by_cases hk : s' k = 0
    · simp [hk]
    · have h1 : √(s k) ≠ 0 := (Real.sqrt_pos.2 (hs k hk)).ne'
      field_simp

/-- **The error of the posterior means of the features**, for features that are bounded almost
everywhere: it is `E u_k² - E ⟨u_k⟩²`. -/
theorem integral_sq_sub_separableMean_eq (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ᵐ x ∂ν, ∀ k, |u k x| ≤ B) (a : K → ℝ) (k : K) :
    ∫ p, (u k p.1 - separableMean ν a u p.1 p.2 k) ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) =
      (∫ x, u k x ^ 2 ∂ν) - ∫ p, separableMean ν a u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1) := by
  obtain ⟨v, hv, hvb, huv⟩ := exists_measurable_abs_le_eq_ae hu hub
  have h := Measure.quasiMeasurePreserving_fst (ν := Measure.pi fun _ : K => gaussianReal 0 1)
    |>.ae huv
  have h1 := h.mono fun p hp => congrArg₂ (fun s t => (s - t) ^ 2) (hp k)
    (congrFun (separableMean_congr_ae hp huv a p.2) k)
  have h2 := h.mono fun p hp => congrArg (· ^ 2) (congrFun (separableMean_congr_ae hp huv a p.2) k)
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_congr_ae (huv.mono fun x hx =>
    congrArg (· ^ 2) (hx k))]
  simp only [separableMean_def]
  exact integral_sq_sub_separablePosterior_eq hv a (hv k) (hvb k)

/-- **I-MMSE for a separable channel**: at strengths `√lam c_k`, the derivative in `lam` of the
free entropy is `∑_k c_k² E ⟨u_k⟩² / 2`. The features are bounded almost everywhere. -/
theorem hasDerivAt_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ᵐ x ∂ν, ∀ k, |u k x| ≤ B) (c : K → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun s => separableFreeEntropy ν (fun k => √s * c k) u)
      (∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √lam * c k) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) lam := by
  obtain ⟨v, hv, hvb, huv⟩ := exists_measurable_abs_le_eq_ae hu hub
  have h := hasDerivAt_separableFreeEntropy_sqrt_add_mul (ν := ν) hv (le_max_right B 0) hvb c
    (s := fun _ => lam) (s' := fun _ => 1) fun _ _ => hlam
  simp only [mul_one, one_mul] at h
  refine (((h.comp_of_eq lam ((hasDerivAt_id' lam).sub_const lam)
    (sub_self lam).symm).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Function.comp_apply, add_sub_cancel, separableFreeEntropy_congr_ae huv]
  · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (integral_congr_ae ?_)
    refine (Measure.quasiMeasurePreserving_fst.ae huv).mono fun p hp => ?_
    dsimp only
    rw [separableMean_congr_ae hp huv]

/-- **The free entropy of a separable channel is convex in the signal-to-noise ratio.** -/
theorem convexOn_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k)) {B : ℝ}
    (hub : ∀ᵐ x ∂ν, ∀ k, |u k x| ≤ B) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ConvexOn ℝ (Ioi 0) fun lam => separableFreeEntropy ν (fun k => √lam * c k) u := by
  obtain ⟨v, hv, hvb, huv⟩ := exists_measurable_abs_le_eq_ae hu hub
  simp only [separableFreeEntropy_congr_ae huv]
  refine MonotoneOn.convexOn_of_hasDerivAt (convex_Ioi 0) isOpen_Ioi (fun _ hlam =>
    hasDerivAt_separableFreeEntropy_sqrt hv (.of_forall fun x k => hvb k x) c hlam)
      fun x _ y _ hxy => ?_
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_sq_separableMean_mono hv (fun j => ?_) (hv k) (hvb k)
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc j))]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (hc j)

end ProbabilityTheory
