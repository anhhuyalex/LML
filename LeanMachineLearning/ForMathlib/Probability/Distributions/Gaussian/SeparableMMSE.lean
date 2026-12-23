/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SeparableChannel
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogMeanExp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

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
* `ProbabilityTheory.integral_sq_separableMean_mono`.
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
      ((hg.comp measurable_fst).mul (hpm.comp measurable_snd)) (B := Bg * Bg) fun x y => by
        rw [abs_mul]
        exact mul_le_mul (hgb x) (abs_postAvg_le hu a hgb y) (abs_nonneg _) hBg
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
    rw [abs_mul]; exact mul_le_mul (hgb _) (hmb p) (abs_nonneg _) hBg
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

/-- **I-MMSE for a separable channel**: at strengths `√lam c_k`, the derivative in `lam` of the
free entropy is `∑_k c_k² E ⟨u_k⟩² / 2`. -/
theorem hasDerivAt_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k)) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ k x, |u k x| ≤ B) (c : K → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun s => separableFreeEntropy ν (fun k => √s * c k) u)
      (∑ k, c k ^ 2 / 2 * ∫ p, separableMean ν (fun k => √lam * c k) u p.1 p.2 k ^ 2
        ∂ν.prod (Measure.pi fun _ : K => gaussianReal 0 1)) lam := by
  set M := √(2 * lam) with hM
  have hM0 : 0 < M := Real.sqrt_pos.2 (by positivity)
  set C := ∑ k, |c k| with hC
  have hcC (k : K) : |c k| ≤ C :=
    Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ k)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set θ := fun s : ℝ => arcsin (√s / M) with hθ
  have hsin {s : ℝ} (hs : s ∈ Ioo 0 (2 * lam)) : M * sin (θ s) = √s := by
    have h1 : √s / M ≤ 1 := (div_le_one hM0).2 (Real.sqrt_le_sqrt hs.2.le)
    have h0 : (-1 : ℝ) ≤ √s / M := le_trans (by norm_num) (div_nonneg (Real.sqrt_nonneg _) hM0.le)
    rw [hθ]
    dsimp only
    rw [sin_arcsin h0 h1, mul_div_cancel₀ _ hM0.ne']
  have hlm : lam ∈ Ioo 0 (2 * lam) := ⟨hlam, by linarith⟩
  have h := hasDerivAt_separableFreeEntropy (ν := ν) (u := u) hu hB hub
    (a := fun k r => M * sin r * c k) (a' := fun k r => M * cos r * c k)
    (fun k r => ((hasDerivAt_sin r).const_mul M).mul_const (c k)) (A := M * C) (C := M * C)
    (fun k r => by
      rw [abs_mul, abs_mul, abs_of_pos hM0]
      exact mul_le_mul (mul_le_of_le_one_right hM0.le (abs_sin_le_one r)) (hcC k)
        (abs_nonneg _) hM0.le)
    (fun k r => by
      rw [abs_mul, abs_mul, abs_of_pos hM0]
      exact mul_le_mul (mul_le_of_le_one_right hM0.le (abs_cos_le_one r)) (hcC k)
        (abs_nonneg _) hM0.le) (θ lam)
  have hy : √lam / M < 1 := (div_lt_one hM0).2 (Real.sqrt_lt_sqrt hlam.le (by linarith))
  have hy0 : 0 ≤ √lam / M := div_nonneg (Real.sqrt_nonneg _) hM0.le
  have hy1 : √lam / M ≠ -1 := fun h => by linarith
  have hθd : HasDerivAt θ (1 / √(1 - (√lam / M) ^ 2) * (1 / (2 * √lam) / M)) lam :=
    HasDerivAt.comp (h₂ := arcsin) lam (Real.hasDerivAt_arcsin hy1 hy.ne)
      ((Real.hasDerivAt_sqrt hlam.ne').div_const M)
  have heq : (fun s => separableFreeEntropy ν (fun k => √s * c k) u) =ᶠ[nhds lam]
      (fun r => separableFreeEntropy ν (fun k => M * sin r * c k) u) ∘ θ := by
    filter_upwards [Ioo_mem_nhds hlm.1 hlm.2] with s hs
    simp only [Function.comp_apply, hsin hs]
  refine ((h.comp lam hθd).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : √lam ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
  have hc : √(1 - (√lam / M) ^ 2) ≠ 0 := by
    refine (Real.sqrt_pos.2 (sub_pos.2 ?_)).ne'
    exact pow_lt_one₀ hy0 hy two_ne_zero
  have e1 : cos (θ lam) = √(1 - (√lam / M) ^ 2) := cos_arcsin _
  simp only [hsin hlm, e1]
  generalize √(1 - (√lam / M) ^ 2) = q at hc ⊢
  field_simp

/-- **The free entropy of a separable channel is convex in the signal-to-noise ratio.** -/
theorem convexOn_separableFreeEntropy_sqrt (hu : ∀ k, Measurable (u k)) {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ k x, |u k x| ≤ B) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) :
    ConvexOn ℝ (Ioi 0) fun lam => separableFreeEntropy ν (fun k => √lam * c k) u := by
  have hd (lam : ℝ) (hlam : 0 < lam) :=
    hasDerivAt_separableFreeEntropy_sqrt (ν := ν) hu hB hub c hlam
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hd x hx).deriv, (hd y hy).deriv]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_sq_separableMean_mono hu (fun j => ?_) (hu k) (hub k)
  rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc j))]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (hc j)

end ProbabilityTheory
