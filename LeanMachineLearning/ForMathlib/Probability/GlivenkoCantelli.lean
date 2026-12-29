/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SignedSumEntropy
public import Mathlib.Probability.ProductMeasure

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.Moments.Desymmetrization
import LeanMachineLearning.ForMathlib.Probability.Moments.SymmetricTruncation
import LeanMachineLearning.ForMathlib.Probability.UniformDeviationConvergence
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import TauCeti.Probability.Distributions.Gaussian.Symmetry
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomField.MetricEntropy
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization

/-!
# Glivenko–Cantelli classes

Let `f t`, `t : T`, be a countable class of measurable functions with `|f t| ≤ C`, and let
`z 1, z 2, …` be independent with law `μ`. The law of large numbers holds uniformly over the class
if and only if the averages with random signs, or with Gaussian multipliers, tend to zero, if and
only if the metric entropy of the class in `L²` of the empirical measure is `o(n)` in probability.

This file first proves the inequalities for a fixed sample size, and then the equivalence.

## Main results

* `ProbabilityTheory.integral_iSup_abs_sum_sub_le_two_mul_average`,
  `ProbabilityTheory.integral_average_le_two_mul_add`: uniform deviations and random signs.
* `ProbabilityTheory.integral_iSup_abs_sum_gaussian_le_mul_average_add`,
  `ProbabilityTheory.average_iSup_abs_sum_le_sqrt_mul_integral_gaussian`: random signs and Gaussian
  multipliers.
* `ProbabilityTheory.mul_card_le_integral_gaussian_of_exp_lt_coveringNumber`,
  `ProbabilityTheory.average_iSup_abs_sum_le_of_coveringNumber_le_exp`: these averages and the
  covering numbers of the class in `L²` of the empirical measure.
* `ProbabilityTheory.glivenkoCantelli_tfae`: the equivalences.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.2.
-/

public section

open Filter MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι]

/-! ### Random signs and Gaussian multipliers for a fixed sample -/

section FixedSample

variable {a : T → ι → ℝ} {C : ℝ}

private theorem abs_sum_mul_le (ha : ∀ t i, |a t i| ≤ C) (u : ι → ℝ) (t : T) :
    |∑ i, u i * a t i| ≤ C * ∑ i, |u i| := by
  rw [Finset.mul_sum]
  refine Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (ha t i) (abs_nonneg _)

private theorem iSup_abs_sum_smul (c : ℝ) (hc : 0 < c) (u : ι → ℝ) :
    ⨆ t, |∑ i, (c • u) i * a t i| = c * ⨆ t, |∑ i, u i * a t i| := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_pos hc,
    Real.mul_iSup_of_nonneg hc.le]

private theorem iSup_abs_sum_add_le (ha : ∀ t i, |a t i| ≤ C) (u v : ι → ℝ) :
    ⨆ t, |∑ i, (u + v) i * a t i| ≤
      (⨆ t, |∑ i, u i * a t i|) + ⨆ t, |∑ i, v i * a t i| := by
  have hb (u : ι → ℝ) : BddAbove (Set.range fun t => |∑ i, u i * a t i|) :=
    ⟨_, Set.forall_mem_range.2 (abs_sum_mul_le ha u)⟩
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  refine ciSup_le fun t => ?_
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (le_ciSup (hb u) t) (le_ciSup (hb v) t))

/-- **Gaussian multipliers against random signs**: for vectors with entries at most `C` and every
`M > 0`, `𝔼 ⨆ t, |∑ i, g i * a t i| ≤ M 𝔼 ⨆ t, |∑ i, σ i * a t i| + |ι| C / M`. -/
theorem integral_iSup_abs_sum_gaussian_le_mul_average_add [DecidableEq ι] [Nonempty T]
    (ha : ∀ t i, |a t i| ≤ C) (hC : 0 ≤ C) {M : ℝ} (hM : 0 < M) :
    ∫ g, ⨆ t, |∑ i, g i * a t i| ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      M * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * a t i|) +
        Fintype.card ι * C / M := by
  have h := integral_pi_le_mul_average_labelSign_add (ν := fun _ : ι => gaussianReal 0 1)
    (F := fun u => ⨆ t, |∑ i, u i * a t i|) (v := fun _ => 1) iSup_abs_sum_smul
      (iSup_abs_sum_add_le ha) hC
    (fun u => ciSup_le (abs_sum_mul_le ha u)) hM (fun _ => memLp_id_gaussianReal 2) fun _ => by
      simpa using (integral_sq_gaussianReal_zero_one).le
  simpa [mul_comm C] using h

/-- **Random signs against Gaussian multipliers**: for vectors with bounded entries,
`𝔼 ⨆ t, |∑ i, σ i * a t i| ≤ √(π / 2) 𝔼 ⨆ t, |∑ i, g i * a t i|`. -/
theorem average_iSup_abs_sum_le_sqrt_mul_integral_gaussian [DecidableEq ι]
    (ha : ∀ t i, |a t i| ≤ C) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * a t i| ≤
      √(Real.pi / 2) *
        ∫ g, ⨆ t, |∑ i, g i * a t i| ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
  average_labelSign_le_sqrt_mul_integral_gaussian (F := fun u => ⨆ t, |∑ i, u i * a t i|)
    iSup_abs_sum_smul (iSup_abs_sum_add_le ha)

end FixedSample

/-! ### Uniform deviations and random signs -/

variable [Countable T] [Nonempty T] {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
  [IsProbabilityMeasure μ] {f : T → Z → ℝ} {C : ℝ}

omit [Nonempty T] in
private theorem integrable_iSup_abs_sum_mul (hf : ∀ t, Measurable (f t)) (hC : ∀ t x, |f t x| ≤ C)
    (u : ι → ℝ) :
    Integrable (fun z : ι → Z => ⨆ t, |∑ i, u i * f t (z i)|) (Measure.pi fun _ : ι => μ) :=
  integrable_iSup_of_abs_le (B := fun _ => C * ∑ i, |u i|)
    (fun t => (continuous_abs.measurable.comp (by have := hf t; fun_prop)).aemeasurable)
    (integrable_const _) (ae_of_all _ fun z t => (abs_abs _).trans_le
      (abs_sum_mul_le (a := fun t i => f t (z i)) (fun t i => hC t (z i)) u t))

omit [Nonempty T] in
/-- The average with random signs is an integrable function of the sample. -/
theorem integrable_average_iSup_abs_sum [DecidableEq ι] (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) :
    Integrable (fun z : ι → Z => ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
      ⨆ t, |∑ i, labelSign (σ i) * f t (z i)|) (Measure.pi fun _ : ι => μ) :=
  (integrable_finsetSum _ fun _ _ => integrable_iSup_abs_sum_mul μ hf hC _).const_mul _

/-- **Symmetrization** for a class of bounded functions and independent samples with the same law:
the uniform deviation is at most twice the average with random signs. -/
theorem integral_iSup_abs_sum_sub_le_two_mul_average [DecidableEq ι] (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) :
    ∫ z, ⨆ t, |∑ i, (f t (z i) - ∫ x, f t x ∂μ)| ∂(Measure.pi fun _ : ι => μ) ≤
      2 * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂Measure.pi fun _ : ι => μ := by
  refine (integral_iSup_abs_sum_sub_integral_le_two_mul (fun _ : ι => μ) (f := fun t _ => f t)
    (F := fun _ _ => C) (fun t _ => hf t) (fun _ => integrable_const _)
      fun _ => ae_of_all _ fun x t => hC t x).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => integrable_iSup_abs_sum_mul μ hf hC _,
    ← Finset.mul_sum]
  ring

/-- The expected supremum with fixed signs, bounded by twice the uniform deviation. The means of the
functions contribute `C |∑ i, σ i|`. -/
private theorem integral_iSup_abs_sum_labelSign_le (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) (σ : ι → Bool) :
    ∫ z, ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂(Measure.pi fun _ : ι => μ) ≤
      2 * ∫ z, ⨆ t, |∑ i, (f t (z i) - ∫ x, f t x ∂μ)| ∂(Measure.pi fun _ : ι => μ) +
        C * |∑ i, labelSign (σ i)| := by
  have hm (t : T) : |∫ x, f t x ∂μ| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (C := C) (μ := μ) (f := f t)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC t x))
  have hc (t : T) (x : Z) : |f t x - ∫ y, f t y ∂μ| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hC t x) (hm t))
  have hfc (t : T) : Measurable fun x => f t x - ∫ y, f t y ∂μ := (hf t).sub_const _
  have h1 := integral_iSup_abs_sum_labelSign_mul_le (fun _ : ι => μ)
    (h := fun t _ x => f t x - ∫ y, f t y ∂μ) (F := fun _ _ => C + C) (fun t _ => hfc t)
    (fun _ => integrable_const _) (fun _ => ae_of_all _ fun x t => hc t x) (fun t _ => by
      rw [integral_sub (.of_bound (hf t).aestronglyMeasurable C (ae_of_all _ fun x =>
        (Real.norm_eq_abs _).trans_le (hC t x))) (integrable_const _)]
      simp) σ
  have hi := integrable_iSup_abs_sum_mul (ι := ι) μ hfc hc fun i => labelSign (σ i)
  refine le_trans ?_ (add_le_add_left h1 _)
  have h3 := integral_add hi (integrable_const (C * |∑ i, labelSign (σ i)|))
  rw [integral_const, probReal_univ, one_smul] at h3
  rw [← h3]
  refine integral_mono (integrable_iSup_abs_sum_mul μ hf hC _) (hi.add (integrable_const _))
    fun z => ciSup_le fun t => ?_
  have h2 : ∑ i, labelSign (σ i) * f t (z i) =
      ∑ i, labelSign (σ i) * (f t (z i) - ∫ y, f t y ∂μ) +
        (∫ y, f t y ∂μ) * ∑ i, labelSign (σ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]
  refine (abs_add_le _ _).trans (add_le_add (le_ciSup
    (f := fun t => |∑ i, labelSign (σ i) * (f t (z i) - ∫ y, f t y ∂μ)|)
      ⟨_, Set.forall_mem_range.2 (abs_sum_mul_le (fun t i => hc t (z i)) _)⟩ t) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm t) (abs_nonneg _)

/-- **Desymmetrization** for a class of bounded functions and independent samples with the same law:
the average with random signs is at most twice the uniform deviation, up to an error of the order
`√|ι|` that comes from the means of the functions. -/
theorem integral_average_le_two_mul_add [DecidableEq ι] (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) :
    ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂(Measure.pi fun _ : ι => μ) ≤
      2 * ∫ z, ⨆ t, |∑ i, (f t (z i) - ∫ x, f t x ∂μ)| ∂(Measure.pi fun _ : ι => μ) +
        C * √(2 * Real.log 2 * Fintype.card ι) := by
  set D := ∫ z, ⨆ t, |∑ i, (f t (z i) - ∫ x, f t x ∂μ)| ∂(Measure.pi fun _ : ι => μ)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (hC (Classical.arbitrary T) (Classical.choice μ.nonempty_of_neZero))
  have hs := average_iSup_abs_sum_labelSign_mul_le_of_cover (ι := ι) (T := Unit)
    (a := fun _ _ => 1) (A := {()}) (r := 0) (D := NNReal.sqrt (Fintype.card ι))
    (fun _ => ⟨(), by simp⟩) fun _ _ => by simp
  simp only [ciSup_unique, mul_one, mul_zero, zero_add, Finset.card_singleton, Nat.cast_one] at hs
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => integrable_iSup_abs_sum_mul μ hf hC _]
  calc _ ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, (2 * D + C * |∑ i, labelSign (σ i)|) := by
        gcongr with σ
        exact integral_iSup_abs_sum_labelSign_le μ hf hC σ
    _ = 2 * D + C * (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, |∑ i, labelSign (σ i)|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum Finset.univ _ C]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ _ := by
        refine add_le_add_right (mul_le_mul_of_nonneg_left (hs.trans_eq ?_) hC0) _
        congr 1
        simp
        ring

/-! ### Metric entropy in `L²` of the empirical measure -/

omit [Nonempty T] [IsProbabilityMeasure μ] in
/-- **Large entropy makes Gaussian averages large** (Sudakov): if the covering number at scale `ε`
of the class in `L²` of the empirical measure of the sample `z` exceeds `exp (δ |ι|)`, then
`𝔼 ⨆ t, |∑ i, g i * f t (z i)|` is at least `ε √δ |ι| / 156`. -/
theorem mul_card_le_integral_gaussian_of_exp_lt_coveringNumber (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) {z : ι → Z}
    (hz : ENNReal.ofReal (Real.exp (δ * Fintype.card ι)) <
      canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε) :
    ε * √δ / 156 * Fintype.card ι ≤
      ∫ g, ⨆ t, |∑ i, g i * f t (z i)| ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  set x := Real.exp (δ * Fintype.card ι)
  have hk : ((⌊x⌋₊ : ℕ∞) : ℝ≥0∞) <
      canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε := by
    refine lt_of_le_of_lt ?_ hz
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (Real.exp_pos _).le)
  obtain ⟨A, hA, hsep⟩ := exists_card_eq_of_le_canonicalCoveringNumber hε (n := ⌊x⌋₊ + 1) (by
    exact_mod_cast Order.add_one_le_of_lt (ENat.toENNReal_lt.1 hk))
  have h := mul_sqrt_log_card_le_integral_iSup_abs_sum_gaussian (a := fun t i => f t (z i))
    (fun t i => hC t (z i)) (A := A) (Finset.card_pos.1 (by omega))
    (r := √(Fintype.card ι) * ε) fun s hs t ht hst => by
      rw [← sqrt_card_mul_canonicalDist_empiricalFiniteMeasure hf z s t]
      exact mul_le_mul_of_nonneg_left (hsep s hs t ht hst).le (Real.sqrt_nonneg _)
  refine le_trans ?_ h
  have hlog : δ * Fintype.card ι ≤ Real.log A.card := by
    rw [hA, Real.le_log_iff_exp_le (by positivity)]
    exact_mod_cast (Nat.lt_floor_add_one x).le
  have h1 : √(Fintype.card ι) * √(Fintype.card ι) = (Fintype.card ι : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc ε * √δ / 156 * Fintype.card ι
      = √(Fintype.card ι) * ε * √(δ * Fintype.card ι) / 156 := by
        rw [Real.sqrt_mul hδ]
        linear_combination -(ε * √δ / 156) * h1
    _ ≤ _ := by gcongr

omit [Countable T] [IsProbabilityMeasure μ] in
/-- **Small entropy makes averages with random signs small**: if the covering number at scale `ε` of
the class in `L²` of the empirical measure of the sample `z` is at most `exp (δ |ι|)`, then
`𝔼 ⨆ t, |∑ i, σ i * f t (z i)|` is at most `|ι| ε + √(2 |ι| C² (log 2 + δ |ι|))`. -/
theorem average_iSup_abs_sum_le_of_coveringNumber_le_exp [DecidableEq ι]
    (hf : ∀ t, Measurable (f t)) (hC : ∀ t x, |f t x| ≤ C) {ε δ : ℝ} {z : ι → Z}
    (hz : canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε ≤
      ENNReal.ofReal (Real.exp (δ * Fintype.card ι))) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ≤
      Fintype.card ι * ε +
        √(2 * (Fintype.card ι * C ^ 2) * (Real.log 2 + δ * Fintype.card ι)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.arbitrary T) (z (Classical.arbitrary ι)))
  have hD : ((NNReal.sqrt (Fintype.card ι) * C.toNNReal : ℝ≥0) : ℝ) ^ 2 =
      Fintype.card ι * C ^ 2 := by
    rw [NNReal.coe_mul, mul_pow, Real.coe_toNNReal _ hC0]
    simp
  obtain ⟨A, hA, hcard⟩ := exists_cover_card_eq_canonicalCoveringNumber
    (f := f) (P := (empiricalFiniteMeasure z : Measure Z)) (ε := ε) fun h => by
      rw [h, ENat.toENNReal_top] at hz
      exact ENNReal.ofReal_ne_top (top_le_iff.1 hz)
  rw [← hcard, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hz
  have hpos : 0 < A.card := by
    obtain ⟨c, hc, -⟩ := hA (Classical.arbitrary T)
    exact Finset.card_pos.2 ⟨c, hc⟩
  have h := average_iSup_abs_sum_labelSign_mul_le_of_cover (a := fun t i => f t (z i)) (A := A)
    (r := √(Fintype.card ι) * ε) (D := NNReal.sqrt (Fintype.card ι) * C.toNNReal)
    (fun t => by
      obtain ⟨c, hc, h⟩ := hA t
      refine ⟨c, hc, ?_⟩
      rw [← sqrt_card_mul_canonicalDist_empiricalFiniteMeasure hf z t c]
      exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)) fun c _ => by
      rw [hD]
      exact (Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.1 (hC c (z i))).1
        (abs_le.1 (hC c (z i))).2).trans_eq (by simp)
  have hlog : Real.log (2 * A.card) ≤ Real.log 2 + δ * Fintype.card ι := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    exact add_le_add_right ((Real.log_le_iff_le_exp (by positivity)).2 hz) _
  rw [hD, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
  refine h.trans (add_le_add_right (Real.sqrt_le_sqrt ?_) _)
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-! ### The equivalences -/

omit [Nonempty T] in
private theorem integrable_iSup_abs_sum_prod (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) :
    Integrable (fun p : (ι → Z) × (ι → ℝ) => ⨆ t, |∑ i, p.2 i * f t (p.1 i)|)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  have hB : Integrable (fun g : ι → ℝ => C * ∑ i, |g i|)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (integrable_finsetSum _ fun i _ => (integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1)
      (i := i) (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl)).abs).const_mul C
  refine integrable_iSup_of_abs_le
    (fun t => (continuous_abs.measurable.comp (by have := hf t; fun_prop)).aemeasurable)
    (hB.comp_snd _) (ae_of_all _ fun p t => (abs_abs _).trans_le
      (abs_sum_mul_le (a := fun t i => f t (p.1 i)) (fun t i => hC t (p.1 i)) p.2 t))

/-- Averages with Gaussian multipliers against averages with random signs, for a random sample. -/
theorem integral_integral_gaussian_le_mul_add [DecidableEq ι] (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) {M : ℝ} (hM : 0 < M) :
    ∫ z, ∫ g, ⨆ t, |∑ i, g i * f t (z i)| ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        ∂(Measure.pi fun _ : ι => μ) ≤
      M * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂(Measure.pi fun _ : ι => μ) +
          Fintype.card ι * C / M := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (hC (Classical.arbitrary T) (Classical.choice μ.nonempty_of_neZero))
  have hi := ((integrable_average_iSup_abs_sum (ι := ι) μ hf hC).const_mul M).add
    (integrable_const (Fintype.card ι * C / M))
  refine (integral_mono (integrable_iSup_abs_sum_prod μ hf hC).integral_prod_left hi fun z =>
    integral_iSup_abs_sum_gaussian_le_mul_average_add (fun t i => hC t (z i)) hC0 hM).trans_eq ?_
  rw [Pi.add_def, integral_add ((integrable_average_iSup_abs_sum μ hf hC).const_mul _)
    (integrable_const _)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

omit [Nonempty T] in
/-- Averages with random signs against averages with Gaussian multipliers, for a random sample. -/
theorem integral_average_le_sqrt_mul_integral_integral_gaussian [DecidableEq ι]
    (hf : ∀ t, Measurable (f t)) (hC : ∀ t x, |f t x| ≤ C) :
    ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂(Measure.pi fun _ : ι => μ) ≤
      √(Real.pi / 2) * ∫ z, ∫ g, ⨆ t, |∑ i, g i * f t (z i)|
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂Measure.pi fun _ : ι => μ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_average_iSup_abs_sum μ hf hC)
    ((integrable_iSup_abs_sum_prod μ hf hC).integral_prod_left.const_mul _) fun z =>
      average_iSup_abs_sum_le_sqrt_mul_integral_gaussian fun t i => hC t (z i)

omit [Nonempty T] in
/-- **The entropy is small with high probability if the Gaussian averages are small.** -/
theorem measureReal_exp_lt_coveringNumber_le (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    ε * √δ / 156 * Fintype.card ι * (Measure.pi fun _ : ι => μ).real
        {z | ENNReal.ofReal (Real.exp (δ * Fintype.card ι)) <
          canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε} ≤
      ∫ z, ∫ g, ⨆ t, |∑ i, g i * f t (z i)| ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
        ∂Measure.pi fun _ : ι => μ := by
  have hM := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z : ι → Z => integral_nonneg fun g : ι → ℝ =>
      Real.iSup_nonneg fun t => abs_nonneg (∑ i, g i * f t (z i)))
    (integrable_iSup_abs_sum_prod μ hf hC).integral_prod_left (ε * √δ / 156 * Fintype.card ι)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun z hz => ?_) (by positivity)) hM
  exact mul_card_le_integral_gaussian_of_exp_lt_coveringNumber hf hC hε hδ hz

/-- **Averages with random signs are small if the entropy is small with high probability.** -/
theorem integral_average_iSup_abs_sum_le_of_coveringNumber [DecidableEq ι]
    (hf : ∀ t, Measurable (f t)) (hC : ∀ t x, |f t x| ≤ C) {ε δ : ℝ} (hε : 0 ≤ ε) :
    ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂(Measure.pi fun _ : ι => μ) ≤
      Fintype.card ι * ε + √(2 * (Fintype.card ι * C ^ 2) * (Real.log 2 + δ * Fintype.card ι)) +
        C * Fintype.card ι * (Measure.pi fun _ : ι => μ).real
          {z | ENNReal.ofReal (Real.exp (δ * Fintype.card ι)) <
            canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε} := by
  set P := Measure.pi fun _ : ι => μ
  set S := {z : ι → Z | ENNReal.ofReal (Real.exp (δ * Fintype.card ι)) <
    canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε}
  set b := Fintype.card ι * ε +
    √(2 * (Fintype.card ι * C ^ 2) * (Real.log 2 + δ * Fintype.card ι))
  have hS := measurableSet_toMeasurable P S
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (hC (Classical.arbitrary T) (Classical.choice μ.nonempty_of_neZero))
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have hle (z : ι → Z) : ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
      ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ≤
        b + (toMeasurable P S).indicator (fun _ => C * Fintype.card ι) z := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem (subset_toMeasurable P S hz), inv_mul_le_iff₀ h2]
      have h1 (σ : ι → Bool) : ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ≤ C * Fintype.card ι :=
        ciSup_le fun t => (abs_sum_mul_le (fun t i => hC t (z i)) _ t).trans_eq
          (by simp [abs_labelSign])
      refine (Finset.sum_le_sum fun σ _ => h1 σ).trans ?_
      have hb : 0 ≤ b := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) h2.le
    · refine (average_iSup_abs_sum_le_of_coveringNumber_le_exp hf hC (not_lt.1 hz)).trans ?_
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by positivity) z)
  have hI : Integrable ((toMeasurable P S).indicator fun _ => C * (Fintype.card ι : ℝ)) P :=
    (integrable_const _).indicator hS
  refine (integral_mono (integrable_average_iSup_abs_sum μ hf hC) ((integrable_const b).add hI)
    hle).trans_eq ?_
  rw [Pi.add_def, integral_add (integrable_const _) hI, integral_indicator_const _ hS]
  simp [measureReal_def, measure_toMeasurable, mul_comm]

/-- If `r n ≤ ε n + √(2 n C² (log 2 + δ n)) + C n p n` with `p n → 0` for all `ε, δ > 0`, then
`r n / n → 0`. -/
private theorem tendsto_div_zero_of_le {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) {p : ℝ → ℝ → ℕ → ℝ}
    (hC : 0 ≤ C) (hp : ∀ ε > 0, ∀ δ > 0, Tendsto (p ε δ) atTop (𝓝 0))
    (h : ∀ ε > 0, ∀ δ > 0, ∀ n : ℕ, r n ≤ n * ε + √(2 * (n * C ^ 2) * (Real.log 2 + δ * n)) +
      C * n * p ε δ n) : Tendsto (fun n => r n / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le
    (div_nonneg (hr n) n.cast_nonneg), fun η hη => ?_⟩
  set δ := (η / (4 * (C + 1))) ^ 2 / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hsq : √(2 * C ^ 2 * (0 + δ)) < η / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : C ^ 2 * (η / (4 * (C + 1))) ^ 2 ≤ (η / 4) ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [hδ]
    nlinarith
  have hlim : Tendsto (fun n : ℕ => η / 4 + √(2 * C ^ 2 * (Real.log 2 / n + δ)) +
      C * p (η / 4) δ n) atTop (𝓝 (η / 4 + √(2 * C ^ 2 * (0 + δ)) + C * 0)) :=
    ((((tendsto_const_div_atTop_nhds_zero_nat _).add_const δ).const_mul _).sqrt.const_add _).add
      ((hp _ (by positivity) δ hδ0).const_mul C)
  filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : _ < η)), eventually_gt_atTop 0]
    with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine lt_of_le_of_lt ?_ hn
  rw [div_le_iff₀ hn0']
  refine (h (η / 4) (by positivity) δ hδ0 n).trans_eq ?_
  have h3 : 2 * (n * C ^ 2) * (Real.log 2 + δ * n) =
      (n : ℝ) ^ 2 * (2 * C ^ 2 * (Real.log 2 / n + δ)) := by
    field_simp
  rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn0'.le]
  ring

/-- If `s n ≤ M r n + C n / M` for all `M > 0` and `r n / n → 0`, then `s n / n → 0`. -/
private theorem tendsto_div_zero_of_forall_le_mul_add {r s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (hC : 0 ≤ C) (h : ∀ M > 0, ∀ n : ℕ, s n ≤ M * r n + n * C / M)
    (hr : Tendsto (fun n => r n / n) atTop (𝓝 0)) : Tendsto (fun n => s n / n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le
    (div_nonneg (hs n) n.cast_nonneg), fun η hη => ?_⟩
  have hM : 0 < 2 * (C + 1) / η := by positivity
  have hCM : C / (2 * (C + 1) / η) < η / 2 := by
    rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hlim : Tendsto (fun n => 2 * (C + 1) / η * (r n / n)) atTop (𝓝 0) := by
    simpa using hr.const_mul (2 * (C + 1) / η)
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hη)), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine (div_le_div_of_nonneg_right (h _ hM n) hn0'.le).trans_lt ?_
  rw [add_div, mul_div_assoc, mul_div_assoc (n : ℝ), mul_div_cancel_left₀ _ hn0'.ne']
  linarith

/-- If `s n ≤ 2 r n + C √(2 log 2 n)` and `r n / n → 0`, then `s n / n → 0`. -/
private theorem tendsto_div_zero_of_le_two_mul_add {r s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (h : ∀ n : ℕ, s n ≤ 2 * r n + C * √(2 * Real.log 2 * n))
    (hr : Tendsto (fun n => r n / n) atTop (𝓝 0)) : Tendsto (fun n => s n / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => C * √(2 * Real.log 2) * (√n)⁻¹) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      ).const_mul (C * √(2 * Real.log 2))
  refine squeeze_zero (fun n => div_nonneg (hs n) n.cast_nonneg) (fun n => ?_)
    (by simpa only [mul_zero, add_zero] using (hr.const_mul 2).add h1)
  refine (div_le_div_of_nonneg_right (h n) n.cast_nonneg).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), add_div, ← Real.sqrt_div_self (x := n)]
  ring

/-- **Characterizations of Glivenko–Cantelli classes** (van Handel, Problem 7.2): for a countable
class of uniformly bounded functions and independent samples with law `μ`, the following are
equivalent.
1. The mean of the uniform deviation of the averages from the expectations tends to zero.
2. The uniform deviation tends to zero almost surely.
3. The averages with random signs tend to zero, uniformly over the class, in mean.
4. The averages with Gaussian multipliers tend to zero, uniformly over the class, in mean.
5. The metric entropy of the class in `L²` of the empirical measure, at every scale `ε`, is `o(n)`
in probability. -/
theorem glivenkoCantelli_tfae (hf : ∀ t, Measurable (f t)) (hC : ∀ t x, |f t x| ≤ C) :
    List.TFAE [
      Tendsto (fun n : ℕ => (∫ z, ⨆ t, |∑ i, (f t (z i) - ∫ x, f t x ∂μ)|
        ∂Measure.pi fun _ : Fin n => μ) / n) atTop (𝓝 0),
      ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => μ, Tendsto (fun n : ℕ =>
        (⨆ t, |∑ i : Fin n, (f t (x i) - ∫ y, f t y ∂μ)|) / n) atTop (𝓝 0),
      Tendsto (fun n : ℕ => (∫ z, ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂Measure.pi fun _ : Fin n => μ) / n) atTop (𝓝 0),
      Tendsto (fun n : ℕ => (∫ z, ∫ g, ⨆ t, |∑ i, g i * f t (z i)|
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) ∂Measure.pi fun _ : Fin n => μ) / n)
          atTop (𝓝 0),
      ∀ ε > 0, ∀ δ > 0, Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => μ).real
        {z | ENNReal.ofReal (Real.exp (δ * n)) <
          canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε}) atTop (𝓝 0)] := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (hC (Classical.arbitrary T) (Classical.choice μ.nonempty_of_neZero))
  have hrad (n : ℕ) : 0 ≤ ∫ z, ((2 : ℝ) ^ n)⁻¹ * ∑ σ : Fin n → Bool,
      ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂Measure.pi fun _ : Fin n => μ :=
    integral_nonneg fun z => mul_nonneg (by positivity) <|
      Finset.sum_nonneg fun σ _ => Real.iSup_nonneg fun t => abs_nonneg _
  have hz (c : ℝ) {r : ℕ → ℝ} (h : Tendsto (fun n => r n / n) atTop (𝓝 0)) :
      Tendsto (fun n => c * r n / n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using h.const_mul c
  tfae_have 1 ↔ 2 := by
    refine (ae_tendsto_iSup_abs_sum_div_iff (ν := fun _ => μ)
      (h := fun t _ x => f t x - ∫ y, f t y ∂μ) (C := C + C) (fun t _ => (hf t).sub_const _)
      fun t _ x => (abs_sub _ _).trans (add_le_add (hC t x) ?_)).symm
    simpa using norm_integral_le_of_norm_le_const (C := C) (μ := μ) (f := f t)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hC t x))
  tfae_have 3 → 1 := fun h => by
    refine squeeze_zero (fun n => div_nonneg (integral_nonneg fun z =>
      Real.iSup_nonneg fun t => abs_nonneg _) n.cast_nonneg) (fun n => ?_) (hz 2 h)
    have h1 := integral_iSup_abs_sum_sub_le_two_mul_average (ι := Fin n) μ hf hC
    rw [Fintype.card_fin] at h1
    exact div_le_div_of_nonneg_right h1 n.cast_nonneg
  tfae_have 1 → 3 := tendsto_div_zero_of_le_two_mul_add hrad fun n => by
    simpa only [Fintype.card_fin] using integral_average_le_two_mul_add (ι := Fin n) μ hf hC
  tfae_have 4 → 3 := fun h => by
    refine squeeze_zero (fun n => div_nonneg (hrad n) n.cast_nonneg) (fun n => ?_)
      (hz √(Real.pi / 2) h)
    have h1 := integral_average_le_sqrt_mul_integral_integral_gaussian (ι := Fin n) μ hf hC
    rw [Fintype.card_fin] at h1
    exact div_le_div_of_nonneg_right h1 n.cast_nonneg
  tfae_have 3 → 4 := tendsto_div_zero_of_forall_le_mul_add (fun n => integral_nonneg fun z =>
      integral_nonneg fun g => Real.iSup_nonneg fun t => abs_nonneg _) hC0 fun M hM n => by
    simpa only [Fintype.card_fin] using
      integral_integral_gaussian_le_mul_add (ι := Fin n) μ hf hC hM
  tfae_have 4 → 5 := fun h ε hε δ hδ => by
    have hc : 0 < ε * √δ / 156 := by positivity
    refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ (hz (ε * √δ / 156)⁻¹ h)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := measureReal_exp_lt_coveringNumber_le (ι := Fin n) μ hf hC hε.le hδ.le
    rw [Fintype.card_fin] at h1
    rw [inv_mul_eq_div, div_div, le_div_iff₀ (mul_pos hc (Nat.cast_pos.2 hn)), mul_comm]
    exact h1
  tfae_have 5 → 3 := fun h => tendsto_div_zero_of_le hrad hC0 h fun ε hε δ _ n => by
    simpa only [Fintype.card_fin] using
      integral_average_iSup_abs_sum_le_of_coveringNumber (ι := Fin n) μ hf hC (δ := δ) hε.le
  tfae_finish

end ProbabilityTheory
