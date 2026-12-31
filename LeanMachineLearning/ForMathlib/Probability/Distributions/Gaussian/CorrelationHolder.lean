/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelationComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CorrelationSemicontinuity
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality for Gaussian pairs with nearby correlations

Let `z` and `y` be independent standard Gaussian variables. The pair `(z, s z + √(1 - s ^ 2) y)` is
a standard Gaussian pair with the correlation `s`. The laws for two correlations `s ≠ t` have an
unbounded ratio of densities, so an integrable function for `s` need not be integrable for `t`. But
the ratio has finite moments of every order if `t` is close to `s`. So the mean for `t` of a
function `g ≥ 0` is at most a constant times the `L^q` norm of `g` for `s`, for every `q > 1`.

## Main results

* `MeasureTheory.lintegral_mul_le_Lp_mul_of_le_rpow_mul`: Hölder's inequality for a change of
  density, for any measure.
* `ProbabilityTheory.exists_eventually_lintegral_correlated_gaussian_le`: the inequality, with a
  parameter `θ` that is independent of the pair.
* `ProbabilityTheory.eventually_integrable_exp_and_exists_integral_exp_sub_exp_min_le`: an
  exponential moment of an order `q > 1` for one correlation gives uniformly small upper tails for
  all correlations near it.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- **Hölder's inequality for a change of density.** Let `k` and `l` be densities with respect to a
measure `μ`, and let `k ≤ l ^ (1 / q) R`, where `p` and `q` are conjugate exponents. Then the mean
of `g ≥ 0` for the density `k` is at most the `L^p` norm of `R` times the `L^q` norm of `g` for the
density `l`. The best choice is `R = k / l ^ (1 / q)`. -/
theorem lintegral_mul_le_Lp_mul_of_le_rpow_mul {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {p q : ℝ} (hpq : p.HolderConjugate q)
    {k l R g : α → ℝ≥0∞} (hR : AEMeasurable R μ) (hl : AEMeasurable l μ) (hg : AEMeasurable g μ)
    (h : ∀ᵐ x ∂μ, k x ≤ l x ^ (1 / q) * R x) :
    ∫⁻ x, k x * g x ∂μ ≤
      (∫⁻ x, R x ^ p ∂μ) ^ (1 / p) * (∫⁻ x, l x * g x ^ q ∂μ) ^ (1 / q) := by
  refine (lintegral_mono_ae (h.mono fun x hx => ?_)).trans
    ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hR ((hl.pow_const (1 / q)).mul hg)).trans_eq ?_)
  · exact (mul_le_mul_left hx _).trans_eq (by simp only [Pi.mul_apply]; ring)
  · congr 3 with x
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpq.symm.ne_zero, ENNReal.rpow_one]

end MeasureTheory

namespace ProbabilityTheory

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}

/-- The exponent in the `p`-th moment of the ratio of the densities of the second variable given the
first, for a correlation `t` near `s`. The difference of the exponents is bounded by
`abs_sq_sub_mul_div_sub_le`. -/
private theorem neg_mul_add_mul_sq_div_le {p s t z w c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    (ht : c ≤ 1 - t ^ 2) (hs : c ≤ 1 - s ^ 2) (hst : 256 * p * |s - t| ≤ c ^ 2) :
    -(p * ((w - t * z) ^ 2 / (2 * (1 - t ^ 2)))) +
      (p - 1) * ((w - s * z) ^ 2 / (2 * (1 - s ^ 2))) ≤ z ^ 2 / 4 - w ^ 2 / 32 := by
  have hs0 : 0 < 1 - s ^ 2 := hc.trans_le hs
  have h1 := (abs_le.1 (abs_sq_sub_mul_div_sub_le hc ht hs (L := |z| + |w|)
    (le_add_of_nonneg_right (abs_nonneg w)) (le_add_of_nonneg_left (abs_nonneg z)))).2
  have h2 : p * (4 * (|z| + |w|) ^ 2 * |s - t| / c ^ 2) ≤ (z ^ 2 + w ^ 2) / 32 := by
    have h3 : (|z| + |w|) ^ 2 ≤ 2 * (z ^ 2 + w ^ 2) := by
      nlinarith [sq_abs z, sq_abs w, sq_nonneg (|z| - |w|)]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc p * (4 * (|z| + |w|) ^ 2 * |s - t|) = (|z| + |w|) ^ 2 * (4 * p * |s - t|) := by ring
      _ ≤ 2 * (z ^ 2 + w ^ 2) * (4 * p * |s - t|) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (z ^ 2 + w ^ 2) / 32 * (256 * p * |s - t|) := by ring
      _ ≤ (z ^ 2 + w ^ 2) / 32 * c ^ 2 := mul_le_mul_of_nonneg_left hst (by positivity)
  have h4 : w ^ 2 / 16 - z ^ 2 / 8 ≤ (w - s * z) ^ 2 / (2 * (1 - s ^ 2)) := by
    have h5 : w ^ 2 ≤ 2 * (w - s * z) ^ 2 + 2 * z ^ 2 := by
      nlinarith [sq_nonneg (w - 2 * s * z), mul_nonneg hs0.le (sq_nonneg z)]
    have h6 : (w - s * z) ^ 2 / 8 ≤ (w - s * z) ^ 2 / (2 * (1 - s ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg s])
    linarith
  have h7 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hp)
  have h8 : 0 ≤ w ^ 2 := sq_nonneg w
  have h9 : 0 ≤ z ^ 2 := sq_nonneg z
  linarith

/-- The density of the second variable given the first for the correlation `t`, divided by the power
`1 / q` of the density for `s`. -/
private theorem gaussianPDFReal_mul_rpow_le {p q s t z w c : ℝ} (hpq : p.HolderConjugate q)
    (hc : 0 < c) (ht : c ≤ 1 - t ^ 2) (hs : c ≤ 1 - s ^ 2) (hst : 256 * p * |s - t| ≤ c ^ 2) :
    gaussianPDFReal (t * z) (1 - t ^ 2).toNNReal w ≤
      gaussianPDFReal (s * z) (1 - s ^ 2).toNNReal w ^ (1 / q) *
        ((√(2 * Real.pi * c))⁻¹ * √(2 * Real.pi) ^ (1 / q) *
          Real.exp ((z ^ 2 / 4 - w ^ 2 / 32) / p)) := by
  have hs0 : 0 < 1 - s ^ 2 := hc.trans_le hs
  have ht0 : 0 < 1 - t ^ 2 := hc.trans_le ht
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have h1 := neg_mul_add_mul_sq_div_le (z := z) (w := w) hpq.lt.le hc ht hs hst
  have h2 : (√(2 * Real.pi * (1 - t ^ 2)))⁻¹ ≤ (√(2 * Real.pi * c))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))
  have h3 : 1 ≤ ((√(2 * Real.pi * (1 - s ^ 2)))⁻¹) ^ (1 / q) * √(2 * Real.pi) ^ (1 / q) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.one_le_rpow ?_ (by positivity)
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg s]))
  have h4 : -((w - t * z) ^ 2 / (2 * (1 - t ^ 2))) ≤
      -((w - s * z) ^ 2 / (2 * (1 - s ^ 2))) * (1 / q) + (z ^ 2 / 4 - w ^ 2 / 32) / p := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hp]
    have h5 : p * (1 / q) = p - 1 := by rw [mul_one_div, hpq.div_conj_eq_sub_one]
    linear_combination h1 + (w - s * z) ^ 2 / (2 * (1 - s ^ 2)) * h5
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hs0.le, Real.coe_toNNReal _ ht0.le, neg_div]
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  calc _ ≤ (√(2 * Real.pi * c))⁻¹ * 1 * Real.exp
        (-((w - s * z) ^ 2 / (2 * (1 - s ^ 2))) * (1 / q) + (z ^ 2 / 4 - w ^ 2 / 32) / p) := by
        rw [mul_one]
        exact mul_le_mul h2 (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)
    _ ≤ (√(2 * Real.pi * c))⁻¹ * (((√(2 * Real.pi * (1 - s ^ 2)))⁻¹) ^ (1 / q) *
        √(2 * Real.pi) ^ (1 / q)) * Real.exp
        (-((w - s * z) ^ 2 / (2 * (1 - s ^ 2))) * (1 / q) + (z ^ 2 / 4 - w ^ 2 / 32) / p) := by
        gcongr
    _ = _ := by
        rw [Real.exp_add]
        ring

/-- The bound of `gaussianPDFReal_mul_rpow_le` is in `L^p`. -/
private theorem lintegral_ofReal_mul_exp_rpow_ne_top [IsFiniteMeasure ν] {A p : ℝ} (hA : 0 ≤ A)
    (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (A * Real.exp ((x.1.2 ^ 2 / 4 - x.2 ^ 2 / 32) / p)) ^ p
      ∂(ν.prod (gaussianReal 0 1)).prod volume ≠ ∞ := by
  have h1 : Integrable (fun x : (Θ × ℝ) × ℝ =>
      A ^ p * (Real.exp (1 / 4 * x.1.2 ^ 2) * Real.exp (-(1 / 32) * x.2 ^ 2)))
        ((ν.prod (gaussianReal 0 1)).prod volume) :=
    (((integrable_exp_mul_sq_gaussianReal (by norm_num)).comp_snd ν).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num))).const_mul _
  refine ne_top_of_le_ne_top h1.lintegral_lt_top.ne (lintegral_mono fun x => ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.mul_rpow hA (Real.exp_pos _).le]
  rw [← Real.exp_mul, div_mul_cancel₀ _ hp.ne', ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring_nf))

/-- **Hölder's inequality for nearby correlations.** Let `s ∈ (-1, 1)` and let `p` and `q` be
conjugate exponents. There is a constant `C < ∞` such that for all correlations `t` near `s` and all
measurable `g ≥ 0`, the mean of `g` over the standard Gaussian pair with the correlation `t` is at
most `C` times the `L^q` norm of `g` for the correlation `s`. Here `g` may depend on an independent
variable `θ`. -/
theorem exists_eventually_lintegral_correlated_gaussian_le [IsFiniteMeasure ν] {p q s : ℝ}
    (hpq : p.HolderConjugate q) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ t in 𝓝 s, ∀ g : (Θ × ℝ) × ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x, g (x.1, t * x.1.2 + √(1 - t ^ 2) * x.2)
          ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1) ≤
        C * (∫⁻ x, g (x.1, s * x.1.2 + √(1 - s ^ 2) * x.2) ^ q
          ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) ^ (1 / q) := by
  have hs0 : 0 < 1 - s ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs))
  obtain ⟨c, hc, hcs⟩ := exists_between hs0
  obtain ⟨A, hA, hA0⟩ : ∃ A, A = (√(2 * Real.pi * c))⁻¹ * √(2 * Real.pi) ^ (1 / q) ∧ 0 ≤ A :=
    ⟨_, rfl, by positivity⟩
  refine ⟨_, ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hpq.nonneg)
    (lintegral_ofReal_mul_exp_rpow_ne_top (ν := ν) hA0 hpq.pos), ?_⟩
  have h1 : ∀ᶠ t in 𝓝 s, c < 1 - t ^ 2 :=
    (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t ^ 2) s).eventually_const_lt hcs
  have h2 : ∀ᶠ t in 𝓝 s, 256 * p * |s - t| < c ^ 2 :=
    (by fun_prop : ContinuousAt (fun t : ℝ => 256 * p * |s - t|) s).eventually_lt_const
      (by simpa using pow_pos hc 2)
  filter_upwards [h1, h2, isOpen_Ioo.mem_nhds hs] with t ht hst ht1 g hg
  rw [lintegral_correlated_gaussian_eq hg ht1, lintegral_correlated_gaussian_eq (hg.pow_const q) hs]
  refine lintegral_mul_le_Lp_mul_of_le_rpow_mul hpq ?_ ?_ hg.aemeasurable (.of_forall fun x => ?_)
  · fun_prop
  · simp only [gaussianPDF, gaussianPDFReal]
    fun_prop
  · simp only [gaussianPDF]
    rw [ENNReal.ofReal_rpow_of_nonneg (gaussianPDFReal_nonneg _ _ _)
      (one_div_nonneg.2 hpq.symm.nonneg), ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (gaussianPDFReal_nonneg _ _ _) _), hA]
    exact ENNReal.ofReal_le_ofReal (gaussianPDFReal_mul_rpow_le hpq hc ht.le hcs.le hst.le)

/-- **Exponential tails near one correlation.** Let `exp (q h)` be integrable for the correlation
`s ∈ (-1, 1)` and some `q > 1`. Then `exp h` is integrable for all correlations near `s`, and the
error of a truncation of `h` at a high level `L` is small, uniformly for the correlations near
`s`. -/
theorem eventually_integrable_exp_and_exists_integral_exp_sub_exp_min_le [IsFiniteMeasure ν]
    {h : (Θ × ℝ) × ℝ → ℝ} (hh : Measurable h) {q s : ℝ} (hq : 1 < q) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hi : Integrable (fun x => Real.exp (q * h (x.1, s * x.1.2 + √(1 - s ^ 2) * x.2)))
      ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1))) :
    (∀ᶠ t in 𝓝 s, Integrable (fun x => Real.exp (h (x.1, t * x.1.2 + √(1 - t ^ 2) * x.2)))
      ((ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1))) ∧
    ∀ δ > 0, ∃ L, ∀ᶠ t in 𝓝 s,
      ∫ x, (Real.exp (h (x.1, t * x.1.2 + √(1 - t ^ 2) * x.2)) -
        Real.exp (min (h (x.1, t * x.1.2 + √(1 - t ^ 2) * x.2)) L))
          ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1) ≤ δ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨C, hC, hb⟩ := exists_eventually_lintegral_correlated_gaussian_le (ν := ν)
    (Real.HolderConjugate.conjExponent hq).symm hs
  have hpow (x : ℝ) : ENNReal.ofReal (Real.exp x) ^ q = ENNReal.ofReal (Real.exp (q * x)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
  -- the errors of the truncations, and their limit for the correlation `s`
  let e (n : ℕ) (x : (Θ × ℝ) × ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (h x) - Real.exp (min (h x) n))
  have he (n : ℕ) : Measurable (e n) := by fun_prop
  have hlim : Tendsto (fun n => C * (∫⁻ x, e n (x.1, s * x.1.2 + √(1 - s ^ 2) * x.2) ^ q
      ∂(ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)) ^ (1 / q)) atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence
      (μ := (ν.prod (gaussianReal 0 1)).prod (gaussianReal 0 1))
      (F := fun n x => e n (x.1, s * x.1.2 + √(1 - s ^ 2) * x.2) ^ q) (f := fun _ => 0)
      (fun x => ENNReal.ofReal (Real.exp (q * h (x.1, s * x.1.2 + √(1 - s ^ 2) * x.2))))
      (fun n => by fun_prop) (fun n => .of_forall fun x => ?_) hi.lintegral_lt_top.ne
      (.of_forall fun x => ?_)
    · have h2 := ENNReal.Tendsto.const_mul (h1.ennrpow_const (1 / q)) (.inr hC)
      simpa [hq0.ne', hq0] using h2
    · dsimp only
      rw [← hpow]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_pos _).le))
        hq0.le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈h (x.1, s * x.1.2 + √(1 - s ^ 2) * x.2)⌉₊] with n hn
      simp only [e, min_eq_left (Nat.ceil_le.1 hn), sub_self, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hq0]
  refine ⟨hb.mono fun t ht => ?_, fun δ hδ => ?_⟩
  · refine ⟨Measurable.aestronglyMeasurable (by fun_prop),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)).2
        ((ht (fun x => ENNReal.ofReal (Real.exp (h x)))
        (by fun_prop)).trans_lt ?_)⟩
    simp only [hpow]
    exact ENNReal.mul_lt_top hC.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hi.lintegral_lt_top.ne)
  · obtain ⟨n, hn⟩ := (hlim.eventually_le_const (ENNReal.ofReal_pos.2 hδ)).exists
    refine ⟨n, hb.mono fun t ht => ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sub_nonneg.2
      (Real.exp_le_exp.2 (min_le_left _ _)))
        (Measurable.aestronglyMeasurable (by fun_prop))]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le ((ht (e n) (he n)).trans hn)

end ProbabilityTheory
