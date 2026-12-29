/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.IidLogSumExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The participation ratio of the random energy model

Let `g i`, `i ∈ ι`, be independent standard Gaussians, `L = log |ι| → ∞`, and let
`p i ∝ exp (t √(2 L) g i)` be the Gibbs weights. The mean participation ratio `𝔼 ∑ i, p i ^ 2`,
the probability that two replicas coincide, tends to `max 0 (1 - 1 / t)`: it vanishes above the
condensation temperature and is positive below it (Krzakala–Zdeborová, (15.30)–(15.42), where it
is obtained by the replica method).

The proof is the general principle that the limit free entropy determines the mean Gibbs averages
of the covariance (`tendsto_mul_integral_covariance_sub_deriv`), applied to the covariance
`2 t² L` times the identity.

## Main results

* `ProbabilityTheory.tendsto_integral_sum_sq_gibbs_gaussian`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set Real Matrix
open scoped Topology

namespace ProbabilityTheory

/-- The limit free entropy of the random energy model is differentiable, also at the transition. -/
private theorem hasDerivAt_remFreeEntropy (t : ℝ) :
    HasDerivAt (fun s : ℝ => if s ≤ 1 then 1 + s ^ 2 else 2 * s) (2 * min t 1) t := by
  have h1 (x : ℝ) : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 (x : ℝ) : HasDerivAt (fun s : ℝ => 2 * s) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [min_eq_left ht.le]
    refine (h1 t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using ite_eq_left (le_of_lt hs)
  · rw [min_self, mul_one]
    have hl : HasDerivWithinAt (fun s : ℝ => if s ≤ 1 then 1 + s ^ 2 else 2 * s) 2 (Iic 1) 1 := by
      have := (h1 1).hasDerivWithinAt (s := Iic (1 : ℝ))
      rw [mul_one] at this
      exact this.congr (fun s hs => ite_eq_left hs) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (fun s : ℝ => if s ≤ 1 then 1 + s ^ 2 else 2 * s) 2 (Ici 1) 1 := by
      refine (h2 1).hasDerivWithinAt.congr (fun s hs => ?_) (by norm_num)
      split_ifs with h
      · rw [le_antisymm h hs]
        norm_num
      · rfl
    simpa [Iic_union_Ici] using hl.union hr
  · rw [min_eq_right ht.le, mul_one]
    refine (h2 t).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using ite_eq_right (not_le.2 hs)

/-- For two replicas of the Gibbs measure, the mean of `1 σ⁰σ⁰ - 1 σ⁰σ¹` is one minus the
participation ratio. -/
private theorem integral_pi_count_tilted_one_sub {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : ι → ℝ) :
    ∫ σ : Fin 2 → ι, ((1 : Matrix ι ι ℝ) (σ 0) (σ 0) - (1 : Matrix ι ι ℝ) (σ 0) (σ 1))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted f) =
      1 - ∑ i, (exp (f i) / ∑ j, exp (f j)) ^ 2 := by
  set p : ι → ℝ := fun i => exp (f i) / ∑ j, exp (f j) with hp
  have hp1 : ∑ i, p i = 1 := by
    rw [← sum_div, div_self (sum_pos (fun _ _ => exp_pos _) univ_nonempty).ne']
  rw [integral_pi_fin_two_count_tilted f
    (fun x y => (1 : Matrix ι ι ℝ) x x - (1 : Matrix ι ι ℝ) x y)]
  change ∑ x, ∑ y, p x * p y * ((1 : Matrix ι ι ℝ) x x - (1 : Matrix ι ι ℝ) x y) = _
  simp only [one_apply_eq, mul_one, mul_sub, sum_sub_distrib, ← mul_sum, hp1]
  refine congrArg (1 - ·) (sum_congr rfl fun x _ => ?_)
  rw [sum_eq_single x (fun y _ hy => by rw [one_apply_ne (Ne.symm hy), mul_zero])
    (fun h => absurd (Finset.mem_univ x) h), one_apply_eq, mul_one, sq]

/-- The covariance of the field `(t √c g i)` is `t² c` times the identity. -/
private theorem integral_const_mul_eval_mul_const_mul_eval {ι : Type*} [Fintype ι]
    [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (t : ℝ) (i j : ι) :
    ∫ g, t * √c * g i * (t * √c * g j) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      t ^ 2 * c * (1 : Matrix ι ι ℝ) i j := by
  have hmul : (fun g : ι → ℝ => t * √c * g i * (t * √c * g j)) =
      fun g => t ^ 2 * c * (g i * g j) := by
    funext g
    linear_combination t ^ 2 * g i * g j * mul_self_sqrt hc
  rw [hmul, integral_const_mul, integral_pi_gaussianReal_coord_mul]
  rfl

/-- The mean free entropy of the Gaussian field with covariance `x² c` times the identity is that
of the independent Gaussians `(|x| √c g i)`. -/
private theorem integral_log_sum_exp_multivariateGaussian_smul_one {ι : Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ∫ ω, log (∑ i, exp (ω i))
        ∂multivariateGaussian 0 (0 + (x ^ 2 * c) • (1 : Matrix ι ι ℝ)) =
      ∫ g, log (∑ i, exp (|x| * √c * g i)) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have hS : ((x ^ 2 * c) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    PosSemidef.one.smul (by positivity)
  rw [zero_add]
  have h0 (i : ι) : ∫ g, |x| * √c * g i ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun y => y) (by fun_prop), integral_id_gaussianReal, mul_zero]
  have h := abs_integral_log_sum_exp_sub_le_of_covariance (δ := 0)
    (X := fun i (g : ι → ℝ) => |x| * √c * g i)
    (Y := fun i (ω : EuclideanSpace ℝ ι) => ω i)
    (hasGaussianLaw_const_mul (|x| * √c)).1
    (hasGaussianLaw_ofLp_multivariateGaussian ((x ^ 2 * c) • (1 : Matrix ι ι ℝ))) h0
    (fun i => TauCeti.Probability.integral_eval_multivariateGaussian 0 _ i) (fun i j => ?_) 0
  · simp only [Pi.zero_apply, add_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  rw [integral_mul_eval_multivariateGaussian hS, integral_const_mul_eval_mul_const_mul_eval hc,
    sq_abs, Matrix.smul_apply, smul_eq_mul, sub_self, abs_zero]

/-- A participation ratio is at most `card ι`, hence integrable. -/
private theorem integrable_sum_sq_gibbs {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ι → ℝ} (hf : Measurable f) :
    Integrable (fun ω => ∑ i, (exp (f ω i) / ∑ j, exp (f ω j)) ^ 2) μ := by
  refine integrable_finsetSum _ fun i _ => Integrable.of_bound
    (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (single_le_sum
    (f := fun j => exp (f ω j)) (fun _ _ => (exp_pos _).le)
    (Finset.mem_univ i)) (sum_nonneg fun _ _ => (exp_pos _).le))

/-- **The participation ratio of the random energy model** tends to `max 0 (1 - 1 / t)`. -/
theorem tendsto_integral_sum_sq_gibbs_gaussian {α : Type*} {l : Filter α} {κ : α → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    (hκ : Tendsto (fun n => Fintype.card (κ n)) l atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ∫ g, ∑ i, (exp (t * √(2 * log (Fintype.card (κ n))) * g i) /
          ∑ j, exp (t * √(2 * log (Fintype.card (κ n))) * g j)) ^ 2
        ∂(Measure.pi fun _ : κ n => gaussianReal 0 1)) l (𝓝 (max 0 (1 - 1 / t))) := by
  classical
  let : ∀ n, MeasurableSpace (κ n) := fun _ => ⊤
  set L := fun n => log (Fintype.card (κ n)) with hLdef
  have hL : Tendsto L l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hκ)
  have hc (n : α) : 0 ≤ 2 * L n :=
    mul_nonneg zero_le_two (log_natCast_nonneg _)
  have hp (x : ℝ) : Tendsto (fun n => (∫ ω, log (∑ i, exp (ω i)) ∂multivariateGaussian 0
      ((0 : Matrix (κ n) (κ n) ℝ) + (x ^ 2 * (2 * L n)) • 1)) / (2 * L n)) l
      (𝓝 ((if |x| ≤ 1 then 1 + |x| ^ 2 else 2 * |x|) / 2)) := by
    refine ((tendsto_integral_log_sum_exp_gaussian_div_log_card hκ (abs_nonneg x)).div_const
      2).congr fun n => ?_
    rw [integral_log_sum_exp_multivariateGaussian_smul_one (hc n), div_div, mul_comm (L n)]
  have hd : HasDerivAt (fun x : ℝ => (if |x| ≤ 1 then 1 + |x| ^ 2 else 2 * |x|) / 2)
      (min t 1) t := by
    have h := (hasDerivAt_remFreeEntropy t).div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [abs_of_pos hx]
  have h := tendsto_mul_integral_covariance_sub_deriv (l := l) (α := κ) (D := fun _ => 0)
    (C := fun _ => 1) (fun _ => PosSemidef.zero) (fun _ => PosSemidef.one)
    (n := fun n => 2 * L n) ((hL.eventually_gt_atTop 0).mono fun n hn => mul_pos two_pos hn)
    hp (t := t) hd.differentiableAt (Ω := fun n => κ n → ℝ)
    (μ := fun n => Measure.pi fun _ : κ n => gaussianReal 0 1)
    (H := fun n g i => t * √(2 * L n) * g i)
    (Eventually.of_forall fun n => (hasGaussianLaw_const_mul _).1)
    (Eventually.of_forall fun n i => by
      rw [integral_const_mul, integral_comp_eval (μ := fun _ : κ n => gaussianReal 0 1) (i := i)
        (f := fun y => y) (by fun_prop), integral_id_gaussianReal, mul_zero])
    (Eventually.of_forall fun n i j => by
      rw [integral_const_mul_eval_mul_const_mul_eval (hc n), Matrix.zero_apply, zero_add])
  rw [hd.deriv] at h
  have hlim : 1 - min t 1 / t = max 0 (1 - 1 / t) := by
    rcases le_total t 1 with h1 | h1
    · rw [min_eq_left h1, div_self ht.ne', sub_self, max_eq_left]
      exact sub_nonpos.2 ((one_le_div₀ ht).2 h1)
    · rw [min_eq_right h1, max_eq_right]
      exact sub_nonneg.2 ((div_le_one₀ ht).2 h1)
  rw [← hlim]
  refine ((h.div_const t).const_sub 1).congr fun n => ?_
  simp only [integral_pi_count_tilted_one_sub]
  rw [integral_sub (integrable_const _) (integrable_sum_sq_gibbs (by fun_prop)),
    integral_const, probReal_univ, one_smul,
    mul_div_cancel_left₀ _ ht.ne', sub_sub_cancel]

end ProbabilityTheory
