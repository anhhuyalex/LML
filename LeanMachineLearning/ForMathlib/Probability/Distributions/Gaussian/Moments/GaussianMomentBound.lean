/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
public import Mathlib.Probability.Distributions.Gaussian.Real
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bounds on products of scaled Gaussian moments

The moments of a centered Gaussian satisfy `|𝔼 g^n| ≤ n!`. A product of scaled moments
`∏_k 𝔼 (σ g)^{n_k}` is therefore bounded by `(∏ n_k!) σ^{∑ n_k}`.  The first absolute moment
gives the coupling bound `E |θ_q - θ_{q₀}| ≤ (1/√q₀ + 1/√(1-q₀)) |q - q₀|` for the Gaussian paths
`θ_q = √q z + √(1-q) ξ` (`integrable_dist_sqrt_path_and_integral_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Nat

open scoped NNReal

namespace ProbabilityTheory

/-- The first absolute moment of the standard Gaussian is at most one. -/
theorem integral_abs_gaussianReal_le_one : ∫ z : ℝ, |z| ∂gaussianReal 0 1 ≤ 1 := by
  have hm : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := hm.integrable_sq
  have habs : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) :=
    (hm.integrable (by norm_num)).abs
  calc ∫ z : ℝ, |z| ∂gaussianReal 0 1 ≤ ∫ z : ℝ, (1 + z ^ 2) / 2 ∂gaussianReal 0 1 :=
        integral_mono habs ((integrable_const (1 : ℝ)).add hsq |>.div_const 2) fun z => by
          nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const _) hsq,
          TauCeti.Probability.integral_sq_gaussianReal]
        simp

/-- The moments of the standard Gaussian satisfy `|𝔼 g^n| ≤ n!`. -/
theorem abs_integral_pow_gaussianReal_le (n : ℕ) :
    |∫ x : ℝ, x ^ n ∂(gaussianReal 0 1)| ≤ (n ! : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [integral_id_gaussianReal]
  | more n ih1 ih2 =>
    rw [integral_pow_add_two_gaussianReal, abs_mul]
    have h1 : |((n : ℝ) + 1)| = (n : ℝ) + 1 := abs_of_nonneg (by positivity)
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hb : (0 : ℝ) ≤ ((n : ℝ) + 1) * (n ! : ℝ) := by positivity
    calc ((n : ℝ) + 1) * |∫ x : ℝ, x ^ n ∂(gaussianReal 0 1)| ≤ ((n : ℝ) + 1) * (n ! : ℝ) :=
          mul_le_mul_of_nonneg_left ih1 (by positivity)
      _ ≤ ((n : ℝ) + 1 + 1) * (((n : ℝ) + 1) * (n ! : ℝ)) :=
          le_mul_of_one_le_left hb (by linarith)

/-- The moments of a centered Gaussian of variance `v` satisfy `|𝔼 g^n| ≤ n! (√v)^n`. -/
theorem abs_integral_pow_gaussianReal_zero_le (v : ℝ≥0) (n : ℕ) :
    |∫ x : ℝ, x ^ n ∂(gaussianReal 0 v)| ≤ (n ! : ℝ) * Real.sqrt v ^ n := by
  rw [gaussianReal_zero_eq_map_sqrt_mul, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_integral_pow_gaussianReal_le n)
    (pow_nonneg (Real.sqrt_nonneg _) _)

/-- A product of moments with a scale `σ k ≥ 0` for each factor, taken under arbitrary measures
`μ k` whose relevant moments satisfy `|∫ x ^ n_k dμ_k| ≤ n_k!`, is bounded by
`∏ (n_k! σ_k ^ {n_k})`. -/
theorem abs_prod_integral_pow_scaled_le_prod {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    (c : ι → ℕ) (hμ : ∀ k, |∫ x : ℝ, x ^ (c k) ∂(μ k)| ≤ ((c k)! : ℝ)) {σ : ι → ℝ}
    (hσ : ∀ k, 0 ≤ σ k) :
    |∏ k, ∫ x : ℝ, (σ k * x) ^ (c k) ∂(μ k)| ≤ ∏ k, ((c k) ! : ℝ) * σ k ^ (c k) := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
  have : ∫ x : ℝ, (σ k * x) ^ (c k) ∂(μ k) = σ k ^ (c k) * ∫ x : ℝ, x ^ (c k) ∂(μ k) := by
    simp only [mul_pow]
    rw [integral_const_mul]
  rw [this, abs_mul, abs_of_nonneg (pow_nonneg (hσ k) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hμ k) (pow_nonneg (hσ k) _)

/-- A product of Gaussian moments with a scale `σ k ≥ 0` for each factor is bounded by
`∏ (n_k! σ_k^{n_k})`. -/
theorem abs_prod_integral_pow_scaled_gaussianReal_le_prod {ι : Type*} [Fintype ι] (c : ι → ℕ)
    {σ : ι → ℝ} (hσ : ∀ k, 0 ≤ σ k) :
    |∏ k, ∫ x : ℝ, (σ k * x) ^ (c k) ∂(gaussianReal 0 1)| ≤ ∏ k, ((c k) ! : ℝ) * σ k ^ (c k) :=
  abs_prod_integral_pow_scaled_le_prod (fun _ => gaussianReal 0 1) c
    (fun _ => abs_integral_pow_gaussianReal_le _) hσ

/-- A product of scaled Gaussian moments is bounded by `(∏ n_k!) σ^{∑ n_k}`. -/
theorem abs_prod_integral_pow_scaled_gaussianReal_le {ι : Type*} [Fintype ι] (c : ι → ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    |∏ k, ∫ x : ℝ, (σ * x) ^ (c k) ∂(gaussianReal 0 1)| ≤
      (∏ k, ((c k) ! : ℝ)) * σ ^ (∑ k, c k) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact abs_prod_integral_pow_scaled_gaussianReal_le_prod c fun _ => hσ

/-- Gaussian moments of total degree `∑ n_k` with variance `v / x`, `v ≤ B`, decay like
`x ^ (-(∑ n_k) / 2)`. -/
theorem abs_prod_integral_pow_scaled_gaussianReal_le_div_rpow {ι : Type*} [Fintype ι]
    (c : ι → ℕ) {x v B : ℝ} (hx : 0 < x) (hv : 0 ≤ v) (hB : v ≤ B) :
    |∏ k, ∫ y : ℝ, (√(v / x) * y) ^ (c k) ∂(gaussianReal 0 1)| ≤
      (∏ k, ((c k) ! : ℝ)) * √B ^ (∑ k, c k) / x ^ (((∑ k, c k : ℕ) : ℝ) / 2) := by
  refine (abs_prod_integral_pow_scaled_gaussianReal_le c (Real.sqrt_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_div_pow_le hx hv hB _) (by positivity)

/-- **The coupling distance of two Gaussian paths.**  Let `z ∼ μ`, `ξ ∼ ν` be independent with
`E |z|, E |ξ| ≤ 1` (for instance standard Gaussians, `integral_abs_gaussianReal_le_one`).  For
`q ∈ [0, 1]` and `q₀ ∈ (0, 1)` the paths `θ_q = √q z + √(1-q) ξ` satisfy
`E |θ_q - θ_{q₀}| ≤ (1/√q₀ + 1/√(1-q₀)) |q - q₀|`, and the distance is integrable. -/
theorem integrable_dist_sqrt_path_and_integral_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun t : ℝ => |t|) μ)
    (hν : Integrable (fun t : ℝ => |t|) ν) (hμ1 : ∫ t, |t| ∂μ ≤ 1) (hν1 : ∫ t, |t| ∂ν ≤ 1)
    {q q₀ : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq₀ : q₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun p : ℝ × ℝ => dist (√q * p.1 + √(1 - q) * p.2) (√q₀ * p.1 + √(1 - q₀) * p.2))
        (μ.prod ν) ∧
      ∫ p : ℝ × ℝ, dist (√q * p.1 + √(1 - q) * p.2) (√q₀ * p.1 + √(1 - q₀) * p.2) ∂(μ.prod ν) ≤
        (1 / √q₀ + 1 / √(1 - q₀)) * |q - q₀| := by
  set a := √q - √q₀
  set b := √(1 - q) - √(1 - q₀)
  have hdist (p : ℝ × ℝ) : dist (√q * p.1 + √(1 - q) * p.2) (√q₀ * p.1 + √(1 - q₀) * p.2) ≤
      |a| * |p.1| + |b| * |p.2| := by
    rw [Real.dist_eq, show √q * p.1 + √(1 - q) * p.2 - (√q₀ * p.1 + √(1 - q₀) * p.2) =
      a * p.1 + b * p.2 by ring, ← abs_mul, ← abs_mul]
    exact abs_add_le _ _
  have hR : Integrable (fun p : ℝ × ℝ => |a| * |p.1| + |b| * |p.2|) (μ.prod ν) :=
    ((hμ.comp_fst ν).const_mul _).add ((hν.comp_snd μ).const_mul _)
  have hint : Integrable (fun p : ℝ × ℝ =>
      dist (√q * p.1 + √(1 - q) * p.2) (√q₀ * p.1 + √(1 - q₀) * p.2)) (μ.prod ν) :=
    hR.mono' (by fun_prop) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact hdist p)
  refine ⟨hint, (integral_mono hint hR hdist).trans ?_⟩
  -- the square-root increments
  have hsq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : |√x - √y| ≤ 1 / √y * |x - y| := by
    have hy' : 0 < √y := Real.sqrt_pos.2 hy
    have hsum : 0 < √x + √y := by positivity
    have hprod : (√x - √y) * (√x + √y) = x - y := by
      rw [show (√x - √y) * (√x + √y) = √x ^ 2 - √y ^ 2 by ring, Real.sq_sqrt hx,
        Real.sq_sqrt hy.le]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hy', ← hprod, abs_mul,
      abs_of_pos hsum]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg x]) (abs_nonneg _)
  have ha : |a| ≤ 1 / √q₀ * |q - q₀| := hsq hq.1 hq₀.1
  have hb : |b| ≤ 1 / √(1 - q₀) * |q - q₀| := by
    refine (hsq (sub_nonneg.2 hq.2) (sub_pos.2 hq₀.2)).trans_eq ?_
    rw [show 1 - q - (1 - q₀) = -(q - q₀) by ring, abs_neg]
  rw [integral_add ((hμ.comp_fst ν).const_mul _) ((hν.comp_snd μ).const_mul _),
    integral_const_mul, integral_const_mul, integral_fun_fst (fun t : ℝ => |t|),
    integral_fun_snd (fun t : ℝ => |t|)]
  simp only [probReal_univ, one_smul]
  calc |a| * ∫ t, |t| ∂μ + |b| * ∫ t, |t| ∂ν ≤ |a| * 1 + |b| * 1 := by gcongr
    _ ≤ 1 / √q₀ * |q - q₀| + 1 / √(1 - q₀) * |q - q₀| := by linarith
    _ = _ := by ring

/-- The sum of the absolute values of the coordinates in `J` of a standard Gaussian vector has
mean at most `card J`. -/
theorem integral_sum_abs_eval_pi_gaussianReal_le {ι : Type*} [Fintype ι] (J : Finset ι) :
    ∫ z, ∑ i ∈ J, |z i| ∂Measure.pi (fun _ : ι => gaussianReal 0 1) ≤ J.card := by
  have hi (i : ι) : Integrable (fun z : ι → ℝ => |z i|)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => |x|)
      ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  rw [integral_finsetSum _ fun i _ => hi i]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_one])
  rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => |x|)
    continuous_abs.aestronglyMeasurable]
  exact integral_abs_gaussianReal_le_one

/-- The sum of the absolute values of the coordinates in `J` of a standard Gaussian vector has
variance at most `card J`. -/
theorem variance_sum_abs_eval_pi_gaussianReal_le {ι : Type*} [Fintype ι] (J : Finset ι) :
    Var[fun z => ∑ i ∈ J, |z i|; Measure.pi (fun _ : ι => gaussianReal 0 1)] ≤ J.card := by
  have h2 : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 1) := (memLp_id_gaussianReal 2).norm
  have hL (i : ι) : MemLp (fun z : ι → ℝ => |z i|) 2
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    h2.comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  have hind : iIndepFun (fun (i : ι) (z : ι → ℝ) => |z i|)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    iIndepFun_pi (μ := fun _ : ι => gaussianReal 0 1) (X := fun _ x => |x|)
      fun _ => continuous_abs.aemeasurable
  have h := IndepFun.variance_sum (s := J) (fun i _ => hL i)
    fun i _ j _ hij => hind.indepFun hij
  rw [Finset.sum_fn] at h
  rw [h]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by rw [Finset.sum_const, nsmul_one])
  refine (variance_le_expectation_sq (hL i).aestronglyMeasurable).trans (le_of_eq ?_)
  simp only [Pi.pow_apply, sq_abs]
  rw [integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x ^ 2)
    (continuous_pow 2).aestronglyMeasurable]
  simpa using integral_pow_add_two_gaussianReal 0

end ProbabilityTheory
