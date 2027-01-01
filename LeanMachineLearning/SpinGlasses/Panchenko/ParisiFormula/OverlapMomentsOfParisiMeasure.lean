/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiDifferentiability
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiMeasureSupport
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
public import LeanMachineLearning.SpinGlasses.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFunctionalOfLaw
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The overlap moments of a pure `p`-spin model and the Parisi measure

Let `p ≥ 2`, and let `H N` be centered Gaussian Hamiltonians on `{-1, 1}^N` with the covariance
`N t² R^p`, where `R` is the overlap. If `μ` minimizes the Parisi functional of this model, then the
mean Gibbs averages of `R₁₂^p` converge to `∫ x^p dμ`.

By Panchenko's theorem the averages converge to a number that is given by the derivative of the
Parisi formula in `t`. This file computes the derivative with a scaling argument. Let `X` have the
law `μ`. If `t'² ρ^(p - 1) = t²`, then the law of `ρ X` in the model with the parameter `t'` has the
same path `p t² X^(p - 1)` as `μ` in the model with the parameter `t`. So the difference of the two
values of the Parisi functional is explicit. The largest point of the support of `μ` is smaller
than `1`, and hence `ρ` can be on both sides of `1`. The infimum lies below an explicit function of
`ρ` with equality at `ρ = 1`, and the derivatives agree.

## Main results

* `SpinGlasses.monotonePathRecursion_eq_add_mul_sub`: the value of the recursion as a function of
  the total variance, for a fixed path and a terminal function that Gaussian smoothing with the
  weight `1` changes only by a constant.
* `SpinGlasses.exists_parisiFunctionalOfLaw_scaled_eq`: the value at the law of `ρ X`.
* `SpinGlasses.deriv_parisiInfimum_pow_eq`: the derivative of the Parisi formula in `t` is
  `t (1 - ∫ x^p dμ)`.
* `SpinGlasses.tendsto_integral_overlap_pow_integral_parisiMeasure`: the limit of the mean Gibbs
  averages of `R₁₂^p`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 3.7.
* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Theorem 14.11.6 (even powers,
  mixed models).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace SpinGlasses

open scoped IsingPerturbation

variable {f : ℝ → ℝ} {p : ℕ} {t : ℝ}

/-- **The value of the recursion as a function of the total variance.** Suppose that Gaussian
smoothing with the weight `1` and the variance `s` adds the constant `c s` to the terminal function,
as for `log (2 cosh (x + h))` with `c = 1 / 2`. If the path `q` has values in `[0, T]`, then the
total variance `T' ≥ T` gives the value for `T` plus `c (T' - T)`. -/
theorem monotonePathRecursion_eq_add_mul_sub (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {c : ℝ} (hc : ∀ s, 0 ≤ s →
      (fun x => Real.log (∫ y, Real.exp (f (x + √s * y)) ∂gaussianReal 0 1)) = fun x => f x + c * s)
    {T T' : ℝ} (hT : T ≤ T') {q : ℝ → ℝ} (hq : IsMonotonePath T q) :
    monotonePathRecursion f T' q = monotonePathRecursion f T q + c * (T' - T) := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hq.exists_seq_isStepPath
  have hq' : IsMonotonePath T' q :=
    ⟨hq.monotoneOn, fun u hu => ⟨(hq.mem_Icc u hu).1, (hq.mem_Icc u hu).2.trans hT⟩⟩
  have h := tendsto_stepPathRecursion_monotonePathRecursion hf hO hq' (fun n => (hr n).1)
    (fun n => (hr n).2.1.trans hT) hlr
  refine tendsto_nhds_unique h (((tendsto_stepPathRecursion_monotonePathRecursion hf hO hq
    (fun n => (hr n).1) (fun n => (hr n).2.1) hlr).add_const (c * (T' - T))).congr fun n => ?_)
  simp only [stepPathRecursion_eq_parisiRecursion f T (hr n).1,
    stepPathRecursion_eq_parisiRecursion f T' (hr n).1, hc _ (sub_nonneg.2 (hr n).2.1),
    hc _ (sub_nonneg.2 ((hr n).2.1.trans hT)), parisiRecursion_add_const hf hO]
  ring

/-- **The Parisi functional at a scaled law.** Let `X` have the law `μ`, let `ρ ≥ 0` with `ρ X ≤ 1`,
and let `s' ρ^(p - 1) = s`. For the terminal function `log (2 cosh (x + h))`, the value at the law
of `ρ X` in the model with the covariance function `s' x^p` is the value at `μ` in the model with
the covariance function `s x^p` plus `(s' - s) / 2 + s (p - 1) (ρ - 1) 𝔼 X^p / 2`. -/
theorem exists_parisiFunctionalOfLaw_scaled_eq (h : ℝ) (hp : p ≠ 0) {s s' ρ : ℝ} (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (hρ : 0 ≤ ρ) (hsρ : s' * ρ ^ (p - 1) = s) {μ : Measure (Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x : Icc (0 : ℝ) 1 ∂μ, ρ * x ≤ 1) :
    ∃ μ' : ProbabilityMeasure (Icc (0 : ℝ) 1),
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h)))
          (fun x => s' * (p * x ^ (p - 1))) (fun x => s' * ((p - 1) * x ^ p)) μ' =
        parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh (x + h)))
            (fun x => s * (p * x ^ (p - 1))) (fun x => s * ((p - 1) * x ^ p)) μ +
          (s' - s) / 2 + s * (p - 1) * (ρ - 1) * (∫ x, (x : ℝ) ^ p ∂μ) / 2 := by
  have hL := Real.lipschitzWith_log_two_mul_cosh_add h
  have hf := hL.continuous.measurable
  have hO := hL.isBigO_one_add_abs
  have hmono {s : ℝ} (hs : 0 ≤ s) : MonotoneOn (fun x : ℝ => s * (p * x ^ (p - 1))) (Icc 0 1) :=
    fun x hx y _ hxy => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hxy _) p.cast_nonneg) hs
  have hpow : ρ ^ p = ρ * ρ ^ (p - 1) := (mul_pow_sub_one hp ρ).symm
  set q := (μ.map ((↑) : Icc (0 : ℝ) 1 → ℝ)).quantile
  have hq : IsMonotonePath 1 q := isMonotonePath_quantile μ
  have hqρ : ∀ u ∈ Ioo (0 : ℝ) 1, ρ * q u ≤ 1 := fun u hu => by
    have := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_subtypeVal.aemeasurable).2
      inferInstance
    have hc : OrdConnected {x : ℝ | ρ * x ≤ 1} :=
      ⟨fun x _ y hy z hz => (mul_le_mul_of_nonneg_left hz.2 hρ).trans hy⟩
    exact hc.quantile_mem ((ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_le (by fun_prop) measurable_const)).2 hμ) hu.1 hu.2
  have hq' : IsMonotonePath 1 fun u => ρ * q u :=
    ⟨fun u hu v hv huv => mul_le_mul_of_nonneg_left (hq.monotoneOn hu hv huv) hρ,
      fun u hu => ⟨mul_nonneg hρ (hq.mem_Icc u hu).1, hqρ u hu⟩⟩
  obtain ⟨μ', hμ'⟩ := hq'.exists_probabilityMeasure_map_eq
  refine ⟨μ', ?_⟩
  -- the two models have the same path
  have hpath : (fun u => s' * (p * (ρ * q u) ^ (p - 1))) = fun u => s * (p * q u ^ (p - 1)) :=
    funext fun u => by rw [← hsρ, mul_pow]; ring
  have hP := hq.comp_monotoneOn (hmono hs) (by positivity)
  have hP' := hq'.comp_monotoneOn (hmono hs') (by positivity)
  rw [hpath] at hP'
  have hPm : IsMonotonePath (min (s * (p * 1 ^ (p - 1))) (s' * (p * 1 ^ (p - 1))))
      fun u => s * (p * q u ^ (p - 1)) :=
    ⟨hP.monotoneOn, fun u hu => ⟨(hP.mem_Icc u hu).1, le_min (hP.mem_Icc u hu).2
      (hP'.mem_Icc u hu).2⟩⟩
  have hsmooth (s : ℝ) (hs : 0 ≤ s) : (fun x => Real.log (∫ y, Real.exp (Real.log (2 * Real.cosh
      (x + √s * y + h))) ∂gaussianReal 0 1)) =
        fun x => Real.log (2 * Real.cosh (x + h)) + 1 / 2 * s :=
    (log_integral_exp_log_two_mul_cosh_add h hs).trans (funext fun x => by ring)
  have h1 := monotonePathRecursion_eq_add_mul_sub hf hO hsmooth (min_le_left _ _) hPm
  have h2 := monotonePathRecursion_eq_add_mul_sub hf hO hsmooth (min_le_right _ _) hPm
  have hint : ∫ x, s' * ((p - 1) * (x : ℝ) ^ p) ∂(μ' : Measure (Icc (0 : ℝ) 1)) =
      s * (p - 1) * ρ * ∫ x, (x : ℝ) ^ p ∂μ := by
    rw [← hq'.integral_comp_eq_integral (C := fun x => s' * ((p - 1) * x ^ p)) (by fun_prop)
      hμ'.symm, ← hq.integral_comp_eq_integral (C := fun x => x ^ p) (by fun_prop)
      (map_quantile_subtypeVal μ), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [mul_pow, hpow, ← hsρ]
    ring
  rw [parisiFunctionalOfLaw_eq_of_map_eq hf hO (hmono hs') (by positivity) _ hq' hμ'.symm,
    parisiFunctionalOfLaw_def]
  rw [hpath, h1, h2, hint]
  simp only [integral_const_mul, one_pow, mul_one]
  ring

/-- The functions of the Parisi functional for one coefficient `t²` at the power `p`. -/
private theorem parisiInfimum_single_eq (hp : p ≠ 0) (t : ℝ) :
    parisiInfimum[fun q => 0 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q] =
      parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1))) fun x => t ^ 2 * ((p - 1) * x ^ p) := by
  have h1 (x : ℝ) : ∑' q : ℕ, (q : ℝ) * (0 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q) * x ^ (q - 1) =
      t ^ 2 * (p * x ^ (p - 1)) := by
    rw [tsum_eq_single p fun q hq => by simp [Pi.single_eq_of_ne hq], Pi.single_eq_same]
    ring
  have h2 (x : ℝ) : ∑' q : ℕ, (0 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q) * x ^ q = t ^ 2 * x ^ p := by
    rw [tsum_eq_single p fun q hq => by simp [Pi.single_eq_of_ne hq], Pi.single_eq_same]
    ring
  simp only [h1, h2]
  congr 1
  funext x
  rw [← mul_pow_sub_one hp x]
  ring

private theorem isLeast_parisiInfimum_pow (p : ℕ) (t : ℝ) :
    IsLeast (range fun μ : ProbabilityMeasure (Icc (0 : ℝ) 1) => parisiFunctionalOfLaw
      (fun x => Real.log (2 * Real.cosh x)) (fun x => t ^ 2 * (p * x ^ (p - 1)))
        (fun x => t ^ 2 * ((p - 1) * x ^ p)) μ)
      (parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1))) fun x => t ^ 2 * ((p - 1) * x ^ p)) :=
  isLeast_parisiInfimum (by fun_prop) (by fun_prop)
    (fun x hx y _ hxy => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hxy _) p.cast_nonneg) (sq_nonneg t)) (by positivity)

/-- The Parisi formula of a pure `p`-spin model is a convex and differentiable function of the
parameter `t`. -/
theorem convexOn_and_differentiable_parisiInfimum_pow (hp : p ≠ 0) :
    ConvexOn ℝ univ (fun t : ℝ => parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1)))
        fun x => t ^ 2 * ((p - 1) * x ^ p)) ∧
      Differentiable ℝ fun t : ℝ => parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1)))
        fun x => t ^ 2 * ((p - 1) * x ^ p) := by
  have hb : (0 : ℕ → ℝ) ≤ Pi.single p 1 := Pi.single_nonneg.2 zero_le_one
  have hb0 : (Pi.single p 1 : ℕ → ℝ) 0 = 0 := Pi.single_eq_of_ne hp.symm 1
  have hbs : Summable fun q : ℕ => (q : ℝ) * (Pi.single p 1 : ℕ → ℝ) q :=
    summable_of_ne_finset_zero (s := {p}) fun q hq => by
      rw [Pi.single_eq_of_ne (by simpa using hq), mul_zero]
  have h1 := convexOn_parisiInfimum_coeff (a := fun _ => 0) (b := Pi.single p 1)
    (c := fun t q => 0 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q) (fun _ => le_rfl) hb rfl hb0
    (by simp) hbs fun _ _ => rfl
  have h2 := differentiable_parisiInfimum_coeff (a := fun _ => 0) (b := Pi.single p 1)
    (c := fun t q => 0 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q) (fun _ => le_rfl) hb rfl hb0
    (by simp) hbs fun _ _ => rfl
  simp only [parisiInfimum_single_eq hp] at h1 h2
  exact ⟨h1, h2⟩

/-- The Parisi formula of a pure `p`-spin model is differentiable in the parameter `t`. -/
theorem differentiable_parisiInfimum_pow (hp : p ≠ 0) :
    Differentiable ℝ fun t : ℝ => parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1)))
      fun x => t ^ 2 * ((p - 1) * x ^ p) :=
  (convexOn_and_differentiable_parisiInfimum_pow hp).2

section Minimizer

variable (hp : 2 ≤ p) (ht : t ≠ 0) {μ : Measure (Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
  (hμ : ∀ ν : ProbabilityMeasure (Icc (0 : ℝ) 1),
    parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x)) (fun x => t ^ 2 * (p * x ^ (p - 1)))
        (fun x => t ^ 2 * ((p - 1) * x ^ p)) μ ≤
      parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
        (fun x => t ^ 2 * (p * x ^ (p - 1))) (fun x => t ^ 2 * ((p - 1) * x ^ p)) ν)

include hp ht hμ

/-- The support of a minimizer lies in an interval `[0, b]` with `b < 1`. -/
private theorem exists_lt_one_ae_le : ∃ b : ℝ, b < 1 ∧ ∀ᵐ x : Icc (0 : ℝ) 1 ∂μ, x ≤ b := by
  refine ⟨1 - Real.exp (-(t ^ 2 * (p * 1 ^ (p - 1)))), sub_lt_self 1 (Real.exp_pos _), ?_⟩
  filter_upwards [μ.support_mem_ae] with x hx
  rcases x.property.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hp' : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have hpp : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1 : HasDerivAt (fun x : ℝ => t ^ 2 * (p * x ^ (p - 1)))
      (t ^ 2 * (p * ((p - 1 : ℕ) * (x : ℝ) ^ (p - 1 - 1)))) x :=
    ((hasDerivAt_pow (p - 1) (x : ℝ)).const_mul _).const_mul _
  have h2 : HasDerivAt (fun x : ℝ => t ^ 2 * ((p - 1) * x ^ p))
      (x * (t ^ 2 * (p * ((p - 1 : ℕ) * (x : ℝ) ^ (p - 1 - 1))))) x := by
    refine (((hasDerivAt_pow p (x : ℝ)).const_mul _).const_mul _).congr_deriv ?_
    rw [← mul_pow_sub_one (show p - 1 ≠ 0 by omega) (x : ℝ), hpp]
    ring
  have h := le_one_sub_exp_neg_of_mem_support (h := 0)
    (Cz := fun x => t ^ 2 * (p * x ^ (p - 1))) (Cy := fun x => t ^ 2 * ((p - 1) * x ^ p))
    (fun x hx y _ hxy => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1 hxy _) p.cast_nonneg) (sq_nonneg t)) (by positivity) (by fun_prop)
    (by fun_prop) (by simpa only [add_zero] using hμ) hx (by positivity) h1.hasDerivWithinAt
    h2.hasDerivWithinAt
  simpa using h

/-- The case `t ≠ 0` of `deriv_parisiInfimum_pow_eq`. -/
private theorem deriv_parisiInfimum_pow_eq_of_ne_zero :
    deriv (fun t : ℝ => parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1)))
      fun x => t ^ 2 * ((p - 1) * x ^ p)) t = t * (1 - ∫ x, (x : ℝ) ^ p ∂μ) := by
  have hp0 : p ≠ 0 := by omega
  set V : ℝ → ℝ := fun t => parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1)))
    fun x => t ^ 2 * ((p - 1) * x ^ p)
  set m : ℝ := ∫ x, (x : ℝ) ^ p ∂μ
  have hleast := isLeast_parisiInfimum_pow p
  have hVt : V t = parisiFunctionalOfLaw (fun x => Real.log (2 * Real.cosh x))
      (fun x => t ^ 2 * (p * x ^ (p - 1))) (fun x => t ^ 2 * ((p - 1) * x ^ p)) μ := by
    obtain ⟨ν, hν⟩ := (hleast t).1
    exact le_antisymm ((hleast t).2 ⟨⟨μ, inferInstance⟩, rfl⟩) ((hμ ν).trans_eq hν)
  have hV : HasDerivAt V (deriv V t) t := (differentiable_parisiInfimum_pow hp0 t).hasDerivAt
  -- the parameter `τ ρ` with `(τ ρ)² ρ^(p - 1) = t²`
  set τ : ℝ → ℝ := fun ρ => t * √((ρ ^ (p - 1))⁻¹)
  have hτ1 : τ 1 = t := by simp [τ]
  have hpp : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hinv : HasDerivAt (fun ρ : ℝ => (ρ ^ (p - 1))⁻¹) (-(p - 1)) 1 := by
    simpa [hpp] using (hasDerivAt_pow (p - 1) (1 : ℝ)).fun_inv (by simp)
  have hτ : HasDerivAt τ (t * (-(p - 1) / 2)) 1 :=
    ((hinv.sqrt (by simp)).const_mul t).congr_deriv (by simp)
  have hsq (ρ : ℝ) (hρ : 0 < ρ) : τ ρ ^ 2 = t ^ 2 * (ρ ^ (p - 1))⁻¹ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hd : HasDerivAt (fun ρ => V (τ ρ) - (V t + (t ^ 2 * (ρ ^ (p - 1))⁻¹ - t ^ 2) / 2 +
      t ^ 2 * (p - 1) * (ρ - 1) * m / 2))
      (deriv V t * (t * (-(p - 1) / 2)) - (t ^ 2 * -(p - 1) / 2 + t ^ 2 * (p - 1) * m / 2)) 1 := by
    rw [← hτ1] at hV
    have h2 := ((hinv.const_mul (t ^ 2)).sub_const (t ^ 2)).div_const 2
    have h3 := ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul (t ^ 2 * (p - 1))).mul_const
      m).div_const 2
    rw [hτ1] at hV
    exact ((hτ1 ▸ hV : HasDerivAt V (deriv V t) (τ 1)).comp 1 hτ).sub
      (((h2.const_add (V t)).add h3).congr_deriv (by ring))
  have hmax : IsLocalMax (fun ρ => V (τ ρ) - (V t + (t ^ 2 * (ρ ^ (p - 1))⁻¹ - t ^ 2) / 2 +
      t ^ 2 * (p - 1) * (ρ - 1) * m / 2)) 1 := by
    obtain ⟨b, hb, hbμ⟩ := exists_lt_one_ae_le hp ht hμ
    have h1 : ∀ᶠ ρ : ℝ in 𝓝 1, ρ * b < 1 :=
      (tendsto_id.mul_const b).eventually_lt_const (by simpa using hb)
    filter_upwards [h1, lt_mem_nhds zero_lt_one] with ρ hρb hρ
    obtain ⟨μ', hμ'⟩ := exists_parisiFunctionalOfLaw_scaled_eq 0 hp0 (sq_nonneg t)
      (sq_nonneg (τ ρ)) hρ.le (by rw [hsq ρ hρ, inv_mul_cancel_right₀ (by positivity)])
      (hbμ.mono fun x hx => (mul_le_mul_of_nonneg_left hx hρ.le).trans hρb.le)
    simp only [add_zero] at hμ'
    have h : V (τ ρ) ≤ _ := (hleast (τ ρ)).2 ⟨μ', rfl⟩
    simp only [hτ1, one_pow, inv_one, mul_one, sub_self, zero_div, add_zero, mul_zero, zero_mul]
    refine sub_nonpos.2 (h.trans_eq ?_)
    beta_reduce
    rw [hμ', ← hVt, hsq ρ hρ]
  have h0 := hmax.hasDerivAt_eq_zero hd
  have hp1 : (p : ℝ) - 1 ≠ 0 := by rw [← hpp]; exact Nat.cast_ne_zero.2 (by omega)
  refine mul_right_cancel₀ (mul_ne_zero ht hp1) ?_
  linear_combination -2 * h0

omit ht in
/-- **The derivative of the Parisi formula of a pure `p`-spin model.** Let `p ≥ 2`, and let `μ`
minimize the Parisi functional for the covariance function `t² x^p`. The derivative of the infimum
in `t` is `t (1 - ∫ x^p dμ)`. For `t = 0` every law is a minimizer, and both sides are `0`. -/
theorem deriv_parisiInfimum_pow_eq :
    deriv (fun t : ℝ => parisiInfimum (fun x => t ^ 2 * (p * x ^ (p - 1)))
      fun x => t ^ 2 * ((p - 1) * x ^ p)) t = t * (1 - ∫ x, (x : ℝ) ^ p ∂μ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · -- the infimum is an even function of `t`
    have h := (Function.Even.deriv (f := fun t : ℝ => parisiInfimum
      (fun x => t ^ 2 * (p * x ^ (p - 1))) fun x => t ^ 2 * ((p - 1) * x ^ p))
        fun t => by simp only [neg_sq]) 0
    rw [neg_zero] at h
    linarith only [h]
  · exact deriv_parisiInfimum_pow_eq_of_ne_zero hp ht hμ

/-- **The overlap moments of a pure `p`-spin model.** Let `p ≥ 2` and `t ≠ 0`, and let `μ` minimize
the Parisi functional for the covariance function `t² x^p`. For all centered Gaussian Hamiltonians
with the covariance `N t² R^p`, the mean Gibbs averages of `R₁₂^p` converge to `∫ x^p dμ`. -/
theorem tendsto_integral_overlap_pow_integral_parisiMeasure {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
    (hH : ∀ N, 0 < N → HasGaussianLaw (fun ω σ => H N ω σ) (P N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P N = N * (t ^ 2 * overlap[N, σ, τ] ^ p)) :
    Tendsto (fun N : ℕ => ∫ ω, ∫ σ, overlap[N, σ 0, σ 1] ^ p
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H N ω)) ∂P N) atTop
        (𝓝 (∫ x, (x : ℝ) ^ p ∂μ)) := by
  have hp0 : p ≠ 0 := by omega
  have hsum (x : ℝ) : ∑' q, (Pi.single p 1 : ℕ → ℝ) q * x ^ q = x ^ p := by
    rw [tsum_eq_single p fun q hq => by rw [Pi.single_eq_of_ne hq, zero_mul], Pi.single_eq_same,
      one_mul]
  have h := tendsto_mul_sub_integral_overlap_deriv_parisiInfimum (a := fun _ => 0)
    (b := Pi.single p 1) (c := fun t q => 0 + t ^ 2 * (Pi.single p 1 : ℕ → ℝ) q)
    (fun _ => le_rfl) (Pi.single_nonneg.2 zero_le_one) rfl
    (Pi.single_eq_of_ne hp0.symm 1) (by simp) (summable_of_ne_finset_zero (s := {p}) fun q hq => by
      rw [Pi.single_eq_of_ne (by simpa using hq), mul_zero]) (fun _ _ => rfl) (t := t) hH hH0
    (fun N hN σ τ => by simp only [zero_add, mul_assoc, tsum_mul_left, hsum, hHc N hN])
  simp only [parisiInfimum_single_eq hp0, deriv_parisiInfimum_pow_eq hp hμ, tsum_pi_single,
    hsum] at h
  have h1 := (h.const_mul t⁻¹).const_sub 1
  simpa only [inv_mul_cancel_left₀ ht, sub_sub_cancel] using h1

end Minimizer

end SpinGlasses
