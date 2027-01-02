/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.MillsRatio
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.PositivePartSquare
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.RandomHalfspaces

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The replica-symmetric functional of hard constraints with a law of thresholds

For hard constraints `⟪g k, σ⟫ / √N ≥ τ k` with different thresholds, the logarithm of the Gaussian
tail in the replica-symmetric functional is averaged over the thresholds. The average is an integral
with respect to a finite measure `ν` on `ℝ`, whose mass is the load. One threshold `τ` with load `α`
is `ν = α δ_τ`, a finite family is `ν = N⁻¹ ∑ k, δ_{τ k}`, and a limit of the empirical measures of
random thresholds is another case.

## Main definitions

* `SpinGlasses.thresholdLawHardFunctional ν κ h q ρ`: the functional.

## Main results

* `SpinGlasses.thresholdLawHardFunctional_smul_dirac`, `SpinGlasses.thresholdLawHardFunctional_sum`:
  one threshold and a finite family.
* `SpinGlasses.exists_forall_le_thresholdLawHardFunctional`: for a mass at most `a < 2`, the
  functional is at least `(c ρ - b T) / (ρ - q) + log (ρ - q) / 2 - κ₁ ρ - C`, where `T` bounds the
  integral of the squared positive part of the thresholds and the constants depend only on `a`.
* `SpinGlasses.exists_forall_ge_thresholdLawHardFunctional_zero`: without confinement and field, the
  infimum over `q` of the functional tends to `+∞` with `ρ`, uniformly in `ν`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Springer, 2011, Section 3.3.
* A. Y. Chen, A. El Alaoui, *How abundant are good interpolators?*, arXiv:2606.06469.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SpinGlasses

local notation "γ" => gaussianReal 0 1

/-- The mean logarithm of the Gaussian tail for one hard constraint with threshold `t`. It is the
analogue of `rowFree[u, q, v]`, with the indicator function of `[t, ∞)` in place of `exp u`. -/
scoped[SpinGlasses.ConstraintOverlaps] notation "rowHard[" t ", " q ", " v "]" =>
  ∫ z, Real.log (MeasureTheory.Measure.real (ProbabilityTheory.gaussianReal 0 1)
    (Set.Ici ((t - Real.sqrt q * z) / Real.sqrt v))) ∂(ProbabilityTheory.gaussianReal 0 1)

open scoped ConstraintOverlaps

/-- **The replica-symmetric functional of hard constraints whose thresholds have the law `ν`:**
`∫ 𝔼 log ℙ_ξ (z √q + ξ √(ρ - q) ≥ t) dν(t) + q / (2 (ρ - q)) + log (ρ - q) / 2 - κ ρ
  + h² (ρ - q) / 2`. The mass of `ν` is the number of constraints per spin. -/
noncomputable def thresholdLawHardFunctional (ν : Measure ℝ) (κ h q ρ : ℝ) : ℝ :=
  ∫ t, rowHard[t, q, (ρ - q)] ∂ν +
    q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2

/-- The defining formula of `thresholdLawHardFunctional`, for rewriting. -/
theorem thresholdLawHardFunctional_def (ν : Measure ℝ) (κ h q ρ : ℝ) :
    thresholdLawHardFunctional ν κ h q ρ = ∫ t, rowHard[t, q, (ρ - q)] ∂ν +
      q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2 := by
  rw [thresholdLawHardFunctional]

/-- One threshold `τ` with load `α` is the measure `α δ_τ`. -/
theorem thresholdLawHardFunctional_smul_dirac {α : ℝ} (hα : 0 ≤ α) (κ h τ q ρ : ℝ) :
    thresholdLawHardFunctional (ENNReal.ofReal α • Measure.dirac τ) κ h q ρ =
      shcherbinaTirozziHardFunctional α κ h τ q ρ := by
  simp only [thresholdLawHardFunctional_def, shcherbinaTirozziHardFunctional_def,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hα, smul_eq_mul]

/-- An integral with respect to the measure `N⁻¹ ∑ k, δ_{τ k}`. -/
theorem integral_inv_smul_sum_dirac {ι : Type*} [Fintype ι] (N : ℕ) (τ : ι → ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂((N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k)) = (N : ℝ)⁻¹ * ∑ k, f (τ k) := by
  rw [integral_smul_measure, integral_finsetSum_measure fun k _ => integrable_dirac (by simp)]
  simp

/-- A finite family of thresholds `τ k` for `N` spins is the measure `N⁻¹ ∑ k, δ_{τ k}`. -/
theorem thresholdLawHardFunctional_sum {ι : Type*} [Fintype ι] (N : ℕ) (τ : ι → ℝ)
    (κ h q ρ : ℝ) :
    thresholdLawHardFunctional ((N : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (τ k)) κ h q ρ =
      (N : ℝ)⁻¹ * ∑ k, rowHard[τ k, q, (ρ - q)] +
        q / (2 * (ρ - q)) + Real.log (ρ - q) / 2 - κ * ρ + h ^ 2 * (ρ - q) / 2 := by
  rw [thresholdLawHardFunctional_def, integral_inv_smul_sum_dirac]

/-- The confinement `κ` enters the functional through the term `-κ ρ` only. -/
theorem thresholdLawHardFunctional_eq_sub (ν : Measure ℝ) (κ h q ρ : ℝ) :
    thresholdLawHardFunctional ν κ h q ρ = thresholdLawHardFunctional ν 0 h q ρ - κ * ρ := by
  simp only [thresholdLawHardFunctional_def]
  ring

/-! ### One threshold -/

/-- The logarithm of the Gaussian tail at an affine function of a Gaussian variable is
integrable. -/
theorem integrable_log_gaussianTail (t q v : ℝ) :
    Integrable (fun z => Real.log (Measure.real γ (Ici ((t - √q * z) / √v)))) γ := by
  refine (integrable_log_cdf_affine_gaussianReal (√q / √v) (-(t / √v))).congr
    (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← measureReal_gaussianReal_Ici_neg]
  congr 3
  ring

/-- The mean logarithm of the Gaussian tail is nonpositive. -/
theorem integral_log_gaussianTail_nonpos (t q v : ℝ) : rowHard[t, q, v] ≤ 0 :=
  integral_nonpos fun _ => Real.log_nonpos measureReal_nonneg measureReal_le_one

/-- The squared positive part of the argument of the Gaussian tail, for a variance `v`. -/
private theorem max_div_sqrt_sq (t q : ℝ) {v : ℝ} (hv : 0 < v) (z : ℝ) :
    max ((t - √q * z) / √v) 0 ^ 2 = v⁻¹ * max (t + -√q * z) 0 ^ 2 := by
  have h := max_div_div_right (Real.sqrt_nonneg v) (t - √q * z) 0
  rw [zero_div] at h
  rw [show t + -√q * z = t - √q * z by ring, h, div_pow, Real.sq_sqrt hv.le]
  exact div_eq_inv_mul _ _

/-- **An upper bound for the mean logarithm of the Gaussian tail** at threshold `t`, by the mean
squared positive part of a Gaussian variable with mean `t` and variance `q`. -/
theorem integral_log_gaussianTail_le (t q : ℝ) {v : ℝ} (hv : 0 < v) :
    rowHard[t, q, v] ≤ -(1 / (2 * v)) * ∫ z, max (t + √q * z) 0 ^ 2 ∂γ := by
  rw [← integral_max_add_neg_mul_sq_gaussianReal, ← integral_const_mul]
  refine integral_mono (integrable_log_gaussianTail t q v)
    ((integrable_max_add_mul_sq_gaussianReal t (-√q)).const_mul _) fun z => ?_
  refine (log_measureReal_gaussianReal_Ici_le _).trans_eq ?_
  rw [max_div_sqrt_sq t q hv]
  field_simp

/-- **A lower bound for the mean logarithm of the Gaussian tail** at threshold `t`, by the mean
squared positive part of a Gaussian variable with mean `t` and variance `q`. The constant differs
from the one in the upper bound by a factor `1 + s`. -/
theorem neg_mul_integral_max_sq_sub_le_integral_log_gaussianTail {s : ℝ} (hs : 0 < s) (t q : ℝ)
    {v : ℝ} (hv : 0 < v) :
    -((1 + s) / (2 * v)) * ∫ z, max (t + √q * z) 0 ^ 2 ∂γ -
      ((1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2) ≤ rowHard[t, q, v] := by
  set C := (1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2
  have hi : Integrable (fun z : ℝ => max (t + -√q * z) 0 ^ 2) γ :=
    integrable_max_add_mul_sq_gaussianReal t (-√q)
  have h1 := integral_mono ((hi.const_mul (-((1 + s) / (2 * v)))).sub (integrable_const C))
    (integrable_log_gaussianTail t q v) fun z => by
      have h := neg_mul_max_sq_sub_le_log_measureReal_Ici hs ((t - √q * z) / √v)
      rw [max_div_sqrt_sq t q hv] at h
      refine le_of_eq_of_le ?_ h
      simp only [Pi.sub_apply, C]
      field_simp
  rwa [integral_sub' (hi.const_mul _) (integrable_const C), integral_const_mul, integral_const,
    probReal_univ, one_smul, integral_max_add_neg_mul_sq_gaussianReal] at h1

/-- **A lower bound for the mean logarithm of the Gaussian tail** at threshold `t`. Only the
positive part of `t` occurs, so very negative thresholds cost nothing. -/
theorem neg_le_integral_log_gaussianTail {s : ℝ} (hs : 0 < s) (t : ℝ) {q v : ℝ} (hq : 0 ≤ q)
    (hv : 0 < v) :
    -((1 + s) ^ 2 * q / (4 * v)) - (1 + s) ^ 2 / (2 * s * v) * max t 0 ^ 2 -
      ((1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2) ≤ rowHard[t, q, v] := by
  have h1 := neg_mul_integral_max_sq_sub_le_integral_log_gaussianTail hs t q hv
  have h2 := integral_max_add_mul_sq_gaussianReal_le t (Real.sqrt_nonneg q) hs
  rw [Real.sq_sqrt hq] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + s) / (2 * v))
  have e : (1 + s) / (2 * v) * ((1 + s⁻¹) * max t 0 ^ 2 + (1 + s) * q / 2) =
      (1 + s) ^ 2 * q / (4 * v) + (1 + s) ^ 2 / (2 * s * v) * max t 0 ^ 2 := by
    field_simp
    ring
  linarith only [h1, h3, e]

/-- The mean logarithm of the Gaussian tail is continuous in the threshold. -/
theorem continuous_integral_log_gaussianTail (q : ℝ) {v : ℝ} (hv : 0 < v) :
    Continuous fun t => rowHard[t, q, v] := by
  have := (continuousOn_id (X := ℝ) (s := univ)).integral_log_gaussianTail_overlap
    (continuousOn_const (c := q)) (continuousOn_const (c := q + v))
    fun _ _ => lt_add_of_pos_right q hv
  simpa only [continuousOn_univ, id_eq, add_sub_cancel_left] using this

/-! ### Lower bounds for the functional -/

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The mean logarithm of the Gaussian tail is integrable in the threshold, if the squared positive
part of the threshold is. -/
theorem integrable_integral_log_gaussianTail (hν : Integrable (fun t => max t 0 ^ 2) ν) {q v : ℝ}
    (hq : 0 ≤ q) (hv : 0 < v) : Integrable (fun t => rowHard[t, q, v]) ν := by
  refine (((integrable_const ((1 + 1) ^ 2 * q / (4 * v))).add
    (hν.const_mul ((1 + 1) ^ 2 / (2 * 1 * v)))).add (integrable_const
      ((1 + 1⁻¹) / 2 + Real.log (2 * Real.pi) / 2))).mono'
      (continuous_integral_log_gaussianTail q hv).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonpos (integral_log_gaussianTail_nonpos t q v)]
  simp only [Pi.add_apply]
  linarith only [neg_le_integral_log_gaussianTail one_pos t hq hv]

/-- **The functional is bounded below for a load less than two.** Let the mass of `ν` be at most
`a < 2` and let `∫ t₊² dν ≤ T`. Then the functional is at least
`(c ρ - b T) / (ρ - q) + log (ρ - q) / 2 - κ₁ ρ - C` with constants `c > 0` and `b, C ≥ 0` that
depend only on `a`. -/
theorem exists_forall_le_thresholdLawHardFunctional {a : ℝ} (ha : a < 2) :
    ∃ c b C : ℝ, 0 < c ∧ 0 ≤ b ∧ 0 ≤ C ∧ ∀ (T : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν],
      ν.real univ ≤ a → Integrable (fun t => max t 0 ^ 2) ν → ∫ t, max t 0 ^ 2 ∂ν ≤ T →
      ∀ κ κ₁ h q ρ : ℝ, κ ≤ κ₁ → 0 ≤ q → q < ρ →
        (c * ρ - b * T) / (ρ - q) + Real.log (ρ - q) / 2 - κ₁ * ρ - C ≤
          thresholdLawHardFunctional ν κ h q ρ := by
  -- the parameter `s` of the bound for the Gaussian tail
  obtain ⟨s, hs, hsa⟩ : ∃ s : ℝ, 0 < s ∧ max a 0 * (1 + s) ^ 2 < 2 := by
    have hcont : Continuous fun s : ℝ => max a 0 * (1 + s) ^ 2 := by fun_prop
    have h0 : max a 0 * (1 + 0) ^ 2 < 2 := by simpa using ha
    obtain ⟨s, h1, h2⟩ := (((hcont.tendsto 0).eventually_lt_const h0).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
    exact ⟨s, h2, h1⟩
  set c := (2 - max a 0 * (1 + s) ^ 2) / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith only [hsa]
  set C₀ := (1 + s⁻¹) / 2 + Real.log (2 * Real.pi) / 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
    positivity
  refine ⟨c, (1 + s) ^ 2 / (2 * s), c + max a 0 * C₀, hc0, by positivity, by positivity,
    fun T ν _ hνa hν hνT κ κ₁ h q ρ hκ hq hqρ => ?_⟩
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  set v := ρ - q with hv'
  have h1 := integral_mono (((integrable_const (-((1 + s) ^ 2 * q / (4 * v)))).sub
    (hν.const_mul ((1 + s) ^ 2 / (2 * s * v)))).sub (integrable_const C₀))
    (integrable_integral_log_gaussianTail hν hq hv)
    fun t => neg_le_integral_log_gaussianTail hs t hq hv
  simp only [integral_sub' ((integrable_const _).sub (hν.const_mul _)) (integrable_const _),
    integral_sub' (integrable_const _) (hν.const_mul _), integral_const, integral_const_mul,
    smul_eq_mul] at h1
  have hm := hνa.trans (le_max_left a 0)
  have h2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1 + s) ^ 2 * q / (4 * v))
  have h3 := mul_le_mul_of_nonneg_right hm hC₀0
  have h4 := mul_le_mul_of_nonneg_left hνT (by positivity : 0 ≤ (1 + s) ^ 2 / (2 * s * v))
  have h5 := mul_le_mul_of_nonneg_right hκ (hq.trans hqρ.le)
  have h6 : 0 ≤ h ^ 2 * v / 2 := by positivity
  have e1 : (c * ρ - (1 + s) ^ 2 / (2 * s) * T) / v =
      c + (q / (2 * v) - max a 0 * ((1 + s) ^ 2 * q / (4 * v))) -
        (1 + s) ^ 2 / (2 * s * v) * T := by
    rw [show ρ = v + q by ring, hc]
    field_simp
    ring
  rw [thresholdLawHardFunctional_def, ← hv', e1]
  linarith only [h1, h2, h3, h4, h5, h6]

/-- For `A > 0`, the function `A / v + log v / 2` of `v > 0` is at least
`1 / 2 + log (2 A) / 2`. -/
theorem half_add_log_le_div_add_log {A v : ℝ} (hA : 0 < A) (hv : 0 < v) :
    1 / 2 + Real.log (2 * A) / 2 ≤ A / v + Real.log v / 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * A / v)
  rw [Real.log_div (by positivity) hv.ne', mul_div_assoc] at h
  linarith only [h]

/-- **At one radius the functional is bounded below, uniformly in the overlap**, for a load less
than two. The radius and the bound depend only on `a`, `T` and `κ₁`. -/
theorem exists_forall_neg_le_thresholdLawHardFunctional {a T : ℝ} (ha : a < 2) (hT : 0 ≤ T)
    (κ₁ : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ a →
      Integrable (fun t => max t 0 ^ 2) ν → ∫ t, max t 0 ^ 2 ∂ν ≤ T →
      ∀ κ h q : ℝ, κ ≤ κ₁ → 0 ≤ q → q < R → -C ≤ thresholdLawHardFunctional ν κ h q R := by
  obtain ⟨c, B, C, hc, hB, hC, H⟩ := exists_forall_le_thresholdLawHardFunctional ha
  refine ⟨(B * T + 1) / c, |κ₁ * ((B * T + 1) / c)| + C, by positivity, by positivity,
    fun ν _ hνa hν hνT κ h q hκ hq hqR => ?_⟩
  have h1 := H T ν hνa hν hνT κ κ₁ h q _ hκ hq hqR
  have h2 := half_add_log_le_div_add_log one_pos (sub_pos.2 hqR)
  rw [mul_one] at h2
  rw [mul_div_cancel₀ _ hc.ne', add_sub_cancel_left] at h1
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h4 := le_abs_self (κ₁ * ((B * T + 1) / c))
  refine le_trans ?_ h1
  linarith only [h2, h3, h4]

/-- **Without confinement the infimum over the overlap tends to `+∞` with the radius**, uniformly in
the law of the thresholds, for a load less than two. -/
theorem exists_forall_ge_thresholdLawHardFunctional_zero {a T : ℝ} (ha : a < 2) (hT : 0 ≤ T)
    (b : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ a →
      Integrable (fun t => max t 0 ^ 2) ν → ∫ t, max t 0 ^ 2 ∂ν ≤ T →
      ∀ h q ρ : ℝ, R ≤ ρ → 0 ≤ q → q < ρ → b ≤ thresholdLawHardFunctional ν 0 h q ρ := by
  obtain ⟨c, B, C, hc, hB, hC, H⟩ := exists_forall_le_thresholdLawHardFunctional ha
  set A := Real.exp (2 * (b + C)) / 2 with hA
  refine ⟨(B * T + A) / c, by positivity, fun ν _ hνa hν hνT h q ρ hR hq hqρ => ?_⟩
  have h1 := H T ν hνa hν hνT 0 0 h q ρ le_rfl hq hqρ
  have hv : 0 < ρ - q := sub_pos.2 hqρ
  have h2 := half_add_log_le_div_add_log (by positivity : 0 < A) hv
  rw [hA, mul_div_cancel₀ _ two_ne_zero, Real.log_exp] at h2
  have h3 : A / (ρ - q) ≤ (c * ρ - B * T) / (ρ - q) :=
    div_le_div_of_nonneg_right (by linarith only [(div_le_iff₀' hc).1 hR]) hv.le
  linarith only [h1, h2, h3]

end SpinGlasses
