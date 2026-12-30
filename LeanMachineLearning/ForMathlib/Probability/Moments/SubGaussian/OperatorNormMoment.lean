/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square

/-!
# Moments of the norm of a random operator with sub-Gaussian bilinear forms

A union bound over two nets of the unit balls bounds the exponential moment of the squared norm of a
random operator `G` between Euclidean spaces, and therefore all its moments. The hypothesis is that
the variables `⟪y, G x⟫`, for `x` and `y` in the unit balls, are sub-Gaussian with one variance
proxy. Nothing is assumed about the dependence between the entries of `G`.

## Main results

* `ProbabilityTheory.integral_exp_mul_opNorm_sq_le`: if `𝔼 exp (l ⟪y, G x⟫²) ≤ C` for all `x`, `y`
  in the unit balls, then `𝔼 exp (l ‖G‖² / 16) ≤ 5 ^ (dim E + dim F) C`.
* `ProbabilityTheory.integral_exp_opNorm_sq_div_le_of_hasSubgaussianMGF` and
  `ProbabilityTheory.integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF`: the exponential moment and
  the moments of `‖G‖²` when the bilinear forms are sub-Gaussian.
* `ProbabilityTheory.memLp_and_integral_opNorm_le_of_hasSubgaussianMGF`: under the same assumption,
  `𝔼 ‖G‖ ≤ 16 √c √(1 + dim E + dim F)`.

## References

* [R. Vershynin, *High-Dimensional Probability*, 2018], Section 4.4, for the tail of the norm.
-/

public section

open MeasureTheory Module
open scoped NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-- **Exponential moment of the squared norm of a random operator** (union bound over two nets). -/
theorem integral_exp_mul_opNorm_sq_le {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {G : Ω → E →L[ℝ] F}
    (hGm : AEStronglyMeasurable (fun ω => ‖G ω‖) P) {l C : ℝ} (hl : 0 ≤ l)
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      Integrable (fun ω => Real.exp (l * ⟪y, G ω x⟫ ^ 2)) P ∧
        ∫ ω, Real.exp (l * ⟪y, G ω x⟫ ^ 2) ∂P ≤ C) :
    Integrable (fun ω => Real.exp (l / 16 * ‖G ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (l / 16 * ‖G ω‖ ^ 2) ∂P ≤ 5 ^ (finrank ℝ E + finrank ℝ F) * C := by
  obtain ⟨S, hSc, hS1, hS⟩ := ContinuousLinearMap.exists_finset_opNorm_le_four_mul_abs_inner E F
  have hle (ω : Ω) : Real.exp (l / 16 * ‖G ω‖ ^ 2) ≤
      ∑ p ∈ S, Real.exp (l * ⟪p.2, G ω p.1⟫ ^ 2) := by
    obtain ⟨p, hp, h1⟩ := hS (G ω)
    refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum
      (f := fun p : E × F => Real.exp (l * ⟪p.2, G ω p.1⟫ ^ 2)) (fun p _ => (Real.exp_pos _).le) hp)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by positivity : 0 ≤ l / 16)
    rw [mul_pow, sq_abs] at h2
    linarith only [h2]
  have hpi {p : E × F} (hp : p ∈ S) := hG p.1 p.2 (hS1 p hp).1 (hS1 p hp).2
  have hi := integrable_finsetSum S fun p hp => (hpi hp).1
  have hi' : Integrable (fun ω => Real.exp (l / 16 * ‖G ω‖ ^ 2)) P :=
    hi.mono' (Real.continuous_exp.comp_aestronglyMeasurable ((hGm.pow 2).const_mul _))
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hle ω)
  have hC : 0 ≤ C := (integral_nonneg fun _ => (Real.exp_pos _).le).trans
    (hG 0 0 (by simp) (by simp)).2
  refine ⟨hi', (integral_mono hi' hi hle).trans ?_⟩
  rw [integral_finsetSum _ fun p hp => (hpi hp).1]
  refine (Finset.sum_le_card_nsmul _ _ C fun p hp => (hpi hp).2).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) hC

section Subgaussian

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {G : Ω → E →L[ℝ] F}
  {c : ℝ≥0}

/-- **Exponential moment of the squared norm of a random operator with sub-Gaussian bilinear
forms:** `𝔼 exp (‖G‖² / (64 c)) ≤ 5 ^ (dim E + dim F) √2`. -/
theorem integral_exp_opNorm_sq_div_le_of_hasSubgaussianMGF
    (hGm : AEStronglyMeasurable (fun ω => ‖G ω‖) P) (hc : c ≠ 0)
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, G ω x⟫) c P) :
    Integrable (fun ω => Real.exp (‖G ω‖ ^ 2 / (64 * c))) P ∧
      ∫ ω, Real.exp (‖G ω‖ ^ 2 / (64 * c)) ∂P ≤ 5 ^ (finrank ℝ E + finrank ℝ F) * √2 := by
  have h := integral_exp_mul_opNorm_sq_le (l := (4 * (c : ℝ))⁻¹) hGm (by positivity)
    fun x y hx hy => by
      simpa only [div_eq_inv_mul] using (hG x y hx hy).integrable_exp_sq_div_and_integral_le hc
  have e (ω : Ω) : (4 * (c : ℝ))⁻¹ / 16 * ‖G ω‖ ^ 2 = ‖G ω‖ ^ 2 / (64 * c) := by ring
  simpa only [e] using h

/-- **Moments of the norm of a random operator with sub-Gaussian bilinear forms:**
`𝔼 (‖G‖² / (64 c)) ^ k` is at most `2 ^ k (k ^ k + (1 + 2 (dim E + dim F)) ^ k)`. For `c = 0` the
left side is `0 ^ k`, by the convention `x / 0 = 0`. -/
theorem integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hGm : AEStronglyMeasurable (fun ω => ‖G ω‖) P)
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, G ω x⟫) c P) (k : ℕ) :
    Integrable (fun ω => (‖G ω‖ ^ 2 / (64 * c)) ^ k) P ∧
      ∫ ω, (‖G ω‖ ^ 2 / (64 * c)) ^ k ∂P ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((finrank ℝ E : ℝ) + finrank ℝ F)) ^ k) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h1 : (0 : ℝ) ^ k ≤ 1 := pow_le_one₀ le_rfl zero_le_one
    have h2 : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    have h3 : 1 ≤ (1 + 2 * ((finrank ℝ E : ℝ) + finrank ℝ F)) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    simpa using h1.trans (one_le_mul_of_one_le_of_one_le h2
      (h3.trans (le_add_of_nonneg_left (by positivity))))
  obtain ⟨h1, h2⟩ := integral_exp_opNorm_sq_div_le_of_hasSubgaussianMGF hGm hc hG
  refine integral_pow_le_of_integral_exp_le (.of_forall fun ω => by positivity) h1 (h2.trans ?_) k
  rw [Real.exp_add, mul_comm ((5 : ℝ) ^ _)]
  have h5 : (5 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)
    linarith only [this]
  have h6 : (5 : ℝ) ^ (finrank ℝ E + finrank ℝ F) ≤
      Real.exp (2 * (finrank ℝ E + finrank ℝ F)) := by
    refine (pow_le_pow_left₀ (by norm_num) h5 _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h7 : √2 ≤ 2 := (Real.sqrt_le_sqrt (by norm_num)).trans_eq
    (Real.sqrt_sq (zero_le_two : (0 : ℝ) ≤ 2))
  exact mul_le_mul (by linarith only [Real.add_one_le_exp 1, h7]) h6 (by positivity)
    (Real.exp_pos _).le

/-- **The mean norm of a random operator with sub-Gaussian bilinear forms.** If the variables
`⟪y, G x⟫`, for `‖x‖, ‖y‖ ≤ 1`, are sub-Gaussian with variance proxy `c`, then `‖G‖` is square
integrable with `𝔼 ‖G‖² ≤ 256 c (1 + dim E + dim F)`, and `𝔼 ‖G‖` is at most the square root of this
bound. Nothing is assumed about the dependence between the entries of `G`. -/
theorem memLp_and_integral_opNorm_le_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hGm : AEStronglyMeasurable (fun ω => ‖G ω‖) P)
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, G ω x⟫) c P) :
    MemLp (fun ω => ‖G ω‖) 2 P ∧
      ∫ ω, ‖G ω‖ ^ 2 ∂P ≤ 256 * c * (1 + finrank ℝ E + finrank ℝ F) ∧
      ∫ ω, ‖G ω‖ ∂P ≤ 16 * √c * √(1 + finrank ℝ E + finrank ℝ F) := by
  have key {b : ℝ≥0} (hb : c < b) : Integrable (fun ω => ‖G ω‖ ^ 2) P ∧
      ∫ ω, ‖G ω‖ ^ 2 ∂P ≤ 256 * b * (1 + finrank ℝ E + finrank ℝ F) := by
    have hb0 : (0 : ℝ) < b := by exact_mod_cast zero_le.trans_lt hb
    obtain ⟨hi, h⟩ := integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF hGm
      (fun x y hx hy => (hG x y hx hy).mono hb.le) 1
    simp only [pow_one, Nat.cast_one] at hi h
    rw [integral_div, div_le_iff₀ (by positivity)] at h
    exact ⟨(hi.mul_const (64 * b)).congr (.of_forall fun ω => div_mul_cancel₀ _ (by positivity)),
      by linarith only [h]⟩
  have hmem := (memLp_two_iff_integrable_sq hGm).2 (key (lt_add_one c)).1
  have hsq : ∫ ω, ‖G ω‖ ^ 2 ∂P ≤ 256 * c * (1 + finrank ℝ E + finrank ℝ F) := by
    refine ge_of_tendsto (x := 𝓝[>] c)
      (f := fun b : ℝ≥0 => 256 * (b : ℝ) * (1 + finrank ℝ E + finrank ℝ F)) ?_
      (Filter.mem_of_superset self_mem_nhdsWithin fun b hb => (key hb).2)
    exact ((by fun_prop : Continuous fun b : ℝ≥0 =>
      256 * (b : ℝ) * (1 + finrank ℝ E + finrank ℝ F)).tendsto c).mono_left nhdsWithin_le_nhds
  refine ⟨hmem, hsq, le_of_sq_le_sq ?_ (by positivity)⟩
  have hvar := variance_nonneg (fun ω => ‖G ω‖) P
  rw [variance_eq_sub hmem] at hvar
  rw [mul_pow, mul_pow, Real.sq_sqrt c.coe_nonneg, Real.sq_sqrt (by positivity)]
  norm_num
  exact (sub_nonneg.1 hvar).trans hsq

end Subgaussian

end ProbabilityTheory
