/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.Square

/-!
# Moments of the operator norm of a Gaussian matrix

The tail bound for the operator norm of a Gaussian matrix comes from a union bound over two nets of
the unit balls. The same argument bounds the exponential moment of the squared norm, and therefore
all its moments.

* `ProbabilityTheory.integral_exp_mul_opNorm_sq_le`: if `𝔼 exp (l ⟪y, G x⟫²) ≤ C` for all `x`, `y`
  in the unit balls, then `𝔼 exp (l ‖G‖² / 16) ≤ 5 ^ (dim E + dim F) C`.
* `ProbabilityTheory.integral_exp_opNorm_sq_div_le_of_hasSubgaussianMGF` and
  `ProbabilityTheory.integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF`: the exponential moment and
  the moments of `‖G‖²` when the bilinear forms are sub-Gaussian.
* `ProbabilityTheory.integral_l2_opNorm_sq_pow_gaussian_le`: `𝔼 ‖G‖ ^ (2 k)` is at most a constant,
  depending on `k`, times `1 + (m + n) ^ k` for a standard Gaussian `m × n` matrix.
-/

public section

open MeasureTheory Module Matrix
open scoped NNReal RealInnerProductSpace Matrix.Norms.L2Operator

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
`𝔼 (‖G‖² / (64 c)) ^ k` is at most `2 ^ k (k ^ k + (1 + 2 (dim E + dim F)) ^ k)`. -/
theorem integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF [IsProbabilityMeasure P]
    (hGm : AEStronglyMeasurable (fun ω => ‖G ω‖) P) (hc : c ≠ 0)
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, G ω x⟫) c P) (k : ℕ) :
    Integrable (fun ω => (‖G ω‖ ^ 2 / (64 * c)) ^ k) P ∧
      ∫ ω, (‖G ω‖ ^ 2 / (64 * c)) ^ k ∂P ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((finrank ℝ E : ℝ) + finrank ℝ F)) ^ k) := by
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

end Subgaussian

/-- **Moments of the operator norm of a standard Gaussian matrix:** `𝔼 (‖G‖² / 64) ^ k` is at most
`2 ^ k (k ^ k + (1 + 2 (n + m)) ^ k)` for a matrix with `m` rows and `n` columns. -/
theorem integral_l2_opNorm_sq_pow_gaussian_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (k : ℕ) :
    Integrable (fun g : κ → ι → ℝ => (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ k)
        (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ∧
      ∫ g : κ → ι → ℝ, (1 / 64 * ‖Matrix.of g‖ ^ 2) ^ k
          ∂(Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) ≤
        2 ^ k * ((k : ℝ) ^ k + (1 + 2 * ((Fintype.card ι : ℝ) + Fintype.card κ)) ^ k) := by
  have hc : Continuous fun g : κ → ι → ℝ => ‖Matrix.of g‖ :=
    continuous_norm.comp (continuous_matrix fun k i => (continuous_apply i).comp
      (continuous_apply k))
  have h := integral_opNorm_sq_div_pow_le_of_hasSubgaussianMGF (c := 1)
    (P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (G := fun g => (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (Matrix.of g))
    (by simpa only [← Matrix.l2_opNorm_def] using hc.aestronglyMeasurable) one_ne_zero
    (fun x y hx hy => by
      have := hasSubgaussianMGF_inner_toEuclideanLin_gaussian (κ := κ) (x := x) (y := y) hx hy
      exact this) k
  simpa only [← Matrix.l2_opNorm_def, finrank_euclideanSpace, NNReal.coe_one, mul_one,
    div_eq_inv_mul, one_div] using h

end ProbabilityTheory
