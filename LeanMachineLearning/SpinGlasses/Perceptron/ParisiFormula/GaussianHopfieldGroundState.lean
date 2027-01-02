/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticPathValue
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticFreeEnergyLimit
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import Mathlib.Analysis.InnerProductSpace.PiL2
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EntropyStrongConvexity
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MinimalTrainingLoss
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Order.FunctionMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianTanhAverage
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Hyperbolic.GaussianHyperbolicRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ZeroTemperatureFreeEnergy
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# The largest energy of the Hopfield model with Gaussian patterns

Let `X` be a matrix with `M` rows and `N` columns and independent standard Gaussian entries, and let
`M / N → α > 0`. The energy of the Hopfield model with these patterns is `|X σ|² / (2N)` for
`σ ∈ {±1}^N`. Its free energy at the inverse temperature `b` is known for every `b`
(`QuadraticFreeEnergyLimit.lean`). The largest energy per spin differs from the free energy per
spin, divided by `b`, by at most `b⁻¹ log 2`. So it converges, and the limit is the limit of the
free energies for `b → ∞`. Equivalently, the norm of `X` from `ℓ^∞` to `ℓ²`, divided by `N`,
converges.

The upper bound for the limit comes from constant paths. Take `c = 𝔼 tanh² (w G)` with `w` a
multiple of `b`. Then `b (1 - c)` stays below `1`, and the entropy of `c` grows like
`w √(2/π) / 2`. The best multiple gives `√α + √(2/π)` for the norm.

## Main results

* `SpinGlasses.exists_const_isingEntropy_le`: the entropy of a constant path near `1`.
* `SpinGlasses.le_of_forall_quadraticPathValue_add_isingEntropy`: an upper bound for the free
  energy at every temperature.
* `SpinGlasses.exists_tendsto_integral_abs_max_half_mul_sq`: the limit of the largest energy.
* `SpinGlasses.exists_tendsto_integral_abs_max_norm`: the limit of the norm from `ℓ^∞` to `ℓ²`.

## References

* [R. Vershynin, *High-Dimensional Probability*, 2018], Exercise 8.7.4, for Chevet's inequality with
  constant `1`, which gives the same upper bound `√α + √(2/π)` for the mean of the norm.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, 2013], Eq. (1.7), for the comparison of the
  free energy with the maximum of the energy.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

open scoped IsingPerturbation Matrix

/-- **The entropy of constant paths near `1`.** For every `w > 0` there is a constant path
`c ∈ [0, 1]` with `w (1 - c) ≤ √(2/π)` whose entropy is at most `(w √(2/π) + log 2) / 2`. It is
`c = 𝔼 tanh² (w G)`. Here `√(2/π) = 𝔼 |G|`, and `w (1 - c) = 𝔼 G tanh (w G)` by Gaussian integration
by parts. -/
theorem exists_const_isingEntropy_le {w : ℝ} (hw : 0 < w) :
    ∃ c ∈ Icc (0 : ℝ) 1, w * (1 - c) ≤ √(2 / Real.pi) ∧
      isingEntropy (fun _ => c) ≤ (((w * √(2 / Real.pi) + Real.log 2) / 2 : ℝ) : EReal) := by
  have hm : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / Real.pi) := by
    simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  have hia : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal _ _
  set c := ∫ z, Real.tanh (z * √(w ^ 2)) ^ 2 ∂gaussianReal 0 1 with hc
  have hsq : √(w ^ 2) = w := Real.sqrt_sq hw.le
  have hc1 : c ∈ Icc (0 : ℝ) 1 := integral_tanh_sq_mem_Icc _
  have h1 : ∫ z, z * Real.tanh (w * z) ∂gaussianReal 0 1 = w * (1 - c) := by
    have h2 := integral_id_mul_tanh_affine_gaussianReal w 0
    rw [integral_one_sub_tanh_sq_mul_add_gaussianReal] at h2
    simpa only [add_zero, hc, hsq, mul_comm] using h2
  have hit : Integrable (fun z : ℝ => z * Real.tanh (w * z)) (gaussianReal 0 1) :=
    hia.mono' (by fun_prop) (.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le)
  refine ⟨c, hc1, ?_, ?_⟩
  · rw [← h1, ← hm]
    exact integral_mono hit hia fun z => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le)
  · rw [isingEntropy_const_eq_integral (sq_nonneg w) hc.symm, EReal.coe_le_coe_iff, hsq]
    have h3 : ∫ x, Real.log (Real.cosh (w * x)) ∂gaussianReal 0 1 ≤ w * √(2 / Real.pi) := by
      rw [← hm, ← integral_const_mul]
      refine integral_mono ?_ (hia.const_mul w) fun x => ?_
      · exact (hia.const_mul w).mono' (Continuous.log_cosh (by fun_prop)).aestronglyMeasurable
          (.of_forall fun x => by
            simpa [abs_mul, abs_of_pos hw] using Real.abs_log_cosh_le_abs (w * x))
      · simpa [abs_mul, abs_of_pos hw] using Real.log_cosh_le_abs (w * x)
    have h4 : w * √(2 / Real.pi) - Real.log 2 ≤ w * (w * (1 - c)) := by
      rw [← hm, ← h1, ← integral_const_mul, ← integral_const_mul]
      have h5 : ∫ x, (w * |x| - Real.log 2) ∂gaussianReal 0 1 =
          ∫ x, w * |x| ∂gaussianReal 0 1 - Real.log 2 := by
        rw [integral_sub (hia.const_mul w) (integrable_const _)]; simp
      rw [← h5]
      refine integral_mono ((hia.const_mul w).sub (integrable_const _)) (hit.const_mul w)
        fun x => ?_
      have := Real.abs_sub_log_two_le_mul_tanh (w * x)
      simp only [abs_mul, abs_of_pos hw] at this ⊢
      linarith
    nlinarith

variable {α b P t : ℝ}

/-- **An upper bound for the free energy of the Gaussian Hopfield model from constant paths.** Let
`P` be at most the value of the variational formula at every allowed path. Then for every
`t ∈ (0, 1)`, `P ≤ α (b / (2 (1 - t)) - log (1 - t) / 2) + (2 b / (π t) + log 2) / 2`. -/
theorem le_of_forall_quadraticPathValue_add_isingEntropy (hα : 0 ≤ α) (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) 1)
    (hP : ∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
      (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) :
    P ≤ α * (b / (2 * (1 - t)) - Real.log (1 - t) / 2) +
      (b * (2 / Real.pi) / t + Real.log 2) / 2 := by
  obtain ⟨c, hc, h1, h2⟩ := exists_const_isingEntropy_le (w := b * √(2 / Real.pi) / t)
    (div_pos (by positivity) ht.1)
  have hm : 0 < √(2 / Real.pi) := by positivity
  have h3 : b * (1 - c) ≤ t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht.1] at h1
    nlinarith
  have h4 : b * (1 - c) < 1 := h3.trans_lt ht.2
  have h5 := hP _ (IsMonotonePath.const hc)
    (by rw [quadraticPathDenom_const, max_eq_left hc.1]; linarith)
  replace h5 := h5.trans (add_le_add_right h2 _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, quadraticPathValue_const hc h4] at h5
  have h6 : b * √(2 / Real.pi) / t * √(2 / Real.pi) = b * (2 / Real.pi) / t := by
    rw [div_mul_eq_mul_div, mul_assoc, Real.mul_self_sqrt (by positivity)]
  rw [h6] at h5
  have ht' : 0 < 1 - t := sub_pos.2 ht.2
  refine h5.trans (add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) hα) _)
  · exact div_le_div₀ hb.le (mul_le_of_le_one_right hb.le hc.2) (by positivity) (by linarith)
  · exact div_le_div_of_nonneg_right (Real.log_le_log ht' (by linarith)) two_pos.le

/-- The bounds of `le_of_forall_quadraticPathValue_add_isingEntropy`, divided by `b`, give
`(√α + √(2/π))² / 2` for `b → ∞` and the best choice of `t`. -/
private theorem le_of_forall_half_mul_sq_bound {E : ℝ} (hα : 0 < α)
    (h : ∀ b > 0, ∀ t ∈ Ioo (0 : ℝ) 1, E ≤ b⁻¹ * Real.log 2 +
      b⁻¹ * (α * (b / (2 * (1 - t)) - Real.log (1 - t) / 2) +
      (b * (2 / Real.pi) / t + Real.log 2) / 2)) : E ≤ (√α + √(2 / Real.pi)) ^ 2 / 2 := by
  have hs : 0 < √α := Real.sqrt_pos.2 hα
  have hm : 0 < √(2 / Real.pi) := by positivity
  have hs2 := Real.sq_sqrt hα.le
  have hm2 := Real.sq_sqrt (show 0 ≤ 2 / Real.pi by positivity)
  set s := √α
  set m := √(2 / Real.pi)
  have ht : m / (s + m) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2
    (by linarith)⟩
  have e1 : 1 - m / (s + m) = s / (s + m) := by field_simp; ring
  have hl : Tendsto (fun b : ℝ => (s + m) ^ 2 / 2 + b⁻¹ * (Real.log 2 -
      s ^ 2 * (Real.log (s / (s + m)) / 2) + Real.log 2 / 2)) atTop (𝓝 ((s + m) ^ 2 / 2)) := by
    convert (tendsto_inv_atTop_zero.mul_const (Real.log 2 -
        s ^ 2 * (Real.log (s / (s + m)) / 2) + Real.log 2 / 2)).const_add ((s + m) ^ 2 / 2) using 2
    ring
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  refine (h b hb _ ht).trans_eq ?_
  rw [e1, ← hs2, ← hm2]
  field_simp
  ring

/-- The largest energy of the Hopfield model with Gaussian patterns is integrable. -/
theorem integrable_max_half_mul_sq (M N : ℕ) :
    Integrable (fun x => Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2))
      patternLaw[M, N] := by
  refine integrable_max_of_integrable_log_sum_exp (fun σ => ?_) ?_
  · refine Measurable.aemeasurable ?_
    simp only [dotProduct]
    fun_prop
  · have h := integrable_log_sum_exp_neg_loss (β := 1)
      (U := fun (σ : Fin N → ℤˣ) (y : Fin N → ℝ) => -(patternField[N, σ, y] ^ 2 / 2))
      ((integrable_perceptronFreeEnergy_half_mul_sq (M := M) (N := N) 1).congr
        (ae_of_all _ fun x => by
          simp only [perceptronFreeEnergy_def, isingPatternFreeEnergy_def, one_mul,
            neg_neg, mul_one, div_eq_inv_mul]))
    simpa only [one_mul, Finset.sum_neg_distrib, neg_neg] using h

/-- **The largest energy of the Hopfield model with Gaussian patterns.** Let `M / N → α > 0`. The
maximum over the configurations `σ` of `∑ a, (N^{-1/2} σ · x a)² / 2`, divided by `N`, converges in
`L¹` to a constant `E`. This constant has two more properties.

* `E ≤ (√α + √(2/π))² / 2`.
* Let `P` be the limit of the free energy per spin at the inverse temperature `b > 0`, which is the
  minimum of the variational formula, attained at the path `q`. Then `E` is above `b⁻¹ P` by at
  most `b⁻¹ log 2`. So `E` is the limit of `b⁻¹ P` for `b → ∞`. -/
theorem exists_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α) :
    ∃ E : ℝ, E ≤ (√α + √(2 / Real.pi)) ^ 2 / 2 ∧
      (∀ b > 0, ∀ (P : ℝ) (q : ℝ → ℝ), IsMonotonePath 1 q → 0 < quadraticPathDenom b q 0 →
        ((α * quadraticPathValue b q : ℝ) : EReal) + isingEntropy q = P →
        (∀ p, IsMonotonePath 1 p → 0 < quadraticPathDenom b p 0 →
          (P : EReal) ≤ ((α * quadraticPathValue b p : ℝ) : EReal) + isingEntropy p) →
        E - b⁻¹ * P ∈ Icc 0 (b⁻¹ * Real.log 2)) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x,
          |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
            ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E|
            ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  choose! P q hq h0 hqP hP using fun (b : ℝ) (hb : 0 ≤ b) =>
    exists_quadraticPathValue_add_isingEntropy_eq hb hα
  have hf (b : ℝ) (N : ℕ) : (fun (σ : Fin N → ℤˣ) (y : Fin N → ℝ) =>
      -(b * -(patternField[N, σ, y] ^ 2 / 2))) = fun σ y => b / 2 * patternField[N, σ, y] ^ 2 := by
    ext; ring
  have hi (M : ℕ → ℕ) : ∀ b > 0, ∀ᶠ N in atTop, Integrable
      (fun x => isingPatternFreeEnergy
        (fun σ y => -(b * -(patternField[N, σ, y] ^ 2 / 2))) x) patternLaw[M N, N] :=
    fun b _ => .of_forall fun N => by
      simp only [hf]
      exact integrable_perceptronFreeEnergy_half_mul_sq b
  have hlim (M : ℕ → ℕ) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
      ∀ b > 0, Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * isingPatternFreeEnergy
        (fun σ y => -(b * -(patternField[N, σ, y] ^ 2 / 2))) x - P b| ∂patternLaw[M N, N])
          atTop (𝓝 0) := fun b hb => by
    simp only [hf]
    exact tendsto_integral_abs_perceptronFreeEnergy_half_mul_sq_of_isMinimizer
      hb.le hα (hq b hb.le) (h0 b hb.le) (hqP b hb.le) (fun p hp hp0 => (hP b hb.le p hp hp0).1) hM
  have hE (b : ℝ) (hb : 0 < b) : -(⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ)) - b⁻¹ * P b ∈
      Icc 0 (b⁻¹ * Real.log 2) := by
    have h := neg_inv_mul_sub_iInf_mem_Icc (hi _)
      (hlim _ (tendsto_natFloor_mul_natCast_div hα.le)) hb
    rwa [sub_eq_neg_add, ← sub_eq_add_neg] at h
  refine ⟨-⨅ γ : Ioi (0 : ℝ), -((γ : ℝ)⁻¹ * P γ), ?_, fun b hb P' p hp hp0 hpP hP' => ?_,
    fun M hM => ?_⟩
  · refine le_of_forall_half_mul_sq_bound hα fun b hb t ht => ?_
    have h1 := le_of_forall_quadraticPathValue_add_isingEntropy hα.le hb ht
      fun p hp hp0 => (hP b hb.le p hp hp0).1
    exact (sub_le_iff_le_add.1 (hE b hb).2).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hb.le)) _)
  · have e : P' = P b := EReal.coe_injective (((hP' _ (hq b hb.le) (h0 b hb.le)).trans_eq
      (hqP b hb.le)).antisymm ((hP b hb.le p hp hp0).1.trans_eq hpP))
    exact e ▸ hE b hb
  · refine (tendsto_integral_abs_min_sum_sub_iInf (hi M) (hlim M hM)).congr fun N =>
      integral_congr_ae (ae_of_all _ fun x => ?_)
    have h := min_loss_eq_neg_max (fun (σ : Fin N → ℤˣ) (y : Fin N → ℝ) =>
      -(patternField[N, σ, y] ^ 2 / 2)) x
    simp only [Finset.sum_neg_distrib, neg_neg] at h ⊢
    rw [h, mul_neg, ← abs_neg]
    congr 1
    ring

/-- For a configuration `σ`, the root of twice the energy `(2N)⁻¹ ∑ a, (N^{-1/2} σ · x a)²` per spin
is the length of `X σ` divided by `N`, where `X` is the matrix with the rows `x a`. -/
theorem sqrt_two_mul_sum_patternField_sq {M N : ℕ} (σ : Fin N → ℤˣ) (x : Fin M → Fin N → ℝ) :
    √(2 * ((N : ℝ)⁻¹ * ∑ a, patternField[N, σ, x a] ^ 2 / 2)) =
      (N : ℝ)⁻¹ * ‖WithLp.toLp 2 (Matrix.of x *ᵥ fun i => ((σ i : ℤ) : ℝ))‖ := by
  have hfield (a : Fin M) : patternField[N, σ, x a] =
      (√(N : ℝ))⁻¹ * (Matrix.of x *ᵥ fun i => ((σ i : ℤ) : ℝ)) a := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (inv_nonneg.2 (Nat.cast_nonneg N)), ← Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.2 (Nat.cast_nonneg N))]
  congr 1
  simp only [hfield, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

/-- The root of twice the largest energy per spin is the largest length of `X σ` divided by `N`,
where `X` is the matrix with the rows `x a`. -/
theorem sqrt_two_mul_max_sum_patternField_sq {M N : ℕ} (x : Fin M → Fin N → ℝ) :
    √(2 * ((N : ℝ)⁻¹ * Function.max
      fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)) =
      (N : ℝ)⁻¹ * Function.max fun σ : Fin N → ℤˣ =>
        ‖WithLp.toLp 2 (Matrix.of x *ᵥ fun i => ((σ i : ℤ) : ℝ))‖ := by
  have h1 : Monotone fun t : ℝ => √(2 * ((N : ℝ)⁻¹ * t)) := fun s t hst =>
    Real.sqrt_le_sqrt (by gcongr)
  have h2 : Monotone fun t : ℝ => (N : ℝ)⁻¹ * t := fun s t hst =>
    mul_le_mul_of_nonneg_left hst (by positivity)
  refine (h1.apply_max_eq _).trans (.trans (congrArg Function.max (funext fun σ => ?_))
    (h2.apply_max_eq _).symm)
  exact sqrt_two_mul_sum_patternField_sq σ x

/-- **The norm of a Gaussian matrix from `ℓ^∞` to `ℓ²`.** Let `X` be an `M × N` matrix with
independent standard Gaussian entries, and let `M / N → α > 0`. Then the largest length of `X σ`
over the sign vectors `σ`, divided by `N`, converges in `L¹` to a constant `L`, and
`L ≤ √α + √(2 / π)`. -/
theorem exists_tendsto_integral_abs_max_norm (hα : 0 < α) :
    ∃ L ∈ Icc 0 (√α + √(2 / Real.pi)), ∀ M : ℕ → ℕ,
      Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
          ‖WithLp.toLp 2 (Matrix.of x *ᵥ fun i => ((σ i : ℤ) : ℝ))‖) - L| ∂patternLaw[M N, N])
            atTop (𝓝 0) := by
  obtain ⟨E, hE, -, h⟩ := exists_tendsto_integral_abs_max_half_mul_sq hα
  refine ⟨√(2 * E), ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩⟩,
    fun M hM => ?_⟩
  have hint : ∀ᶠ N : ℕ in atTop, Integrable (fun x : Fin (M N) → Fin N → ℝ => 2 * ((N : ℝ)⁻¹ *
      Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)))
        patternLaw[M N, N] :=
    .of_forall fun N => ((integrable_max_half_mul_sq (M N) N).const_mul _).const_mul 2
  have h2 : Tendsto (fun N : ℕ => ∫ x, |2 * ((N : ℝ)⁻¹ *
      Function.max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2)) - 2 * E|
        ∂patternLaw[M N, N]) atTop (𝓝 0) := by
    simpa only [← mul_sub, abs_mul, abs_two, integral_const_mul, mul_zero] using
      (h M hM).const_mul 2
  simpa only [sqrt_two_mul_max_sum_patternField_sq] using tendsto_integral_abs_sqrt_sub_sqrt hint h2

end SpinGlasses
