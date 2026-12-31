/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MemLpDotProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNormMoment
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.OrthogonalCombination
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Algebra.Ring.Int.Units
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Truncation of a quadratic activation function

For the activation `f y = b y² / 2` with `b ≥ 1` the exponential `exp f` is not integrable for the
standard Gaussian law. So the usual replacement of `f` by a bounded function, pattern by pattern,
fails. For Gaussian patterns there is another argument. The energy of a configuration depends only
on the sum of the squares of its `M` fields. This sum does not change under orthogonal combinations
of the patterns, and these preserve the law of the patterns. So the fields share the sum equally:
under the Gibbs measure, the mean sum of the fourth powers is `3 / (M + 2)` times the mean of the
square of the sum of the squares. The latter is at most the fourth moment of the operator norm of
the matrix of the patterns.

## Main results

* `SpinGlasses.integrable_and_integral_abs_log_sum_exp_add_half_mul_sq_sub_le`: the error of a
  truncation, for all `N`, `M` and `b`, and for every additional energy that does not depend on the
  patterns.
* `SpinGlasses.exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le`: the error per spin of
  the truncation at the level `K` is `O(1 / K)`, uniformly in the additional energy.
* `SpinGlasses.exists_forall_eventually_integral_log_sum_exp_half_mul_sq_le_min_add`: the same for
  the means.
* `SpinGlasses.integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq`,
  `SpinGlasses.integrable_perceptronFreeEnergy_half_mul_sq`: the free energy is integrable for every
  `b`, for independent entries with finite second moments and for Gaussian entries.

## References

* F. Camilli, P. Contucci, E. Mingione, *The solution of the Hopfield model with Gaussian patterns*,
  2026, arXiv:2610.32618. No source was found for this truncation.
-/

public section

open MeasureTheory Matrix ProbabilityTheory Filter Topology

namespace SpinGlasses

open scoped IsingPerturbation Matrix.Norms.L2Operator

variable {N M : ℕ} {b D : ℝ} {g : ℝ → ℝ}

/-- The vector `c^{-1/2} σ` of scaled signs has at most norm `1` if `c` is at least the number of
coordinates. -/
theorem sum_sq_inv_sqrt_mul_units_le_one {ι : Type*} [Fintype ι] {c : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ c) (σ : ι → ℤˣ) :
    ∑ i, ((√c)⁻¹ * ((σ i : ℤ) : ℝ)) ^ 2 ≤ 1 := by
  have hc0 : 0 ≤ c := (Nat.cast_nonneg _).trans hc
  simp only [mul_pow, inv_pow, Real.sq_sqrt hc0, Int.cast_units_sq, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.2 hc0)).trans mul_inv_le_one

/-- The sum of the squares of the fields of one configuration is at most the square of the operator
norm of the matrix of the patterns. -/
theorem sum_sq_patternField_le (x : Fin M → Fin N → ℝ) (σ : Fin N → ℤˣ) :
    ∑ a, patternField[N, σ, x a] ^ 2 ≤ ‖Matrix.of x‖ ^ 2 := by
  have h2 := Matrix.sum_norm_sq_mulVec_le (Matrix.of x) fun i => (√N)⁻¹ * ((σ i : ℤ) : ℝ)
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec] at h2
  simp only [dotProduct_comm _ (x _)]
  exact h2.trans (mul_le_of_le_one_right (sq_nonneg _)
    (sum_sq_inv_sqrt_mul_units_le_one (by simp) σ))

/-- **Truncation of the energy of the Hopfield model with Gaussian patterns, with an error that is
uniform in the system size.** Let `f y = b y² / 2` with any real `b`, and let `g ≤ f` be a
measurable function with `f y - g y ≤ D y⁴`. The free energies of `N` spins and `M` patterns differ
in mean by at most `D` times a number of the order `(N + M)² / M`. So for `M ~ α N` with `α > 0` the
error per spin is `O(D)`. The function `exp f` need not be integrable. An additional energy `e σ`
that does not depend on the patterns, for example an external field, does not change the bound. -/
theorem integrable_and_integral_abs_log_sum_exp_add_half_mul_sq_sub_le (hD : 0 ≤ D)
    (hg : Measurable g) (hgu : ∀ y, g y ≤ b / 2 * y ^ 2)
    (hgl : ∀ y, b / 2 * y ^ 2 - D * y ^ 4 ≤ g y) (e : (Fin N → ℤˣ) → ℝ) :
    Integrable (fun x =>
      Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
      Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ a, g patternField[N, σ, x a])))
        patternLaw[M, N] ∧
    ∫ x, |Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
      Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ a, g patternField[N, σ, x a]))|
        ∂patternLaw[M, N] ≤ D * (49152 * (4 + (1 + 2 * ((N : ℝ) + M)) ^ 2) / (M + 2)) := by
  let L (σ : Fin N → ℤˣ) : StrongDual ℝ (Fin N → ℝ) :=
    ∑ i, ((√((N : ℕ) : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) • ContinuousLinearMap.proj i
  have hL (σ) (y : Fin N → ℝ) : L σ y = patternField[N, σ, y] := by simp [L, dotProduct]
  have h0 : (Measure.pi fun _ : Fin N => gaussianReal 0 1)[id] = 0 :=
    (integral_id_pi fun _ => IsGaussian.integrable_id).trans (funext fun _ => by simp)
  obtain ⟨hi, hm⟩ := integral_l2_opNorm_sq_pow_gaussian_le (ι := Fin N) (κ := Fin M) 2
  have hB (x : Fin M → Fin N → ℝ) : (‖Matrix.of x‖ ^ 2) ^ 2 =
      4096 * (1 / 64 * ‖Matrix.of x‖ ^ 2) ^ 2 := by ring
  obtain ⟨h1, h2⟩ := IsGaussian.card_add_two_mul_integral_gibbs_sum_pow_four_le h0 (κ := Fin M) L
    (u := fun σ s => e σ + b / 2 * s) (fun _ => by fun_prop)
    (B := fun x => ‖Matrix.of x‖ ^ 2)
    (fun σ x => by simpa only [hL] using sum_sq_patternField_le x σ)
    (by simpa only [hB] using hi.const_mul 4096)
  simp only [hB, integral_const_mul, hL, Fintype.card_fin] at h1 h2
  have hsub (x : Fin M → Fin N → ℝ) :
      Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
        Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ + ∑ a, g patternField[N, σ, x a])) =
      Real.log (∑ σ, Real.exp (e σ + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
        Real.log (∑ σ, Real.exp (e σ + ∑ a, g patternField[N, σ, x a])) := by
    have hZ (H : (Fin N → ℤˣ) → ℝ) : ∑ σ, Real.exp (H σ) ≠ 0 :=
      (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
    rw [Real.log_mul (by positivity) (hZ _), Real.log_mul (by positivity) (hZ _),
      add_sub_add_left_eq_sub]
  have key (x : Fin M → Fin N → ℝ) :
      |Real.log (∑ σ, Real.exp (e σ + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
        Real.log (∑ σ, Real.exp (e σ + ∑ a, g patternField[N, σ, x a]))| ≤
      D * ∑ σ : Fin N → ℤˣ, Real.exp (e σ + b / 2 * ∑ a, patternField[N, σ, x a] ^ 2) /
        (∑ τ : Fin N → ℤˣ, Real.exp (e τ + b / 2 * ∑ a, patternField[N, τ, x a] ^ 2)) *
          ∑ a, patternField[N, σ, x a] ^ 4 := by
    refine (abs_log_sum_exp_sub_le_of_sub_le (φ := fun σ => D * ∑ a, patternField[N, σ, x a] ^ 4)
      (fun σ => add_le_add_right (Finset.sum_le_sum fun a _ => hgu _) _) fun σ => ?_).trans_eq ?_
    · rw [add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact add_le_add_right (Finset.sum_le_sum fun a _ => hgl _) _
    · simp only [← Finset.mul_sum, mul_left_comm _ D]
  simp only [hsub]
  have hI : Integrable (fun x : Fin M → Fin N → ℝ =>
      Real.log (∑ σ, Real.exp (e σ + ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
        Real.log (∑ σ, Real.exp (e σ + ∑ a, g patternField[N, σ, x a]))) patternLaw[M, N] :=
    (h1.const_mul D).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall key)
  refine ⟨hI, (integral_mono hI.abs (h1.const_mul D) key).trans ?_⟩
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [le_div_iff₀ (by positivity)]
  norm_num at hm
  linarith

/-- The bound of the error of the truncation converges if `M N / N → α > 0`. -/
private theorem tendsto_truncation_error {M : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (49152 * (4 + (1 + 2 * ((N : ℝ) + M N)) ^ 2) /
      (M N + 2))) atTop (𝓝 (49152 * (4 * (1 + α) ^ 2) / α)) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h3 : Tendsto (fun N : ℕ => 49152 * (4 * (N : ℝ)⁻¹ ^ 2 +
      ((N : ℝ)⁻¹ + 2 * (1 + (M N : ℝ) / N)) ^ 2) / ((M N : ℝ) / N + 2 * (N : ℝ)⁻¹)) atTop
        (𝓝 (49152 * (4 * 0 ^ 2 + (0 + 2 * (1 + α)) ^ 2) / (α + 2 * 0))) :=
    ((((hN.pow 2).const_mul 4).add ((hN.add ((hM.const_add 1).const_mul 2)).pow 2)).const_mul
      49152).div (hM.add (hN.const_mul 2)) (by simpa using hα.ne')
  refine (h3.congr' ?_).trans_eq (by congr 1; ring)
  filter_upwards [eventually_gt_atTop 0] with N hN0
  have : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  field_simp

/-- The function `min (b y² / 2) K` is at least `b y² / 2 - b² y⁴ / (16 K)`. -/
private theorem half_mul_sq_sub_le_min {K : ℝ} (hK : 0 < K) (y : ℝ) :
    b / 2 * y ^ 2 - b ^ 2 / (16 * K) * y ^ 4 ≤ min (b / 2 * y ^ 2) K := by
  refine le_min (sub_le_self _ (by positivity)) ?_
  have h : 0 ≤ (b * y ^ 2 - 4 * K) ^ 2 / (16 * K) := by positivity
  have e : (b * y ^ 2 - 4 * K) ^ 2 / (16 * K) =
      b ^ 2 / (16 * K) * y ^ 4 - b / 2 * y ^ 2 + K := by
    field_simp
    ring
  linarith

/-- **The error per spin of a truncation at the level** `K`. Let `M N / N → α > 0`. There is a
constant `C`, which depends only on `b` and `α`, such that for every `K > 0` the free energies per
spin for the activations `b y² / 2` and `min (b y² / 2) K` differ in mean by at most `C / K` for all
large `N`. The bound is uniform in the additional energies `e σ`. -/
theorem exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le {M : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℝ, 0 < K → ∀ᶠ N : ℕ in atTop, ∀ e : (Fin N → ℤˣ) → ℝ,
      Integrable (fun x =>
        (N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ +
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
        (N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ +
          ∑ a, min (b / 2 * patternField[N, σ, x a] ^ 2) K))) patternLaw[M N, N] ∧
      ∫ x, |(N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ +
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) -
        (N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ +
          ∑ a, min (b / 2 * patternField[N, σ, x a] ^ 2) K))| ∂patternLaw[M N, N] ≤ C / K := by
  set R := 49152 * (4 * (1 + α) ^ 2) / α with hR
  refine ⟨b ^ 2 / 16 * (R + 1), by positivity, fun K hK => ?_⟩
  filter_upwards [(tendsto_truncation_error hα hM).eventually_lt_const (lt_add_one R)] with N hN e
  obtain ⟨h1, h2⟩ := integrable_and_integral_abs_log_sum_exp_add_half_mul_sq_sub_le (N := N)
    (M := M N) (g := fun y => min (b / 2 * y ^ 2) K) (by positivity) (by fun_prop)
    (fun y => min_le_left _ _) (half_mul_sq_sub_le_min hK) e
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.2 N.cast_nonneg
  simp only [← mul_sub, abs_mul, abs_of_nonneg hN0, integral_const_mul]
  refine ⟨h1.const_mul _, (mul_le_mul_of_nonneg_left h2 hN0).trans ?_⟩
  calc _ = b ^ 2 / (16 * K) * ((N : ℝ)⁻¹ * _) := mul_left_comm _ _ _
    _ ≤ b ^ 2 / (16 * K) * (R + 1) := mul_le_mul_of_nonneg_left hN.le (by positivity)
    _ = _ := by field_simp

/-- The square of the field of the pattern `y` in terms of the sum `∑ i, y i σ i`. -/
theorem patternField_sq_eq (N : ℕ) (σ : Fin N → ℤˣ) (y : Fin N → ℝ) :
    patternField[N, σ, y] ^ 2 = (N : ℝ)⁻¹ * (∑ i, y i * ((σ i : ℤ) : ℝ)) ^ 2 := by
  simp only [dotProduct, mul_assoc, ← Finset.mul_sum, mul_pow, inv_pow,
    Real.sq_sqrt N.cast_nonneg, mul_comm (y _)]

/-- The energy of one configuration in the Hopfield model with Gaussian patterns, an additional
energy `h` and a constant `c`, is integrable. -/
theorem integrable_energy_add_sum_sq {b : ℝ} {N m : ℕ} (hN : N ≠ 0) {c : ℝ} (h : (Fin N → ℤˣ) → ℝ)
    (σ : Fin N → ℤˣ) : Integrable (fun g : Fin m → Fin N → ℝ =>
      c + (h σ + ∑ a, b / 2 * patternField[N, σ, g a] ^ 2)) patternLaw[m, N] := by
  refine (integrable_const _).add ((integrable_const _).add (integrable_finsetSum _ fun a _ => ?_))
  exact (measurePreserving_eval (fun _ : Fin m => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    a).integrable_comp_of_integrable (g := fun y => b / 2 * patternField[N, σ, y] ^ 2)
      (integrable_comp_patternField hN
        ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (b / 2)) σ)

/-- **The mean free energy is at most the one of the truncated activation, plus** `C / K`. This is
`exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le` for the means. The threshold for `N`
does not depend on the additional energies `e σ`. -/
theorem exists_forall_eventually_integral_log_sum_exp_half_mul_sq_le_min_add {M : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ K : ℝ, 0 < K → ∀ᶠ N : ℕ in atTop, ∀ e : (Fin N → ℤˣ) → ℝ,
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ +
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2)) ∂patternLaw[M N, N] ≤
        (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ, Real.exp (e σ +
          ∑ a, min (b / 2 * patternField[N, σ, x a] ^ 2) K)) ∂patternLaw[M N, N] + C / K := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_eventually_integral_abs_min_half_mul_sq_sub_le hα hM b
  refine ⟨C, hC0, fun K hK => ?_⟩
  filter_upwards [hC K hK, eventually_ne_atTop 0] with N h hN e
  have hi {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) :
      Integrable (fun x : Fin (M N) → Fin N → ℝ => (N : ℝ)⁻¹ * Real.log ((2 ^ N)⁻¹ *
        ∑ σ, Real.exp (e σ + ∑ a, f patternField[N, σ, x a]))) patternLaw[M N, N] := by
    simp only [log_inv_two_pow_mul_sum_exp]
    refine (integrable_log_sum_exp fun σ => (integrable_const _).add ((integrable_const _).add
      (integrable_finsetSum _ fun a _ => ?_))).const_mul _
    exact (measurePreserving_eval (fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) a).integrable_comp_of_integrable
        (g := fun y => f patternField[N, σ, y])
        (integrable_comp_patternField hN hf σ)
  have hsq : Integrable (fun y : ℝ => b / 2 * y ^ 2) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _
  have hmin : Integrable (fun y : ℝ => min (b / 2 * y ^ 2) K) (gaussianReal 0 1) :=
    hsq.inf (integrable_const K)
  have h2 := (le_abs_self _).trans (abs_integral_le_integral_abs.trans (h e).2)
  rw [integral_sub (hi hsq) (hi hmin), integral_const_mul,
    integral_const_mul] at h2
  exact sub_le_iff_le_add'.1 h2

/-- **The free energy of the Hopfield model is integrable** for every real `b`, if the entries of
the patterns are independent with finite second moments. The laws of the entries may differ. -/
theorem integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq {N m : ℕ}
    {μ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (μ a i)]
    (h2 : ∀ a i, Integrable (fun y => y ^ 2) (μ a i)) (b : ℝ) :
    Integrable (fun x => perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x)
      (Measure.pi fun a => Measure.pi (μ a)) :=
  integrable_isingPatternFreeEnergy (U := fun σ y => b / 2 * patternField[N, σ, y] ^ 2)
    fun a _ => (memLp_dotProduct_pi (fun i =>
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (h2 a i)) _).integrable_sq.const_mul _

/-- **The free energy of the Hopfield model with Gaussian patterns is integrable** for every real
`b`, also if `exp (b y² / 2)` is not integrable for the Gaussian law. -/
theorem integrable_perceptronFreeEnergy_half_mul_sq (b : ℝ) :
    Integrable (perceptronFreeEnergy fun y => b / 2 * y ^ 2) patternLaw[M, N] :=
  integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq
    (fun _ _ => TauCeti.integrable_pow_gaussianReal 0 1 2) b

end SpinGlasses
