/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit

/-!
# Moments of polynomials in the norm of a Gaussian vector

All moments of the norm of a Gaussian vector with values in a normed space are controlled by the
first one (Kahane–Khintchine). Tau Ceti has this for finite sums `∑ gᵢ xᵢ`; here it is stated for a
linear image `A Z` of a standard Gaussian vector `Z` in any finite-dimensional inner product space.
Together with Minkowski's inequality it bounds the `L^p` norm of `r (‖A Z‖)`, for a polynomial `r`
with nonnegative coefficients, by the value of `r` at a multiple of `E ‖A Z‖`.

## Main results

* `Polynomial.eLpNorm_eval_norm_le`: if `‖f‖_{L^{pd}} ≤ L` and `r` has degree at most `d` and
  nonnegative coefficients, then `‖r (‖f‖)‖_{L^p} ≤ r (L)`.
* `ProbabilityTheory.eLpNorm_stdGaussian_le_kahaneConst_mul`: the Kahane–Khintchine inequality for
  linear images of a standard Gaussian vector.
* `ProbabilityTheory.eLpNorm_eval_norm_stdGaussian_le`: the combination of the two.

## References

* R. van Handel, *Probability in High Dimension*, proof of Lemma 9.26, where the moments of the
  operator norm of a Gaussian matrix come from Gaussian concentration.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial TauCeti
open scoped ENNReal NNReal

/-- **Minkowski's inequality for polynomials.** Let `r` be a real polynomial of degree at most `d`
with nonnegative coefficients. If the norm of `f` in `L^{p d}` is at most `L`, then the norm of
`r (‖f‖)` in `L^p` is at most `r (L)`, for `1 ≤ p < ∞` and a probability measure. -/
theorem Polynomial.eLpNorm_eval_norm_le {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup V] {f : Ω → V} (hf : AEStronglyMeasurable f μ)
    {r : ℝ[X]} (hr : ∀ k, 0 ≤ r.coeff k) {d : ℕ} (hd : r.natDegree ≤ d) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {L : ℝ≥0} (hL : eLpNorm f (p * d) μ ≤ L) :
    eLpNorm (fun x => r.eval ‖f x‖) p μ ≤ ENNReal.ofReal (r.eval (L : ℝ)) := by
  simp only [eval_eq_sum_range]
  have hterm (k : ℕ) (hk : k ∈ Finset.range (r.natDegree + 1)) :
      eLpNorm (fun x => r.coeff k * ‖f x‖ ^ k) p μ ≤ ENNReal.ofReal (r.coeff k * (L : ℝ) ^ k) := by
    have hkd : k ≤ d := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans hd
    refine (eLpNorm_const_smul (r.coeff k) (fun x => ‖f x‖ ^ k) p μ).trans_le ?_
    rw [ENNReal.ofReal_mul (hr k), Real.eNorm_of_nonneg (hr k)]
    gcongr
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero μ)]
    have h := eLpNorm_norm_rpow (p := p) f hf (Nat.cast_pos.2 hk0 : (0 : ℝ) < k)
    simp only [Real.rpow_natCast, ENNReal.ofReal_natCast, ENNReal.rpow_natCast] at h
    rw [h, ENNReal.ofReal_pow L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    gcongr
    exact (eLpNorm_le_eLpNorm_of_exponent_le (by gcongr)).trans hL
  have hsum := eLpNorm_sum_le (μ := μ) (s := Finset.range (r.natDegree + 1))
    (f := fun k x => r.coeff k * ‖f x‖ ^ k) hp
  simp only [Finset.sum_fn] at hsum
  exact hsum.trans ((Finset.sum_le_sum hterm).trans_eq (ENNReal.ofReal_sum_of_nonneg fun k _ =>
    mul_nonneg (hr k) (pow_nonneg L.coe_nonneg k)).symm)

namespace ProbabilityTheory

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Kahane–Khintchine inequality for Gaussian vectors.** The `q`-th moment of the norm of a
linear image of a standard Gaussian vector is at most `kahaneConst p q` times its `p`-th moment. -/
theorem eLpNorm_stdGaussian_le_kahaneConst_mul (A : E →L[ℝ] V) {p q : ℝ} (hp : 0 < p) :
    eLpNorm A (.ofReal q) (stdGaussian E) ≤
      kahaneConst p q * eLpNorm A (.ofReal p) (stdGaussian E) := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  have hmap (s : ℝ≥0∞) : eLpNorm A s (stdGaussian E) =
      eLpNorm (gaussianSumCLM fun i => A (stdOrthonormalBasis ℝ E i)) s
        (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    rw [← stdGaussian_map e, eLpNorm_map_measure A.continuous.aestronglyMeasurable
      e.continuous.aemeasurable]
    congr 1
    ext g
    simp only [e, Function.comp_apply, gaussianSumCLM_apply, ← map_smul, ← map_sum,
      (stdOrthonormalBasis ℝ E).sum_repr_symm]
  rw [hmap, hmap]
  exact eLpNorm_gaussianSumCLM_le_kahaneConst_mul hp _

/-- **Moments of a polynomial in the norm of a Gaussian vector.** Let `r` be a polynomial of degree
at most `d` with nonnegative coefficients. If `E ‖A Z‖ ≤ M`, the norm of `r (‖A Z‖)` in `L^p` is at
most the value of `r` at `kahaneConst 1 (p d) M`. -/
theorem eLpNorm_eval_norm_stdGaussian_le (A : E →L[ℝ] V) {r : ℝ[X]} (hr : ∀ k, 0 ≤ r.coeff k)
    {d : ℕ} (hd : r.natDegree ≤ d) {p : ℝ} (hp : 1 ≤ p) {M : ℝ≥0}
    (hM : ∫ x, ‖A x‖ ∂stdGaussian E ≤ M) :
    eLpNorm (fun x => r.eval ‖A x‖) (.ofReal p) (stdGaussian E) ≤
      ENNReal.ofReal (r.eval ((kahaneConst 1 (p * d) * M : ℝ≥0) : ℝ)) := by
  have hint : Integrable A (stdGaussian E) :=
    A.integrable_comp (memLp_one_iff_integrable.1 (IsGaussian.memLp_id _ 1 ENNReal.one_ne_top))
  refine eLpNorm_eval_norm_le A.continuous.aestronglyMeasurable hr hd
    (by simpa using ENNReal.ofReal_le_ofReal hp) ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (zero_le_one.trans hp)]
  refine (eLpNorm_stdGaussian_le_kahaneConst_mul A one_pos).trans ?_
  rw [ENNReal.coe_mul, ENNReal.ofReal_one,
    eLpNorm_one_eq_lintegral_eNorm A.continuous.aestronglyMeasurable]
  gcongr
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using hM)

end ProbabilityTheory
