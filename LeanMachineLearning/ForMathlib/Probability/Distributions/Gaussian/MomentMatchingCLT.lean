/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergMoments
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Rates in the central limit theorem for variables with Gaussian moments

If the first `m - 1` moments of independent variables `x i` are those of a standard Gaussian
variable, then the average of a smooth function of `∑ᵢ w i * x i` is close to its Gaussian average,
up to an error of order `∑ᵢ |w i| ^ m`. For `n` variables with the weights `1 / √n` the error is of
order `n ^ (1 - m / 2)`. The case `m = 3` is the usual rate `n ^ (-1 / 2)`.

## Main results

* `ProbabilityTheory.norm_integral_comp_sum_smul_sub_integral_comp_sum_smul_le`: the comparison of
  two sums `∑ᵢ x i • w i`, with vectors `w i`, of independent variables with the same moments of
  order less than `m`.
* `ProbabilityTheory.norm_integral_comp_sum_mul_sub_integral_gaussianReal_le`: the comparison of a
  weighted sum with a Gaussian variable.
* `ProbabilityTheory.norm_integral_comp_inv_sqrt_mul_sum_sub_integral_gaussianReal_le`: the rate
  `n ^ (1 - m / 2)` in the central limit theorem.

## References

* [R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 9.2].
-/

public section

open MeasureTheory Function Finset
open scoped Nat

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- **Weighted sums of independent variables with the same moments of order less than `m`.** Let the
weights `w i` be vectors of a normed space `G`. If the derivative of order `m` of `g : G → E` is at
most `L` in norm, then the averages of `g (∑ᵢ x i • w i)` and of `g (∑ᵢ y i • w i)` differ by at
most `(L / m!) ∑ᵢ ‖w i‖ᵐ (𝔼 |x i|ᵐ + 𝔼 |y i|ᵐ)`. -/
theorem norm_integral_comp_sum_smul_sub_integral_comp_sum_smul_le {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {m : ℕ}
    (hμ : ∀ i, Integrable (fun x => |x| ^ m) (μ i)) (hν : ∀ i, Integrable (fun x => |x| ^ m) (ν i))
    (h : ∀ i, ∀ j < m, ∫ x, x ^ j ∂μ i = ∫ x, x ^ j ∂ν i) {g : G → E} (hg : ContDiff ℝ m g) {L : ℝ}
    (hL : ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ L) (w : ι → G) :
    ‖(∫ x, g (∑ i, x i • w i) ∂Measure.pi μ) - ∫ x, g (∑ i, x i • w i) ∂Measure.pi ν‖ ≤
      L / m ! * ∑ i, ‖w i‖ ^ m * ((∫ x, |x| ^ m ∂μ i) + ∫ x, |x| ^ m ∂ν i) := by
  classical
  have e : ∀ (k : ι) (x : ι → ℝ), (fun y => g (∑ i, update x k y i • w i)) =
      fun y => g (∑ i ∈ univ.erase k, x i • w i + y • w k) := fun k x => by
    ext y
    rw [← add_sum_erase _ _ (mem_univ k), update_self, add_comm]
    congr 2
    exact sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  refine (norm_integral_pi_sub_integral_pi_le_of_integral_pow_eq hμ hν h
    (f := fun x => g (∑ i, x i • w i)) (L := fun k => L * ‖w k‖ ^ m) (fun k x => ?_)
    fun k x y => ?_).trans_eq ?_
  · rw [e]; fun_prop
  · rw [e, hg.contDiffAt.iteratedDeriv_comp_add_smul]
    simpa using (iteratedFDeriv ℝ m g _).le_of_opNorm_le (hL _) fun _ => w k
  · rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring

/-- **The central limit theorem for weighted sums of variables with Gaussian moments.** Let `x i` be
independent variables whose moments of order less than `m` are those of the standard Gaussian law.
Then the average of `g (∑ᵢ w i * x i)` differs from the average of `g` against `𝒩(0, ∑ᵢ (w i)²)` by
at most `(L / m!) ∑ᵢ |w i|ᵐ (𝔼 |x i|ᵐ + 𝔼 |ξ|ᵐ)`, where `ξ` is a standard Gaussian variable. -/
theorem norm_integral_comp_sum_mul_sub_integral_gaussianReal_le {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} (hμ : ∀ i, Integrable (fun x => |x| ^ m) (μ i))
    (h : ∀ i, ∀ j < m, ∫ x, x ^ j ∂μ i = ∫ x, x ^ j ∂gaussianReal 0 1) {g : ℝ → E}
    (hg : ContDiff ℝ m g) {L : ℝ} (hL : ∀ x, ‖iteratedDeriv m g x‖ ≤ L) (w : ι → ℝ) :
    ‖(∫ x, g (∑ i, w i * x i) ∂Measure.pi μ) -
        ∫ x, g x ∂gaussianReal 0 (∑ i, w i ^ 2).toNNReal‖ ≤
      L / m ! * ∑ i, |w i| ^ m * ((∫ x, |x| ^ m ∂μ i) + ∫ x, |x| ^ m ∂gaussianReal 0 1) := by
  have hν : Integrable (fun x : ℝ => |x| ^ m) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal m).integrable_norm_pow'
  have hw : (∑ i, w i ^ 2).toNNReal = (w ⬝ᵥ w).toNNReal := by simp [dotProduct, sq]
  rw [hw, ← map_dotProduct_pi_gaussianReal w, integral_map (by fun_prop)
    hg.continuous.aestronglyMeasurable]
  simpa [dotProduct, mul_comm] using norm_integral_comp_sum_smul_sub_integral_comp_sum_smul_le hμ
    (fun _ => hν) h hg (by simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hL) w

/-- **Fast rates in the central limit theorem.** Let `x i` be `n` independent variables with the
same law `μ`, whose moments of order less than `m` are those of the standard Gaussian law. Then the
average of `g ((x 1 + ⋯ + x n) / √n)` differs from the Gaussian average of `g` by at most
`n ^ (1 - m / 2) (L / m!) (𝔼 |x 1|ᵐ + 𝔼 |ξ|ᵐ)`. -/
theorem norm_integral_comp_inv_sqrt_mul_sum_sub_integral_gaussianReal_le [Nonempty ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (hμ : Integrable (fun x => |x| ^ m) μ)
    (h : ∀ j < m, ∫ x, x ^ j ∂μ = ∫ x, x ^ j ∂gaussianReal 0 1) {g : ℝ → E} (hg : ContDiff ℝ m g)
    {L : ℝ} (hL : ∀ x, ‖iteratedDeriv m g x‖ ≤ L) :
    ‖(∫ x, g ((√(Fintype.card ι))⁻¹ * ∑ i, x i) ∂Measure.pi fun _ : ι => μ) -
        ∫ x, g x ∂gaussianReal 0 1‖ ≤
      (Fintype.card ι : ℝ) ^ (1 - m / 2 : ℝ) *
        (L / m ! * ((∫ x, |x| ^ m ∂μ) + ∫ x, |x| ^ m ∂gaussianReal 0 1)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : ∑ _i : ι, ((√(Fintype.card ι))⁻¹ : ℝ) ^ 2 = 1 := by
    simp [hn.le, hn.ne']
  have key := norm_integral_comp_sum_mul_sub_integral_gaussianReal_le (fun _ : ι => hμ)
    (fun _ => h) hg hL fun _ => (√(Fintype.card ι))⁻¹
  simp only [hs, Real.toNNReal_one, ← mul_sum] at key
  refine key.trans_eq ?_
  have hp : (Fintype.card ι : ℝ) * (√(Fintype.card ι))⁻¹ ^ m =
      (Fintype.card ι : ℝ) ^ (1 - m / 2 : ℝ) := by
    simp only [Real.rpow_sub hn, Real.rpow_one, Real.sqrt_eq_rpow, inv_pow,
      ← Real.rpow_mul_natCast hn.le, div_eq_mul_inv]
    congr 3
    ring
  rw [← hp, abs_of_nonneg (by positivity)]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

end ProbabilityTheory
