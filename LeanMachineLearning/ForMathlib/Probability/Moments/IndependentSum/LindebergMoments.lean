/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultivariateTaylor
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeparateGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.SeparatelyContinuous
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiReplacement
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import Mathlib.Probability.Moments.Variance

/-!
# The Lindeberg replacement method with any number of moments

Let `f` be a function of independent random vectors which has `m` derivatives in each vector. If
each vector is replaced by another one, then the average of `f` changes by at most the difference of
the moments of order less than `m`, weighted by the derivatives of `f` at `0`, plus a term with the
moments of order `m`. If the moments of order less than `m` are the same, only the last term
remains. The case `m = 3` with equal moments is in
`LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement`.

For real variables, only the pure partial derivatives of order `m` have to be bounded: this already
gives that `f` is integrable, because such a function has polynomial growth in each coordinate.

## Main results

* `ProbabilityTheory.norm_integral_sub_integral_le_of_norm_iteratedFDeriv_le`: the comparison of two
  laws on a normed space.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_norm_iteratedFDeriv_le`: the replacement
  theorem for independent random vectors.
* `ProbabilityTheory.integrable_pi_of_norm_iteratedDeriv_le`: a function on `ℝ ^ ι` with bounded
  pure partial derivatives of order `m` is integrable against products of laws with `m` moments.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_norm_iteratedDeriv_le`: the replacement
  theorem for independent real variables, whose moments need not be equal.
* `ProbabilityTheory.norm_integral_pi_sub_integral_pi_le_of_integral_pow_eq`: the same for variables
  with the same moments of order less than `m`.

## References

* [R. van Handel, *Probability in High Dimension*, version of December 2016, Problems 9.1 and 9.2].
* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
-/

public section

open MeasureTheory Function Finset
open scoped Nat

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section OneBlock

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [OpensMeasurableSpace F] [SecondCountableTopology F]

/-- A homogeneous polynomial of degree `j` is integrable if the norm has a moment of order
`m ≥ j`. -/
theorem integrable_continuousMultilinearMap_apply_const {μ : Measure F} [IsFiniteMeasure μ]
    {j m : ℕ} (hjm : j ≤ m) (hμ : Integrable (fun x => ‖x‖ ^ m) μ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => F) E) :
    Integrable (fun x => A fun _ => x) μ := by
  have hc : Continuous fun x : F => A fun _ => x := by fun_prop
  have hj : Integrable (fun x : F => ‖x‖ ^ j) μ :=
    integrable_norm_pow_of_le (f := fun x => x) aestronglyMeasurable_id hjm hμ
  exact (hj.const_mul ‖A‖).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using A.le_opNorm fun _ => x)

/-- **Comparison of two laws through a polynomial of degree less than `m`.** If `g` is equal to the
polynomial `x ↦ ∑_{j < m} p j (x, …, x)` up to the error `C ‖x‖ ^ m`, then the averages of `g`
against `μ` and `ν` differ by at most the sum of the differences for the terms of the polynomial,
plus `C` times the sum of the moments of order `m`. -/
theorem norm_integral_sub_integral_le_of_norm_sub_partialSum_le {μ ν : Measure F}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {m : ℕ} (hμ : Integrable (fun x => ‖x‖ ^ m) μ)
    (hν : Integrable (fun x => ‖x‖ ^ m) ν) {g : F → E} (hgμ : Integrable g μ)
    (hgν : Integrable g ν) {p : FormalMultilinearSeries ℝ F E} {C : ℝ}
    (hg : ∀ x, ‖g x - p.partialSum m x‖ ≤ C * ‖x‖ ^ m) :
    ‖(∫ x, g x ∂μ) - ∫ x, g x ∂ν‖ ≤
      (∑ j ∈ range m, ‖(∫ x, p j (fun _ => x) ∂μ) - ∫ x, p j (fun _ => x) ∂ν‖) +
        C * ((∫ x, ‖x‖ ^ m ∂μ) + ∫ x, ‖x‖ ^ m ∂ν) := by
  have hi : ∀ (ρ : Measure F) [IsFiniteMeasure ρ], Integrable (fun x => ‖x‖ ^ m) ρ →
      ∀ j ∈ range m, Integrable (fun x => p j fun _ => x) ρ := fun ρ _ hρ j hj =>
    integrable_continuousMultilinearMap_apply_const (mem_range.1 hj).le hρ (p j)
  refine (norm_integral_sub_integral_le_add_of_norm_sub_le (hμ.const_mul C) (hν.const_mul C)
    (integrable_finsetSum _ (hi μ hμ)) (integrable_finsetSum _ (hi ν hν)) hgμ hgν hg).trans ?_
  rw [integral_finsetSum _ (hi μ hμ), integral_finsetSum _ (hi ν hν), ← sum_sub_distrib]
  simp only [integral_const_mul, ← mul_add]
  exact add_le_add_left (norm_sum_le _ _) _

/-- **Comparison of two laws with a smooth function.** If the derivative of order `m` of `g` is at
most `L` in norm, then the averages of `g` against `μ` and `ν` differ by at most
`∑_{j < m} (1 / j!) ‖∫ g⁽ʲ⁾(0)(x, …, x) dμ - ∫ g⁽ʲ⁾(0)(x, …, x) dν‖` plus `L / m!` times the sum of
the moments of order `m`. -/
theorem norm_integral_sub_integral_le_of_norm_iteratedFDeriv_le {μ ν : Measure F}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {m : ℕ} (hμ : Integrable (fun x => ‖x‖ ^ m) μ)
    (hν : Integrable (fun x => ‖x‖ ^ m) ν) {g : F → E} (hg : ContDiff ℝ m g) {L : ℝ}
    (hL : ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ L) :
    ‖(∫ x, g x ∂μ) - ∫ x, g x ∂ν‖ ≤
      (∑ j ∈ range m, (j ! : ℝ)⁻¹ * ‖(∫ x, iteratedFDeriv ℝ j g 0 (fun _ => x) ∂μ) -
        ∫ x, iteratedFDeriv ℝ j g 0 (fun _ => x) ∂ν‖) +
        L / m ! * ((∫ x, ‖x‖ ^ m ∂μ) + ∫ x, ‖x‖ ^ m ∂ν) := by
  let p : FormalMultilinearSeries ℝ F E := fun j => (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j g 0
  have hp : ∀ x, ‖g x - p.partialSum m x‖ ≤ L / m ! * ‖x‖ ^ m := fun x => by
    simpa [p, FormalMultilinearSeries.partialSum] using
      hg.norm_sub_sum_iteratedFDeriv_le 0 x fun t _ => hL _
  have hi : ∀ (ρ : Measure F) [IsFiniteMeasure ρ], Integrable (fun x => ‖x‖ ^ m) ρ →
      Integrable g ρ := fun ρ _ hρ => by
    have hP : Integrable (p.partialSum m) ρ := integrable_finsetSum _ fun j hj =>
      integrable_continuousMultilinearMap_apply_const (mem_range.1 hj).le hρ (p j)
    have := ((hρ.const_mul (L / m !)).mono'
      (hg.continuous.aestronglyMeasurable.sub hP.aestronglyMeasurable) (ae_of_all _ hp)).add hP
    simpa using this
  refine (norm_integral_sub_integral_le_of_norm_sub_partialSum_le hμ hν (hi μ hμ) (hi ν hν)
    hp).trans_eq ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [p, smul_apply, integral_smul]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

end OneBlock

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Lindeberg replacement theorem of order `m`.** Let `x` and `y` be two families of
independent random vectors, such that `x k` and `y k` have values in the normed space `F k` and
moments of order `m`. Let `f` be `m` times continuously differentiable in each block, with a
derivative of order `m` at most `L k` in the block `k`. If the averages of the derivative of order
`j < m` at `0` in the block `k`, applied to `(x k, …, x k)` and to `(y k, …, y k)`, differ by at
most `D k j`, then
`‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ (∑_{j < m} D k j / j! + (L k / m!) (𝔼 ‖x k‖ᵐ + 𝔼 ‖y k‖ᵐ))`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_norm_iteratedFDeriv_le {F : ι → Type*}
    [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)] [∀ k, MeasurableSpace (F k)]
    [∀ k, BorelSpace (F k)] [∀ k, SecondCountableTopology (F k)] {μ ν : ∀ k, Measure (F k)}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {m : ℕ}
    (hμ : ∀ k, Integrable (fun x => ‖x‖ ^ m) (μ k)) (hν : ∀ k, Integrable (fun x => ‖x‖ ^ m) (ν k))
    {f : (∀ k, F k) → E} (hfi : ∀ s : Finset ι, Integrable f (Measure.pi (s.piecewise μ ν)))
    (hf : ∀ k x, ContDiff ℝ m fun y => f (update x k y)) {L : ι → ℝ}
    (hL : ∀ k x y, ‖iteratedFDeriv ℝ m (fun y => f (update x k y)) y‖ ≤ L k) {D : ι → ℕ → ℝ}
    (hD : ∀ k x, ∀ j < m,
      ‖(∫ y, iteratedFDeriv ℝ j (fun y => f (update x k y)) 0 (fun _ => y) ∂μ k) -
        ∫ y, iteratedFDeriv ℝ j (fun y => f (update x k y)) 0 (fun _ => y) ∂ν k‖ ≤ D k j) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, ((∑ j ∈ range m, (j ! : ℝ)⁻¹ * D k j) +
        L k / m ! * ((∫ x, ‖x‖ ^ m ∂μ k) + ∫ x, ‖x‖ ^ m ∂ν k)) := by
  have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν)
  refine norm_integral_pi_sub_integral_pi_le_sum (B := fun k _ =>
    (∑ j ∈ range m, (j ! : ℝ)⁻¹ * D k j) +
      L k / m ! * ((∫ x, ‖x‖ ^ m ∂μ k) + ∫ x, ‖x‖ ^ m ∂ν k)) hfi
    (fun _ _ => integrable_const _) (fun _ _ => by simp) fun k x _ _ => ?_
  refine (norm_integral_sub_integral_le_of_norm_iteratedFDeriv_le (hμ k) (hν k) (hf k x)
    (hL k x)).trans (add_le_add_left (sum_le_sum fun j hj => ?_) _)
  exact mul_le_mul_of_nonneg_left (hD k x j (mem_range.1 hj)) (by positivity)

/-- **Integrability from the pure partial derivatives of order `m`.** Let `f` be a function on
`ℝ ^ ι` whose pure partial derivatives of order `m` exist, are continuous in their own coordinate
and are bounded. Then `f` is integrable against every product of finite measures with moments of
order `m`. -/
theorem integrable_pi_of_norm_iteratedDeriv_le {μ : ι → Measure ℝ} [∀ k, IsFiniteMeasure (μ k)]
    {m : ℕ} (hμ : ∀ k, Integrable (fun x => |x| ^ m) (μ k)) {f : (ι → ℝ) → E} {L : ι → ℝ}
    (hf : ∀ k x, ContDiff ℝ m fun y => f (update x k y))
    (hL : ∀ k x y, ‖iteratedDeriv m (fun y => f (update x k y)) y‖ ≤ L k) :
    Integrable f (Measure.pi μ) := by
  obtain ⟨C, -, hC⟩ := exists_forall_norm_le_mul_prod_one_add_abs_pow hf hL
  have h1 : ∀ k, Integrable (fun x : ℝ => (1 + |x|) ^ m) (μ k) := fun k => by
    refine (((integrable_const 1).add (hμ k)).const_mul (2 ^ (m - 1))).mono' (by fun_prop)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simpa using add_pow_le zero_le_one (abs_nonneg x) m
  exact ((Integrable.fintype_prod_dep h1).const_mul C).mono'
    (stronglyMeasurable_of_forall_continuous_update
      fun k x => (hf k x).continuous).aestronglyMeasurable (ae_of_all _ hC)

/-- **The Lindeberg replacement theorem for real variables whose moments need not be equal.** Let
`x` and `y` be two families of independent real variables with moments of order `m`. Let the pure
partial derivatives of order `m` of `f` be bounded by `L k`. For each `j < m`, suppose that the
moments of order `j` of `x k` and `y k` are equal, or that the pure partial derivative of order `j`
is at most `M k j` where the coordinate `k` is `0`. Then
`‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ (∑_{j < m} (M k j / j!) |𝔼 (x k)ʲ - 𝔼 (y k)ʲ| +
  (L k / m!) (𝔼 |x k|ᵐ + 𝔼 |y k|ᵐ))`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_norm_iteratedDeriv_le {μ ν : ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {m : ℕ}
    (hμ : ∀ k, Integrable (fun x => |x| ^ m) (μ k)) (hν : ∀ k, Integrable (fun x => |x| ^ m) (ν k))
    {f : (ι → ℝ) → E} (hf : ∀ k x, ContDiff ℝ m fun y => f (update x k y)) {L : ι → ℝ}
    (hL : ∀ k x y, ‖iteratedDeriv m (fun y => f (update x k y)) y‖ ≤ L k) {M : ι → ℕ → ℝ}
    (hM : ∀ k, ∀ j < m, (∫ x, x ^ j ∂μ k) = ∫ x, x ^ j ∂ν k ∨
      ∀ x, ‖iteratedDeriv j (fun y => f (update x k y)) 0‖ ≤ M k j) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, ((∑ j ∈ range m, M k j / j ! * |(∫ x, x ^ j ∂μ k) - ∫ x, x ^ j ∂ν k|) +
        L k / m ! * ((∫ x, |x| ^ m ∂μ k) + ∫ x, |x| ^ m ∂ν k)) := by
  have := isProbabilityMeasure_piecewise (μ := μ) (ν := ν)
  refine (norm_integral_pi_sub_integral_pi_le_of_norm_iteratedFDeriv_le
    (L := L) (D := fun k j => M k j * |(∫ x, x ^ j ∂μ k) - ∫ x, x ^ j ∂ν k|) hμ hν (fun s => ?_) hf
    (fun k x y => ?_) fun k x j hj => ?_).trans_eq ?_
  · refine integrable_pi_of_norm_iteratedDeriv_le (fun k => ?_) hf hL
    by_cases hk : k ∈ s
    · simpa [hk] using hμ k
    · simpa [hk] using hν k
  · simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hL k x y
  · simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, prod_const, card_univ,
      Fintype.card_fin]
    by_cases hE : CompleteSpace E
    · rw [integral_smul_const, integral_smul_const, ← sub_smul, norm_smul]
      rw [Real.norm_eq_abs, mul_comm]
      obtain h | h := hM k j hj
      · simp [h]
      · exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
    · simp only [integral_of_not_completeSpace hE, sub_zero, norm_zero]
      obtain h | h := hM k j hj
      · simp [h]
      · exact mul_nonneg ((norm_nonneg _).trans (h x)) (abs_nonneg _)
  · simp only [Real.norm_eq_abs]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    exact sum_congr rfl fun j _ => by ring

/-- **The Lindeberg replacement theorem for real variables with the same moments of order less than
`m`.** Only the pure partial derivatives of order `m` enter:
`‖𝔼 f(x) - 𝔼 f(y)‖ ≤ ∑ₖ (L k / m!) (𝔼 |x k|ᵐ + 𝔼 |y k|ᵐ)`. -/
theorem norm_integral_pi_sub_integral_pi_le_of_integral_pow_eq {μ ν : ι → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)] {m : ℕ}
    (hμ : ∀ k, Integrable (fun x => |x| ^ m) (μ k)) (hν : ∀ k, Integrable (fun x => |x| ^ m) (ν k))
    (h : ∀ k, ∀ j < m, ∫ x, x ^ j ∂μ k = ∫ x, x ^ j ∂ν k) {f : (ι → ℝ) → E}
    (hf : ∀ k x, ContDiff ℝ m fun y => f (update x k y)) {L : ι → ℝ}
    (hL : ∀ k x y, ‖iteratedDeriv m (fun y => f (update x k y)) y‖ ≤ L k) :
    ‖(∫ x, f x ∂Measure.pi μ) - ∫ x, f x ∂Measure.pi ν‖ ≤
      ∑ k, L k / m ! * ((∫ x, |x| ^ m ∂μ k) + ∫ x, |x| ^ m ∂ν k) := by
  simpa using norm_integral_pi_sub_integral_pi_le_of_norm_iteratedDeriv_le (M := fun _ _ => 0)
    hμ hν hf hL fun k j hj => Or.inl (h k j hj)

end Product

end ProbabilityTheory
