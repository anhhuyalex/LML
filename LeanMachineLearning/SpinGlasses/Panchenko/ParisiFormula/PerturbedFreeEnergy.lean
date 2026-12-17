/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExp
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpVariance
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbationFamily

/-!
# The free energy of a perturbed Hamiltonian

The Hamiltonian `H` on a finite set is perturbed by the Gaussian series
`g y a = ∑' q, b q y q (c a q ⬝ᵥ ω q)` with unit vectors `c a q` and parameters `|y q| ≤ K`
(`PerturbationFamily.lean`). The variance of `g y a` is at most `K² ∑ b²`. Therefore:

* the perturbation changes the mean free energy by at most `K² ∑ b² / 2`
  (`ProbabilityTheory.integral_log_sum_exp_perturbation_mem_Icc`; Panchenko, Eqs. (3.21), (3.22));
* if `H` is the sum of a Gaussian field with second moments at most `V` and a deterministic
  function, then the mean absolute deviation of the free energy is at most `√(V + K² ∑ b²)`
  (`ProbabilityTheory.integral_abs_log_sum_exp_perturbation_sub_le`). Example 3.1 of the book is the
  case of a deterministic `H`, with `V = 0`, and Example 3.2 is the case of a mixed `p`-spin
  Hamiltonian.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.2.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped Matrix

namespace ProbabilityTheory

variable {α τ Ω₀ : Type*} [Countable τ] {ρ : τ → Type*} [∀ p, Fintype (ρ p)]
  [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {c : α → ∀ p, ρ p → ℝ} {b : τ → ℝ}

/-- The disorder law: independent vectors with i.i.d. standard Gaussian coordinates. -/
local notation "gaussianField" =>
  Measure.infinitePi fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1

omit [Countable τ] in
/-- The variance of the perturbation is at most `K² ∑ b²` for parameters in `[-K, K]`. -/
theorem tsum_smul_dotProduct_self_le (hb : Summable b)
    (hc : ∀ a p, c a p ⬝ᵥ c a p = 1) {y : τ → ℝ} {K : ℝ} (hy : ∀ p, |y p| ≤ K) (a : α) :
    ∑' p, ((b p * y p) • c a p) ⬝ᵥ ((b p * y p) • c a p) ≤ K ^ 2 * ∑' p, b p ^ 2 := by
  have hb2 : Summable fun p => b p ^ 2 := (hb.pow two_pos)
  have e : ∀ p, ((b p * y p) • c a p) ⬝ᵥ ((b p * y p) • c a p) = y p ^ 2 * b p ^ 2 := fun p => by
    rw [smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, smul_eq_mul]
    ring
  have hle : ∀ p, y p ^ 2 * b p ^ 2 ≤ K ^ 2 * b p ^ 2 := fun p =>
    mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hy p)).1 (abs_le.1 (hy p)).2) (sq_nonneg _)
  simp only [e, ← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun p => by positivity) hle (hb2.mul_left _)).tsum_le_tsum hle
    (hb2.mul_left _)

/-- **The perturbation hardly changes the mean free energy** (Panchenko, Eqs. (3.21), (3.22)).  For
parameters in `[-K, K]` the perturbation raises the mean free energy of a random energy `H` by a
number in `[0, K² ∑ b² / 2]`. -/
theorem integral_log_sum_exp_perturbation_mem_Icc [Fintype α] [Nonempty α] [IsProbabilityMeasure P₀]
    {H : Ω₀ → α → ℝ} (hH : ∀ a, AEMeasurable (fun ω => H ω a) P₀)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    {y : τ → ℝ} {K : ℝ} (hy : ∀ p, |y p| ≤ K) :
    Integrable (fun ω : Ω₀ × ∀ p, ρ p → ℝ => Real.log (∑ a, Real.exp
      (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q))) (P₀.prod gaussianField) ∧
    ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, Real.log (∑ a, Real.exp
        (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)) ∂(P₀.prod gaussianField) ∈
      Set.Icc (∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂P₀)
        ((∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂P₀) + K ^ 2 * (∑' p, b p ^ 2) / 2) := by
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc hy
  refine integral_log_sum_exp_prod_add_mem_Icc hH hZ
    (fun a => (hasGaussianLaw_tsum_dotProduct hs).eval a)
    (fun a => integral_tsum_dotProduct_eq_zero (hs a)) fun a => ?_
  simp only [sq (∑' q, _)]
  rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs a) (hs a)]
  exact tsum_smul_dotProduct_self_le hb hc hy a

/-- **The free energy of a perturbed Gaussian Hamiltonian is concentrated** (Panchenko, Examples 3.1
and 3.2).  Let `X` be a Gaussian field on a finite set with second moments at most `V`, let `h` be a
deterministic function, and let the parameters be in `[-K, K]`. Then the free energy `φ` of
`X + h` and the perturbation satisfies `𝔼|φ - 𝔼 φ| ≤ √(V + K² ∑ b²)`. -/
theorem integral_abs_log_sum_exp_perturbation_sub_le [Fintype α] [Nonempty α] {X : Ω₀ → α → ℝ}
    (hX : HasGaussianLaw X P₀) {V : ℝ} (hV : ∀ a, ∫ ω, X ω a ^ 2 ∂P₀ ≤ V) (h : α → ℝ)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    {y : τ → ℝ} {K : ℝ} (hy : ∀ p, |y p| ≤ K) {φ : (Ω₀ × ∀ p, ρ p → ℝ) → ℝ}
    (hφ : ∀ ω, φ ω = Real.log (∑ a, Real.exp
      (X ω.1 a + h a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q))) :
    ∫ ω, |φ ω - ∫ ω', φ ω' ∂(P₀.prod gaussianField)| ∂(P₀.prod gaussianField) ≤
      √(V + K ^ 2 * ∑' p, b p ^ 2) := by
  have := hX.isProbabilityMeasure
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc hy
  let L : (α → ℝ) × (α → ℝ) →L[ℝ] (α → ℝ) := .fst ℝ _ _ + .snd ℝ _ _
  have hg : HasGaussianLaw (fun (ω : Ω₀ × ∀ p, ρ p → ℝ) a =>
      X ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) (P₀.prod gaussianField) :=
    (hX.prodMk_prod (hasGaussianLaw_tsum_dotProduct hs)).map L
  have hXi : ∀ a, MemLp (fun ω => X ω a) 2 P₀ := fun a => (hX.eval a).memLp_two
  have hYi : ∀ a, MemLp (fun ω : ∀ p, ρ p → ℝ => ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω q) 2
      gaussianField := fun a => ((hasGaussianLaw_tsum_dotProduct hs).eval a).memLp_two
  have hv : ∀ a, ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, (X ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) ^ 2
      ∂(P₀.prod gaussianField) ≤ V + K ^ 2 * ∑' p, b p ^ 2 := fun a => by
    rw [integral_sq_add_prod (hXi a) (hYi a) (integral_tsum_dotProduct_eq_zero (hs a))]
    refine add_le_add (hV a) ?_
    simp only [sq (∑' q, _)]
    rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs a) (hs a)]
    exact tsum_smul_dotProduct_self_le hb hc hy a
  have hvar := variance_log_sum_exp_le_of_hasGaussianLaw hg hv h
  have hφ' : φ = fun ω => Real.log (∑ a, Real.exp
      ((X ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) + h a)) := funext fun ω => by
    simp only [hφ, add_right_comm]
  rw [hφ']
  refine (integral_abs_sub_integral_le_sqrt_variance ?_).trans (Real.sqrt_le_sqrt hvar)
  exact hg.memLp_log_sum_exp h

end ProbabilityTheory
