/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbationFamily
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeries
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianSeriesLaw
import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProd

/-!
# The free energy of a perturbed Hamiltonian

The Hamiltonian `H` on a finite set is perturbed by the Gaussian series
`g y a = ∑' q, b q y q (c a q ⬝ᵥ ω q)` with unit vectors `c a q` and parameters `|y q| ≤ K`
(`PerturbationFamily.lean`). The sum of a Gaussian field and the perturbation is a Gaussian field
(`ProbabilityTheory.hasGaussianLaw_add_perturbation`). The variance of `g y a` is at most `K² ∑ b²`.
Therefore:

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

omit [Countable τ] in
/-- The variance of the perturbation is at most `K² ∑ b²` for parameters in `[-K, K]`. -/
theorem tsum_smul_dotProduct_self_le (hb : Summable b)
    (hc : ∀ a p, c a p ⬝ᵥ c a p = 1) {y : τ → ℝ} {K : ℝ} (hy : ∀ p, |y p| ≤ K) (a : α) :
    ∑' p, ((b p * y p) • c a p) ⬝ᵥ ((b p * y p) • c a p) ≤ K ^ 2 * ∑' p, b p ^ 2 := by
  have hb2 : Summable fun p => b p ^ 2 := (hb.pow two_pos)
  have e : ∀ p, ((b p * y p) • c a p) ⬝ᵥ ((b p * y p) • c a p) = y p ^ 2 * b p ^ 2 := fun p => by
    simp only [smul_dotProduct, dotProduct_smul, hc, smul_eq_mul]
    ring
  have hle : ∀ p, y p ^ 2 * b p ^ 2 ≤ K ^ 2 * b p ^ 2 := fun p =>
    mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hy p)).1 (abs_le.1 (hy p)).2) (sq_nonneg _)
  simp only [e, ← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun p => by positivity) hle (hb2.mul_left _)).tsum_le_tsum hle
    (hb2.mul_left _)

/-- **The perturbation is integrable in the parameters and the disorder together**, for any finite
law `μ` of the parameters that is carried by `[-K, K]`. -/
theorem integrable_perturbation_prod {c : ∀ p, ρ p → ℝ} (hc : ∀ p, c p ⬝ᵥ c p = 1)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {μ : Measure (τ → ℝ)} [IsFiniteMeasure μ] {K : ℝ}
    (hμ : ∀ᵐ y ∂μ, ∀ q, |y q| ≤ K) :
    Integrable (fun x : (τ → ℝ) × (∀ p, ρ p → ℝ) =>
      ∑' q, ((b q * x.1 q) • c q) ⬝ᵥ x.2 q) (μ.prod gaussianField[ρ]) := by
  have hm : Measurable fun x : (τ → ℝ) × (∀ p, ρ p → ℝ) =>
      ∑' q, ((b q * x.1 q) • c q) ⬝ᵥ x.2 q :=
    Measurable.tsum_dotProduct (by fun_prop) (by fun_prop)
  have hs : ∀ y : τ → ℝ, (∀ q, |y q| ≤ K) → _ := fun y hy =>
    summable_sqrt_smul_dotProduct (α := Unit) (c := fun _ => c) hb hb0 (fun _ => hc) hy ()
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨hμ.mono fun y hy => integrable_tsum_dotProduct (hs y hy), ?_⟩
  refine .of_bound (C := 1 + K ^ 2 * ∑' p, b p ^ 2)
    (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (hμ.mono fun y hy => ?_)
  have hg := (hasGaussianLaw_tsum_dotProduct (S := Unit) (a := fun _ p => (b p * y p) • c p)
    fun _ => hs y hy).eval ()
  have h2 : Integrable (fun g : ∀ p, ρ p → ℝ => (∑' q, ((b q * y q) • c q) ⬝ᵥ g q) ^ 2)
      gaussianField[ρ] := hg.memLp_two.integrable_sq
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ g, ‖∑' q, ((b q * y q) • c q) ⬝ᵥ g q‖ ∂gaussianField[ρ]
      ≤ ∫ g, (1 + (∑' q, ((b q * y q) • c q) ⬝ᵥ g q) ^ 2) ∂gaussianField[ρ] :=
        integral_mono (integrable_tsum_dotProduct (hs y hy)).norm ((integrable_const _).add h2)
          fun g => by
            rw [Real.norm_eq_abs, ← sq_abs]
            nlinarith [sq_nonneg (|∑' q, ((b q * y q) • c q) ⬝ᵥ g q| - 1)]
    _ = 1 + ∑' p, ((b p * y p) • c p) ⬝ᵥ ((b p * y p) • c p) := by
        rw [integral_add (integrable_const _) h2, integral_const, probReal_univ, one_smul]
        simp only [sq]
        rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs y hy) (hs y hy)]
    _ ≤ 1 + K ^ 2 * ∑' p, b p ^ 2 := by
        gcongr
        exact tsum_smul_dotProduct_self_le (α := Unit) (c := fun _ => c) hb (fun _ => hc) hy ()

/-- **The perturbation is a centered Gaussian field.** If `K a a' ^ m p` is the kernel of the scalar
products of the unit vectors `c a p`, then `∑' q, b q y q (c a q ⬝ᵥ ω q)` is a centered Gaussian
field with the covariance `∑' q, (b q y q)² K a a' ^ m q`. -/
theorem hasGaussianLaw_perturbation_field [Finite α] (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {K : α → α → ℝ} {m : τ → ℕ} (hc : ∀ a a' p, c a p ⬝ᵥ c a' p = K a a' ^ m p)
    (hK : ∀ a, K a a = 1) {y : τ → ℝ} {M : ℝ} (hy : ∀ p, |y p| ≤ M) :
    HasGaussianLaw (fun (ω : ∀ p, ρ p → ℝ) a => ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω q)
      gaussianField[ρ] ∧
    (∀ a, ∫ ω : ∀ p, ρ p → ℝ, ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω q ∂gaussianField[ρ] = 0) ∧
    ∀ a a', ∫ ω : ∀ p, ρ p → ℝ, (∑' q, ((b q * y q) • c a q) ⬝ᵥ ω q) *
        ∑' q, ((b q * y q) • c a' q) ⬝ᵥ ω q ∂gaussianField[ρ] =
      ∑' q, (b q * y q) ^ 2 * K a a' ^ m q := by
  have hs := summable_sqrt_smul_dotProduct hb hb0 (c := c)
    (fun a p => by rw [hc, hK, one_pow]) hy
  refine ⟨hasGaussianLaw_tsum_dotProduct hs, fun a => integral_tsum_dotProduct_eq_zero (hs a),
    fun a a' => ?_⟩
  rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs _) (hs _)]
  simp only [smul_dotProduct, dotProduct_smul, hc, smul_eq_mul, ← mul_assoc, ← sq]

/-- **The perturbed Gaussian field.** Let `X` be a centered Gaussian field on a finite set, and let
`K a a' ^ m p` be the kernel of the scalar products of the unit vectors `c a p`. The sum of `X` and
the independent perturbation `∑' q, b q y q (c a q ⬝ᵥ ω q)` is a centered Gaussian field, and its
covariance is the covariance of `X` plus `∑' q, (b q y q)² K a a' ^ m q`. -/
theorem hasGaussianLaw_add_perturbation [Finite α] {X : α → Ω₀ → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P₀) (h0 : ∀ a, ∫ ω, X a ω ∂P₀ = 0) (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : α → α → ℝ} {m : τ → ℕ}
    (hc : ∀ a a' p, c a p ⬝ᵥ c a' p = K a a' ^ m p) (hK : ∀ a, K a a = 1) {y : τ → ℝ} {M : ℝ}
    (hy : ∀ p, |y p| ≤ M) :
    HasGaussianLaw (fun (ω : Ω₀ × ∀ p, ρ p → ℝ) a =>
      X a ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) (P₀.prod gaussianField[ρ]) ∧
    (∀ a, ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, (X a ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)
      ∂(P₀.prod gaussianField[ρ]) = 0) ∧
    ∀ a a', ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, (X a ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) *
        (X a' ω.1 + ∑' q, ((b q * y q) • c a' q) ⬝ᵥ ω.2 q) ∂(P₀.prod gaussianField[ρ]) =
      ∫ ω, X a ω * X a' ω ∂P₀ + ∑' q, (b q * y q) ^ 2 * K a a' ^ m q := by
  have := Fintype.ofFinite α
  obtain ⟨g1, g2, g3⟩ := hasGaussianLaw_perturbation_field hb hb0 hc hK hy
  obtain ⟨h1, h2, h3⟩ := hX.add_prod_of_centered g1 h0 g2 (κ := α) id id
  exact ⟨h1, h2, fun a a' => (h3 a a').trans (congrArg _ (g3 a a'))⟩

/-- **The perturbation hardly changes the mean free energy** (Panchenko, Eqs. (3.21), (3.22)).  For
parameters in `[-K, K]` the perturbation raises the mean free energy of a random energy `H` by a
number in `[0, K² ∑ b² / 2]`. -/
theorem integral_log_sum_exp_perturbation_mem_Icc [Fintype α] [Nonempty α] [IsProbabilityMeasure P₀]
    {H : Ω₀ → α → ℝ} (hH : ∀ a, AEMeasurable (fun ω => H ω a) P₀)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    {y : τ → ℝ} {K : ℝ} (hy : ∀ p, |y p| ≤ K) :
    Integrable (fun ω : Ω₀ × ∀ p, ρ p → ℝ => Real.log (∑ a, Real.exp
      (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q))) (P₀.prod gaussianField[ρ]) ∧
    ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, Real.log (∑ a, Real.exp
        (H ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)) ∂(P₀.prod gaussianField[ρ]) ∈
      Set.Icc (∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂P₀)
        ((∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂P₀) + K ^ 2 * (∑' p, b p ^ 2) / 2) := by
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc hy
  have h := integral_log_sum_exp_prod_add_mem_Icc hH hZ
    (fun a => (hasGaussianLaw_tsum_dotProduct hs).eval a)
    (fun a => integral_tsum_dotProduct_eq_zero (hs a)) fun a => by
      simp only [sq (∑' q, _)]
      rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs a) (hs a)]
      exact tsum_smul_dotProduct_self_le hb hc hy a
  exact h

/-- **The perturbation hardly changes the mean free energy**, for a disorder space `Ω` with a
measure-preserving map `Y` to the product of the disorder of `H` and the disorder of the
perturbation. This form applies when the two independent parts are stored in another order. -/
theorem integral_log_sum_exp_perturbation_mem_Icc_of_measurePreserving [Fintype α] [Nonempty α]
    [IsProbabilityMeasure P₀] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → Ω₀ × ∀ p, ρ p → ℝ} (hY : MeasurePreserving Y P (P₀.prod gaussianField[ρ]))
    {H : Ω₀ → α → ℝ} (hH : ∀ a, Measurable fun ω => H ω a)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H (Y ω).1 a))) P)
    (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) (hc : ∀ a p, c a p ⬝ᵥ c a p = 1)
    {y : τ → ℝ} {K : ℝ} (hy : ∀ p, |y p| ≤ K) :
    ∫ ω, Real.log (∑ a, Real.exp
        (H (Y ω).1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ (Y ω).2 q)) ∂P ∈
      Set.Icc (∫ ω, Real.log (∑ a, Real.exp (H (Y ω).1 a)) ∂P)
        ((∫ ω, Real.log (∑ a, Real.exp (H (Y ω).1 a)) ∂P) + K ^ 2 * (∑' p, b p ^ 2) / 2) := by
  have hfst : MeasurePreserving (fun ω => (Y ω).1) P P₀ := measurePreserving_fst.comp hY
  have hm : AEStronglyMeasurable (fun ω => Real.log (∑ a, Real.exp (H ω a))) P₀ :=
    (by fun_prop : Measurable _).aestronglyMeasurable
  have hZ₀ := (hfst.integrable_comp hm).1 hZ
  obtain ⟨h1, h2⟩ := integral_log_sum_exp_perturbation_mem_Icc
    (fun a => (hH a).aemeasurable) hZ₀ hb hb0 hc hy
  rwa [← hY.integral_comp_of_aestronglyMeasurable h1.1,
    ← hfst.integral_comp_of_aestronglyMeasurable hm] at h2

/-- **A perturbation with random parameters hardly changes the mean free energy.**  This is
`integral_log_sum_exp_perturbation_mem_Icc` after averaging over parameters with a law `μ` that is
carried by `[-K, K]`. The mean free energy is an integrable function of the parameters. -/
theorem integral_integral_log_sum_exp_perturbation_mem_Icc [Fintype α] [Nonempty α]
    [IsProbabilityMeasure P₀] (hc : ∀ a p, c a p ⬝ᵥ c a p = 1) (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {μ : Measure (τ → ℝ)} [IsProbabilityMeasure μ] {K : ℝ}
    (hμ : ∀ᵐ y ∂μ, ∀ q, |y q| ≤ K) {W : α → Ω₀ → ℝ} (hW : ∀ a, Integrable (W a) P₀) :
    Integrable (fun y => ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, Real.log (∑ a, Real.exp
      (W a ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)) ∂(P₀.prod gaussianField[ρ])) μ ∧
    ∫ y, ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, Real.log (∑ a, Real.exp
        (W a ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)) ∂(P₀.prod gaussianField[ρ]) ∂μ ∈
      Set.Icc (∫ ω, Real.log (∑ a, Real.exp (W a ω)) ∂P₀)
        ((∫ ω, Real.log (∑ a, Real.exp (W a ω)) ∂P₀) + K ^ 2 * (∑' p, b p ^ 2) / 2) ∧
    ∫ x, Real.log (∑ a, Real.exp (W a x.2 + ∑' q, ((b q * x.1.1 q) • c a q) ⬝ᵥ x.1.2 q))
        ∂((μ.prod gaussianField[ρ]).prod P₀) = ∫ y, ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, Real.log (∑ a, Real.exp
        (W a ω.1 + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q)) ∂(P₀.prod gaussianField[ρ]) ∂μ := by
  obtain ⟨h1, h2⟩ := (integrable_log_sum_exp (μ := (μ.prod gaussianField[ρ]).prod P₀)
    (H := fun x a => W a x.2 + ∑' q, ((b q * x.1.1 q) • c a q) ⬝ᵥ x.1.2 q)
    fun a => ((hW a).comp_snd _).add
      ((integrable_perturbation_prod (hc a) hb hb0 hμ).comp_fst P₀)).integral_prod_prod_swap
  have h3 := hμ.mono fun y hy => (integral_log_sum_exp_perturbation_mem_Icc
    (H := fun ω a => W a ω) (fun a => (hW a).aemeasurable) (integrable_log_sum_exp hW) hb hb0 hc
      hy).2
  refine ⟨h1, ⟨?_, ?_⟩, h2⟩
  · simpa using integral_mono_ae (integrable_const _) h1 (h3.mono fun _ h => h.1)
  · simpa using integral_mono_ae h1 (integrable_const _) (h3.mono fun _ h => h.2)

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
    ∫ ω, |φ ω - ∫ ω', φ ω' ∂(P₀.prod gaussianField[ρ])| ∂(P₀.prod gaussianField[ρ]) ≤
      √(V + K ^ 2 * ∑' p, b p ^ 2) := by
  have := hX.isProbabilityMeasure
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc hy
  have hg : HasGaussianLaw (fun (ω : Ω₀ × ∀ p, ρ p → ℝ) a =>
      X ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) (P₀.prod gaussianField[ρ]) :=
    hX.add_prod (hasGaussianLaw_tsum_dotProduct hs) id id
  have hXi : ∀ a, MemLp (fun ω => X ω a) 2 P₀ := fun a => (hX.eval a).memLp_two
  have hYi : ∀ a, MemLp (fun ω : ∀ p, ρ p → ℝ => ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω q) 2
      gaussianField[ρ] := fun a => ((hasGaussianLaw_tsum_dotProduct hs).eval a).memLp_two
  have hv : ∀ a, ∫ ω : Ω₀ × ∀ p, ρ p → ℝ, (X ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) ^ 2
      ∂(P₀.prod gaussianField[ρ]) ≤ V + K ^ 2 * ∑' p, b p ^ 2 := fun a => by
    rw [integral_sq_add_prod (hXi a) (hYi a) (integral_tsum_dotProduct_eq_zero (hs a))]
    refine add_le_add (hV a) ?_
    simp only [sq (∑' q, _)]
    rw [integral_tsum_dotProduct_mul_tsum_dotProduct (hs a) (hs a)]
    exact tsum_smul_dotProduct_self_le hb hc hy a
  have hφ' : φ = fun ω => Real.log (∑ a, Real.exp
      ((X ω.1 a + ∑' q, ((b q * y q) • c a q) ⬝ᵥ ω.2 q) + h a)) := funext fun ω => by
    simp only [hφ, add_right_comm]
  rw [hφ']
  exact integral_abs_log_sum_exp_sub_le_sqrt_of_hasGaussianLaw hg hv h

end ProbabilityTheory
