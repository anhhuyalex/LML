/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogTsum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.WeightedExpTsum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The enriched model without patterns

At `t = 0` and without the perturbation, the enriched model consists of `N` independent Ising spins
in the hierarchical Gaussian field. With the full cascade, its mean log-partition function is
`N ℓ(h)` (Eq. (5.4) of the paper, `CascadeStepPath.lean`). This file bounds the finite-leaf model by
the model with the full cascade.

The finite-leaf model uses a Gaussian field that is defined only for the leaves in `L`. The first
step replaces it by the field on the whole tree, which has the same covariance. The partial sum over
`L` is then at most the series over all leaves, and the normalization of the truncated weights gives
the penalty `-log ∑_{β ∈ L} v_β`.

## Main declarations

* `SpinGlasses.enrichedMeanLogPartition_zero_t_zero_u_eq`: the model for fixed weights.
* `SpinGlasses.integral_hierarchicalField_eq_siteField`: the change of the Gaussian field.
* `SpinGlasses.enrichedMeanLogPartition_zero_t_zero_u_le_siteField`: the bound by the full cascade
  for fixed weights.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp`: the bound for the mean
  over the cascade, if the weights of the spin configurations are at most those of independent spins
  in an external field.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_t_zero_u_le`: the bound for all probability
  weights of the spin configurations.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- The law of the site field: a standard Gaussian vector in `ℝ^N` at the root and an independent
one at every vertex of the infinite tree. -/
scoped notation "siteFieldLaw[" N "]" =>
  (Measure.prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    labelLaw(fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1))

/-- The Gaussian field `z(α) · σ` on the whole tree for the field path `h`, at the spin
configuration `σ` and the leaf `α`. -/
local notation "siteField[" h ", " σ ", " α ", " z "]" =>
  ((√(extendFieldPath h 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ Prod.fst z +
    ∑ i : Fin _, (√(extendFieldPath h (i + 2) - extendFieldPath h (i + 1)) •
      fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ leafLabel (Prod.snd z) α i)

/-- **The mean log-partition function at `t = 0` without perturbation** is the one of independent
spins in the hierarchical field. -/
theorem enrichedMeanLogPartition_zero_t_zero_u_eq {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L]
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (w : (Fin N → ℤˣ) × L → ℝ) (b : ℕ × ℕ → ℝ)
    (h : Fin (r + 1) → ℝ) :
    enrichedMeanLogPartition (N := N) ρ f w b 0 h 0 =
      (∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + Real.log (w x)))
        ∂fieldLaw[N, L]) - N * (h (Fin.last r) / 2) := by
  have hpt : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳),
      enrichedLogPartition f w h b 0 0 ω =
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (hierarchicalFieldVec h x ⬝ᵥ ω.1.1 +
          Real.log (w x))) - N * (h (Fin.last r) / 2) := fun ω => by
    simp only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero,
      enrichedBaseEnergy, Pi.zero_apply, mul_zero, zero_smul, zero_dotProduct, tsum_zero]
    rw [sub_eq_add_neg, ← Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
    exact congrArg Real.log (Finset.sum_congr rfl fun x _ => congrArg Real.exp (by ring))
  have hint := ((hasGaussianLaw_dotProduct_family (hierarchicalFieldVec (L := L) (N := N) h)
    ).memLp_log_sum_exp fun x => Real.log (w x)).integrable one_le_two
  have hmp := (measurePreserving_fst (μ := fieldLaw[N, L]) (ν := perturbLaw[N, L])).comp
    (measurePreserving_fst (ν := patternSeqLaw[ρ]))
  simp only [enrichedMeanLogPartition, mul_zero, Real.toNNReal_zero,
    TauCeti.Probability.poissonMeasure_zero, integral_dirac, hpt]
  refine (hmp.integral_comp_of_aestronglyMeasurable
    (hint.sub (integrable_const _)).aestronglyMeasurable).trans ?_
  rw [integral_sub' hint (integrable_const _), integral_const, probReal_univ, one_smul]

/-- The site field on the whole tree is a Gaussian process. -/
theorem isGaussianProcess_siteField_extendFieldPath (h : Fin (r + 1) → ℝ) :
    IsGaussianProcess (fun (x : (Fin N → ℤˣ) × (Fin r → ℕ)) z => siteField[h, x.1, x.2, z])
      siteFieldLaw[N] := by
  simpa only [id_eq, zero_add] using isGaussianProcess_siteField (r := r)
    (q := fun i => extendFieldPath h (i + 1)) (ψ := id)
    fun (σ : Fin N → ℤˣ) (i : Fin N) => ((σ i : ℤ) : ℝ)

/-- **The covariance of the site field** is `(σ · σ') h(α ∧ α')`. -/
theorem integral_siteField_extendFieldPath_mul {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h) (σ σ' : Fin N → ℤˣ) (α α' : Fin r → ℕ) :
    ∫ z, siteField[h, σ, α, z] * siteField[h, σ', α', z] ∂siteFieldLaw[N] =
      ((fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ fun i => ((σ' i : ℤ) : ℝ)) *
        h (Fin.prefixOverlap α α') := by
  have h1 : 0 ≤ extendFieldPath h (0 + 1) := h0.trans_eq (extendFieldPath_succ h 0).symm
  have hsf := integral_siteField_mul (r := r) (q := fun i => extendFieldPath h (i + 1)) (ψ := id)
    h1 (fun p hp => extendFieldPath_le_succ h0 hm hp) (fun i => ((σ i : ℤ) : ℝ))
    (fun i => ((σ' i : ℤ) : ℝ)) α α'
  simp only [id_eq, zero_add] at hsf
  exact hsf.trans (congrArg _ (extendFieldPath_succ h _))

/-- **The Gaussian field of the finite-leaf model can be replaced by the field on the whole tree**:
the two fields have the same covariance on the leaves in `L`. The energy may contain any other terms
`c`. -/
theorem integral_hierarchicalField_eq_siteField {L : Finset (Fin r → ℕ)} [Nonempty L]
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) (c : (Fin N → ℤˣ) × L → ℝ) :
    ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + c x))
      ∂fieldLaw[N, L] =
    ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (((√(extendFieldPath h 1) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(extendFieldPath h (i + 2) - extendFieldPath h (i + 1)) •
            fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
            leafLabel z.2 x.2.val i) + c x)) ∂siteFieldLaw[N] := by
  have hY := ((isGaussianProcess_siteField_extendFieldPath (N := N) h).comp_right
    fun x : (Fin N → ℤˣ) × L => (x.1, x.2.val)).hasGaussianLaw_pi
  refine (sub_eq_zero.1 (abs_nonpos_iff.1 (abs_integral_log_sum_exp_sub_le_of_covariance
    (hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)) hY
    (fun x => integral_dotProduct_pi_gaussianReal _) (fun x => ?_) (fun x y => ?_)
    c))).symm
  · dsimp only [Function.comp_def]
    simpa only [id_eq, zero_add] using integral_siteField (r := r)
      (q := fun i => extendFieldPath h (i + 1)) (ψ := id) (fun i => ((x.1 i : ℤ) : ℝ)) x.2.val
  · rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal, dotProduct_hierarchicalFieldVec h0 hm]
    refine (abs_nonpos_iff.2 (sub_eq_zero.2 ?_))
    exact integral_siteField_extendFieldPath_mul h0 hm x.1 y.1 x.2.val y.2.val

/-- The partition function with the normalized truncated weights is the partial sum over `L` with
the weights of the full cascade, divided by the total weight of `L`. -/
private theorem log_sum_exp_add_log_truncatedCascadeWeight {S : Type*} [Fintype S] [Nonempty S]
    {L : Finset (Fin r → ℕ)} (hL : L.Nonempty) {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α)) (G : S → (Fin r → ℕ) → ℝ) :
    Real.log (∑ x : S × L, Real.exp (G x.1 x.2.val + Real.log (truncatedCascadeWeight L u x.2))) =
      Real.log (∑ α ∈ L, cascadeWeight(r, u; α) * ∑ σ, Real.exp (G σ α)) -
        Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) := by
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β) := Finset.sum_pos (fun β _ => hpos β) hL
  have : Nonempty L := hL.coe_sort
  rw [← Real.log_div (Finset.sum_pos (fun α _ => mul_pos (hpos α) (by positivity)) hL).ne' hS.ne',
    Finset.sum_div, ← Finset.sum_coe_sort L, Fintype.sum_prod_type_right]
  refine congrArg Real.log (Finset.sum_congr rfl fun α _ => ?_)
  simp only [Real.exp_add, Real.exp_log (truncatedCascadeWeight_pos hpos α), ← Finset.sum_mul]
  rw [truncatedCascadeWeight_of_pos hS]
  ring

/-- **Spin weights that are bounded by those of independent spins.** If
`m₀ σ ≤ exp (c + ∑ i, e i * σ i)`, then the partition function with the weights `m₀` in any energy
is at most `exp c` times the one of the spins with the external field `e`. -/
private theorem log_sum_exp_add_log_configWeight_le {L : Finset (Fin r → ℕ)} [Nonempty L]
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α))
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ σ, 0 < m₀ σ) {c : ℝ} {e : Fin N → ℝ}
    (hle : ∀ σ, m₀ σ ≤ Real.exp (c + ∑ i, e i * ((σ i : ℤ) : ℝ))) (G : (Fin N → ℤˣ) × L → ℝ) :
    Real.log (∑ x, Real.exp (G x + Real.log (configWeight[m₀, L, u] x))) ≤
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (G x + (∑ i, e i * ((x.1 i : ℤ) : ℝ) +
        Real.log (truncatedCascadeWeight L u x.2)))) + c := by
  rw [← Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
  refine Finset.log_sum_exp_mono fun x _ => ?_
  have h1 := (Real.log_le_iff_le_exp (hm₀ x.1)).2 (hle x.1)
  rw [Real.log_mul (hm₀ _).ne' (truncatedCascadeWeight_pos hpos _).ne']
  linarith

/-- **Pointwise in the cascade `u`, the model with the leaf set `L` at `t = 0` without perturbation
is at most the model with the full cascade.** The weights of the spin configurations satisfy
`m₀ σ ≤ exp (c + ∑ i, e i * σ i)`, the full model has the external field `e`, and the bound contains
the term `-log ∑_{β ∈ L} cascadeWeight(r, u; β)`. -/
theorem enrichedMeanLogPartition_zero_t_zero_u_le_siteField {L : Finset (Fin r → ℕ)} [Nonempty L]
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (b : ℕ × ℕ → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u; α)) 1) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : ∀ σ, 0 < m₀ σ) {c : ℝ} {e : Fin N → ℝ}
    (hle : ∀ σ, m₀ σ ≤ Real.exp (c + ∑ i, e i * ((σ i : ℤ) : ℝ))) :
    enrichedMeanLogPartition (N := N) ρ f configWeight[m₀, L, u] b 0 h 0 ≤
      (∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
          ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(extendFieldPath h 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(extendFieldPath h (i + 2) - extendFieldPath h (i + 1)) •
                fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i + ∑ i, e i * ((σ i : ℤ) : ℝ))) ∂siteFieldLaw[N]) + c -
        N * (h (Fin.last r) / 2) - Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) := by
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  let E : (Fin N → ℤˣ) → ℝ := fun σ => ∑ i, e i * ((σ i : ℤ) : ℝ)
  have hgauss := fun (α : Fin r → ℕ) (σ : Fin N → ℤˣ) =>
    (isGaussianProcess_siteField_extendFieldPath (N := N) h).hasGaussianLaw_eval (σ, α)
  have hv : ∀ (α : Fin r → ℕ) (σ : Fin N → ℤˣ), ∫ z, siteField[h, σ, α, z] ^ 2 ∂siteFieldLaw[N] ≤
      N * h (Fin.last r) :=
    fun α σ => by
      simp only [sq]
      rw [integral_siteField_extendFieldPath_mul h0 hm, Fin.prefixOverlap_self]
      simp [dotProduct, ← Int.cast_mul, Int.units_coe_mul_self]
  have hexp (α : Fin r → ℕ) (σ : Fin N → ℤˣ) :
      Integrable (fun z => Real.exp (siteField[h, σ, α, z])) siteFieldLaw[N] := by
    simpa using (hgauss α σ).integrable_exp_mul_gaussianReal 1
  obtain ⟨hint, hs, hlog⟩ := integrable_and_summable_integral_mul_sum_exp (P := siteFieldLaw[N])
    (H := fun (α : Fin r → ℕ) (σ : Fin N → ℤˣ) z => siteField[h, σ, α, z] + E σ)
    (B := Real.exp (√(N * h (Fin.last r)) + N * h (Fin.last r) / 2) *
      Real.exp (∑ i, |e i|))
    (fun α σ => by simpa only [Real.exp_add] using (hexp α σ).mul_const _)
    (fun α σ => by
      simp only [Real.exp_add (siteField[h, σ, α, _])]
      rw [integral_mul_const]
      refine mul_le_mul ((hgauss α σ).integral_exp_le (hv α σ)) (Real.exp_le_exp.2
        (Finset.sum_le_sum fun i _ => ?_)) (Real.exp_pos _).le (Real.exp_pos _).le
      rcases Int.units_eq_one_or (σ i) with hi | hi <;> simp [hi, le_abs_self, neg_le_abs])
    (w := fun α => cascadeWeight(r, u; α)) (fun α => (hpos α).le) hsum.summable
    (a₀ := hL.choose) (hpos _) fun σ => (hgauss _ σ).integrable.add (integrable_const _)
  have hnn := fun α => ae_of_all siteFieldLaw[N] fun z => mul_nonneg (hpos α).le
    (show 0 ≤ ∑ σ : Fin N → ℤˣ, Real.exp (siteField[h, σ, α, z] + E σ) by positivity)
  have hp := ae_of_all siteFieldLaw[N] fun z => mul_pos (hpos hL.choose)
    (show 0 < ∑ σ : Fin N → ℤˣ, Real.exp (siteField[h, σ, hL.choose, z] + E σ) by positivity)
  have hG := hasGaussianLaw_dotProduct_family (hierarchicalFieldVec (L := L) (N := N) h)
  have hmono := integral_mono ((hG.memLp_log_sum_exp _).integrable one_le_two)
    (((hG.memLp_log_sum_exp _).integrable one_le_two).add (integrable_const c)) fun z =>
      log_sum_exp_add_log_configWeight_le hpos hm₀ hle fun x => hierarchicalFieldVec h x ⬝ᵥ z
  rw [integral_add' ((hG.memLp_log_sum_exp _).integrable one_le_two) (integrable_const _),
    integral_hierarchicalField_eq_siteField h0 hm fun x : (Fin N → ℤˣ) × L =>
      E x.1 + Real.log (truncatedCascadeWeight L u x.2)] at hmono
  simp only [integral_const, probReal_univ, one_smul, ← add_assoc] at hmono
  rw [integral_congr_ae (ae_of_all _ fun z => log_sum_exp_add_log_truncatedCascadeWeight hL hpos
      fun (σ : Fin N → ℤˣ) α => siteField[h, σ, α, z] + E σ),
    integral_sub (integrable_log_sum_of_mem (fun α _ => hnn α) (fun α _ => hint α) hL.choose_spec
      hp hlog) (integrable_const _)] at hmono
  simp only [integral_const, probReal_univ, one_smul] at hmono
  rw [enrichedMeanLogPartition_zero_t_zero_u_eq]
  have hlast := integral_log_sum_le_integral_log_tsum hnn hint hs hL.choose_spec hp hlog
  linarith only [hlast, hmono]

/-- **The bound at `t = 0` for `cascadeTruncatedMeanLogPartition`** (OpenAI, Eq. (5.4) with a finite
leaf set, for general weights of the spin configurations): if `0 ∈ L` and
`m₀ σ ≤ exp (c + ∑ i, e i * σ i)`, then the mean log-partition function at `t = 0` without
perturbation is at most `c + N log 2`, plus the sum over the sites of the recursions of the path `h`
that start from `log cosh (x + e i) - h_r / 2`, plus `𝔼[-log ∑_{β ∈ L} v_β]`. If `m₀` is the uniform
law on the configurations with `∑ i, σ i = N s`, then `e i = lam` and
`c = -N lam s - log #{σ | ∑ i, σ i = N s}` are allowed for every `lam`. -/
theorem cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {c : ℝ} {e : Fin N → ℝ}
    (hle : ∀ σ, m₀ σ ≤ Real.exp (c + ∑ i, e i * ((σ i : ℤ) : ℝ)))
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b 0 h 0 ≤
      c + N * Real.log 2 + ∑ i, stepPathRecursion
          (fun x => Real.log (Real.cosh (x + e i)) - h (Fin.last r) / 2) (h (Fin.last r)) (r + 1)
          cascadePartition[r, ζ] (extendFieldPath h) +
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have : Nonempty L := ⟨⟨fun _ => 0, h0L⟩⟩
  have hhi := integrable_enrichedMeanLogPartition_truncatedCascadeWeight (ρ := ρ) (L := L) hN hζ0
    hζ1 hmono hf hC hm₀ h0 hm hb hb0 (u := 0) (K := 0) (fun _ => by simp) le_rfl
  have hpen := integrable_neg_log_sum_cascadeWeight hζ0 hζ1 hmono h0L
  obtain ⟨hfull, hsite⟩ := integrable_and_integral_log_tsum_cascadeWeight_mul_siteField_add
    (h := extendFieldPath h) hζ0 hζ1 hmono (monotoneOn_extendFieldPath h0 hm)
    (extendFieldPath_zero h) e
  have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
  simp only [Fintype.card_fin, hlast] at hsite
  rw [← hsite]
  have hsub := hfull.add (integrable_const (c - N * (h (Fin.last r) / 2)))
  refine (integral_mono_ae hhi (hsub.add hpen) ?_).trans_eq ?_
  · filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono] with u ⟨hpos, hsum⟩
    have := enrichedMeanLogPartition_zero_t_zero_u_le_siteField (ρ := ρ) (L := L) f b h0 hm hpos
      hsum hm₀.1 hle
    simp only [Pi.add_apply]
    linarith only [this]
  · rw [integral_add' hsub hpen, integral_add' hfull (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring

/-- **The bound at `t = 0` for all probability weights of the spin configurations:** the mean
log-partition function is at most `N (ℓ(h) + log 2) + 𝔼[-log ∑_{β ∈ L} v_β]`, because the weights
are at most `1`. For the uniform weights `2⁻ᴺ` the term `log 2` can be omitted. -/
theorem cascadeTruncatedMeanLogPartition_zero_t_zero_u_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b 0 h 0 ≤
      N * (isingFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) + Real.log 2) +
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  refine (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp (c := 0) (e := 0) hN hζ0 hζ1
    hmono h0L hf hC hm₀ (fun σ => ?_) hb hb0 h0 hm).trans_eq ?_
  · simpa using hm₀.2 ▸ Finset.single_le_sum (fun τ _ => (hm₀.1 τ).le) (Finset.mem_univ σ)
  · have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
    simp only [isingFieldFunctional_def, hlast, Pi.zero_apply, add_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end SpinGlasses
