/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension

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
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_t_zero_u_le`: at `t = 0, u = 0`, the
  cascade-averaged truncated mean log-partition function is at most `N * ℓ(h)` plus the expected
  truncation penalty `𝔼[-log ∑_{β ∈ L} cascadeWeight(r, u; β)]`.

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
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (w : L → ℝ) (b : ℕ × ℕ → ℝ) (h : Fin (r + 1) → ℝ) :
    enrichedMeanLogPartition (N := N) ρ f w b 0 h 0 =
      (∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec h x ⬝ᵥ z +
            (-Real.log (2 ^ N) + Real.log (w x.2))))
        ∂fieldLaw[N, L]) - N * (h (Fin.last r) / 2) := by
  have hpt : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳),
      enrichedLogPartition f w h b 0 0 ω =
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (hierarchicalFieldVec h x ⬝ᵥ ω.1.1 +
          (-Real.log (2 ^ N) + Real.log (w x.2)))) - N * (h (Fin.last r) / 2) := fun ω => by
    simp only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero,
      enrichedBaseEnergy, Pi.zero_apply, mul_zero, zero_smul, zero_dotProduct, tsum_zero]
    rw [sub_eq_add_neg, ← Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
    exact congrArg Real.log (Finset.sum_congr rfl fun x _ => congrArg Real.exp (by ring))
  have hint := ((hasGaussianLaw_dotProduct_family (hierarchicalFieldVec (L := L) (N := N) h)
    ).memLp_log_sum_exp fun x => -Real.log (2 ^ N) + Real.log (w x.2)).integrable one_le_two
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
the two fields have the same covariance on the leaves in `L`. -/
theorem integral_hierarchicalField_eq_siteField {L : Finset (Fin r → ℕ)} [Nonempty L]
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) (w : L → ℝ) :
    ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + (-Real.log (2 ^ N) + Real.log (w x.2))))
      ∂fieldLaw[N, L] =
    ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (((√(extendFieldPath h 1) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(extendFieldPath h (i + 2) - extendFieldPath h (i + 1)) •
            fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
            leafLabel z.2 x.2.val i) + (-Real.log (2 ^ N) + Real.log (w x.2))))
                ∂siteFieldLaw[N] := by
  have hY := ((isGaussianProcess_siteField_extendFieldPath (N := N) h).comp_right
    fun x : (Fin N → ℤˣ) × L => (x.1, x.2.val)).hasGaussianLaw_pi
  refine (sub_eq_zero.1 (abs_nonpos_iff.1 (abs_integral_log_sum_exp_sub_le_of_covariance
    (hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)) hY
    (fun x => integral_dotProduct_pi_gaussianReal _) (fun x => ?_) (fun x y => ?_)
    fun x => -Real.log (2 ^ N) + Real.log (w x.2)))).symm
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
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α)) {c : ℝ} (hc : 0 < c)
    (G : S → (Fin r → ℕ) → ℝ) :
    Real.log (∑ x : S × L, Real.exp (G x.1 x.2.val +
        (-Real.log c + Real.log (truncatedCascadeWeight L u x.2)))) =
      Real.log (∑ α ∈ L, cascadeWeight(r, u; α) * (c⁻¹ * ∑ σ, Real.exp (G σ α))) -
        Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) := by
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β) := Finset.sum_pos (fun β _ => hpos β) hL
  have : Nonempty L := hL.coe_sort
  rw [← Real.log_div (Finset.sum_pos (fun α _ => mul_pos (hpos α) (by positivity)) hL).ne' hS.ne',
    Finset.sum_div, ← Finset.sum_coe_sort L, Fintype.sum_prod_type_right]
  refine congrArg Real.log (Finset.sum_congr rfl fun α _ => ?_)
  simp only [Real.exp_add, Real.exp_neg, Real.exp_log hc,
    Real.exp_log (truncatedCascadeWeight_pos hpos α), ← Finset.sum_mul]
  rw [truncatedCascadeWeight_of_pos hS]
  ring

/-- **Pointwise in cascade realization `u`, the truncated mean log-partition function at `t = 0,
u_pert = 0` is at most the full-cascade mean log-partition function plus
`-log ∑_{β ∈ L} cascadeWeight(r, u; β)`.** -/
theorem enrichedMeanLogPartition_zero_t_zero_u_le_siteField {L : Finset (Fin r → ℕ)} [Nonempty L]
    (f : (Fin N → ℤˣ) → 𝒳 → ℝ) (b : ℕ × ℕ → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u; α)) 1) :
    enrichedMeanLogPartition (N := N) ρ f (truncatedCascadeWeight L u) b 0 h 0 ≤
      (∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(extendFieldPath h 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(extendFieldPath h (i + 2) - extendFieldPath h (i + 1)) •
                fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂siteFieldLaw[N]) -
        N * (h (Fin.last r) / 2) - Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) := by
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  have hgauss := fun (α : Fin r → ℕ) (σ : Fin N → ℤˣ) =>
    (isGaussianProcess_siteField_extendFieldPath (N := N) h).hasGaussianLaw_eval (σ, α)
  have hv : ∀ (α : Fin r → ℕ) (σ : Fin N → ℤˣ), ∫ z, siteField[h, σ, α, z] ^ 2 ∂siteFieldLaw[N] ≤
      N * h (Fin.last r) :=
    fun α σ => by
      simp only [sq]
      rw [integral_siteField_extendFieldPath_mul h0 hm, Fin.prefixOverlap_self]
      simp [dotProduct, ← Int.cast_mul, Int.units_coe_mul_self]
  obtain ⟨hint, hs, hlog⟩ := integrable_and_summable_integral_mul_sum_exp (P := siteFieldLaw[N])
    (H := fun (α : Fin r → ℕ) (σ : Fin N → ℤˣ) z => siteField[h, σ, α, z])
    (fun α σ => by simpa using integrable_exp_mul_of_hasGaussianLaw (hgauss α σ) 1)
    (fun α σ => (hgauss α σ).integral_exp_le (hv α σ))
    (w := fun α => cascadeWeight(r, u; α) * (2 ^ N : ℝ)⁻¹)
    (fun α => mul_nonneg (hpos α).le (by positivity)) (hsum.summable.mul_right _)
    (a₀ := hL.choose) (mul_pos (hpos _) (by positivity)) fun σ => (hgauss _ σ).integrable
  simp only [mul_assoc] at hint hs hlog
  have hnn := fun α => ae_of_all siteFieldLaw[N] fun z => mul_nonneg (hpos α).le
    (show 0 ≤ (2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp siteField[h, σ, α, z] by positivity)
  have hp := ae_of_all siteFieldLaw[N] fun z => mul_pos (hpos hL.choose)
    (show 0 < (2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp siteField[h, σ, hL.choose, z] by
      positivity)
  rw [enrichedMeanLogPartition_zero_t_zero_u_eq, integral_hierarchicalField_eq_siteField h0 hm,
    integral_congr_ae (ae_of_all _ fun z => log_sum_exp_add_log_truncatedCascadeWeight hL hpos
      (c := 2 ^ N) (by positivity) fun (σ : Fin N → ℤˣ) α => siteField[h, σ, α, z]),
    integral_sub (integrable_log_sum_of_mem (fun α _ => hnn α) (fun α _ => hint α) hL.choose_spec
      hp hlog) (integrable_const _), integral_const, probReal_univ, one_smul]
  have hle := integral_log_sum_le_integral_log_tsum hnn hint hs hL.choose_spec hp hlog
  linarith only [hle]

/-- **Zero-time upper bound for `cascadeTruncatedMeanLogPartition` (OpenAI, Eq. (5.4) with
finite-leaf truncation):** for any finite leaf set `L` containing `0`,
`cascadeTruncatedMeanLogPartition ρ ζ L f b 0 h 0 ≤ N * ℓ(h) + 𝔼[-log ∑_{β ∈ L} v_β]`. -/
theorem cascadeTruncatedMeanLogPartition_zero_t_zero_u_le (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (b : ℕ × ℕ → ℝ) (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f b 0 h 0 ≤
      N * isingFieldFunctional (r + 1)
        cascadePartition[r, ζ] (extendFieldPath h) +
      ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have : Nonempty L := ⟨⟨fun _ => 0, h0L⟩⟩
  have hhi := integrable_enrichedMeanLogPartition_truncatedCascadeWeight (ρ := ρ) (L := L) hN hζ0
    hζ1 hmono hf hC h0 hm hb hb0 (u := 0) (K := 0) (fun _ => by simp) le_rfl
  have hpen := integrable_neg_log_sum_cascadeWeight hζ0 hζ1 hmono h0L
  have hsite := integral_log_tsum_cascadeWeight_mul_siteField_sub_eq_isingFieldFunctional
    (ι := Fin N) (h := extendFieldPath h) hζ0 hζ1 hmono (monotoneOn_extendFieldPath h0 hm)
    (extendFieldPath_zero h)
  have hfull := (integrable_and_integral_log_tsum_cascadeWeight_mul_siteField (ι := Fin N) hζ0 hζ1
    hmono (√(extendFieldPath h 1))
    fun p => √(extendFieldPath h (p + 2) - extendFieldPath h (p + 1))).1
  have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
  simp only [Fintype.card_fin, hlast] at hsite hfull
  rw [← hsite]
  have hsub := hfull.sub (integrable_const ((N : ℝ) * (h (Fin.last r) / 2)))
  refine (integral_mono_ae hhi (hsub.add hpen) ?_).trans_eq ?_
  · filter_upwards [ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono] with u ⟨hpos, hsum⟩
    simpa only [Pi.add_apply, Pi.sub_apply, ← sub_eq_add_neg] using
      enrichedMeanLogPartition_zero_t_zero_u_le_siteField (ρ := ρ) (L := L) f b h0 hm hpos hsum
  · rw [integral_add' hsub hpen, integral_sub' hfull (integrable_const _), integral_const,
      probReal_univ, one_smul]

end SpinGlasses
