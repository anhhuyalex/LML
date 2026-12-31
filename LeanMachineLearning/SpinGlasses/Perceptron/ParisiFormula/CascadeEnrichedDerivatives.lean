/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.TripleProduct
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Derivatives of the cascade-averaged finite-leaf free energy

Lemma 5.3 of the paper for the finite-leaf enriched model, first for fixed weights and then for
the average over the cascade weights.

* `SpinGlasses.hasDerivAt_cascadeTruncatedMeanLogPartition_t`: the derivative in the pattern density
  `t > 0`;
* `SpinGlasses.hasDerivWithinAt_Ici_enrichedMeanLogPartition_h`: the right derivative at `0` along a
  direction `λ` of the field path, for fixed weights. The hierarchical field is independent of the
  perturbation and the patterns, so these are a random bias for the Gaussian computation in
  `EnrichedModel.lean`;
* `SpinGlasses.hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h`: the same with the cascade
  average.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **Time derivative of `cascadeTruncatedMeanLogPartition` at `t > 0`** (OpenAI, Lemma 5.3, the
step before (5.8), for the cascade-averaged finite-leaf enriched model): the derivative in `t` is
`N` times the expected increment `L(n + 1) - L(n)` from one more pattern, averaged over the cascade
weights `u_c ~ cascadeLaw(ζ)`. The paper's form `-𝔼 log ⟨exp f(ĝ · x / √N)⟩` of this increment is
not derived here. -/
theorem hasDerivAt_cascadeTruncatedMeanLogPartition_t (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b s h u)
      (N * ∫ u_c, ∫ n, ∫ ω,
        (enrichedLogPartition f configWeight[m₀, L, u_c] h b u (n + 1) ω -
          enrichedLogPartition f configWeight[m₀, L, u_c] h b u n ω)
          ∂enrichedLaw[N, L, ρ]
          ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ)) t := by
  rw [← integral_const_mul]
  simp only [cascadeTruncatedMeanLogPartition, ← hasDerivWithinAt_univ]
  have hpos : ∀ᶠ s in 𝓝[Set.univ] t, 0 < s := by
    rw [nhdsWithin_univ]
    exact lt_mem_nhds ht
  refine hasDerivWithinAt_integral_of_dominated_loc_of_lip (bound := fun _ => (C : ℝ) * N)
    (hpos.mono fun s hs => integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1
      hmono hf hC hm₀ h0 hm hb hb0 hu hs.le)
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀ h0 hm hb
      hb0 hu ht.le)
    (hpos.mono fun s hs => ae_of_all _ fun u_c => abs_enrichedMeanLogPartition_sub_t_le hN hf hC
      configWeight[m₀, L, u_c] h0 hm hb hb0 hu hs.le ht.le) (integrable_const _)
    (ae_of_all _ fun u_c => ?_)
  exact (hasDerivAt_integral_poissonMeasure_enrichedLogPartition hN hf hC
    configWeight[m₀, L, u_c] h0 hm hb hb0 hu ht).hasDerivWithinAt

section FieldDerivative

/-- The part of the energy of the finite-leaf model that does not depend on the hierarchical field:
the weights, the normalization for the field path `h`, the perturbation and the patterns. -/
local notation "fieldBias[" N ", " f ", " w ", " h ", " b ", " u "]" =>
  fun (ω₀ : ℕ × (JointPerturbDisorder _ _ × (ℕ → _))) (x : (Fin _ → ℤˣ) × _) =>
    Real.log (w x) - N * h (Fin.last _) / 2 +
      (∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ Prod.fst (Prod.snd ω₀) p) +
      ∑ j ∈ Finset.range (Prod.fst ω₀), f (Prod.fst x) (Prod.snd (Prod.snd ω₀) j)

variable {L : Finset (Fin r → ℕ)} {f : (Fin N → ℤˣ) → 𝒳 → ℝ}

private theorem measurable_fieldBias (hf : ∀ σ, Measurable (f σ)) (w : (Fin N → ℤˣ) × L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L) :
    Measurable fun ω₀ => fieldBias[N, f, w, h, b, u] ω₀ x := by
  have h2 : Measurable fun p : ℕ × (ℕ → 𝒳) => ∑ j ∈ Finset.range p.1, f x.1 (p.2 j) :=
    measurable_from_prod_countable_right fun n => by dsimp only; fun_prop
  exact (measurable_const.add ((measurable_tsum_dotProduct _).comp measurable_snd.fst)).add
    (h2.comp (measurable_fst.prodMk measurable_snd.snd))

omit [MeasurableSpace 𝒳] in
/-- The enriched log-partition function for the field path `h'` in terms of the hierarchical field
and the bias for another field path `h`. -/
private theorem log_sum_exp_add_fieldBias [Nonempty L] (w : (Fin N → ℤˣ) × L → ℝ)
    (h h' : Fin (r + 1) → ℝ)
    (b u : ℕ × ℕ → ℝ) (d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → 𝒳))) :
    Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (hierarchicalFieldVec h' x ⬝ᵥ d.2.1.1 +
        fieldBias[N, f, w, h, b, u] (d.1, (d.2.1.2, d.2.2)) x)) =
      enrichedLogPartition f w h' b u d.1 d.2 +
        N * (h' (Fin.last r) - h (Fin.last r)) / 2 := by
  rw [enrichedLogPartition, ← Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
  refine congrArg Real.log (Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_)
  rw [enrichedBaseEnergy]
  ring

/-- The mean enriched log-partition function as an integral over the bias and then over the
independent hierarchical field. -/
private theorem integrable_and_enrichedMeanLogPartition_eq_fieldBias (hN : N ≠ 0) [Nonempty L]
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C) (w : (Fin N → ℤˣ) × L → ℝ)
    (h : Fin (r + 1) → ℝ) {h' : Fin (r + 1) → ℝ} (h0 : 0 ≤ h' 0) (hm : Monotone h')
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    Integrable (fun ω₀ => ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h' x ⬝ᵥ z + fieldBias[N, f, w, h, b, u] ω₀ x))
        ∂fieldLaw[N, L])
      ((poissonMeasure (N * t).toNNReal).prod (perturbLaw[N, L].prod patternSeqLaw[ρ])) ∧
    enrichedMeanLogPartition (N := N) ρ f w b t h' u =
      (∫ ω₀, ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h' x ⬝ᵥ z + fieldBias[N, f, w, h, b, u] ω₀ x))
        ∂fieldLaw[N, L]
        ∂(poissonMeasure (N * t).toNNReal).prod (perturbLaw[N, L].prod patternSeqLaw[ρ])) -
      N * (h' (Fin.last r) - h (Fin.last r)) / 2 := by
  have hmp := measurePreserving_prod_prod_right_comm (poissonMeasure (N * t).toNNReal)
    fieldLaw[N, L] perturbLaw[N, L] patternSeqLaw[ρ]
  have hi := (memLp_two_enrichedLogPartition_poisson (ρ := ρ) hN hf hC w h0 hm hb hb0 hu
    (N * t).toNNReal).integrable one_le_two
  have hGm : Measurable fun q : (ℕ × (JointPerturbDisorder N L × (ℕ → 𝒳))) × FieldDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (hierarchicalFieldVec h' x ⬝ᵥ q.2 +
        fieldBias[N, f, w, h, b, u] q.1 x)) :=
    Real.measurable_log.comp (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp
      ((by simp only [dotProduct]; fun_prop : Measurable fun q : (ℕ × (JointPerturbDisorder N L ×
        (ℕ → 𝒳))) × FieldDisorder N L => hierarchicalFieldVec h' x ⬝ᵥ q.2).add
          ((measurable_fieldBias hf w h b u x).comp measurable_fst)))
  have hG := (hmp.integrable_comp hGm.aestronglyMeasurable).1 ((hi.add (integrable_const _)).congr
    (ae_of_all _ fun d => (log_sum_exp_add_fieldBias w h h' b u d).symm))
  refine ⟨hG.integral_prod_left, ?_⟩
  rw [← integral_prod _ hG, ← hmp.integral_comp_of_aestronglyMeasurable hGm.aestronglyMeasurable,
    integral_congr_ae (ae_of_all _ fun d => log_sum_exp_add_fieldBias w h h' b u d)]
  rw [integral_add hi (integrable_const _), enrichedMeanLogPartition, ← integral_prod _ hi]
  simp only [integral_const, probReal_univ, one_smul, add_sub_cancel_right]

/-- **Right directional derivative of `enrichedMeanLogPartition` in the field `h`** (OpenAI,
Lemma 5.3, Eq. (5.7)) for fixed weights `w` and Poisson pattern mean `t ≥ 0`. -/
theorem hasDerivWithinAt_Ici_enrichedMeanLogPartition_h (hN : N ≠ 0) [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    (w : (Fin N → ℤˣ) × L → ℝ) {h lam : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    HasDerivWithinAt
      (fun a : ℝ => enrichedMeanLogPartition (N := N) ρ f w b t (fun i => h i + a * lam i) u)
      (-(2 : ℝ)⁻¹ * ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L, ρ]))
      (Set.Ici 0) 0 := by
  have hB := measurable_fieldBias (N := N) hf w h b u
  have hmean : ∀ a ∈ Set.Ici (0 : ℝ), _ := fun a ha =>
    integrable_and_enrichedMeanLogPartition_eq_fieldBias (ρ := ρ) hN hf hC w h
      (h' := fun i => h i + a * lam i) (add_nonneg h0 (mul_nonneg ha hlam0))
      (hm.add (hlam_m.const_mul ha)) hb hb0 hu t
  have hd := hasDerivWithinAt_Ici_integral_hierarchicalField_sub
    ((poissonMeasure (N * t).toNNReal).prod (perturbLaw[N, L].prod patternSeqLaw[ρ])) h0 hm hlam0
    hlam_m hB (by simpa only [zero_mul, add_zero] using (hmean 0 Set.self_mem_Ici).1)
  have hval : ∀ a ∈ Set.Ici (0 : ℝ), enrichedMeanLogPartition (N := N) ρ f w b t
      (fun i => h i + a * lam i) u = _ - a * (N * lam (Fin.last r) / 2) := fun a ha =>
    (hmean a ha).2.trans (congrArg _ (by ring))
  refine (hd.congr hval (hval 0 Set.self_mem_Ici)).congr_deriv (congrArg _ ?_)
  have hE : ∀ x : (Fin N → ℤˣ) × L, Measurable fun q : (ℕ × (JointPerturbDisorder N L ×
      (ℕ → 𝒳))) × FieldDisorder N L => hierarchicalFieldVec h x ⬝ᵥ q.2 +
        fieldBias[N, f, w, h, b, u] q.1 x := fun x =>
    (by simp only [dotProduct]; fun_prop : Measurable fun q : (ℕ × (JointPerturbDisorder N L ×
      (ℕ → 𝒳))) × FieldDisorder N L => hierarchicalFieldVec h x ⬝ᵥ q.2).add
        ((hB x).comp measurable_fst)
  have hint := integrable_integral_pi_count_tilted_det (R := Fin 2)
    (P := ((poissonMeasure (N * t).toNNReal).prod (perturbLaw[N, L].prod patternSeqLaw[ρ])).prod
      fieldLaw[N, L]) (fun x => (hE x).aemeasurable) fun τ =>
    ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
      lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
  rw [← integral_prod _ hint, ← (measurePreserving_prod_prod_right_comm _ _ _ _
    ).integral_comp_of_aestronglyMeasurable hint.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have hg : (fun x : (Fin N → ℤˣ) × L => hierarchicalFieldVec h x ⬝ᵥ d.2.1.1 +
      fieldBias[N, f, w, h, b, u] (d.1, (d.2.1.2, d.2.2)) x) = fun x =>
        enrichedBaseEnergy w h b u d.2.1 x + ∑ j ∈ Finset.range d.1, f x.1 (d.2.2 j) := by
    funext x
    rw [enrichedBaseEnergy]
    ring
  simp only [hg]

end FieldDerivative

/-- **Right directional derivative of `cascadeTruncatedMeanLogPartition` in the field `h`**
(OpenAI, Lemma 5.3, Eq. (5.7) for the cascade-averaged finite-leaf enriched model). -/
theorem hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h lam : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun a : ℝ => cascadeTruncatedMeanLogPartition (N := N) ρ ζ L f m₀ b t
        (fun i => h i + a * lam i) u)
      (-(2 : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
        ∂(Measure.pi fun _ : Fin 2 =>
            enrichedGibbs[N, f, configWeight[m₀, L, u_c], h, b, u, d.1, d.2])
        ∂((poissonMeasure ((N * t).toNNReal)).prod enrichedLaw[N, L, ρ]) ∂cascadeLaw(ζ))
      (Set.Ici 0) 0 := by
  have hh : ∀ a ∈ Set.Ici (0 : ℝ), 0 ≤ h 0 + a * lam 0 ∧ Monotone fun i => h i + a * lam i :=
    fun a ha => ⟨add_nonneg h0 (mul_nonneg ha hlam0), hm.add (hlam_m.const_mul ha)⟩
  have hi : ∀ a ∈ Set.Ici (0 : ℝ), Integrable (fun u_c => enrichedMeanLogPartition (N := N) ρ f
      configWeight[m₀, L, u_c] b t (fun i => h i + a * lam i) u) cascadeLaw(ζ) := fun a ha =>
    integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC hm₀
      (hh a ha).1
      (hh a ha).2 hb hb0 hu ht
  rw [← integral_const_mul]
  refine hasDerivWithinAt_integral_of_dominated_loc_of_lip
    (bound := fun _ => (3 / 2 : ℝ) * N * lam (Fin.last r)) (eventually_nhdsWithin_of_forall hi)
    (hi 0 Set.self_mem_Ici)
    (eventually_nhdsWithin_of_forall fun a ha => ae_of_all _ fun u_c => ?_) (integrable_const _)
    (ae_of_all _ fun u_c => hasDerivWithinAt_Ici_enrichedMeanLogPartition_h hN hf hC
      configWeight[m₀, L, u_c] h0 hm hlam0 hlam_m hb hb0 hu t)
  have hlip := abs_enrichedMeanLogPartition_sub_hu_le (ρ := ρ) hN hf hC
    configWeight[m₀, L, u_c] (hh a ha).1 (hh a ha).2 (hh 0 Set.self_mem_Ici).1
    (hh 0 Set.self_mem_Ici).2 hb hb0 hu hu (δh := lam (Fin.last r) * ‖a - 0‖) (fun i => by
      rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul,
        abs_of_nonneg (hlam0.trans (hlam_m (Fin.zero_le i)))]
      exact (mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_right (hlam_m (Fin.le_last i)) (abs_nonneg _)))
    (δu := 0) (fun p => by simp) t
  rw [mul_zero, zero_mul, add_zero, ← mul_assoc] at hlip
  exact hlip

end SpinGlasses
