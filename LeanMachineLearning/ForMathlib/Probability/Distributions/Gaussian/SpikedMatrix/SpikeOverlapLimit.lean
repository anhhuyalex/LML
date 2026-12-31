/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Calculus.UniqueMaximizerEnvelope
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikePhaseTransition
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSEFiniteMoment
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The limit of the squared overlap in the spiked Wigner model

The free entropies of the spiked Wigner model are convex in the signal-to-noise ratio `lam`, and
they converge to the supremum over `m` of the replica-symmetric free entropy. The supremum is
convex, so it is differentiable for all but countably many `lam`. Where it is differentiable, the
replica-symmetric free entropy has a unique maximizer `m*`, and the second moment of the overlap
`x · x* / N` under the posterior converges to `m*²`, because the finite-size derivative is
`E ⟨(x · x* / N)²⟩ / 4` up to `O(1 / N)`. Conversely, a unique maximizer gives differentiability.

## Main results

* `ProbabilityTheory.hasDerivAt_sSup_spikeRSFreeEntropy`: the derivative of the variational free
  entropy in the signal-to-noise ratio, for a unique maximizer.
* `ProbabilityTheory.differentiableAt_sSup_spikeRSFreeEntropy_iff`: the variational free entropy is
  differentiable at `lam` if and only if the maximizer is unique.
* `ProbabilityTheory.countable_not_differentiableAt_sSup_spikeRSFreeEntropy`: the exceptional
  signal-to-noise ratios are countable.
* `ProbabilityTheory.tendsto_quenchedPosterior_sq_overlap_spikeWigner`: the limit of the squared
  overlap where the variational free entropy is differentiable.
* `ProbabilityTheory.exists_countable_forall_tendsto_sq_overlap_rademacher`: for signs `±1` and all
  but countably many `lam > 1` the limit is positive.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapters 8 and 9.
* M. Lelarge and L. Miolane, *Fundamental limits of symmetric low-rank matrix estimation*,
  Probab. Theory Related Fields 173 (2019).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### The derivative of the variational free entropy -/

/-- **Derivative of the variational free entropy**: at a signal-to-noise ratio `lam` where
`Φ_den(lam m) - lam m² / 4` has a unique maximiser `m₀` on `[0, R²]`, the supremum is
differentiable in `lam` with derivative `m₀² / 4`. -/
theorem hasDerivAt_sSup_spikeRSFreeEntropy {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) {lam m₀ : ℝ} (hlam : 0 < lam) (hm₀ : m₀ ∈ Icc 0 (R ^ 2))
    (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) m₀)
    (huniq : ∀ m ∈ Icc 0 (R ^ 2), IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) m →
      m = m₀) :
    HasDerivAt (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 (R ^ 2))) (m₀ ^ 2 / 4) lam := by
  have hsq := integrable_sq_of_ae_abs_le hμ
  set F := fun h t : ℝ => spikeRSFreeEntropy μ (exp h) t with hF
  set F' := fun h t : ℝ => exp h * (t * scalarChannelOverlap μ (exp h * t) / 2 - t ^ 2 / 4)
    with hF'
  have hmaps : MapsTo (fun p : ℝ × ℝ => exp p.1 * p.2) (univ ×ˢ Icc 0 (R ^ 2)) (Ici 0) :=
    fun p hp => mul_nonneg (exp_pos _).le hp.2.1
  have hc : Continuous fun p : ℝ × ℝ => exp p.1 * p.2 := by fun_prop
  have hFc : UpperSemicontinuousOn (F (log lam)) (Icc 0 (R ^ 2)) := by
    simp only [hF, spikeRSFreeEntropy_def]
    exact (((continuousOn_scalarChannelFreeEntropy hsq).comp (by fun_prop)
      fun t (ht : t ∈ Icc (0 : ℝ) (R ^ 2)) => mul_nonneg (exp_pos _).le ht.1).sub
        (by fun_prop)).upperSemicontinuousOn
  have hF'c : ContinuousOn (Function.uncurry F') (univ ×ˢ Icc 0 (R ^ 2)) := by
    have hq := (continuousOn_scalarChannelOverlap hsq).comp hc.continuousOn hmaps
    exact (continuous_exp.comp continuous_fst).continuousOn.mul
      (((continuous_snd.continuousOn.mul hq).div_const 2).sub (by fun_prop))
  have hd (h : ℝ) (t : ℝ) (ht : t ∈ Icc 0 (R ^ 2)) :
      HasDerivAt (fun h => F h t) (F' h t) h := by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [hF, hF', spikeRSFreeEntropy_def, mul_zero]
      simpa using hasDerivAt_const h (scalarChannelFreeEntropy μ 0)
    have h1 := (hasDerivAt_scalarChannelFreeEntropy hsq (mul_pos (exp_pos h) ht0)).comp h
      ((hasDerivAt_exp h).mul_const t)
    have h2 := ((hasDerivAt_exp h).mul_const (t ^ 2)).div_const 4
    simp only [hF, spikeRSFreeEntropy_def]
    refine (h1.sub h2).congr_deriv ?_
    rw [hF']
    ring
  have hexp : exp (log lam) = lam := exp_log hlam
  have hFlam : F (log lam) = spikeRSFreeEntropy μ lam := by simp only [hF, hexp]
  have h := hasDerivAt_sSup_image (F := F) (F' := F') (h₀ := log lam) isCompact_Icc
    hFc (fun t ht => hF'c (log lam, t) ⟨trivial, ht⟩) hd hm₀ (hFlam ▸ hmax)
    fun t ht htm => by rw [huniq t ht (hFlam ▸ htm)]
  have hq : scalarChannelOverlap μ (lam * m₀) = m₀ := by
    have h1 := eq_second_moment_sub_mmse_of_isMaxOn hμ hlam hm₀ hmax
    rw [scalarChannelMMSE_eq_of_ae_abs_le hμ (mul_nonneg hlam.le hm₀.1)] at h1
    linarith
  have heq : (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 (R ^ 2))) =ᶠ[𝓝 lam]
      (fun h => sSup (F h '' Icc 0 (R ^ 2))) ∘ log := by
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    simp only [Function.comp_apply, hF, exp_log (mem_Ioi.1 hl)]
  refine ((h.comp lam (hasDerivAt_log hlam.ne')).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [hF', hexp, hq]
  field_simp
  ring

section Variational

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ R)
include hμ

/-- At a maximizer `m` the derivative of the replica-symmetric free entropy in the signal-to-noise
ratio is `m² / 4`. -/
private theorem hasDerivAt_spikeRSFreeEntropy_of_isMaxOn {lam m : ℝ} (hlam : 0 < lam)
    (hm : m ∈ Icc 0 (R ^ 2)) (hmax : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) m) :
    HasDerivAt (fun l => spikeRSFreeEntropy μ l m) (m ^ 2 / 4) lam := by
  simp only [spikeRSFreeEntropy_def]
  rcases hm.1.eq_or_lt with rfl | hm0
  · simpa using hasDerivAt_const lam (scalarChannelFreeEntropy μ 0)
  have hq := eq_second_moment_sub_mmse_of_isMaxOn hμ hlam hm hmax
  rw [scalarChannelMMSE_eq_of_ae_abs_le hμ (mul_nonneg hlam.le hm.1), sub_sub_cancel] at hq
  have h1 := (hasDerivAt_scalarChannelFreeEntropy_of_ae_abs_le hμ (mul_pos hlam hm0)).comp lam
    ((hasDerivAt_id' lam).mul_const m)
  have h2 := ((hasDerivAt_id' lam).mul_const (m ^ 2)).div_const 4
  refine (h1.sub h2).congr_deriv ?_
  rw [← hq]
  ring

/-- Near a positive signal-to-noise ratio the replica-symmetric free entropy is bounded above. -/
private theorem eventually_bddAbove_spikeRSFreeEntropy {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ l in 𝓝 lam, BddAbove (spikeRSFreeEntropy μ l '' Icc 0 (R ^ 2)) := by
  filter_upwards [Ioi_mem_nhds hlam] with l hl
  exact (isCompact_Icc.image_of_continuousOn
    (continuousOn_spikeRSFreeEntropy hμ (mem_Ioi.1 hl).le)).bddAbove

/-- **The variational free entropy of the spiked Wigner model is differentiable exactly where the
maximizer is unique.** -/
theorem differentiableAt_sSup_spikeRSFreeEntropy_iff {lam : ℝ} (hlam : 0 < lam) :
    DifferentiableAt ℝ (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 (R ^ 2))) lam ↔
      ∃! m, m ∈ Icc 0 (R ^ 2) ∧ IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) m := by
  refine ⟨fun h => ?_, fun ⟨m, ⟨hm, hmax⟩, huniq⟩ =>
    (hasDerivAt_sSup_spikeRSFreeEntropy hμ hlam hm hmax fun t ht htm =>
      huniq t ⟨ht, htm⟩).differentiableAt⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (sq_nonneg R))
    (continuousOn_spikeRSFreeEntropy hμ hlam.le)
  have hd {t : ℝ} (ht : t ∈ Icc 0 (R ^ 2))
      (htm : IsMaxOn (spikeRSFreeEntropy μ lam) (Icc 0 (R ^ 2)) t) :=
      h.hasDerivAt.eq_of_isMaxOn_sSup_image
    (eventually_bddAbove_spikeRSFreeEntropy hμ hlam) ht htm
    (hasDerivAt_spikeRSFreeEntropy_of_isMaxOn hμ hlam ht htm)
  refine ⟨m, ⟨hm, hmax⟩, fun t ⟨ht, htm⟩ => (sq_eq_sq₀ ht.1 hm.1).1 ?_⟩
  linarith [hd ht htm, hd hm hmax]

/-- The variational free entropy of the spiked Wigner model is convex in the signal-to-noise
ratio. -/
theorem convexOn_sSup_spikeRSFreeEntropy :
    ConvexOn ℝ (Ioi 0) fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 (R ^ 2)) := by
  have : Nonempty (Icc 0 (R ^ 2)) := ⟨⟨0, le_rfl, sq_nonneg R⟩⟩
  simp only [sSup_image']
  refine convexOn_ciSup (g := fun (m : Icc 0 (R ^ 2)) l => spikeRSFreeEntropy μ l m)
    (fun m => ?_) fun l hl => ?_
  · have hlin : ConvexOn ℝ (Ioi 0) fun l : ℝ => -(l * (m : ℝ) ^ 2 / 4) :=
      ⟨convex_Ioi 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
    have hψ : ConvexOn ℝ (Ioi 0) fun l : ℝ => scalarChannelFreeEntropy μ (l * m) := by
      rcases m.property.1.eq_or_lt with h0 | h0
      · simpa only [← h0, mul_zero] using convexOn_const _ (convex_Ioi 0)
      · refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
        have h := (convexOn_scalarChannelFreeEntropy (integrable_sq_of_ae_abs_le hμ)).2
          (mul_pos hx h0) (mul_pos hy h0) ha hb hab
        simpa only [smul_eq_mul, add_mul, mul_assoc] using h
    refine (hψ.add hlin).congr fun l _ => ?_
    simp only [Pi.add_apply, spikeRSFreeEntropy_def, sub_eq_add_neg]
  · have h := (isCompact_Icc.image_of_continuousOn
      (continuousOn_spikeRSFreeEntropy hμ (mem_Ioi.1 hl).le)).bddAbove
    rwa [image_eq_range] at h

/-- **The variational free entropy of the spiked Wigner model is differentiable, and the maximizer
is unique, for all but countably many signal-to-noise ratios.** -/
theorem countable_not_differentiableAt_sSup_spikeRSFreeEntropy :
    {lam ∈ Ioi (0 : ℝ) | ¬DifferentiableAt ℝ
      (fun l => sSup (spikeRSFreeEntropy μ l '' Icc 0 (R ^ 2))) lam}.Countable := by
  simpa only [interior_Ioi] using
    (convexOn_sSup_spikeRSFreeEntropy hμ).countable_not_differentiableAt

end Variational

/-! ### The finite-size free entropy of the spiked Wigner model -/

section Finite

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {R : ℝ} (μ : Measure (Icc (-R) R))
  [IsProbabilityMeasure μ]

/-- The pair features `x_i x_j`, `i ≤ j`, of the spiked Wigner model. -/
local notation "𝓊" => fun (p : SymPairs ι) (x : ι → Icc (-R) R) =>
  (Subtype.val (x (Prod.fst (Subtype.val p))) : ℝ) *
    (Subtype.val (x (Prod.snd (Subtype.val p))) : ℝ)

omit [Fintype ι] in
private theorem measurable_pairFeature (p : SymPairs ι) : Measurable (𝓊 p) := by
  fun_prop

omit [Fintype ι] in
private theorem abs_pairFeature_le (p : SymPairs ι) (x : ι → Icc (-R) R) :
    |𝓊 p x| ≤ R * R := by
  have h (i : ι) : |(x i : ℝ)| ≤ R := abs_le.2 (x i).property
  exact abs_mul_le_mul_of_abs_le (h _) (h _)

private theorem integral_log_spikeWignerZ_eq (lam : ℝ) :
    ∫ x₀, ∫ ξ, log (spikeWignerZ (μ.map Subtype.val) lam x₀ ξ)
        ∂Measure.pi (fun _ : SymPairs ι => gaussianReal 0 1)
        ∂Measure.pi (fun _ : ι => μ.map Subtype.val) =
      separableFreeEntropy (Measure.pi fun _ : ι => μ)
        (fun _ => √(lam / Fintype.card ι)) 𝓊 := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_subtypeVal.aemeasurable).2
    inferInstance
  have hmp : MeasurePreserving (fun (x : ι → Icc (-R) R) i => (x i : ℝ))
      (Measure.pi fun _ => μ) (Measure.pi fun _ => μ.map Subtype.val) :=
    measurePreserving_pi _ _ fun _ => measurable_subtypeVal.measurePreserving μ
  have he : MeasurableEmbedding (fun (x : ι → Icc (-R) R) i => (x i : ℝ)) :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).subtypeVal).measurableEmbedding
      fun x y h => funext fun i => Subtype.ext (congrFun h i)
  rw [← hmp.integral_comp he, separableFreeEntropy_def]
  refine integral_congr_ae (.of_forall fun x₀ => integral_congr_ae (.of_forall fun ξ => ?_))
  simp only [separableLogZ_def, spikeWignerZ_def, spikeWignerSignal_def]
  rw [← hmp.integral_comp he]
  simp only [mul_assoc]

variable [Nonempty ι] [Nonempty (Icc (-R) R)]

omit [Nonempty ι] [Nonempty (Icc (-R) R)] in
/-- The diagonal remainder of the pair sum is of order `N`. -/
private theorem abs_quenchedPosterior_diag_le (a : SymPairs ι → ℝ) :
    |quenchedPosterior (Measure.pi fun _ : ι => μ) a 𝓊
        (fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2)| ≤ Fintype.card ι * (R * R) ^ 2 := by
  have hD (ξ x : ι → Icc (-R) R) :
      ‖∑ i, ((ξ i : ℝ) * x i) ^ 2‖ ≤ Fintype.card ι * (R * R) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    have h (y : ι → Icc (-R) R) : |(y i : ℝ)| ≤ R := abs_le.2 (y i).property
    rw [← sq_abs, abs_mul]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul (h _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (h ξ))) 2
  have hpost (p : (ι → Icc (-R) R) × (SymPairs ι → ℝ)) :=
    isProbabilityMeasure_separablePosterior (ν := Measure.pi fun _ : ι => μ)
      measurable_pairFeature a p.1 p.2
  rw [quenchedPosterior_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Fintype.card ι * (R * R) ^ 2)
    (.of_forall fun p => ?_)).trans_eq (by simp)
  have := hpost p
  exact (norm_integral_le_of_norm_le_const (.of_forall (hD p.1))).trans_eq (by simp)

omit [Nonempty ι] [Nonempty (Icc (-R) R)] in
/-- The pair sum of the posterior means against the signal features is the squared overlap plus a
diagonal remainder. -/
private theorem two_mul_integral_sum_mul_mean_eq (a : SymPairs ι → ℝ) :
    2 * ∫ p, ∑ k, 𝓊 k p.1 * separableMean (Measure.pi fun _ : ι => μ) a 𝓊 p.1 p.2 k
        ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1) =
      quenchedPosterior (Measure.pi fun _ : ι => μ) a 𝓊
          (fun p x => (∑ i, (p.1 i : ℝ) * x i) ^ 2) +
        quenchedPosterior (Measure.pi fun _ : ι => μ) a 𝓊
          (fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2) := by
  set ν := Measure.pi fun _ : ι => μ
  set P := ν.prod (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1)
  have hm : ∀ k : SymPairs ι, Measurable (𝓊 k) := measurable_pairFeature
  have hpost (p : (ι → Icc (-R) R) × (SymPairs ι → ℝ)) :=
    isProbabilityMeasure_separablePosterior (ν := Measure.pi fun _ : ι => μ)
      measurable_pairFeature a p.1 p.2
  have hb (ξ x : ι → Icc (-R) R) (i : ι) : |(ξ i : ℝ) * x i| ≤ R * R := by
    have h (y : ι → Icc (-R) R) : |(y i : ℝ)| ≤ R := abs_le.2 (y i).property
    exact abs_mul_le_mul_of_abs_le (h _) (h _)
  have hsum (ξ x : ι → Icc (-R) R) : |∑ i, (ξ i : ℝ) * x i| ≤ Fintype.card ι * (R * R) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hb ξ x i
  have hint {G : (ι → Icc (-R) R) × (SymPairs ι → ℝ) → (ι → Icc (-R) R) → ℝ}
      (hG : Measurable (Function.uncurry G)) {C : ℝ} (hC : ∀ p x, |G p x| ≤ C) :
      (∀ p, Integrable (G p) (separablePosterior ν a 𝓊 p.1 p.2)) ∧
        Integrable (fun p => ∫ x, G p x ∂separablePosterior ν a 𝓊 p.1 p.2) P := by
    refine ⟨fun p => ?_, integrable_of_measurable_bound (m := P)
      (measurable_integral_separablePosterior_joint hm a hG) (M := C) fun p => ?_⟩
    · have := hpost p
      exact integrable_of_measurable_bound (hG.comp measurable_prodMk_left) (hC p)
    · have := hpost p
      exact abs_integral_le_of_forall_abs_le _ (hC p)
  have h1 := hint (G := fun p x => (∑ i, (p.1 i : ℝ) * x i) ^ 2)
    (by simp only [Function.uncurry_def]; fun_prop)
    (C := (Fintype.card ι * (R * R)) ^ 2) fun p x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsum p.1 x) 2
  have h2 := hint (G := fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2)
    (by simp only [Function.uncurry_def]; fun_prop) (C := ∑ _i : ι, (R * R) ^ 2) fun p x => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb p.1 x i) 2
  rw [quenchedPosterior_def, quenchedPosterior_def, ← integral_add h1.2 h2.2,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have := hpost p
  have h3 (k : SymPairs ι) : Integrable (fun x => 𝓊 k p.1 * 𝓊 k x)
      (separablePosterior ν a 𝓊 p.1 p.2) :=
    (integrable_of_measurable_bound (hm k) (abs_pairFeature_le k)).const_mul _
  simp only [separableMean_def, ← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ => h3 k, ← integral_const_mul,
    ← integral_add (h1.1 p) (h2.1 p)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h := two_mul_sum_symPairs_eq (fun i j => ((p.1 i : ℝ) * x i) * ((p.1 j : ℝ) * x j))
    fun i j => mul_comm _ _
  simp only [← Finset.sum_mul_sum, ← sq] at h
  refine Eq.trans ?_ h
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun k _ => by ring)

omit [Nonempty ι] in
/-- `∑_{i ≤ j} E ⟨x_i x_j⟩²` in terms of the overlap, by the Nishimori identity. -/
private theorem two_mul_integral_sum_sq_pairMean (a : SymPairs ι → ℝ) :
    2 * ∫ p, ∑ k, separableMean (Measure.pi fun _ : ι => μ) a 𝓊 p.1 p.2 k ^ 2
        ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1) =
      quenchedPosterior (Measure.pi fun _ : ι => μ) a 𝓊
          (fun p x => (∑ i, (p.1 i : ℝ) * x i) ^ 2) +
        quenchedPosterior (Measure.pi fun _ : ι => μ) a 𝓊
          (fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2) := by
  set ν := Measure.pi fun _ : ι => μ
  set P := ν.prod (Measure.pi fun _ : SymPairs ι => gaussianReal 0 1)
  have hR2 : 0 ≤ R * R := mul_self_nonneg R
  have hm : ∀ k : SymPairs ι, Measurable (𝓊 k) := measurable_pairFeature
  have hint (k : SymPairs ι) : Integrable
      (fun p => 𝓊 k p.1 * separableMean ν a 𝓊 p.1 p.2 k) P := by
    refine integrable_of_measurable_bound (m := P) (((hm k).comp measurable_fst).mul
      (measurable_separableMean hm a k)) (M := R * R * (R * R)) fun p => ?_
    exact abs_mul_le_mul_of_abs_le (abs_pairFeature_le k _)
      (abs_separableMean_le hR2 abs_pairFeature_le a p.1 p.2 k)
  have hN (k : SymPairs ι) : ∫ p, separableMean ν a 𝓊 p.1 p.2 k ^ 2 ∂P =
      ∫ p, 𝓊 k p.1 * separableMean ν a 𝓊 p.1 p.2 k ∂P := by
    simp only [separableMean_def]
    exact (integral_signal_mul_mean_eq (ν := ν) (a := a) hm abs_pairFeature_le k).symm
  have hsq (k : SymPairs ι) : Integrable (fun p => separableMean ν a 𝓊 p.1 p.2 k ^ 2) P := by
    refine integrable_of_measurable_bound (m := P) ((measurable_separableMean hm a k).pow_const 2)
      (M := (R * R) ^ 2) fun p => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_separableMean_le hR2 abs_pairFeature_le a p.1 p.2 k) 2
  rw [integral_finsetSum _ fun k _ => hsq k]
  simp only [hN]
  rw [← integral_finsetSum _ fun k _ => hint k]
  exact two_mul_integral_sum_mul_mean_eq μ a

/-! ### The limit of the squared overlap -/

/-- The finite-size free entropy per site, as a function of the signal-to-noise ratio, has
derivative `E ⟨(x · x* / N)²⟩ / 4` up to a diagonal remainder. -/
private theorem hasDerivAt_separableFreeEntropy_spikeWigner {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun l => separableFreeEntropy (Measure.pi fun _ : ι => μ)
        (fun _ => √(l / Fintype.card ι)) 𝓊 / Fintype.card ι)
      ((quenchedPosterior (Measure.pi fun _ : ι => μ) (fun _ => √(lam / Fintype.card ι)) 𝓊
          (fun p x => (∑ i, (p.1 i : ℝ) * x i) ^ 2) +
        quenchedPosterior (Measure.pi fun _ : ι => μ) (fun _ => √(lam / Fintype.card ι)) 𝓊
          (fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2)) / (4 * (Fintype.card ι : ℝ) ^ 2)) lam := by
  set ν := Measure.pi fun _ : ι => μ
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set N := (Fintype.card ι : ℝ)
  set a : SymPairs ι → ℝ := fun _ => √(lam / N)
  have hsqrt {l : ℝ} (hl : 0 ≤ l) : √(l / N) = √l * √(1 / N) := by
    rw [← Real.sqrt_mul hl, mul_one_div]
  have ha : (fun _ : SymPairs ι => √lam * √(1 / N)) = a := by
    funext _
    exact (hsqrt hlam.le).symm
  have h := hasDerivAt_separableFreeEntropy_sqrt (ν := ν) (u := 𝓊) measurable_pairFeature
    (mul_self_nonneg R) abs_pairFeature_le (fun _ => √(1 / N)) hlam
  rw [ha] at h
  have heq : (fun l => separableFreeEntropy ν (fun _ => √(l / N)) 𝓊) =ᶠ[𝓝 lam]
      (fun l => separableFreeEntropy ν (fun _ => √l * √(1 / N)) 𝓊) := by
    filter_upwards [Ioi_mem_nhds hlam] with l hl
    simp only [hsqrt (mem_Ioi.1 hl).le]
  refine ((h.congr_of_eventuallyEq heq).div_const N).congr_deriv ?_
  rw [← two_mul_integral_sum_sq_pairMean μ a, ← Finset.mul_sum,
    ← integral_finsetSum _ fun k _ => ?_, Real.sq_sqrt (by positivity)]
  · field_simp
    ring
  · exact integrable_of_measurable_bound
      ((measurable_separableMean measurable_pairFeature a k).pow_const 2) (M := (R * R) ^ 2)
      fun p => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_separableMean_le (mul_self_nonneg R)
          abs_pairFeature_le a p.1 p.2 k) 2

/-- The finite-size free entropy per site is convex in the signal-to-noise ratio. -/
private theorem convexOn_separableFreeEntropy_spikeWigner (b : ℝ) :
    ConvexOn ℝ (Ioo 0 b) fun l =>
      separableFreeEntropy (Measure.pi fun _ : ι => μ) (fun _ => √(l / Fintype.card ι)) 𝓊 /
        Fintype.card ι := by
  have h := convexOn_separableFreeEntropy_sqrt (ν := Measure.pi fun _ : ι => μ) (u := 𝓊)
    measurable_pairFeature (mul_self_nonneg R) abs_pairFeature_le
    (c := fun _ => √(1 / Fintype.card ι)) fun _ => Real.sqrt_nonneg _
  refine ((h.subset Ioo_subset_Ioi_self (convex_Ioo _ _)).smul
    (c := (Fintype.card ι : ℝ)⁻¹) (by positivity)).congr fun l hl => ?_
  simp only [smul_eq_mul, ← Real.sqrt_mul hl.1.le, mul_one_div, inv_mul_eq_div]

end Finite

/-- The diagonal remainder is negligible after division by `N²`. -/
private theorem tendsto_quenchedPosterior_diag_div_sq {R : ℝ} (μ : Measure (Icc (-R) R))
    [IsProbabilityMeasure μ] (a : (N : ℕ) → SymPairs (Fin (N + 1)) → ℝ) :
    Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ) (a N)
        (fun (p : SymPairs (Fin (N + 1))) x => (x p.val.1 : ℝ) * x p.val.2)
        (fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2) / ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ => (R * R) ^ 2 * (1 / ((N : ℝ) + 1)))
    (fun N => ?_) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((R * R) ^ 2 : ℝ))
  have h := abs_quenchedPosterior_diag_le (ι := Fin (N + 1)) μ (a N)
  rw [Fintype.card_fin] at h
  rw [norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  push_cast
  field_simp

/-- **The squared overlap of the spiked Wigner model converges to `m₀²`**, where `m₀` maximizes the
replica-symmetric free entropy at a signal-to-noise ratio `lam > 0` at which the maximum is
differentiable in `lam`. By `countable_not_differentiableAt_sSup_spikeRSFreeEntropy` this holds for
all but countably many `lam`, and by `differentiableAt_sSup_spikeRSFreeEntropy_iff` it is equivalent
to the uniqueness of `m₀`. The expectation is over the signal, the noise and the posterior. -/
theorem tendsto_quenchedPosterior_sq_overlap_spikeWigner {R lam m₀ : ℝ} (hR : 0 ≤ R)
    (μ : Measure (Icc (-R) R)) [IsProbabilityMeasure μ] (hlam : 0 < lam)
    (hdiff : DifferentiableAt ℝ
      (fun l => sSup (spikeRSFreeEntropy (μ.map Subtype.val) l '' Icc 0 (R ^ 2))) lam)
    (hm₀ : m₀ ∈ Icc 0 (R ^ 2))
    (hmax : IsMaxOn (spikeRSFreeEntropy (μ.map Subtype.val) lam) (Icc 0 (R ^ 2)) m₀) :
    Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => (x p.val.1 : ℝ) * x p.val.2)
        (fun p x => ((∑ i, (p.1 i : ℝ) * x i) / (N + 1 : ℕ)) ^ 2)) atTop (𝓝 (m₀ ^ 2)) := by
  have : Nonempty (Icc (-R) R) := ⟨⟨0, by simpa using hR, hR⟩⟩
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_subtypeVal.aemeasurable).2
    inferInstance
  have hμ : ∀ᵐ x ∂μ.map Subtype.val, |x| ≤ R :=
    (ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_le measurable_norm measurable_const)).2
      (.of_forall fun x => abs_le.2 x.property)
  set ν := fun N : ℕ => Measure.pi fun _ : Fin (N + 1) => μ with hν
  set u := fun N : ℕ => fun (p : SymPairs (Fin (N + 1))) (x : Fin (N + 1) → Icc (-R) R) =>
    (x p.val.1 : ℝ) * x p.val.2 with hu
  set f := fun (N : ℕ) (l : ℝ) =>
    separableFreeEntropy (ν N) (fun _ => √(l / (N + 1 : ℕ))) (u N) / (N + 1 : ℕ) with hf
  set a := fun N : ℕ => fun _ : SymPairs (Fin (N + 1)) => √(lam / (N + 1 : ℕ))
  set Q := fun N : ℕ => quenchedPosterior (ν N) (a N) (u N)
    (fun p x => (∑ i, (p.1 i : ℝ) * x i) ^ 2) with hQ
  set D := fun N : ℕ => quenchedPosterior (ν N) (a N) (u N)
    (fun p x => ∑ i, ((p.1 i : ℝ) * x i) ^ 2) with hD
  have hder (N : ℕ) : HasDerivAt (f N) ((Q N + D N) / (4 * ((N + 1 : ℕ) : ℝ) ^ 2)) lam := by
    simpa only [Fintype.card_fin] using
      hasDerivAt_separableFreeEntropy_spikeWigner (ι := Fin (N + 1)) μ hlam
  have hconv (N : ℕ) : ConvexOn ℝ (Ioo 0 (2 * lam)) (f N) := by
    simpa only [Fintype.card_fin] using
      convexOn_separableFreeEntropy_spikeWigner (ι := Fin (N + 1)) μ (2 * lam)
  have hlim (l : ℝ) (hl : l ∈ Ioo 0 (2 * lam)) : Tendsto (fun N => f N l) atTop
      (𝓝 (sSup (spikeRSFreeEntropy (μ.map Subtype.val) l '' Icc 0 (R ^ 2)))) := by
    refine (tendsto_integral_log_spikeWignerZ hμ hl.1.le).congr fun N => ?_
    rw [integral_log_spikeWignerZ_eq, Fintype.card_fin]
  have hd := tendsto_deriv_of_convexOn_tendsto_sSup_image (x := lam) ⟨hlam, by linarith⟩
    (.of_forall hconv) (.of_forall hder) hlim hdiff
    (eventually_bddAbove_spikeRSFreeEntropy hμ hlam) hm₀ hmax
    (hasDerivAt_spikeRSFreeEntropy_of_isMaxOn hμ hlam hm₀ hmax)
  have hD0 : Tendsto (fun N : ℕ => D N / ((N + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_quenchedPosterior_diag_div_sq μ a
  have key := (hd.const_mul 4).sub hD0
  rw [show 4 * (m₀ ^ 2 / 4) - 0 = m₀ ^ 2 by ring] at key
  refine key.congr fun N => ?_
  have hsq : quenchedPosterior (ν N) (a N) (u N)
      (fun p x => ((∑ i, (p.1 i : ℝ) * x i) / (N + 1 : ℕ)) ^ 2) =
        Q N / ((N + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [hQ, quenchedPosterior_def, div_pow, integral_div]
  rw [hsq]
  field_simp
  ring

/-- **A positive limit of the squared overlap above the threshold.** For signs `±1` with equal
probability there is a countable set of signal-to-noise ratios such that, for all other `lam > 1`,
the second moment of the overlap converges to the square of a positive number, the unique maximizer
of the replica-symmetric free entropy. -/
theorem exists_countable_forall_tendsto_sq_overlap_rademacher (μ : Measure (Icc (-1 : ℝ) 1))
    [IsProbabilityMeasure μ]
    (hμ : μ.map Subtype.val = TauCeti.Probability.rademacherMeasure) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ lam > 1, lam ∉ S → ∃ m₀ > 0,
      Tendsto (fun N : ℕ => quenchedPosterior (Measure.pi fun _ : Fin (N + 1) => μ)
        (fun _ => √(lam / (N + 1 : ℕ)))
        (fun (p : SymPairs (Fin (N + 1))) x => (x p.val.1 : ℝ) * x p.val.2)
        (fun p x => ((∑ i, (p.1 i : ℝ) * x i) / (N + 1 : ℕ)) ^ 2)) atTop (𝓝 (m₀ ^ 2)) := by
  refine ⟨_, countable_not_differentiableAt_sSup_spikeRSFreeEntropy
      TauCeti.Probability.ae_abs_le_one_rademacherMeasure,
    fun lam hlam hS => ?_⟩
  have hlam0 : 0 < lam := one_pos.trans hlam
  have hdiff := not_not.1 fun h => hS ⟨hlam0, h⟩
  obtain ⟨m₀, ⟨hm₀, hmax⟩, -⟩ :=
    (differentiableAt_sSup_spikeRSFreeEntropy_iff
      TauCeti.Probability.ae_abs_le_one_rademacherMeasure hlam0).1 hdiff
  refine ⟨m₀, pos_of_isMaxOn_spikeRSFreeEntropy_rademacher hlam (by simpa using hm₀)
    (by simpa using hmax), ?_⟩
  rw [← hμ] at hdiff hmax
  exact tendsto_quenchedPosterior_sq_overlap_spikeWigner zero_le_one μ hlam0 hdiff hm₀ hmax

end ProbabilityTheory
