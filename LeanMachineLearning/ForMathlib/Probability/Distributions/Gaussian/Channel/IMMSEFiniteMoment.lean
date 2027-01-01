/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.MeasureTheory.Function.L1Space.Integrable
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.IMMSE
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
import LeanMachineLearning.ForMathlib.Analysis.Convex.BoundedSupportingSlope
import LeanMachineLearning.ForMathlib.Analysis.Convex.QuadraticPerturbation
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.ContinuousSelection
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.PriorComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableIMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparablePosteriorMoments
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance

/-!
# The I-MMSE theorem for a prior with a finite second moment

`IMMSE.lean` proves Theorem 14 of Krzakala--Zdeborová for a prior supported in `[-R, R]`. Here
the support assumption is replaced by the book's: a finite second moment. A scalar channel whose
input is a random variable `X` is a separable channel with the single feature `X`. So the results
are cases of the general ones in `PriorComparison.lean`, `SeparableMMSE.lean` and
`SeparableIMMSE.lean`.

## Main results

* `ProbabilityTheory.scalarChannelFreeEntropy_map_eq`,
  `ProbabilityTheory.integral_scalarChannel_map_eq`: a scalar channel as a separable channel.
* `ProbabilityTheory.abs_scalarChannelFreeEntropy_map_sub_le`: the comparison of two scalar
  channels.
* `ProbabilityTheory.tendsto_scalarChannelFreeEntropy`,
  `ProbabilityTheory.tendsto_integral_scalarChannel_observable`: continuity in the prior and SNR.
* `ProbabilityTheory.hasDerivAt_scalarChannelFreeEntropy`: `F'(lam) = q(lam) / 2`.
* `ProbabilityTheory.scalarChannelMMSE_eq`: `MMSE(lam) = 𝔼 [X²] - q(lam)`.
* `ProbabilityTheory.hasDerivAt_scalarChannelMutualInfo`: the I-MMSE theorem.
* `ProbabilityTheory.convexOn_scalarChannelFreeEntropy`,
  `ProbabilityTheory.concaveOn_scalarChannelMutualInfo`.
* `ProbabilityTheory.scalarChannelFreeEntropy_add_mul_sub_le`,
  `ProbabilityTheory.lipschitzOnWith_scalarChannelFreeEntropy`: supporting lines and the Lipschitz
  constant on `[0, ∞)`.

## References

* F. Krzakala and L. Zdeborová, *Statistical physics of inference*, Chapter 7, Section 7.2.5.
* D. Guo, S. Shamai, and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*, IEEE Trans. Inform. Theory **51** (2005), 1261--1282.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {μ : Measure ℝ} {lam : ℝ}

/-- A finite measure on the line with a fourth moment has a second moment. -/
theorem integrable_sq_of_integrable_pow_four [IsFiniteMeasure μ]
    (h4 : Integrable (fun x => x ^ 4) μ) : Integrable (fun x => x ^ 2) μ :=
  ((integrable_const 1).add h4).mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [norm_of_nonneg (sq_nonneg x), Pi.add_apply]
    linarith only [sq_nonneg (x ^ 2 - 1), sq_nonneg (x ^ 2)])

/-- The second moment of a probability law on `[-R, R]` is at most `R²`. -/
theorem integral_sq_le_sq_of_ae_abs_le [IsProbabilityMeasure μ] {R : ℝ}
    (hμ : ∀ᵐ x ∂μ, |x| ≤ R) : ∫ x, x ^ 2 ∂μ ≤ R ^ 2 :=
  (integral_mono_ae (TauCeti.integrable_pow_of_ae_abs_le hμ 2) (integrable_const (R ^ 2))
    (hμ.mono fun x hx => sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2)).trans_eq (by simp)

/-! ### A scalar channel is a separable channel with one feature -/

section OneFeature

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {s : ℝ}

/-- The log-likelihood of the scalar channel in the form of the separable channel. -/
private theorem scalarChannelEnergy_eq (hs : 0 ≤ s) (x y : ℝ) :
    √s * x * y - s * x ^ 2 / 2 = y * (√s * x) - (√s * x) ^ 2 / 2 := by
  rw [mul_pow, sq_sqrt hs]
  ring

/-- The posterior mean of a scalar channel with the input `X` is the posterior mean of the separable
channel with the single feature `X`. -/
theorem separableMean_unit_eq (hX : Measurable X) (hs : 0 ≤ s) (ξ : α) (z : Unit → ℝ) :
    separableMean ν (fun _ : Unit => √s) (fun _ => X) ξ z () =
      postMean[ν.map X, s, (√s * X ξ + z ())] := by
  rw [separableMean_def, separablePosterior_def, ← map_tilted_comp_of_aemeasurable
    hX.aemeasurable (by fun_prop), integral_map (f := fun x : ℝ => x) hX.aemeasurable
      aestronglyMeasurable_id]
  simp [Function.comp_def, scalarChannelEnergy_eq hs]

private theorem separableLogZ_unit_eq (hX : Measurable X) (hs : 0 ≤ s) (ξ : α) (z : Unit → ℝ) :
    separableLogZ ν (fun _ : Unit => √s) (fun _ => X) ξ z =
      log (Z[ν.map X, s, (√s * X ξ + z ())]) := by
  rw [separableLogZ_def, integral_map hX.aemeasurable (by fun_prop)]
  simp [scalarChannelEnergy_eq hs]

private theorem measurePreserving_unit [IsProbabilityMeasure ν] (hX : Measurable X) :
    MeasurePreserving (fun p : α × (Unit → ℝ) => (X p.1, p.2 ()))
      (ν.prod (Measure.pi fun _ : Unit => gaussianReal 0 1)) ((ν.map X).prod (gaussianReal 0 1)) :=
  (hX.measurePreserving ν).prod (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ())

/-- **Expected observables of a scalar channel** with the input `X` are expected observables of the
separable channel with the single feature `X`. -/
theorem integral_scalarChannel_map_eq [IsProbabilityMeasure ν] (hX : Measurable X) (hs : 0 ≤ s)
    {φ : ℝ → ℝ → ℝ} (hφ : Measurable fun q : ℝ × ℝ => φ q.1 q.2) :
    ∫ p : ℝ × ℝ, φ p.1 (postMean[ν.map X, s, (√s * p.1 + p.2)])
        ∂(ν.map X).prod (gaussianReal 0 1) =
      ∫ p : α × (Unit → ℝ), φ (X p.1) (separableMean ν (fun _ => √s) (fun _ => X) p.1 p.2 ())
        ∂ν.prod (Measure.pi fun _ : Unit => gaussianReal 0 1) := by
  have hm : Measurable fun y => postMean[ν.map X, s, y] :=
    measurable_integral_tilted (e := fun y x => √s * x * y - s * x ^ 2 / 2) (by fun_prop)
      measurable_id
  simp only [separableMean_unit_eq hX hs]
  exact ((measurePreserving_unit hX).integral_comp_of_aestronglyMeasurable
    (g := fun p : ℝ × ℝ => φ p.1 (postMean[ν.map X, s, (√s * p.1 + p.2)]))
    (hφ.comp (measurable_fst.prodMk (hm.comp (by fun_prop)))).aestronglyMeasurable).symm

/-- **The scalar channel as a separable channel with one feature** `X`, which is square-integrable.
-/
theorem scalarChannelFreeEntropy_map_eq [IsProbabilityMeasure ν] (hX : Measurable X)
    (h2 : MemLp X 2 ν) (hs : 0 ≤ s) :
    scalarChannelFreeEntropy (ν.map X) s =
      separableFreeEntropy ν (fun _ : Unit => √s) fun _ => X := by
  have hm : Measurable fun y => log (Z[ν.map X, s, y]) :=
    (StronglyMeasurable.integral_prod_right' (ν := ν.map X)
      (f := fun q : ℝ × ℝ => exp (√s * q.2 * q.1 - s * q.2 ^ 2 / 2))
      (by fun_prop : Measurable _).stronglyMeasurable).measurable.log
  rw [scalarChannelFreeEntropy_def, separableFreeEntropy_def, ← integral_prod _
    (integrable_separableLogZ_of_memLp_two (fun _ => hX) (fun _ => h2) _)]
  simp only [separableLogZ_unit_eq hX hs]
  exact ((measurePreserving_unit hX).integral_comp_of_aestronglyMeasurable
    (g := fun p : ℝ × ℝ => log (Z[ν.map X, s, (√s * p.1 + p.2)]))
    (hm.comp (by fun_prop)).aestronglyMeasurable).symm

/-- **Scaling of the overlap of the scalar channel**: if the input is multiplied by `c ≥ 0`, then
the overlap at `s` is `c²` times the overlap of the original input at `c² s`. -/
theorem scalarChannelOverlap_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 ≤ c) (hs : 0 ≤ s) :
    scalarChannelOverlap (μ.map (c * ·)) s = c ^ 2 * scalarChannelOverlap μ (c ^ 2 * s) := by
  have h1 := integral_scalarChannel_map_eq (ν := μ) (X := (c * ·)) (by fun_prop) hs
    (φ := fun _ m => m ^ 2) (by fun_prop)
  have h2 := integral_scalarChannel_map_eq (ν := μ) measurable_id
    (mul_nonneg (sq_nonneg c) hs) (φ := fun _ m => m ^ 2) (by fun_prop)
  rw [Measure.map_id] at h2
  simp only [scalarChannelOverlap_def]
  rw [h1, h2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [separableMean_def, separablePosterior_def, mul_pow, id_eq, sqrt_mul (sq_nonneg c),
    sqrt_sq hc, mul_left_comm _ c, mul_assoc]
  exact (congrArg (· ^ 2) (integral_const_mul c _)).trans (mul_pow _ _ _)

variable [IsProbabilityMeasure ν]

/-- **Comparison of two scalar channels** with square-integrable inputs `X` and `X'`, whose second
moments are at most `M` and whose squared distance in `L²` is at most `D`. -/
theorem abs_scalarChannelFreeEntropy_map_sub_le {X X' : α → ℝ} (hX : Measurable X)
    (hX' : Measurable X') (h2 : MemLp X 2 ν) (h2' : MemLp X' 2 ν) {s : ℝ} (hs : 0 ≤ s) {M D : ℝ}
    (hM : ∫ x, X x ^ 2 ∂ν ≤ M) (hM' : ∫ x, X' x ^ 2 ∂ν ≤ M) (hD : ∫ x, (X x - X' x) ^ 2 ∂ν ≤ D) :
    |scalarChannelFreeEntropy (ν.map X) s - scalarChannelFreeEntropy (ν.map X') s| ≤
      s * (√M * √D) := by
  rw [scalarChannelFreeEntropy_map_eq hX h2 hs, scalarChannelFreeEntropy_map_eq hX' h2' hs]
  refine (abs_separableFreeEntropy_sub_le (fun _ => hX) (fun _ => hX') (fun _ => h2) (fun _ => h2')
    (fun _ : Unit => √s) (M := s * M) (D := s * D) ?_ ?_ ?_).trans_eq ?_
  · simpa [sq_sqrt hs] using mul_le_mul_of_nonneg_left hM hs
  · simpa [sq_sqrt hs] using mul_le_mul_of_nonneg_left hM' hs
  · simpa [sq_sqrt hs] using mul_le_mul_of_nonneg_left hD hs
  · rw [sqrt_mul hs, sqrt_mul hs, mul_mul_mul_comm, mul_self_sqrt hs]

end OneFeature

/-! ### Continuity in the prior and the signal-to-noise ratio -/

section Approximation

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ → ℝ} {s : ι → ℝ}
  (ha : ∀ i, Measurable (a i)) (hax : ∀ i x, |a i x| ≤ |x|)
  (halim : ∀ x, Tendsto (fun i => a i x) l (𝓝 x))
  (hs : ∀ i, 0 ≤ s i) (hslim : Tendsto s l (𝓝 lam))

variable [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ) (hlam : 0 ≤ lam)
include ha hax halim hs hslim h2 hlam

/-- **Continuity of the free entropy** jointly in the prior and the SNR. -/
theorem tendsto_scalarChannelFreeEntropy :
    Tendsto (fun i => scalarChannelFreeEntropy (μ.map (a i)) (s i)) l
      (𝓝 (scalarChannelFreeEntropy μ lam)) := by
  have hL : MemLp id 2 μ := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2
  have hLa (i : ι) : MemLp (a i) 2 μ :=
    hL.mono (ha i).aestronglyMeasurable (.of_forall (hax i))
  have hsq : Tendsto (fun i => ∫ x, (id x - a i x) ^ 2 ∂μ) l (𝓝 0) := by
    have h : Tendsto (fun i => ∫ x, (id x - a i x) ^ 2 ∂μ) l (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * x ^ 2)
        (.of_forall fun i => ((measurable_id.sub (ha i)).pow_const 2).aestronglyMeasurable)
        (.of_forall fun i => .of_forall fun x => ?_) (h2.const_mul 4) (.of_forall fun x => ?_)
      · rw [norm_of_nonneg (sq_nonneg _), id_eq]
        linarith only [sq_le_sq.2 (hax i x), sq_nonneg (x + a i x)]
      · simpa using ((halim x).const_sub x).pow 2
    simpa using h
  have h := tendsto_separableFreeEntropy (ν := μ) (u := fun _ : Unit => id) (fun _ => measurable_id)
    (fun _ => hL) (fun i _ => ha i) (fun i _ => hLa i) (fun _ => hslim.sqrt) fun _ => hsq
  rw [← scalarChannelFreeEntropy_map_eq measurable_id hL hlam, Measure.map_id] at h
  exact h.congr fun i => (scalarChannelFreeEntropy_map_eq (ha i) (hLa i) (hs i)).symm

/-- **Continuity of expected observables with quadratic growth** jointly in the prior and the SNR:
`𝔼 [φ(x₀, ⟨x⟩)]` passes to the limit. -/
theorem tendsto_integral_scalarChannel_observable {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous fun q : ℝ × ℝ => φ q.1 q.2) {C : ℝ}
    (hC : ∀ x m, |φ x m| ≤ C * (1 + x ^ 2 + m ^ 2)) :
    Tendsto (fun i => ∫ p : ℝ × ℝ,
        φ p.1 (postMean[μ.map (a i), s i, (√(s i) * p.1 + p.2)])
          ∂(μ.map (a i)).prod (gaussianReal 0 1)) l
      (𝓝 (∫ p : ℝ × ℝ, φ p.1 (postMean[μ, lam, (√lam * p.1 + p.2)])
        ∂μ.prod (gaussianReal 0 1))) := by
  have h := tendsto_integral_comp_integral_separablePosterior (ν := μ) (g := id)
    (u := fun _ : Unit => id) (v := fun i _ => a i) hφ hC (fun _ => measurable_id) (fun i _ => ha i)
    ha measurable_id ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2) hax
    (fun _ => hslim.sqrt) (fun _ => halim) halim
  have h0 := integral_scalarChannel_map_eq (ν := μ) measurable_id hlam hφ.measurable
  simp only [separableMean_def] at h0
  rw [← h0, Measure.map_id] at h
  refine h.congr fun i => ?_
  rw [integral_scalarChannel_map_eq (ha i) (hs i) hφ.measurable]
  simp only [separableMean_def]

end Approximation

/-! ### The I-MMSE theorem -/

section Limit

variable [IsProbabilityMeasure μ] (h2 : Integrable (fun x => x ^ 2) μ)
include h2

omit [IsProbabilityMeasure μ] h2 in
private theorem tendsto_max_zero_nhdsWithin {t₀ : ℝ} :
    Tendsto (fun t => max t 0) (𝓝[Ici 0] t₀) (𝓝 t₀) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
    (eventually_nhdsWithin_of_forall fun _ ht => (max_eq_left (mem_Ici.1 ht)).symm)

/-- The free entropy is continuous in the SNR on `[0, ∞)`. -/
theorem continuousOn_scalarChannelFreeEntropy :
    ContinuousOn (scalarChannelFreeEntropy μ) (Ici 0) := fun t₀ ht₀ => by
  have h := tendsto_scalarChannelFreeEntropy (μ := μ) (l := 𝓝[Ici 0] t₀) (a := fun _ => id)
    (s := fun t => max t 0) (lam := t₀) (fun _ => measurable_id) (fun _ _ => le_rfl)
    (fun _ => tendsto_const_nhds) (fun _ => le_max_right _ _)
    tendsto_max_zero_nhdsWithin h2 ht₀
  simp only [Measure.map_id] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [max_eq_left (mem_Ici.1 ht)]

/-- The overlap is continuous in the SNR on `[0, ∞)`. -/
theorem continuousOn_scalarChannelOverlap :
    ContinuousOn (scalarChannelOverlap μ) (Ici 0) := fun t₀ ht₀ => by
  have h := tendsto_integral_scalarChannel_observable (μ := μ) (l := 𝓝[Ici 0] t₀)
    (a := fun _ => id) (s := fun t => max t 0) (lam := t₀) (fun _ => measurable_id)
    (fun _ _ => le_rfl) (fun _ => tendsto_const_nhds) (fun _ => le_max_right _ _)
    tendsto_max_zero_nhdsWithin h2 ht₀ (φ := fun _ m => m ^ 2) (by fun_prop) (C := 1)
    (fun x m => by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg x])
  simp only [Measure.map_id, ← scalarChannelOverlap_def] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
  rw [max_eq_left (mem_Ici.1 ht)]

/-- The free entropy and the overlap as quantities of the separable channel with the feature `x`. -/
private theorem scalarChannel_eq_separable {t : ℝ} (ht : 0 ≤ t) :
    scalarChannelFreeEntropy μ t =
        separableFreeEntropy μ (fun _ : Unit => √(0 + t * 1)) (fun _ => id) ∧
      scalarChannelOverlap μ t = ∫ p, separableMean μ (fun _ : Unit => √(0 + t * 1)) (fun _ => id)
        p.1 p.2 () ^ 2 ∂μ.prod (Measure.pi fun _ : Unit => gaussianReal 0 1) := by
  have hF := scalarChannelFreeEntropy_map_eq (ν := μ) measurable_id
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2) ht
  have hq := integral_scalarChannel_map_eq (ν := μ) measurable_id ht (φ := fun _ m => m ^ 2)
    (by fun_prop)
  rw [Measure.map_id] at hF hq
  simp only [mul_one, zero_add]
  exact ⟨hF, hq⟩

/-- `q ≤ 𝔼 [X²]`. -/
theorem scalarChannelOverlap_le {t : ℝ} (ht : 0 ≤ t) :
    scalarChannelOverlap μ t ≤ ∫ x, x ^ 2 ∂μ := by
  rw [(scalarChannel_eq_separable h2 ht).2]
  simp only [separableMean_def]
  exact integral_sq_integral_separablePosterior_le (fun _ => measurable_id) measurable_id
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2) _

omit [IsProbabilityMeasure μ] h2 in
/-- At signal-to-noise ratio zero the free entropy is zero. -/
theorem scalarChannelFreeEntropy_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    scalarChannelFreeEntropy μ 0 = 0 := by
  simp [scalarChannelFreeEntropy_def]

omit [IsProbabilityMeasure μ] h2 in
/-- At signal-to-noise ratio zero the overlap is the square of the mean of the prior. -/
theorem scalarChannelOverlap_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    scalarChannelOverlap μ 0 = (∫ x, x ∂μ) ^ 2 := by
  simp [scalarChannelOverlap_def]

omit h2 [IsProbabilityMeasure μ] in
theorem scalarChannelOverlap_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ scalarChannelOverlap μ t := by
  rw [scalarChannelOverlap_def]
  exact integral_nonneg fun _ => sq_nonneg _

/-- **Supporting lines of the free entropy**: `F(s) + q(s) / 2 * (t - s) ≤ F(t)` for all `s, t ≥ 0`,
also at the end point `0`. -/
theorem scalarChannelFreeEntropy_add_mul_sub_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    scalarChannelFreeEntropy μ s + scalarChannelOverlap μ s / 2 * (t - s) ≤
      scalarChannelFreeEntropy μ t := by
  have h := separableFreeEntropy_add_mul_sub_le (ν := μ) (u := fun _ : Unit => id)
    (fun _ => measurable_id) (fun _ => (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2)
    (b := fun _ => 0) (c := fun _ => 1) (fun _ => le_rfl) (fun _ => zero_le_one) hs ht
  rw [← (scalarChannel_eq_separable h2 hs).1, ← (scalarChannel_eq_separable h2 ht).1] at h
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    ← (scalarChannel_eq_separable h2 hs).2] at h
  linarith only [h]

/-- **`F'(lam) = q(lam) / 2`** (7.43) for every prior with a finite second moment. -/
theorem hasDerivAt_scalarChannelFreeEntropy (hlam : 0 < lam) :
    HasDerivAt (scalarChannelFreeEntropy μ) (scalarChannelOverlap μ lam / 2) lam :=
  hasDerivAt_of_continuousAt_of_le (Ici_mem_nhds hlam) (g := fun t => scalarChannelOverlap μ t / 2)
    (fun _ hs _ ht => scalarChannelFreeEntropy_add_mul_sub_le h2 hs ht)
    (((continuousOn_scalarChannelOverlap h2).continuousAt (Ici_mem_nhds hlam)).div_const 2)

/-- The integrated form `F(c) - F(b) = ∫_b^c q / 2` of (7.43). -/
theorem scalarChannelFreeEntropy_sub_eq_integral_overlap {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    scalarChannelFreeEntropy μ c - scalarChannelFreeEntropy μ b =
      ∫ t in b..c, scalarChannelOverlap μ t / 2 := by
  have hpos : uIcc b c ⊆ Ioi 0 := fun t ht => (lt_min hb hc).trans_le ht.1
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_scalarChannelFreeEntropy h2 (hpos ht))
    (((continuousOn_scalarChannelOverlap h2).mono
      (hpos.trans Ioi_subset_Ici_self)).div_const 2).intervalIntegrable).symm

/-- **Nishimori identity** `𝔼 [x₀ ⟨x⟩] = 𝔼 [⟨x⟩²]` for every prior with a finite second moment. -/
theorem integral_mul_scalarChannelPosteriorMean_eq_overlap (hlam : 0 ≤ lam) :
    ∫ p : ℝ × ℝ, p.1 * postMean[μ, lam, (√lam * p.1 + p.2)] ∂μ.prod (gaussianReal 0 1) =
      scalarChannelOverlap μ lam := by
  have h := integral_scalarChannel_map_eq (ν := μ) measurable_id hlam (φ := fun x m => x * m)
    (by fun_prop)
  rw [Measure.map_id] at h
  rw [h, (scalarChannel_eq_separable h2 hlam).2]
  simp only [separableMean_def, mul_one, zero_add]
  exact integral_mul_integral_separablePosterior_eq (fun _ => measurable_id) _ measurable_id
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2)

/-- `MMSE(lam) = 𝔼 [X²] - q(lam)` for every prior with a finite second moment. -/
theorem scalarChannelMMSE_eq (hlam : 0 ≤ lam) :
    scalarChannelMMSE μ lam = (∫ x, x ^ 2 ∂μ) - scalarChannelOverlap μ lam := by
  have h := integral_scalarChannel_map_eq (ν := μ) measurable_id hlam (φ := fun x m => (x - m) ^ 2)
    (by fun_prop)
  rw [Measure.map_id] at h
  rw [scalarChannelMMSE_def, h, (scalarChannel_eq_separable h2 hlam).2]
  simp only [mul_one, zero_add]
  exact integral_sq_sub_separableMean_eq (u := fun _ : Unit => id) (fun _ => measurable_id) _ ()
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 h2)

/-- **The I-MMSE theorem** (Theorem 14, (7.42)) for every prior with a finite second moment. -/
theorem hasDerivAt_scalarChannelMutualInfo (hlam : 0 < lam) :
    HasDerivAt (scalarChannelMutualInfo μ) (scalarChannelMMSE μ lam / 2) lam := by
  have h := (((hasDerivAt_id lam).mul_const (∫ x, x ^ 2 ∂μ)).div_const 2).sub
    (hasDerivAt_scalarChannelFreeEntropy h2 hlam)
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · rw [scalarChannelMutualInfo_def, Pi.sub_apply, id_eq]
  · rw [scalarChannelMMSE_eq h2 hlam.le]
    ring

/-- Convexity of the free entropy (Exercise 7.3) for every prior with a finite second moment. -/
theorem convexOn_scalarChannelFreeEntropy :
    ConvexOn ℝ (Ici 0) (scalarChannelFreeEntropy μ) :=
  convexOn_of_forall_exists_add_mul_sub_le (convex_Ici 0) fun _ hs =>
    ⟨_, fun _ ht => scalarChannelFreeEntropy_add_mul_sub_le h2 hs ht⟩

/-- Concavity of the mutual information (Exercise 7.3) for every prior with a finite second
moment. -/
theorem concaveOn_scalarChannelMutualInfo :
    ConcaveOn ℝ (Ici 0) (scalarChannelMutualInfo μ) := by
  have hlin : ConcaveOn ℝ (Ici 0) fun t : ℝ => t * (∫ x, x ^ 2 ∂μ) / 2 := by
    refine ⟨convex_Ici 0, fun x _ y _ α β _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    ring
  exact (hlin.sub (convexOn_scalarChannelFreeEntropy h2)).congr
    fun t _ => (scalarChannelMutualInfo_def μ t).symm

/-- **The overlap is nondecreasing in the signal-to-noise ratio**, for every prior with a finite
second moment. -/
theorem monotoneOn_scalarChannelOverlap_Ici : MonotoneOn (scalarChannelOverlap μ) (Ici 0) := by
  intro x hx y hy hxy
  have h := monotoneOn_of_forall_add_mul_sub_le (d := fun t => scalarChannelOverlap μ t / 2)
    (fun x hx y hy => scalarChannelFreeEntropy_add_mul_sub_le h2 hx hy) hx hy hxy
  dsimp only at h
  linarith

/-- **The overlap is at least the square of the mean of the prior**, which is its value at
signal-to-noise ratio zero. -/
theorem sq_integral_le_scalarChannelOverlap {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, x ∂μ) ^ 2 ≤ scalarChannelOverlap μ t :=
  (scalarChannelOverlap_zero μ).symm.trans_le
    (monotoneOn_scalarChannelOverlap_Ici h2 self_mem_Ici ht ht)

/-- The free entropy is Lipschitz on `[0, ∞)` with constant `𝔼 [X²] / 2`. -/
theorem lipschitzOnWith_scalarChannelFreeEntropy :
    LipschitzOnWith (Real.toNNReal ((∫ x, x ^ 2 ∂μ) / 2)) (scalarChannelFreeEntropy μ) (Ici 0) := by
  refine LipschitzOnWith.of_le_add_mul' _ fun s hs t ht => ?_
  have h := scalarChannelFreeEntropy_add_mul_sub_le h2 hs ht
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self (s - t))
    (div_nonneg (scalarChannelOverlap_nonneg μ s) zero_le_two)
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (scalarChannelOverlap_le h2 hs) zero_le_two) (abs_nonneg (s - t))
  rw [Real.dist_eq]
  linarith

end Limit

end ProbabilityTheory
