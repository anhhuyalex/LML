/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.OverlapSideChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.RandomPriorOverlapConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableIMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableMMSE
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignalPlusNoiseLaw
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.Tilted
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDerivative.ConvexDerivativeVariance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Overlap concentration for an inference problem given by its likelihood

An inference problem is often given by a likelihood: the data `ω` and the hidden variable `x` have
the density `exp (E ω x)` with respect to a product `ρ ⊗ μ` of a reference measure and the prior.
We add a Gaussian side channel, which observes `√t * v j x + z j` for bounded features `v j` of the
hidden variable. If the log-partition function has a small variance, then the overlap
`∑ j, v j x * v j x'` of the hidden variable and a sample `x'` from the posterior concentrates, on
average over the strength `t` of the side channel.

The data without the side channel give a posterior `μ.tilted (E ω)`, which is a prior for the side
channel. So the theorem follows from the one for a prior that depends on the disorder.

## Main declarations

* `ProbabilityTheory.sideChannelEnergy`: the log-likelihood with the side channel.
* `ProbabilityTheory.measurePreserving_sideChannel`: the joint law with the side channel is the
  signal plus independent Gaussian noise.
* `ProbabilityTheory.integral_log_sideChannelEnergy_add_mul_sub_le`: half of the mean overlap is the
  slope of a supporting line of the free entropy in the strength of the side channel.
* `ProbabilityTheory.integral_integral_tilted_overlap_pow_nonneg_and_mono`: the moments of the
  overlap are nonnegative, and nondecreasing in the strength of the side channel.
* `ProbabilityTheory.intervalIntegral_integral_tilted_sq_overlap_sub_mean_le`: the concentration of
  the overlap.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
  Appendix E.2: the case of generalized linear models.
-/

public section

open MeasureTheory Real Set

namespace ProbabilityTheory

variable {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι] {ρ : Measure Ω}
  [SFinite ρ] {μ : Measure X} [IsProbabilityMeasure μ] {E : Ω → X → ℝ} {v : ι → X → ℝ}

/-- **The log-likelihood with a Gaussian side channel.** The data `r.1` have the log-likelihood
`E r.1 x` at the hidden variable `x`, and `r.2 j` is an observation of `a * v j x` with independent
standard Gaussian noise. -/
noncomputable def sideChannelEnergy (E : Ω → X → ℝ) (v : ι → X → ℝ) (a : ℝ) (r : Ω × (ι → ℝ))
    (x : X) : ℝ :=
  E r.1 x + ∑ j, (r.2 j * (a * v j x) - (a * v j x) ^ 2 / 2)

omit [MeasurableSpace Ω] [MeasurableSpace X] in
theorem sideChannelEnergy_def (E : Ω → X → ℝ) (v : ι → X → ℝ) (a : ℝ) (r : Ω × (ι → ℝ))
    (x : X) : sideChannelEnergy E v a r x =
      E r.1 x + ∑ j, (r.2 j * (a * v j x) - (a * v j x) ^ 2 / 2) := (rfl)

theorem measurable_sideChannelEnergy (hE : Measurable (Function.uncurry E))
    (hv : ∀ j, Measurable (v j)) (a : ℝ) :
    Measurable (Function.uncurry (sideChannelEnergy E v a)) := by
  have h1 : Measurable fun p : (Ω × (ι → ℝ)) × X => E p.1.1 p.2 :=
    hE.comp (f := fun p : (Ω × (ι → ℝ)) × X => (p.1.1, p.2)) (by fun_prop)
  simp only [Function.uncurry_def, sideChannelEnergy_def]
  fun_prop

/-- The joint law of the data, the side channel and the hidden variable. -/
local notation "J[" ρ "," μ "," E "," v "," a "]" => Measure.withDensity
  (Measure.prod (Measure.prod ρ (Measure.pi fun _ => gaussianReal 0 1)) μ)
  fun p => ENNReal.ofReal (exp (sideChannelEnergy E v a (Prod.fst p) (Prod.snd p)))

/-- **The side channel is the signal plus independent Gaussian noise.** First draw the data and the
hidden variable with the density `exp E`, then the noise `z` of the side channel. The data, the
observation `z + a * v x` and the hidden variable have the joint density
`exp (sideChannelEnergy E v a)`. -/
theorem measurePreserving_sideChannel (hE : Measurable (Function.uncurry E))
    (hv : ∀ j, Measurable (v j)) (a : ℝ) :
    MeasurePreserving (fun p : (Ω × X) × (ι → ℝ) =>
        ((p.1.1, fun j => p.2 j + a * v j p.1.2), p.1.2))
      (((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))).prod
        (Measure.pi fun _ => gaussianReal 0 1)) J[ρ,μ,E,v,a] := by
  set γ : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hEe : Measurable fun p : Ω × X => ENNReal.ofReal (exp (E p.1 p.2)) := hE.exp.ennreal_ofReal
  have h1 := measurePreserving_add_signal_pi_gaussianReal (ι := ι)
    (m := (ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)))
    (u := fun q j => a * v j q.2) (by fun_prop)
  have hR : MeasurePreserving (fun p : (ι → ℝ) × (Ω × X) => ((p.2.1, p.1), p.2.2))
      (γ.prod (ρ.prod μ)) ((ρ.prod γ).prod μ) :=
    ((Measure.measurePreserving_swap (μ := γ) (ν := ρ)).prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc γ ρ μ).symm
  have hS : Measurable fun p : (ι → ℝ) × (Ω × X) => ENNReal.ofReal
      (exp (∑ j, (p.1 j * (a * v j p.2.2) - (a * v j p.2.2) ^ 2 / 2))) := by fun_prop
  have h2 := hR.withDensity_comp
    (measurable_sideChannelEnergy hE hv a).exp.ennreal_ofReal.aemeasurable
  have e : (γ.prod ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)))).withDensity
      (fun p => ENNReal.ofReal
        (exp (∑ j, (p.1 j * (a * v j p.2.2) - (a * v j p.2.2) ^ 2 / 2)))) =
      (γ.prod (ρ.prod μ)).withDensity ((fun p => ENNReal.ofReal
        (exp (sideChannelEnergy E v a p.1 p.2))) ∘ fun p => ((p.2.1, p.1), p.2.2)) := by
    have hEs : Measurable fun p : (ι → ℝ) × (Ω × X) => ENNReal.ofReal (exp (E p.2.1 p.2.2)) :=
      hEe.comp measurable_snd
    rw [prod_withDensity_right hEe, ← withDensity_mul _ hEs hS]
    congr 1
    funext p
    simp only [Pi.mul_apply, Function.comp_apply, sideChannelEnergy_def]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  rw [e] at h1
  exact (h2.comp h1).comp Measure.measurePreserving_swap

/-- If the joint law with the side channel is a probability measure, then so is the joint law of the
data and the hidden variable without the side channel. -/
theorem isProbabilityMeasure_withDensity_exp_of_sideChannel (hE : Measurable (Function.uncurry E))
    (hv : ∀ j, Measurable (v j)) {a : ℝ} (h : IsProbabilityMeasure J[ρ,μ,E,v,a]) :
    IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))) := by
  have h3 := (measurePreserving_sideChannel (ρ := ρ) (μ := μ) hE hv a).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ, h.measure_univ, ← univ_prod_univ, Measure.prod_prod] at h3
  exact ⟨by simpa using h3⟩

omit [IsProbabilityMeasure μ] in
/-- The posterior given the data, as a Markov kernel. -/
private theorem exists_kernel_eq_tilted [NeZero μ] (hE : Measurable (Function.uncurry E))
    (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ) :
    ∃ κ : Kernel Ω X, (∀ ω, κ ω = μ.tilted (E ω)) ∧ IsMarkovKernel κ :=
  ⟨⟨fun ω => μ.tilted (E ω), μ.measurable_tilted hE⟩, fun _ => rfl,
    ⟨fun ω => isProbabilityMeasure_tilted (hi ω)⟩⟩

section Kernel

variable {κ : Kernel Ω X} (hκ : ∀ ω, κ ω = μ.tilted (E ω))
  (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)

include hκ hi

omit [IsProbabilityMeasure μ] in
/-- The posterior of the side channel for the prior `μ.tilted (E ω)`. -/
private theorem separablePosterior_tilted_eq (a : ℝ) (ω : Ω) (ξ : X) (z : ι → ℝ) :
    separablePosterior (κ ω) (fun _ => a) v ξ z =
      μ.tilted (sideChannelEnergy E v a (ω, fun j => z j + a * v j ξ)) := by
  rw [separablePosterior_def, hκ, tilted_tilted (hi ω)]
  refine congrArg _ (funext fun x => ?_)
  simp only [Pi.add_apply, sideChannelEnergy_def, add_comm (z _)]

/-- The log-partition function of the side channel for the prior `μ.tilted (E ω)`. -/
private theorem separableLogZ_tilted_eq (hv : ∀ j, Measurable (v j)) (a : ℝ) (ω : Ω) (ξ : X)
    (z : ι → ℝ) :
    separableLogZ (κ ω) (fun _ => a) v ξ z =
      log (∫ x, exp (sideChannelEnergy E v a (ω, fun j => z j + a * v j ξ) x) ∂μ) -
        log (∫ x, exp (sideChannelEnergy E v 0 (ω, z) x) ∂μ) := by
  have h0 (x : X) : sideChannelEnergy E v 0 (ω, z) x = E ω x := by simp [sideChannelEnergy_def]
  have h1 : ∫ x, exp (∑ j, ((a * v j ξ + z j) * (a * v j x) - (a * v j x) ^ 2 / 2)) ∂κ ω =
      (∫ x, exp (sideChannelEnergy E v a (ω, fun j => z j + a * v j ξ) x) ∂μ) /
        ∫ x, exp (E ω x) ∂μ := by
    rw [hκ, integral_exp_tilted]
    simp only [Pi.add_apply, sideChannelEnergy_def, add_comm (z _)]
  have : IsProbabilityMeasure (κ ω) := by rw [hκ]; exact isProbabilityMeasure_tilted (hi ω)
  have hpos : 0 < ∫ x, exp (∑ j, ((a * v j ξ + z j) * (a * v j x) - (a * v j x) ^ 2 / 2)) ∂κ ω :=
    integral_exp_pos_of_ae_le (by fun_prop : Measurable _).aemeasurable
      (.of_forall (gaussianSignalEnergy_le (fun x j => a * v j x) _))
  rw [separableLogZ_def, h1]
  rw [h1] at hpos
  have hZ : ∫ x, exp (E ω x) ∂μ ≠ 0 := fun h => by simp [h] at hpos
  rw [log_div (fun h => by simp [h] at hpos) hZ]
  simp only [h0]

/-- Averages over the posterior, the data and the hidden variable, for a prior that is the posterior
given the data. -/
private theorem integrable_and_integral_quenchedPosterior_tilted_eq [IsMarkovKernel κ]
    (hE : Measurable (Function.uncurry E)) (hv : ∀ j, Measurable (v j))
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (a : ℝ) {G : X → X → ℝ} (hG : Measurable (Function.uncurry G)) {M : ℝ}
    (hGM : ∀ ξ x, |G ξ x| ≤ M) :
    Integrable (fun ω => quenchedPosterior (κ ω) (fun _ => a) v (fun p x => G p.1 x))
        (ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ∧
      ∫ ω, quenchedPosterior (κ ω) (fun _ => a) v (fun p x => G p.1 x)
        ∂ρ.withDensity (fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) =
      ∫ p, ∫ x, G p.2 x ∂μ.tilted (sideChannelEnergy E v a p.1) ∂J[ρ,μ,E,v,a] := by
  have hF : Measurable fun p : (Ω × (ι → ℝ)) × X =>
      ∫ x, G p.2 x ∂μ.tilted (sideChannelEnergy E v a p.1) :=
    (stronglyMeasurable_integral_tilted_dep (e := fun p : (Ω × (ι → ℝ)) × X =>
        sideChannelEnergy E v a p.1) (Y := fun p x => G p.2 x)
      ((measurable_sideChannelEnergy hE hv a).comp
        (f := fun q : ((Ω × (ι → ℝ)) × X) × X => (q.1.1, q.2)) (by fun_prop))
      (hG.comp (f := fun q : ((Ω × (ι → ℝ)) × X) × X => (q.1.2, q.2))
        (by fun_prop)).stronglyMeasurable).measurable
  have hT := measurePreserving_sideChannel (ρ := ρ) (μ := μ) hE hv a
  have hK := Measure.withDensity_compProd_tilted (ρ := ρ) hE hi hκ
  have hM (ω : Ω) (ξ : X) (z : ι → ℝ) :
      ‖∫ x, G ξ x ∂separablePosterior (κ ω) (fun _ => a) v ξ z‖ ≤ M := by
    have := isProbabilityMeasure_separablePosterior (ν := κ ω) hv (fun _ => a) ξ z
    exact norm_integral_le_of_ae_norm_le (.of_forall fun x => hGM ξ x)
  rw [← hT.integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable, ← hK]
  rw [← hK] at hP hT
  simp only [← separablePosterior_tilted_eq hκ hi]
  have hFm := (hF.comp hT.measurable)
  simp only [Function.comp_def, ← separablePosterior_tilted_eq hκ hi] at hFm
  have hI : Integrable (fun p : (Ω × X) × (ι → ℝ) =>
      ∫ x, G p.1.2 x ∂separablePosterior (κ p.1.1) (fun _ => a) v p.1.2 p.2)
      (((ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ⊗ₘ κ).prod
        (Measure.pi fun _ => gaussianReal 0 1)) :=
    .of_bound hFm.aestronglyMeasurable M (.of_forall fun p => hM _ _ _)
  have hω (ω : Ω) : quenchedPosterior (κ ω) (fun _ => a) v (fun p x => G p.1 x) =
      ∫ ξ, ∫ z, ∫ x, G ξ x ∂separablePosterior (κ ω) (fun _ => a) v ξ z
        ∂(Measure.pi fun _ => gaussianReal 0 1) ∂κ ω := by
    rw [quenchedPosterior_def, integral_prod]
    exact .of_bound (hFm.comp (f := fun p : X × (ι → ℝ) => ((ω, p.1), p.2))
      (by fun_prop)).aestronglyMeasurable M (.of_forall fun p => hM _ _ _)
  simp only [hω]
  exact ⟨MeasureTheory.Integrable.integral_compProd (κ := .const Unit _) (a := ())
    hI.integral_prod_left, by
    rw [integral_prod _ hI, Measure.integral_compProd hI.integral_prod_left]⟩

/-- The mean log-partition function with the side channel is the mean free entropy of the side
channel for the prior `μ.tilted (E ω)`, plus the value without the side channel. -/
private theorem integrable_and_integral_log_sideChannelEnergy_eq [IsMarkovKernel κ]
    (hE : Measurable (Function.uncurry E)) (hv : ∀ j, Measurable (v j)) {B : ℝ}
    (hvb : ∀ j x, |v j x| ≤ B)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (h0 : Integrable (fun p : Ω × X => log (∫ x, exp (E p.1 x) ∂μ))
      ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)))) (a : ℝ) :
    Integrable (fun ω => separableFreeEntropy (κ ω) (fun _ => a) v)
        (ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ∧
      ∫ p, log (∫ x, exp (sideChannelEnergy E v a p.1 x) ∂μ) ∂J[ρ,μ,E,v,a] =
        ∫ ω, separableFreeEntropy (κ ω) (fun _ => a) v
          ∂ρ.withDensity (fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) +
        ∫ p : Ω × X, log (∫ x, exp (E p.1 x) ∂μ)
          ∂(ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)) := by
  have hT := measurePreserving_sideChannel (ρ := ρ) (μ := μ) hE hv a
  have hK := Measure.withDensity_compProd_tilted (ρ := ρ) hE hi hκ
  have hL : Measurable fun p : (Ω × (ι → ℝ)) × X =>
      log (∫ x, exp (sideChannelEnergy E v a p.1 x) ∂μ) :=
    ((measurable_sideChannelEnergy hE hv a).exp.stronglyMeasurable.integral_prod_right'.measurable
      |>.comp measurable_fst).log
  have hL0 : Measurable fun ω => log (∫ x, exp (E ω x) ∂μ) :=
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log
  have e (p : (Ω × X) × (ι → ℝ)) : separableLogZ (κ p.1.1) (fun _ => a) v p.1.2 p.2 =
      log (∫ x, exp (sideChannelEnergy E v a (p.1.1, fun j => p.2 j + a * v j p.1.2) x) ∂μ) -
        log (∫ x, exp (E p.1.1 x) ∂μ) := by
    rw [separableLogZ_tilted_eq hκ hi hv]
    simp [sideChannelEnergy_def]
  have hI : Integrable (fun p : (Ω × X) × (ι → ℝ) =>
      separableLogZ (κ p.1.1) (fun _ => a) v p.1.2 p.2)
      (((ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ⊗ₘ κ).prod
        (Measure.pi fun _ => gaussianReal 0 1)) := by
    rw [← hK] at hP
    refine ((integrable_separableLogZ_bound |a| B).comp_snd _).mono' ?_ (.of_forall fun p => ?_)
    · simp only [e]
      exact ((hL.comp hT.measurable).sub (hL0.comp
        (measurable_fst.comp measurable_fst))).aestronglyMeasurable
    · have : IsProbabilityMeasure (κ p.1.1) := inferInstance
      simpa using abs_separableLogZ_le (ν := κ p.1.1) hv hvb (fun _ => a) (fun _ => le_rfl)
        p.1.2 p.2
  have h0' := h0.comp_fst (Measure.pi fun _ : ι => gaussianReal 0 1)
  refine ⟨MeasureTheory.Integrable.integral_compProd (κ := .const Unit _) (a := ())
    hI.integral_prod_left, ?_⟩
  have h1 : ∫ ω, separableFreeEntropy (κ ω) (fun _ => a) v
      ∂ρ.withDensity (fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) =
      ∫ p, separableLogZ (κ p.1.1) (fun _ => a) v p.1.2 p.2
        ∂((ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ⊗ₘ κ).prod
          (Measure.pi fun _ => gaussianReal 0 1) := by
    rw [integral_prod _ hI, Measure.integral_compProd hI.integral_prod_left]
    simp only [separableFreeEntropy_def]
  rw [h1, hK, ← hT.integral_comp_of_aestronglyMeasurable hL.aestronglyMeasurable,
    ← integral_prod_fun_fst_of_isProbabilityMeasure ((ρ.prod μ).withDensity _)
      (Measure.pi fun _ : ι => gaussianReal 0 1)]
  rw [hK] at hI
  refine (integral_congr_ae (.of_forall fun p => ?_)).trans (integral_add hI h0')
  simp [e]

/-- The variance of the log-partition function of the side channel, for a prior that is the
posterior given the data. -/
private theorem variance_separableLogZ_tilted_le [IsMarkovKernel κ]
    (hE : Measurable (Function.uncurry E)) (hv : ∀ j, Measurable (v j))
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    {a V : ℝ} (ha : ∀ c ∈ ({0, a} : Set ℝ),
      MemLp (fun p => log (∫ x, exp (sideChannelEnergy E v c p.1 x) ∂μ)) 2 J[ρ,μ,E,v,c] ∧
      Var[fun p => log (∫ x, exp (sideChannelEnergy E v c p.1 x) ∂μ); J[ρ,μ,E,v,c]] ≤ V) :
    Var[fun q : (Ω × X) × (ι → ℝ) => separableLogZ (κ q.1.1) (fun _ => a) v q.1.2 q.2;
      ((ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) ⊗ₘ κ).prod
        (Measure.pi fun _ => gaussianReal 0 1)] ≤ 4 * V := by
  rw [Measure.withDensity_compProd_tilted hE hi hκ]
  have hT (c : ℝ) := measurePreserving_sideChannel (ρ := ρ) (μ := μ) hE hv c
  have h (c : ℝ) (hc : c ∈ ({0, a} : Set ℝ)) := (ha c hc).1.comp_measurePreserving (hT c)
  have hV (c : ℝ) (hc : c ∈ ({0, a} : Set ℝ)) :=
    ((hT c).variance_fun_comp (ha c hc).1.aestronglyMeasurable.aemeasurable).trans_le (ha c hc).2
  have h0 := h 0 (by simp)
  have hV0 := hV 0 (by simp)
  simp only [Function.comp_def, zero_mul, add_zero] at h0 hV0
  simp only [separableLogZ_tilted_eq hκ hi hv]
  refine (variance_fun_sub_le_two_mul (h a (by simp)) h0).trans ?_
  have hVa := hV a (by simp)
  simp only [Function.comp_def]
  linarith

end Kernel

/-- The case of features that are bounded everywhere. -/
private theorem intervalIntegral_integral_tilted_sq_overlap_sub_mean_le_of_forall
    [StandardBorelSpace X]
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (hv : ∀ j, Measurable (v j)) {B : ℝ} (hB : 0 ≤ B) (hvb : ∀ j x, |v j x| ≤ B) {s δ V : ℝ}
    (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc 0 (2 * s + δ),
      MemLp (fun p => log (∫ x, exp (sideChannelEnergy E v (√t) p.1 x) ∂μ)) 2 J[ρ,μ,E,v,√t] ∧
      Var[fun p => log (∫ x, exp (sideChannelEnergy E v (√t) p.1 x) ∂μ); J[ρ,μ,E,v,√t]] ≤ V) :
    ∫ t in s..2 * s, ∫ p, ∫ x, ((∑ j, v j p.2 * v j x) -
        ∫ p', ∫ x', ∑ j, v j p'.2 * v j x' ∂μ.tilted (sideChannelEnergy E v (√t) p'.1)
          ∂J[ρ,μ,E,v,√t]) ^ 2 ∂μ.tilted (sideChannelEnergy E v (√t) p.1) ∂J[ρ,μ,E,v,√t] ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * (4 * V) + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) +
      (4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * (4 * V) * s / δ ^ 2) := by
  have : Nonempty X := μ.nonempty_of_neZero
  obtain ⟨κ, hκ, hκM⟩ := exists_kernel_eq_tilted (μ := μ) hE hi
  have hK := Measure.withDensity_compProd_tilted (ρ := ρ) hE hi hκ
  have hP₀ : IsProbabilityMeasure
      (ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) := by
    rw [← hK] at hP
    exact ⟨Measure.compProd_apply_univ.symm.trans hP.measure_univ⟩
  have hm : Measurable (Function.uncurry fun ξ x => ∑ j, v j ξ * v j x) := by
    simp only [Function.uncurry_def]; fun_prop
  have hb (ξ x : X) : |∑ j, v j ξ * v j x| ≤ Fintype.card ι * (B * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (B * B) fun j _ => ?_).trans_eq (by simp))
    exact abs_mul_le_mul_of_abs_le (hvb j ξ) (hvb j x)
  have h := intervalIntegral_integral_quenchedPosterior_kernel_sq_sideOverlap_sub_mean_le
    (P₀ := ρ.withDensity fun ω => ENNReal.ofReal (∫ x, exp (E ω x) ∂μ)) (κ := κ)
    (v := fun j _ x => v j x) (fun j => (hv j).comp measurable_snd) hB (fun j _ => hvb j) hδ hδs
    (V := 4 * V) fun t ht => variance_separableLogZ_tilted_le hκ hi hE hv hP fun c hc => by
      rcases hc with rfl | rfl
      · simpa only [sqrt_zero] using hV 0 ⟨le_rfl, by linarith⟩
      · exact hV t ⟨by linarith [ht.1], ht.2⟩
  have h1 (t : ℝ) :=
    (integrable_and_integral_quenchedPosterior_tilted_eq (ρ := ρ) hκ hi hE hv hP (√t) hm hb).2
  have h2 (t c : ℝ) := (integrable_and_integral_quenchedPosterior_tilted_eq (ρ := ρ) hκ hi hE hv
    hP (√t) (G := fun ξ x => ((∑ j, v j ξ * v j x) - c) ^ 2) ((hm.sub_const c).pow_const 2)
    (M := (Fintype.card ι * (B * B) + |c|) ^ 2) fun ξ x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hb ξ x) _)) 2).2
  simpa only [h1, h2] using h

/-- The case of features that are bounded everywhere. -/
private theorem integral_log_sideChannelEnergy_add_mul_sub_le_of_forall [StandardBorelSpace X]
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (hv : ∀ j, Measurable (v j)) {B : ℝ} (hvb : ∀ j x, |v j x| ≤ B)
    (h0 : Integrable (fun p : Ω × X => log (∫ x, exp (E p.1 x) ∂μ))
      ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)))) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) :
    ∫ p, log (∫ x, exp (sideChannelEnergy E v (√t) p.1 x) ∂μ) ∂J[ρ,μ,E,v,√t] +
        (∫ p, ∫ x, ∑ j, v j p.2 * v j x ∂μ.tilted (sideChannelEnergy E v (√t) p.1)
          ∂J[ρ,μ,E,v,√t]) / 2 * (s - t) ≤
      ∫ p, log (∫ x, exp (sideChannelEnergy E v (√s) p.1 x) ∂μ) ∂J[ρ,μ,E,v,√s] := by
  have : Nonempty X := μ.nonempty_of_neZero
  obtain ⟨κ, hκ, hκM⟩ := exists_kernel_eq_tilted (μ := μ) hE hi
  have hm : Measurable (Function.uncurry fun ξ x => ∑ j, v j ξ * v j x) := by
    simp only [Function.uncurry_def]; fun_prop
  have hb (ξ x : X) : |∑ j, v j ξ * v j x| ≤ Fintype.card ι * (B * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (B * B) fun j _ => ?_).trans_eq (by simp))
    exact abs_mul_le_mul_of_abs_le (hvb j ξ) (hvb j x)
  have hF := integrable_and_integral_log_sideChannelEnergy_eq hκ hi hE hv hvb hP h0
  have hQ := integrable_and_integral_quenchedPosterior_tilted_eq (ρ := ρ) hκ hi hE hv hP (√t) hm hb
  have key (ω : Ω) : separableFreeEntropy (κ ω) (fun _ => √t) v +
      quenchedPosterior (κ ω) (fun _ => √t) v (fun p x => ∑ j, v j p.1 * v j x) * ((s - t) / 2) ≤
        separableFreeEntropy (κ ω) (fun _ => √s) v := by
    have h2 (j : ι) : MemLp (v j) 2 (κ ω) :=
      .of_bound (hv j).aestronglyMeasurable B (.of_forall (hvb j))
    have h := separableFreeEntropy_add_mul_sub_le (ν := κ ω) (b := fun _ => 0) (c := fun _ => 1)
      hv h2 (fun _ => le_rfl) (fun _ => zero_le_one) ht hs
    simp only [mul_one, zero_add, ← Finset.mul_sum, separableMean_def] at h
    rw [quenchedPosterior_sum_mul_eq _ hv hv h2]
    linarith
  have h := integral_mono ((hF (√t)).1.add (hQ.1.mul_const _)) (hF (√s)).1 key
  simp only [Pi.add_apply] at h
  rw [integral_add (hF (√t)).1 (hQ.1.mul_const _), integral_mul_const, hQ.2] at h
  rw [(hF (√t)).2, (hF (√s)).2]
  linarith

/-- The case of features that are bounded everywhere. -/
private theorem integral_integral_tilted_overlap_pow_nonneg_and_mono_of_forall
    [StandardBorelSpace X]
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (hv : ∀ j, Measurable (v j)) {B : ℝ} (hvb : ∀ j x, |v j x| ≤ B) {a c : ℝ}
    (hac : |a| ≤ c) (k : ℕ) :
    0 ≤ ∫ p, ∫ x, (∑ j, v j p.2 * v j x) ^ k ∂μ.tilted (sideChannelEnergy E v a p.1)
        ∂J[ρ,μ,E,v,a] ∧
      ∫ p, ∫ x, (∑ j, v j p.2 * v j x) ^ k ∂μ.tilted (sideChannelEnergy E v a p.1)
        ∂J[ρ,μ,E,v,a] ≤
      ∫ p, ∫ x, (∑ j, v j p.2 * v j x) ^ k ∂μ.tilted (sideChannelEnergy E v c p.1)
        ∂J[ρ,μ,E,v,c] := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨κ, hκ, hκM⟩ := exists_kernel_eq_tilted (μ := μ) hE hi
  have hb (ξ x : X) : |∑ j, v j ξ * v j x| ≤ Fintype.card ι * (B * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (B * B) fun j _ => ?_).trans_eq (by simp))
    exact abs_mul_le_mul_of_abs_le (hvb j ξ) (hvb j x)
  have hQ (a : ℝ) := integrable_and_integral_quenchedPosterior_tilted_eq (ρ := ρ) hκ hi hE hv hP a
    (G := fun ξ x => (∑ j, v j ξ * v j x) ^ k) (M := (Fintype.card ι * (B * B)) ^ k)
    (by simp only [Function.uncurry_def]; fun_prop) fun ξ x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ x) k
  -- a power of the overlap is the overlap of the products of `k` features
  have e (ξ x : X) : (∑ j, v j ξ * v j x) ^ k =
      ∑ q : Fin k → ι, (∏ i, v (q i) ξ) * ∏ i, v (q i) x := by
    simp only [Fintype.sum_pow, Finset.prod_mul_distrib]
  have hgm (q : Fin k → ι) : Measurable fun x => ∏ i, v (q i) x :=
    Finset.measurable_fun_prod _ fun i _ => hv (q i)
  have hg2 (ω : Ω) (q : Fin k → ι) : MemLp (fun x => ∏ i, v (q i) x) 2 (κ ω) := by
    refine .of_bound (hgm q).aestronglyMeasurable (B ^ k) (.of_forall fun x => ?_)
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hvb (q i) x).trans_eq
      (by simp)
  rw [← (hQ a).2, ← (hQ c).2]
  refine ⟨integral_nonneg fun ω => ?_, integral_mono (hQ a).1 (hQ c).1 fun ω => ?_⟩
  · simp only [e, Pi.zero_apply]
    rw [quenchedPosterior_sum_mul_eq _ hv hgm (hg2 ω)]
    exact Finset.sum_nonneg fun q _ => integral_nonneg fun p => sq_nonneg _
  · simp only [e]
    rw [quenchedPosterior_sum_mul_eq _ hv hgm (hg2 ω),
      quenchedPosterior_sum_mul_eq _ hv hgm (hg2 ω)]
    exact Finset.sum_le_sum fun q _ =>
      integral_sq_separableMean_mono hv (fun _ => hac) (hgm q) (hg2 ω q)

omit [SFinite ρ] [IsProbabilityMeasure μ] in
/-- Features that are bounded almost everywhere can be replaced by features that are bounded
everywhere. This does not change the log-partition function, the joint law and the law of the
overlap. -/
private theorem exists_forall_abs_le_sideChannelEnergy_eq (hv : ∀ j, Measurable (v j)) {B : ℝ}
    (hB : 0 ≤ B) (hvb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ B) :
    ∃ u : ι → X → ℝ, (∀ j, Measurable (u j)) ∧ (∀ j x, |u j x| ≤ B) ∧
      (∀ a r, ∫ x, exp (sideChannelEnergy E u a r x) ∂μ =
        ∫ x, exp (sideChannelEnergy E v a r x) ∂μ) ∧
      (∀ a, J[ρ,μ,E,u,a] = J[ρ,μ,E,v,a]) ∧
      ∀ a (c : ℝ → ℝ), ∫ p, ∫ x, c (∑ j, u j p.2 * u j x)
          ∂μ.tilted (sideChannelEnergy E u a p.1) ∂J[ρ,μ,E,u,a] =
        ∫ p, ∫ x, c (∑ j, v j p.2 * v j x)
          ∂μ.tilted (sideChannelEnergy E v a p.1) ∂J[ρ,μ,E,v,a] := by
  choose u hum hub' huv' using fun j => (hv j).aemeasurable.exists_ae_eq_range_subset
    (t := Icc (-B) B) ((hvb j).mono fun x => abs_le.1) ⟨0, neg_nonpos.2 hB, hB⟩
  have hub (j : ι) (x : X) : |u j x| ≤ B := abs_le.2 (hub' j (mem_range_self x))
  have huv : ∀ᵐ x ∂μ, ∀ j, u j x = v j x := ae_all_iff.2 fun j => (huv' j).symm
  have hS (a : ℝ) (r : Ω × (ι → ℝ)) :
      sideChannelEnergy E u a r =ᵐ[μ] sideChannelEnergy E v a r :=
    huv.mono fun x hx => by simp only [sideChannelEnergy_def, hx]
  have hZ (a : ℝ) (r : Ω × (ι → ℝ)) : ∫ x, exp (sideChannelEnergy E u a r x) ∂μ =
      ∫ x, exp (sideChannelEnergy E v a r x) ∂μ :=
    integral_congr_ae ((hS a r).mono fun x hx => congrArg exp hx)
  have huv2 : ∀ᵐ p ∂(ρ.prod (Measure.pi fun _ : ι => gaussianReal 0 1)).prod μ,
      ∀ j, u j p.2 = v j p.2 := Measure.quasiMeasurePreserving_snd.ae huv
  have hJ (a : ℝ) : J[ρ,μ,E,u,a] = J[ρ,μ,E,v,a] :=
    withDensity_congr_ae (huv2.mono fun p hp => by simp only [sideChannelEnergy_def, hp])
  refine ⟨u, hum, hub, hZ, hJ, fun a c => ?_⟩
  rw [hJ]
  refine integral_congr_ae ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le huv2] with p hp
  rw [tilted_congr (hS a p.1)]
  refine integral_congr_ae ?_
  filter_upwards [(tilted_absolutelyContinuous _ _).ae_le huv] with x hx
  simp only [hp, hx]

/-- **The mean overlap is the slope of a supporting line of the free entropy.** The data `ω` and the
hidden variable `x` have the density `exp (E ω x)` with respect to `ρ ⊗ μ`, and for every feature
`v j` of the hidden variable, `√t * v j x` is also observed with independent standard Gaussian
noise. The features are bounded, and the log-partition function of the model without the side
channel is integrable. Then half of the mean of the overlap `∑ j, v j x * v j x'` of the hidden
variable and a sample from the posterior is the slope at `t ≥ 0` of a supporting line of the free
entropy, as a function on `[0, ∞)`. So the free entropy is convex in `t`. -/
theorem integral_log_sideChannelEnergy_add_mul_sub_le [StandardBorelSpace X]
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (hv : ∀ j, Measurable (v j)) {B : ℝ} (hB : 0 ≤ B) (hvb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ B)
    (h0 : Integrable (fun p : Ω × X => log (∫ x, exp (E p.1 x) ∂μ))
      ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2)))) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) :
    ∫ p, log (∫ x, exp (sideChannelEnergy E v (√t) p.1 x) ∂μ) ∂J[ρ,μ,E,v,√t] +
        (∫ p, ∫ x, ∑ j, v j p.2 * v j x ∂μ.tilted (sideChannelEnergy E v (√t) p.1)
          ∂J[ρ,μ,E,v,√t]) / 2 * (s - t) ≤
      ∫ p, log (∫ x, exp (sideChannelEnergy E v (√s) p.1 x) ∂μ) ∂J[ρ,μ,E,v,√s] := by
  obtain ⟨u, hum, hub, hZ, hJ, hO⟩ := exists_forall_abs_le_sideChannelEnergy_eq (ρ := ρ) (E := E)
    hv hB hvb
  have h := integral_log_sideChannelEnergy_add_mul_sub_le_of_forall hE hi hP hum hub h0 ht hs
  have h1 := hO (√t) id
  simp only [id] at h1
  rw [h1] at h
  simpa only [hZ, hJ] using h

/-- **The moments of the overlap are nonnegative, and nondecreasing in the strength of the side
channel.** The `k`-th
power of the overlap `∑ j, v j x * v j x'` is the sum over all `k`-tuples of features of the overlap
of their product. Its mean is the second moment of the posterior mean of the product, which does not
decrease if there are more data. -/
theorem integral_integral_tilted_overlap_pow_nonneg_and_mono [StandardBorelSpace X]
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (hv : ∀ j, Measurable (v j)) {B : ℝ} (hB : 0 ≤ B) (hvb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ B) {a c : ℝ}
    (hac : |a| ≤ c) (k : ℕ) :
    0 ≤ ∫ p, ∫ x, (∑ j, v j p.2 * v j x) ^ k ∂μ.tilted (sideChannelEnergy E v a p.1)
        ∂J[ρ,μ,E,v,a] ∧
      ∫ p, ∫ x, (∑ j, v j p.2 * v j x) ^ k ∂μ.tilted (sideChannelEnergy E v a p.1)
        ∂J[ρ,μ,E,v,a] ≤
      ∫ p, ∫ x, (∑ j, v j p.2 * v j x) ^ k ∂μ.tilted (sideChannelEnergy E v c p.1)
        ∂J[ρ,μ,E,v,c] := by
  obtain ⟨u, hum, hub, -, -, hO⟩ := exists_forall_abs_le_sideChannelEnergy_eq (ρ := ρ) (E := E)
    hv hB hvb
  have h := integral_integral_tilted_overlap_pow_nonneg_and_mono_of_forall hE hi hP hum hub hac k
  have h1 (a : ℝ) := hO a (· ^ k)
  rwa [h1, h1] at h

/-- **Overlap concentration for an inference problem given by its likelihood.** The data `ω` and the
hidden variable `x` have the density `exp (E ω x)` with respect to `ρ ⊗ μ`, and for every feature
`v j` of the hidden variable, `√t * v j x` is also observed with independent standard Gaussian
noise. So the posterior is `μ.tilted (sideChannelEnergy E v (√t) r)`. The features are bounded by
`B`, and the log-partition function of the model with the side channel is square integrable with a
variance of at most `V` for all `t ∈ [0, 2 s + δ]`. Then the overlap `∑ j, v j x * v j x'` of the
hidden variable and a sample from the posterior is close to its mean in quadratic mean, on average
over the strength `t ∈ [s, 2 s]`. If `n` is the number of features and `V` is of order `n`, then the
bound divided by `n ^ 2` tends to zero for a suitable choice of `δ`. -/
theorem intervalIntegral_integral_tilted_sq_overlap_sub_mean_le [StandardBorelSpace X]
    (hE : Measurable (Function.uncurry E)) (hi : ∀ ω, Integrable (fun x => exp (E ω x)) μ)
    (hP : IsProbabilityMeasure ((ρ.prod μ).withDensity fun p => ENNReal.ofReal (exp (E p.1 p.2))))
    (hv : ∀ j, Measurable (v j)) {B : ℝ} (hB : 0 ≤ B) (hvb : ∀ j, ∀ᵐ x ∂μ, |v j x| ≤ B)
    {s δ V : ℝ} (hδ : 0 < δ) (hδs : δ ≤ s / 2)
    (hV : ∀ t ∈ Icc 0 (2 * s + δ),
      MemLp (fun p => log (∫ x, exp (sideChannelEnergy E v (√t) p.1 x) ∂μ)) 2 J[ρ,μ,E,v,√t] ∧
      Var[fun p => log (∫ x, exp (sideChannelEnergy E v (√t) p.1 x) ∂μ); J[ρ,μ,E,v,√t]] ≤ V) :
    ∫ t in s..2 * s, ∫ p, ∫ x, ((∑ j, v j p.2 * v j x) -
        ∫ p', ∫ x', ∑ j, v j p'.2 * v j x' ∂μ.tilted (sideChannelEnergy E v (√t) p'.1)
          ∂J[ρ,μ,E,v,√t]) ^ 2 ∂μ.tilted (sideChannelEnergy E v (√t) p.1) ∂J[ρ,μ,E,v,√t] ≤
      4 * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2)) +
        8 * δ * (Fintype.card ι * (3 * B ^ 2 + 2 * B / √(s / 2))) ^ 2 +
        36 * (2 * (4 * V) + 5 * B ^ 2 * s * Fintype.card ι) * s / δ ^ 2 +
        B ^ 2 * Fintype.card ι / 2) +
      (4 * δ * (Fintype.card ι * B ^ 2) ^ 2 + 72 * (4 * V) * s / δ ^ 2) := by
  obtain ⟨u, hum, hub, hZ, hJ, hO⟩ := exists_forall_abs_le_sideChannelEnergy_eq (ρ := ρ) (E := E)
    hv hB hvb
  have h := intervalIntegral_integral_tilted_sq_overlap_sub_mean_le_of_forall hE hi hP hum hB hub
    hδ hδs (V := V) fun t ht => by simpa only [hZ, hJ] using hV t ht
  have h1 (a : ℝ) := hO a id
  simp only [id] at h1
  simp only [h1] at h
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun t _ => ?_) h
  exact (hO (√t) fun w => (w - ∫ p', ∫ x', ∑ j, v j p'.2 * v j x'
    ∂μ.tilted (sideChannelEnergy E v (√t) p'.1) ∂J[ρ,μ,E,v,√t]) ^ 2).symm

end ProbabilityTheory
