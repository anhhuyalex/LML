/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.MonotoneLawConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BoundedReweighting
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.FieldLogPartition
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.GaussianCascadeDensity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.UniformLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.OverlapLaw
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.GuerraBound
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.LeafField
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathApproximation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The mean free energy of one fresh pattern

Add one pattern to a perceptron. The free energy changes by `log ⟨exp f(g σ)⟩`, where `⟨·⟩` is the
Gibbs average without the new pattern, and the field `g` of the new pattern is a Gaussian field
whose covariance is the overlap. This file computes the limit of the mean of this number.

## Main results

* `SpinGlasses.IsQuantilePath`: the nondecreasing path `p` on `(0, 1)` whose law at a uniform point
  is the law of the overlap of two replicas.
* `SpinGlasses.IsQuantilePath.ae_comp`, `SpinGlasses.IsQuantilePath.integral_comp`: almost sure
  properties and means of the overlap in terms of the quantile path.
* `SpinGlasses.IsQuantilePath.comp`, `SpinGlasses.IsQuantilePath.tendsto_integral_abs_sub`,
  `SpinGlasses.IsQuantilePath.ae_tendsto`: monotone images of a quantile path, and the
  convergence of the quantile paths of converging laws.
* `SpinGlasses.isGaussianProcess_cascadeField`: the Gaussian field on the leaves of a cascade.
* `SpinGlasses.exists_continuousMap_eq_monotonePathRecursion`: for a measurable function `f` of
  linear growth, one continuous function of the law of the overlap array gives the mean free energy
  of a fresh pattern and, at the laws with the Ghirlanda–Guerra identities, the value of the pattern
  recursion.
* `SpinGlasses.IsRestoredMean`: a function of the law of the overlap array computes the mean of a
  test after the measure is reweighted by `exp (∑ i, f (tᵢ) (gᵢ))` for independent fresh fields `gᵢ`
  with independent random types `tᵢ`.
* `SpinGlasses.exists_continuousMap_integral_tilted_cascade_gaussian`: evaluate the continuous
  functional for marked tests by the transformed fields on each finite cascade.
* `SpinGlasses.exists_continuousMap_integral_tilted_pi_gaussian_eq_integral`: reweighting a random
  measure by `exp (f (t₁) (g₁) + ⋯ + f (tₘ) (gₘ))` for independent fresh fields `gᵢ` gives the
  averages of the functions of the overlaps as a continuous function of the law of the overlap
  array, and this function is the plain average at the laws with the Ghirlanda–Guerra identities. So
  restoring fresh patterns does not change a limiting overlap law with these identities.
* `SpinGlasses.tendsto_integral_log_integral_exp_monotonePathRecursion`: if the overlap arrays of a
  sequence of random measures converge in law to an array with the Ghirlanda–Guerra identities, then
  the mean free energies of a fresh pattern converge to the value of the pattern recursion at the
  quantile path of the limiting overlap. Here `f` is any measurable function of linear growth.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemmas 4.7 and 4.8.
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 1.3 and Section 3.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped ENNReal NNReal

namespace SpinGlasses

variable {f : ℝ → ℝ}

/-- **The quantile path of the overlap.** The path `p` is nondecreasing on `(0, 1)` with values in
`[0, 1]`, and its law at a uniform point of `(0, 1)` is the law of the entry `(0, 1)` of the array
with the law `Γ`. -/
structure IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) (p : ℝ → ℝ) : Prop where
  isMonotonePath : IsMonotonePath 1 p
  map_eq : (volume.restrict (Ioo (0 : ℝ) 1)).map p = Γ.map fun R => R 0 1

/-- Every law of overlap arrays with the Ghirlanda–Guerra identities and the diagonal `1` has a
quantile path. -/
theorem exists_isQuantilePath {Γ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure Γ]
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 Γ) : ∃ p, IsQuantilePath Γ p := by
  have hm : Measurable fun R : ℕ → ℕ → ℝ => R 0 1 := by fun_prop
  have : IsProbabilityMeasure (Γ.map fun R => R 0 1) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hae : ∀ᵐ x ∂Γ.map fun R => R 0 1, x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hm.aemeasurable measurableSet_Icc).2 hΓ.ae_apply_zero_one_mem_Icc
  obtain ⟨p, h1, h2, h3⟩ := exists_monotoneOn_map_restrict_Ioo_eq hae
  exact ⟨p, ⟨h1, h2⟩, h3⟩

/-- An almost sure property of the overlap of two replicas holds for almost every value of the
quantile path. -/
theorem IsQuantilePath.ae_comp {Γ : Measure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ} (h : IsQuantilePath Γ p)
    {S : Set ℝ} (hS : MeasurableSet S) (hΓ : ∀ᵐ R ∂Γ, R 0 1 ∈ S) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), p u ∈ S :=
  ae_of_ae_map h.isMonotonePath.aemeasurable <| h.map_eq ▸
    (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hS).2 hΓ

/-- The integral of a function of the quantile path is the mean of this function of the overlap of
two replicas. -/
theorem IsQuantilePath.integral_comp {Γ : Measure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}
    (h : IsQuantilePath Γ p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E}
    (hφ : StronglyMeasurable φ) :
    ∫ u in (0 : ℝ)..1, φ (p u) = ∫ R, φ (R 0 1) ∂Γ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_map h.isMonotonePath.aemeasurable hφ.aestronglyMeasurable]
  rw [h.map_eq, integral_map (Measurable.aemeasurable (by fun_prop)) hφ.aestronglyMeasurable]

/-- The quantile path is unique up to null sets. -/
theorem IsQuantilePath.ae_eq {Γ : Measure (ℕ → ℕ → ℝ)} {p p' : ℝ → ℝ} (h : IsQuantilePath Γ p)
    (h' : IsQuantilePath Γ p') : p =ᵐ[volume.restrict (Ioo 0 1)] p' :=
  ae_eq_of_monotoneOn_of_map_eq
    h.isMonotonePath.aemeasurable h'.isMonotonePath.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) h.isMonotonePath.monotoneOn h'.isMonotonePath.monotoneOn
    (h.map_eq.trans h'.map_eq.symm)

/-- The overlap of two replicas is equal to `c` almost surely if and only if the quantile path is
equal to `c` almost everywhere. -/
theorem IsQuantilePath.map_eq_dirac_iff {Γ : Measure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}
    (h : IsQuantilePath Γ p) {c : ℝ} :
    (Γ.map fun R => R 0 1) = Measure.dirac c ↔ p =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c := by
  rw [← h.map_eq, ← hasLaw_dirac_iff]
  exact ⟨fun e => ⟨h.isMonotonePath.aemeasurable, e⟩, fun e => e.map_eq⟩

/-- The image of a quantile path under a monotone function `θ` which maps `[0, 1]` to itself is the
quantile path of the law of `θ` of the overlap. -/
theorem IsQuantilePath.comp {Γ Γ' : Measure (ℕ → ℕ → ℝ)} {p θ : ℝ → ℝ} (h : IsQuantilePath Γ p)
    (hθ : Monotone θ) (h0 : 0 ≤ θ 0) (h1 : θ 1 ≤ 1)
    (hΓ : (Γ'.map fun R => R 0 1) = Γ.map fun R => θ (R 0 1)) :
    IsQuantilePath Γ' fun u => θ (p u) := by
  refine ⟨⟨hθ.comp_monotoneOn h.isMonotonePath.monotoneOn, fun u hu => ?_⟩, ?_⟩
  · have := h.isMonotonePath.mem_Icc u hu
    exact ⟨h0.trans (hθ this.1), (hθ this.2).trans h1⟩
  · refine (AEMeasurable.map_map_of_aemeasurable hθ.measurable.aemeasurable
      h.isMonotonePath.aemeasurable).symm.trans ?_
    rw [h.map_eq, Measure.map_map hθ.measurable (by fun_prop), hΓ]
    rfl

/-- If laws of arrays converge, then the laws of their quantile paths converge. -/
private theorem IsQuantilePath.tendsto_map {ι : Type*} {l : Filter ι}
    {Γ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : Tendsto Γ l (𝓝 Γ')) :
    Tendsto (fun i => (Γ i).map fun R => R 0 1) l (𝓝 (Γ'.map fun R => R 0 1)) :=
  ((ProbabilityMeasure.continuous_map (by fun_prop)).tendsto Γ').comp hΓ

/-- A quantile path is measurable up to null sets. -/
theorem IsQuantilePath.aemeasurable {Γ : Measure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}
    (h : IsQuantilePath Γ p) : AEMeasurable p (volume.restrict (Ioo 0 1)) :=
  h.isMonotonePath.aemeasurable

/-- If laws of arrays converge, then their quantile paths converge in the mean. -/
theorem IsQuantilePath.tendsto_integral_abs_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {Γ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : Tendsto Γ l (𝓝 Γ')) {p : ι → ℝ → ℝ} {p' : ℝ → ℝ}
    (hp : ∀ i, IsQuantilePath (Γ i : Measure (ℕ → ℕ → ℝ)) (p i))
    (hp' : IsQuantilePath (Γ' : Measure (ℕ → ℕ → ℝ)) p') :
    Tendsto (fun i => ∫ u in Ioo (0 : ℝ) 1, |p i u - p' u|) l (𝓝 0) :=
  tendsto_integral_abs_sub_of_tendsto_map (fun i => (hp i).aemeasurable) hp'.aemeasurable
    (ae_restrict_mem measurableSet_Ioo) (fun i => (hp i).isMonotonePath.monotoneOn)
    hp'.isMonotonePath.monotoneOn (fun i => (hp i).isMonotonePath.mem_Icc)
    hp'.isMonotonePath.mem_Icc (ν := fun i => (Γ i).map fun R => R 0 1)
    (ν' := Γ'.map fun R => R 0 1) (fun i => (hp i).map_eq.symm) hp'.map_eq.symm
    (IsQuantilePath.tendsto_map hΓ)

/-- If laws of arrays converge, then their quantile paths converge almost everywhere. -/
theorem IsQuantilePath.ae_tendsto {ι : Type*} [Countable ι] {l : Filter ι}
    {Γ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : Tendsto Γ l (𝓝 Γ')) {p : ι → ℝ → ℝ} {p' : ℝ → ℝ}
    (hp : ∀ i, IsQuantilePath (Γ i : Measure (ℕ → ℕ → ℝ)) (p i))
    (hp' : IsQuantilePath (Γ' : Measure (ℕ → ℕ → ℝ)) p') :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun i => p i u) l (𝓝 (p' u)) :=
  ae_tendsto_of_monotoneOn_of_tendsto_map (fun i => (hp i).isMonotonePath.monotoneOn)
    hp'.isMonotonePath.monotoneOn (ν := fun i => (Γ i).map fun R => R 0 1)
    (ν' := Γ'.map fun R => R 0 1) (fun i => (hp i).map_eq.symm) hp'.map_eq.symm
    (IsQuantilePath.tendsto_map hΓ)

/-- **The law of the step path of a cascade** gives the mass `ζ p - ζ (p - 1)` to the point
`q p`. -/
theorem map_stepPath_cascade {r : ℕ} {ζ q : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) : (volume.restrict (Ioo (0 : ℝ) 1)).map
        (stepPath (r + 1) cascadePartition[r, ζ] fun i => q (i - 1)) =
      Measure.sum fun p : Fin (r + 1) => ENNReal.ofReal
        ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
          Measure.dirac (q p) := by
  set w : ℕ → ℝ := cascadePartition[r, ζ] with hw
  rw [(isStepPath_cascade hζ0 hζ1 hmono hq hq0).map_stepPath, Measure.sum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun i => ENNReal.ofReal (w (i + 1) - w i) •
      Measure.dirac (q (i + 1 - 1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val ≤ r := Nat.lt_succ_iff.1 i.isLt
  simp only [hw, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
    Nat.add_sub_cancel, Nat.succ_le_iff, hi, ite_true]

/-- The step path of a cascade is the quantile path of the law of its overlaps. -/
theorem isQuantilePath_cascade {r : ℕ} {ζ q : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) (hqr : q r = 1) {Γ : Measure (ℕ → ℕ → ℝ)}
    (h01 : (Γ.map fun R => R 0 1) = Measure.sum fun p : Fin (r + 1) => ENNReal.ofReal
      ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
        Measure.dirac (q p)) :
    IsQuantilePath Γ (stepPath (r + 1)
      cascadePartition[r, ζ] fun i => q (i - 1)) :=
  ⟨(isStepPath_cascade hζ0 hζ1 hmono hq hq0).isMonotonePath (by simp [hqr]),
    (map_stepPath_cascade hζ0 hζ1 hmono hq hq0).trans h01.symm⟩

/-- **The Gaussian field on the leaves of a cascade.** For a nondecreasing `q` with `q 0 = 0`, the
sums `∑ p, √(q (p + 1) - q p) z_p(α)` of independent standard Gaussian labels along the path to the
leaf `α` are a centered Gaussian field with the covariance `q (α ∧ β)`. -/
theorem isGaussianProcess_cascadeField {r : ℕ} {q : ℕ → ℝ} (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) :
    Measurable (uncurry fun (α : Fin r → ℕ) (ℓ : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ) =>
        ∑ p : Fin r, √(q (p + 1) - q p) * leafLabel ℓ α p) ∧
      IsGaussianProcess (fun (α : Fin r → ℕ) ℓ => ∑ p : Fin r, √(q (p + 1) - q p) *
        leafLabel ℓ α p) labelLaw(fun _ => gaussianReal 0 1) ∧
      (∀ α : Fin r → ℕ, ∫ ℓ, ∑ p : Fin r, √(q (p + 1) - q p) * leafLabel ℓ α p
        ∂labelLaw(fun _ => gaussianReal 0 1) = 0) ∧
      ∀ α β : Fin r → ℕ, ∫ ℓ, (∑ p : Fin r, √(q (p + 1) - q p) * leafLabel ℓ α p) *
        ∑ p : Fin r, √(q (p + 1) - q p) * leafLabel ℓ β p ∂labelLaw(fun _ => gaussianReal 0 1) =
          q (Fin.prefixOverlap α β) := by
  refine ⟨measurable_from_prod_countable_right fun α => ?_,
    isGaussianProcess_leafField fun p => √(q (p + 1) - q p),
    integral_leafField fun p => √(q (p + 1) - q p), fun α β => ?_⟩
  · simp only [leafLabel_def, uncurry]
    fun_prop
  · simpa [hq0] using integral_sqrt_mul_leafField_mul (q := q) (ψ := id) zero_le_one
      (fun p hp => hq hp.le hp p.le_succ) α β

/-- `exists_continuousMap_eq_monotonePathRecursion` for bounded Lipschitz functions. -/
private theorem exists_continuousMap_eq_monotonePathRecursion_of_lipschitzWith
    {K : ℝ≥0} (hf : LipschitzWith K f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
        (∀ s, q s s = 1) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) →
        Integrable (fun a => ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂G a) ∂P) μ ∧
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂G a) ∂P ∂μ) ∧
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → Φ Γ = monotonePathRecursion f 1 p := by
  have hexp : ∀ x y : ℝ, |y| ≤ B → Real.exp y ≤ Real.exp B * Real.exp (0 * |x|) :=
    fun x y hy => by simpa using le_of_abs_le hy
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_integral_log_integral_comp.{0, 0, 0}
    (X := ℝ) continuous_id 1 (φ := fun x => Real.exp (f x)) (Real.continuous_exp.comp hf.continuous)
    (fun x => Real.exp_pos _) (K := Real.exp B) (K' := Real.exp B) (fun x => hexp x _ (hB x))
    fun x => by rw [← Real.exp_neg]; exact hexp x _ ((abs_neg _).trans_le (hB x))
  have hΦ' := fun (S : Type) [MeasurableSpace S] (q : S → S → ℝ) (hqm : Measurable (uncurry q))
      (hq1 : ∀ s, q s s = 1) (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)] (hG : Measurable G)
      (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ) (hgm : Measurable (uncurry g))
      (hg : IsGaussianProcess g P) (hg0 : ∀ s, ∫ ω, g s ω ∂P = 0)
      (hgq : ∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) =>
    hΦ S q hqm A μ G hG Ω P g hgm hg hg0 (fun s => by simp [sq, hgq, hq1]) hgq
  refine ⟨Φ, hΦ', fun Γ hΓ p hp => ?_⟩
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  choose hΓg r ζ q hζ0 hζ1 hmono hq hq0 hqr h01 using h
  have hstep := fun n => isStepPath_cascade (hζ0 n) (hζ1 n) (hmono n) (hq n).monotoneOn (hq0 n)
  have hquant := fun n => isQuantilePath_cascade (hζ0 n) (hζ1 n) (hmono n) (hq n).monotoneOn
    (hq0 n) (hqr n) (h01 n)
  -- the values at the cascades
  have hval : ∀ n, Φ (Γ' n) = stepPathRecursion f 1 (r n + 1)
      cascadePartition[r n, ζ n]
      fun i => q n (i - 1) := fun n => by
    have hqm := (hq n).monotoneOn
    obtain ⟨G, hGp, hG, hΓeq⟩ := exists_kernel_cascade_of_map_apply_zero_one_eq
      (hζ0 n) (hζ1 n) (hmono n) hqm (hq0 n) (by simpa only [hqr n] using hΓg n) (h01 n)
    obtain ⟨hgm, hg, hg0, hcov⟩ := isGaussianProcess_cascadeField hqm (hq0 n)
    refine ((hΦ' (Fin (r n) → ℕ) (fun α β => q n (Fin.prefixOverlap α β))
      (measurable_of_countable _) (fun α => by rw [Fin.prefixOverlap_self, Fin.val_last, hqr n]) _
      cascadeLaw(ζ n) G G.measurable _ labelLaw(fun _ => gaussianReal 0 1) _ hgm hg hg0 hcov).2
        (Γ' n) hΓeq).trans ?_
    rw [integral_integral_log_integral_exp_cascade (hζ0 n) (hζ1 n) (hmono n) hqm (hq0 n) hf hG,
      hqr n]
  refine tendsto_nhds_unique ((Φ.continuous.tendsto Γ).comp hΓ') ?_
  simp only [comp_def, hval]
  refine tendsto_stepPathRecursion_monotonePathRecursion hf.continuous.measurable
    hf.isBigO_one_add_abs hp.isMonotonePath hstep (fun n => by simp [hqr]) ?_
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using
    IsQuantilePath.tendsto_integral_abs_sub hΓ' hquant hp

/-- **The mean free energy of a fresh pattern as a functional of the overlap array.** Let `f` be a
measurable function of linear growth. There is a continuous function `Φ` on the laws of infinite
arrays with two properties.

* Let `G` be a random probability measure on a space `S`, and let `g` be a centered Gaussian process
  on `S`, independent of `G`, with the covariance `q s t` and the variance `1`. Then
  `𝔼 log ∫ exp f(g s) dG(s)` is the value of `Φ` at the law of the array `q (σ l) (σ l')`, where `σ`
  is a sample from `G`.
* If the law `Γ` satisfies the Ghirlanda–Guerra identities and has the diagonal `1`, then `Φ Γ` is
  the value of the pattern recursion at the quantile path of the overlap. -/
theorem exists_continuousMap_eq_monotonePathRecursion (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
        (∀ s, q s s = 1) →
        ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P → (∀ s, ∫ ω, g s ω ∂P = 0) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = q s t) →
        Integrable (fun a => ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂G a) ∂P) μ ∧
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂G a) ∂P ∂μ) ∧
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        ∀ p, IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p → Φ Γ = monotonePathRecursion f 1 p := by
  obtain ⟨u, C, hu, huc, huC, hlim⟩ := exists_seq_contDiff_tendsto_ae_of_isBigO hf hO
  have hum := fun n => (hu n).continuous.measurable
  have hlim' : ∀ᵐ x ∂gaussianReal 0 (1 : ℝ).toNNReal,
      Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
    (gaussianReal_absolutelyContinuous 0 (by simp)).ae_le hlim
  have hε := fun k : ℕ => Nat.one_div_pos_of_nat (α := ℝ) (n := k)
  have hB : ∀ t, Integrable (fun x => Real.exp (t * (C * (1 + |x|)))) (gaussianReal 0 1) :=
    fun t => by
      simpa only [zero_add, one_mul] using integrable_exp_mul_comp_gaussianReal_of_isBigO
        (U := fun x => C * (1 + |x|)) (by fun_prop) ((isBigO_refl _ _).const_mul_left C) t 0 1
  choose n hn1 hn2 using fun k => ((eventually_forall_abs_stepPathRecursion_sub_lt hf hO hum huC
    zero_le_one hlim' (hε k)).and
      (eventually_forall_abs_integral_log_integral_exp_comp_sub_lt.{0, 0} (κ := gaussianReal 0 1)
        hf hum (fun n => ae_of_all _ (huC n)) hB (by simpa using hlim') (hε k))).exists
  have hLip := fun k => ContDiff.lipschitzWith_of_hasCompactSupport (huc (n k)) (hu (n k)) (by simp)
  have hbd := fun k => (huc (n k)).exists_bound_of_continuous (hu (n k)).continuous
  choose B' hB' using hbd
  choose F hF hF' using fun k =>
    exists_continuousMap_eq_monotonePathRecursion_of_lipschitzWith (hLip k).choose_spec (hB' k)
  have hε0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → ℝ))
  obtain ⟨Φ, hΦ⟩ := exists_continuousMap_forall_eq_of_dist_le F hε0
  refine ⟨Φ, fun S _ q hqm hq1 A _ μ _ G _ hG Ω _ P g hgm hg hg0 hgq => ?_, fun Γ hΓ p hp => ?_⟩
  · have : IsProbabilityMeasure P := hg.isProbabilityMeasure
    have hlaw : ∀ s, MeasurePreserving (g s) P (gaussianReal 0 1) := fun s => by
      refine ⟨hgm.comp measurable_prodMk_left, ?_⟩
      rw [(hg.hasGaussianLaw_eval s).map_eq_gaussianReal, hg0, variance_of_integral_eq_zero
        (hg.hasGaussianLaw_eval s).aemeasurable (hg0 s)]
      simp [sq, hgq, hq1]
    have hle : ∀ k a, ‖(∫ ω, Real.log (∫ s, Real.exp (f (g s ω)) ∂G a) ∂P) -
        ∫ ω, Real.log (∫ s, Real.exp (u (n k) (g s ω)) ∂G a) ∂P‖ ≤ 1 / ((k : ℝ) + 1) :=
      fun k a => by
        rw [norm_sub_rev]
        exact (hn2 k S (G a) Ω P g hgm hlaw).le
    have hk := fun k => hF k S q hqm hq1 A μ G hG Ω P g hgm hg hg0 hgq
    refine ⟨integrable_of_forall_norm_sub_le hε0 (fun k => (hk k).1) fun k => ae_of_all μ (hle k),
      fun Λ hΛ => hΦ _ _ fun k => ?_⟩
    rw [(hk k).2 Λ hΛ]
    exact norm_integral_sub_le_of_forall_norm_sub_le hε0 (fun k => (hk k).1)
      (fun k => ae_of_all μ (hle k)) k
  · refine hΦ _ _ fun k => ?_
    rw [hF' k Γ hΓ p hp, dist_comm]
    exact abs_monotonePathRecursion_sub_le_of_forall_stepPath
      (fun k' ζ q h h' => (hn1 k k' ζ q h h').le) hp.isMonotonePath

/-- **The covariance of independent copies of the cascade field.** For a nondecreasing `q` with
`q 0 = 0`, the copies `∑ p, √(q (p + 1) - q p) * (label p of α) i` of the field on the leaves are
uncorrelated, and each has the covariance `q (α ∧ β)`. -/
theorem integral_sqrt_leafField_pi_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {q : ℕ → ℝ} (hq : MonotoneOn q (Iic r)) (hq0 : q 0 = 0) (α β : Fin r → ℕ) (i j : ι) :
    ∫ ℓ, (∑ p : Fin r, √(q (p + 1) - q p) * leafLabel ℓ α p i) *
        ∑ p : Fin r, √(q (p + 1) - q p) * leafLabel ℓ β p j
        ∂labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1) =
      if i = j then q (Fin.prefixOverlap α β) else 0 := by
  refine (integral_leafField_pi_mul (V := ℕ) (fun p => √(q (p + 1) - q p)) α β i j).trans
    (if_congr Iff.rfl ?_ rfl)
  have hs := sum_ite_lt_prefixOverlap_sub (q := q) id α β
  simp only [id, hq0, sub_zero] at hs
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) hs
  rw [Real.sq_sqrt (sub_nonneg.2 (hq (mem_Iic.2 p.isLt.le) (mem_Iic.2 p.isLt) p.val.le_succ))]

section RestoredMean

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] {f : Θ → ℝ → ℝ}

omit [IsProbabilityMeasure ν] in
/-- **The mean of a test after restoring Gaussian fields with random types.** Let `G` be a random
probability measure on a space `S`. Let `g (·, i)`, `i ∈ ι`, be independent centred Gaussian
processes on `S`, each with the covariance `q s t`, and let `t i` be independent types with the law
`ν`. The measure `G`, the processes and the types are independent. Tilt `G` by
`exp (∑ i, f (t i) (g (·, i)))`, and sample replicas `σ k`, `k ∈ R`, from the tilted measure. The
function `Ψ` of the law of an infinite array computes the restored mean of `F` if the mean of `F t`
at the overlaps `q (σ k) (σ k')` and the fields `g (σ k, i)` is always the value of `Ψ` at the law
of the array `q (σ l) (σ l')` of a sample from the measure `G` without the tilt. -/
def IsRestoredMean {ι R : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [Fintype R]
    (ν : Measure Θ) (f : Θ → ℝ → ℝ) (F : (ι → Θ) → (R → R → ℝ) × (R → ι → ℝ) → ℝ)
    (Ψ : ProbabilityMeasure (ℕ → ℕ → ℝ) → ℝ) : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
    ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S × ι → Ω → ℝ),
    Measurable (uncurry g) → IsGaussianProcess g P → (∀ x, ∫ ω, g x ω ∂P = 0) →
    (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = if i = j then q s s' else 0) →
    ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
        (fun σ l l' => q (σ l) (σ l')) →
      Ψ Λ = ∫ p : (ι → Θ) × A, ∫ ω,
        (∫ s, Real.exp (∑ i, f (p.1 i) (g (s, i) ω)) ∂G p.2)⁻¹ ^ Fintype.card R *
          ∫ σ : R → S, F p.1 (fun k k' => q (σ k) (σ k'), fun k i => g (σ k, i) ω) *
            ∏ k, Real.exp (∑ i, f (p.1 i) (g (σ k, i) ω)) ∂Measure.pi (fun _ => G p.2) ∂P
          ∂((Measure.pi fun _ => ν).prod μ)

omit [IsProbabilityMeasure ν] in
theorem isRestoredMean_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
    [Fintype R] {F : (ι → Θ) → (R → R → ℝ) × (R → ι → ℝ) → ℝ}
    {Ψ : ProbabilityMeasure (ℕ → ℕ → ℝ) → ℝ} : IsRestoredMean ν f F Ψ ↔
  ∀ (S : Type) [MeasurableSpace S] (q : S → S → ℝ), Measurable (uncurry q) →
    ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
      (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (g : S × ι → Ω → ℝ),
    Measurable (uncurry g) → IsGaussianProcess g P → (∀ x, ∫ ω, g x ω ∂P = 0) →
    (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = if i = j then q s s' else 0) →
    ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
      (Λ : Measure (ℕ → ℕ → ℝ)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
        (fun σ l l' => q (σ l) (σ l')) →
      Ψ Λ = ∫ p : (ι → Θ) × A, ∫ ω,
        (∫ s, Real.exp (∑ i, f (p.1 i) (g (s, i) ω)) ∂G p.2)⁻¹ ^ Fintype.card R *
          ∫ σ : R → S, F p.1 (fun k k' => q (σ k) (σ k'), fun k i => g (σ k, i) ω) *
            ∏ k, Real.exp (∑ i, f (p.1 i) (g (σ k, i) ω)) ∂Measure.pi (fun _ => G p.2) ∂P
          ∂((Measure.pi fun _ => ν).prod μ) := .rfl

/-- The continuous functionals of the overlap law for a family of marked tests are evaluated
on a finite cascade using the same transformed fields for every test. For given types `t` of the
fields, the transformed field `i` is a function `g' (t i)` of independent labels on the path. The
replica and field index types may have arbitrary finite cardinalities, and the family of tests may
have any index type. -/
theorem exists_continuousMap_integral_tilted_cascade_gaussian {ι : Type} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {L : ℝ≥0}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, LipschitzWith L (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {R : Type*} [Fintype R] {J : Type*}
    {F : J → (ι → Θ) → (R → R → ℝ) × (R → ι → ℝ) → ℝ} (hFm : ∀ j, Measurable (uncurry (F j)))
    (hF : ∀ j t, Continuous (F j t)) {M : J → ℝ} (hM0 : ∀ j, 0 ≤ M j)
    (hM : ∀ j t p, |F j t p| ≤ M j) :
    ∃ Ψ : J → C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      (∀ j, IsRestoredMean ν f (F j) (Ψ j)) ∧
      ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
        StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 →
        ∀ {G : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → Measure (Fin r → ℕ)}
          [∀ u, IsProbabilityMeasure (G u)], Measurable G →
        (∀ᵐ u ∂cascadeLaw(ζ), ∀ α, G u {α} = (∏ p, leafLabel u α p) /
          ∑' β : Fin r → ℕ, ∏ p, leafLabel u β p) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → ℝ),
          (Λ : Measure (ℕ → ℕ → ℝ)) =
            ((cascadeLaw(ζ)).bind fun u => Measure.infinitePi fun _ : ℕ => G u).map
              (fun σ k k' => q (Fin.prefixOverlap (σ k) (σ k'))) →
        ∃ g' : Θ → (Fin r → unitInterval) → ℝ, Measurable (uncurry g') ∧
          ∀ j, Ψ j Λ = ∫ t : ι → Θ, ∫ z, ∫ σ : R → Fin r → ℕ,
            F j t (fun k k' => q (Fin.prefixOverlap (σ k) (σ k')),
              fun k i => g' (t i) fun p => leafLabel z.2 (σ k) p i) ∂Measure.pi (fun _ => G z.1)
            ∂(cascadeLaw(ζ).prod labelLaw(fun _ => Measure.pi fun _ : ι =>
              (volume : Measure unitInterval))) ∂(Measure.pi fun _ => ν) := by
  have hsum (t : ι → Θ) (y : ι → ℝ) : |∑ i, f (t i) (y i)| ≤ Fintype.card ι * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hB (t i) (y i)
  have hA : Measurable (uncurry fun (t : ι → Θ) (y : ι → ℝ) => Real.exp (∑ i, f (t i) (y i))) :=
    Real.measurable_exp.comp <| Finset.measurable_fun_sum _ fun i _ =>
      hfm.comp (by fun_prop : Measurable fun p : (ι → Θ) × (ι → ℝ) => (p.1 i, p.2 i))
  choose Ψ hΨ using fun j =>
    exists_continuousMap_integral_tilted_pi_gaussian.{0, 0, 0} (X := ℝ) (O := ℝ) (R := R) (κ := ι)
      (Measure.pi fun _ : ι => ν) continuous_id (covK := fun x i j => if i = j then x else 0)
      (continuous_pi fun i => continuous_pi fun j => by split_ifs <;> fun_prop) hA
      (fun t => by have := fun θ => (hf θ).continuous; fun_prop) (Real.exp_pos _)
      (fun t y => Real.exp_le_exp.2 (neg_le_of_abs_le (hsum t y)))
      (fun t y => Real.exp_le_exp.2 (le_of_abs_le (hsum t y))) (hFm j) (hF j) (hM0 j) (hM j)
  have hΨ' (j : J) : IsRestoredMean ν f (F j) (Ψ j) := by
    intro S _ q hq A _ μ _ G _ hG Ω _ P g
    simpa only [id] using hΨ j S q hq A μ G hG Ω P g
  refine ⟨Ψ, hΨ', ?_⟩
  intro r ζ q hζ0 hζ1 hmono hq hq0 G _ hGm hG Λ hΛ
  let δ : ℕ → ℝ := fun p => √(q (p + 1) - q p)
  obtain ⟨g', hg', -, h⟩ :=
    exists_measurable_integral_pi_cascade_tilt_gaussian hζ0 hζ1 δ hfm hf hmono
  refine ⟨fun θ => g' (θ, 0), hg'.comp (by fun_prop : Measurable
    fun p : Θ × (Fin r → unitInterval) => ((p.1, (0 : ℝ)), p.2)), fun j => ?_⟩
  have hgm : Measurable (uncurry fun (x : (Fin r → ℕ) × ι) (ℓ : (Σ p : ℕ, Fin p → ℕ) → ℕ → ι → ℝ) =>
      ∑ p : Fin r, δ p * leafLabel ℓ x.1 p x.2) :=
    measurable_from_prod_countable_right fun x => by simp only [leafLabel_def, uncurry]; fun_prop
  rw [hΨ' j _ _ (measurable_of_countable _) _ cascadeLaw(ζ) G hGm _
    labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (fun x ℓ => ∑ p : Fin r, δ p * leafLabel ℓ x.1 p x.2) hgm
    (isGaussianProcess_leafField_pi δ) (integral_leafField_pi δ)
    (fun α β i j => integral_sqrt_leafField_pi_mul hq hq0 α β i j) Λ hΛ]
  obtain ⟨h1, h2⟩ := stronglyMeasurable_normalizer_replicaAverage (R := R) continuous_id hA (hFm j)
    (q := fun α β : Fin r → ℕ => q (Fin.prefixOverlap α β)) (measurable_of_countable _) hGm hgm
  refine (integral_prod _ (.of_bound ((((h1.measurable.inv.pow_const _).mul
    h2.measurable).stronglyMeasurable.integral_prod_right'
      (ν := labelLaw(fun _ => Measure.pi fun _ : ι => gaussianReal 0 1))).aestronglyMeasurable)
        (M j) (.of_forall fun p => ?_))).trans (integral_congr_ae (.of_forall fun t => ?_))
  · refine (norm_integral_le_of_norm_le_const (C := M j) (.of_forall fun ℓ =>
      abs_inv_pow_mul_integral_pi_le (fun _ => (Real.exp_pos _).le) (hM0 j)
        fun _ => hM j _ _)).trans_eq (by simp)
  · have key := h (K := R) (ι := ι) (fun i => (t i, 0)) hG
      (H := fun Q y => F j t (fun k k' => q (Q k k'), y))
      (fun Q => (hF j t).measurable.comp (measurable_const.prodMk measurable_id))
        fun _ _ => hM j _ _
    simp only [zero_add] at key
    exact key

/-- **Fresh Gaussian fields do not change an overlap law with the Ghirlanda–Guerra identities.**
Let the functions `f θ` be bounded and Lipschitz, uniformly in the type `θ`, let `F` be a bounded
continuous function of the overlaps of finitely many replicas, and let `ι` index independent fresh
fields with independent types. The restored mean of `F` is a continuous function `Ψ` of the laws of
infinite arrays, and if the law `Γ` satisfies the Ghirlanda–Guerra identities and has the diagonal
`1`, then `Ψ Γ` is the mean of `F` under `Γ`.

This is the first step of the proof of Proposition 6.2 of the paper ("restoration preserves the
overlap law"), with any finite number of restored patterns. The paper has one function `f`. -/
theorem exists_continuousMap_integral_tilted_pi_gaussian_eq_integral {ι : Type} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {L : ℝ≥0}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, LipschitzWith L (f θ)) {B : ℝ}
    (hB : ∀ θ x, |f θ x| ≤ B) {n : ℕ} {F : (Fin n → Fin n → ℝ) → ℝ} (hF : Continuous F) {M : ℝ}
    (hM : ∀ Q, |F Q| ≤ M) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → ℝ), ℝ),
      IsRestoredMean (ι := ι) ν f (fun _ p => F p.1) Ψ ∧
      ∀ Γ : ProbabilityMeasure (ℕ → ℕ → ℝ),
        IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) →
        Ψ Γ = ∫ R, F (fun k k' => R k k') ∂(Γ : Measure (ℕ → ℕ → ℝ)) := by
  have hFc : Continuous fun R : ℕ → ℕ → ℝ => F fun k k' => R k k' := hF.comp (by fun_prop)
  obtain ⟨Ψ, hΨ, hcas⟩ := exists_continuousMap_integral_tilted_cascade_gaussian (ι := ι) (ν := ν)
    hfm hf hB (R := Fin n) (F := fun (_ : Unit) _ p => F p.1)
    (fun _ => hF.measurable.comp measurable_snd.fst) (fun _ _ => hF.comp continuous_fst)
    (fun _ => (abs_nonneg _).trans (hM 0)) (fun _ _ p => hM p.1)
  refine ⟨Ψ (), hΨ (), fun Γ hΓ => ?_⟩
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  choose hΓg r ζ q hζ0 hζ1 hmono hq hq0 hqr h01 using h
  refine tendsto_nhds_unique (((Ψ ()).continuous.tendsto Γ).comp hΓ') ?_
  refine ((ProbabilityMeasure.tendsto_integral_of_ae_abs_le hΓ' hFc (K := M)
    (.of_forall fun _ => .of_forall fun _ => hM _)).2.congr fun m => ?_)
  have hqm := (hq m).monotoneOn
  obtain ⟨G, hGp, hG, hΓeq⟩ := exists_kernel_cascade_of_map_apply_zero_one_eq
    (hζ0 m) (hζ1 m) (hmono m) hqm (hq0 m) (by simpa only [hqr m] using hΓg m) (h01 m)
  have hqK : Measurable (uncurry fun α β : Fin (r m) → ℕ => q m (Fin.prefixOverlap α β)) :=
    measurable_of_countable _
  obtain ⟨g', hg', heval⟩ := hcas (hζ0 m) (hζ1 m) (hmono m) hqm (hq0 m)
    G.measurable hG (Γ' m) hΓeq
  rw [comp_apply, heval ()]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_fun_fst (fun u =>
    ∫ σ : Fin n → Fin (r m) → ℕ, F (fun k k' => q m (Fin.prefixOverlap (σ k) (σ k')))
      ∂Measure.pi (fun _ => G u))]
  simp only [probReal_univ, one_smul]
  rw [hΓeq, integral_map (by fun_prop) (f := fun R : ℕ → ℕ → ℝ => F fun k k' => R k k')
    hFc.aestronglyMeasurable]
  exact Measure.integral_bind_infinitePi_comp (P := cascadeLaw(ζ m))
    (g := fun σ : Fin n → Fin (r m) → ℕ => F fun k k' => q m (Fin.prefixOverlap (σ k) (σ k')))
    G.measurable Fin.val_injective (hF.measurable.comp (measurable_pi_iff.2 fun k =>
      measurable_pi_iff.2 fun k' => hqK.comp (f := fun x : Fin n → Fin (r m) → ℕ => (x k, x k'))
        (by fun_prop))).stronglyMeasurable fun σ => (Real.norm_eq_abs _).trans_le (hM _)

end RestoredMean

/-- `tendsto_integral_log_integral_exp_monotonePathRecursion` for a disorder space in the lowest
universe. -/
private theorem tendsto_integral_log_integral_exp_monotonePathRecursion_of_type (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {ι : Type*} {l : Filter ι} {S A Ω : ι → Type}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (Ω i)]
    {q : ∀ i, S i → S i → ℝ} (hqm : ∀ i, Measurable (uncurry (q i))) (hq1 : ∀ i s, q i s s = 1)
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {P : ∀ i, Measure (Ω i)}
    {g : ∀ i, S i → Ω i → ℝ} (hgm : ∀ i, Measurable (uncurry (g i)))
    (hg : ∀ i, IsGaussianProcess (g i) (P i)) (hg0 : ∀ i s, ∫ ω, g i s ω ∂P i = 0)
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = q i s t)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ l l' => q i (σ l) (σ l'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) {p : ℝ → ℝ}
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.exp (f (g i s ω)) ∂G i a) ∂P i ∂μ i) l
      (𝓝 (monotonePathRecursion f 1 p)) := by
  obtain ⟨Φ, h1, h2⟩ := exists_continuousMap_eq_monotonePathRecursion hf hO
  rw [← h2 Γ hΓ p hp]
  refine ((Φ.continuous.tendsto Γ).comp hlim).congr fun i => ?_
  exact (h1 (S i) (q i) (hqm i) (hq1 i) (A i) (μ i) (G i) (hG i) (Ω i) (P i) (g i) (hgm i) (hg i)
    (hg0 i) (hgq i)).2 (Λ i) (hΛ i)

/-- **The mean free energy of a fresh pattern converges to the value of the pattern recursion.** For
every `i` let `G` be a random probability measure on a space `S i`, and let `g` be an independent
centered Gaussian process with the variance `1`. Suppose that the laws of the arrays of the
covariances of `g` at a sample from `G` converge weakly to a law `Γ` that satisfies the
Ghirlanda–Guerra identities, and let `p` be the quantile path of the overlap. Then
`𝔼 log ∫ exp f(g s) dG(s)` converges to the value of the pattern recursion at `p`, for every
measurable function `f` of linear growth.

This is Lemma 4.8 of the paper, which has bounded continuous functions `f`. -/
theorem tendsto_integral_log_integral_exp_monotonePathRecursion (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) {ι : Type*} {l : Filter ι} {S Ω : ι → Type} {A : ι → Type*}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (Ω i)]
    {q : ∀ i, S i → S i → ℝ} (hqm : ∀ i, Measurable (uncurry (q i))) (hq1 : ∀ i s, q i s s = 1)
    {μ : ∀ i, Measure (A i)} [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
    [∀ i a, IsProbabilityMeasure (G i a)] (hG : ∀ i, Measurable (G i)) {P : ∀ i, Measure (Ω i)}
    {g : ∀ i, S i → Ω i → ℝ} (hgm : ∀ i, Measurable (uncurry (g i)))
    (hg : ∀ i, IsGaussianProcess (g i) (P i)) (hg0 : ∀ i s, ∫ ω, g i s ω ∂P i = 0)
    (hgq : ∀ i s t, ∫ ω, g i s ω * g i t ω ∂P i = q i s t)
    {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ l l' => q i (σ l) (σ l'))
    {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} (hlim : Tendsto Λ l (𝓝 Γ))
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) {p : ℝ → ℝ}
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ ω, Real.log (∫ s, Real.exp (f (g i s ω)) ∂G i a) ∂P i ∂μ i) l
      (𝓝 (monotonePathRecursion f 1 p)) := by
  let G' (i : ι) (a : A i) : ProbabilityMeasure (S i) := ⟨G i a, inferInstance⟩
  have hG' (i : ι) : Measurable (G' i) := (hG i).subtype_mk
  have hinf (i : ι) : Measurable fun m : ProbabilityMeasure (S i) =>
      Measure.infinitePi fun _ : ℕ => (m : Measure (S i)) :=
    Measure.measurable_infinitePi_const measurable_subtypeVal
  have (i : ι) : IsProbabilityMeasure ((μ i).map (G' i)) :=
    (Measure.isProbabilityMeasure_map_iff (hG' i).aemeasurable).2 inferInstance
  have (i : ι) : IsProbabilityMeasure (P i) := (hg i).isProbabilityMeasure
  refine (tendsto_integral_log_integral_exp_monotonePathRecursion_of_type hf hO hqm hq1
    (A := fun i => ProbabilityMeasure (S i)) (μ := fun i => (μ i).map (G' i))
    (G := fun _ m => m.toMeasure) (fun _ => measurable_subtypeVal) hgm hg hg0 hgq (fun i => ?_)
    hlim hΓ hp).congr fun i => ?_
  · rw [hΛ i, Measure.bind_map (hG' i).aemeasurable (hinf i).aemeasurable]
    rfl
  · exact integral_map (hG' i).aemeasurable (measurable_integral_log_integral_exp
      (Ω := ProbabilityMeasure (S i)) (G := fun m => m.toMeasure) (u := fun s ω => f (g i s ω))
      measurable_subtypeVal (hf.comp (hgm i)) (P i)).aestronglyMeasurable

end SpinGlasses
