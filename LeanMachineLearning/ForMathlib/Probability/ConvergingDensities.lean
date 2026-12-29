/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pratt
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Laws under converging densities

Let the densities `Z n` with respect to `P` converge almost surely to a density `Z₀`. By Scheffé's
lemma the measures `Z n P` converge to `Z₀ P` in total variation, so the law of a random variable,
and its independence of a fixed σ-algebra, pass to the limit, also if the random variable itself
depends on `n` and converges almost surely. This proves Girsanov's theorem for general integrands
from the case of bounded ones.

## Main results

* `ProbabilityTheory.hasLaw_and_indep_withDensity_of_tendsto`: limits of laws and of independence.
* `MeasureTheory.tendsto_integral_comp_indicator_Icc`: replacing `h` by `0` where `|h| > n` does not
  change the integral of `F ∘ h` in the limit, if `F 0 = 0`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.11 (b),
  where the result is used.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory TauCeti TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-- **Truncation under an integral.** If `F 0 = 0` and `F ∘ h` is integrable, then the integrals of
`F` of the function `h 1_{|h| ≤ n}` tend to the integral of `F ∘ h`. -/
theorem tendsto_integral_comp_indicator_Icc {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {_ : MeasurableSpace α} {μ : Measure α} {h : α → ℝ} (hh : AEMeasurable h μ) {F : ℝ → E}
    (hF0 : F 0 = 0) (hF : Integrable (fun a ↦ F (h a)) μ) :
    Tendsto (fun n : ℕ ↦ ∫ a, F ((Icc (-n : ℝ) n).indicator id (h a)) ∂μ) atTop
      (𝓝 (∫ a, F (h a) ∂μ)) := by
  have he (n : ℕ) (a : α) : F ((Icc (-n : ℝ) n).indicator id (h a)) =
      (h ⁻¹' Icc (-n : ℝ) n).indicator (fun a ↦ F (h a)) a := by
    by_cases ha : h a ∈ Icc (-n : ℝ) n <;> simp [indicator, ha, hF0]
  simp only [he]
  refine tendsto_integral_of_dominated_convergence (fun a ↦ ‖F (h a)‖)
    (fun n ↦ hF.1.indicator₀ (hh.nullMeasurableSet_preimage measurableSet_Icc)) hF.norm
    (fun n ↦ .of_forall fun a ↦ norm_indicator_le_norm_self _ _) (.of_forall fun a ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|h a|⌉₊] with n hn
  have ha : a ∈ h ⁻¹' Icc (-n : ℝ) n := abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))
  exact (indicator_of_mem ha fun a ↦ F (h a)).symm

end MeasureTheory

namespace ProbabilityTheory

/-- **Laws and independence under converging densities.** Let the densities `Z n` converge almost
surely to `Z₀`, all with mean one, and let `Y n → Y₀` almost surely. If under `Z n P` each `Y n` has
the law `ν` and is independent of the σ-algebra `m`, then `Y₀` has the same two properties under
`Z₀ P`. -/
theorem hasLaw_and_indep_withDensity_of_tendsto {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [HasOuterApproxClosed E] [MeasurableSpace E] [BorelSpace E]
    (hm : m ≤ mΩ) {P : Measure Ω} {ν : Measure E} {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    {Y : ℕ → Ω → E} {Y₀ : Ω → E}
    (hZ : ∀ n, Integrable (Z n) P) (hZ₀ : Integrable Z₀ P) (hZ0 : ∀ n, 0 ≤ᵐ[P] Z n)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z₀ ω)))
    (hint : ∀ n, ∫ ω, Z n ω ∂P = 1) (hint₀ : ∫ ω, Z₀ ω ∂P = 1)
    (hY : ∀ n, AEMeasurable (Y n) P) (hY₀ : AEMeasurable Y₀ P)
    (hYlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)))
    (hlaw : ∀ n, HasLaw (Y n) ν (P.withDensity fun ω ↦ ENNReal.ofReal (Z n ω)))
    (hind : ∀ n, Indep (.comap (Y n) inferInstance) m
      (P.withDensity fun ω ↦ ENNReal.ofReal (Z n ω))) :
    HasLaw Y₀ ν (P.withDensity fun ω ↦ ENNReal.ofReal (Z₀ ω)) ∧
      Indep (.comap Y₀ inferInstance) m (P.withDensity fun ω ↦ ENNReal.ofReal (Z₀ ω)) := by
  have hZ₀0 : 0 ≤ᵐ[P] Z₀ := by
    filter_upwards [hlim, ae_all_iff.2 hZ0] with ω h h' using ge_of_tendsto' h h'
  have := isProbabilityMeasure_withDensity_ofReal hZ₀0 hint₀
  have (n : ℕ) := isProbabilityMeasure_withDensity_ofReal (hZ0 n) (hint n)
  have : IsProbabilityMeasure ν := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  set Q := P.withDensity fun ω ↦ ENNReal.ofReal (Z₀ ω)
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  have key (A : Set Ω) (hA : MeasurableSet[m] A) : HasLaw Y₀ (Q A • ν) (Q.restrict A) := by
    refine ⟨(hY₀.mono_ac hQP).restrict, ?_⟩
    have hYA := (hY₀.mono_ac hQP).restrict (s := A)
    have : IsFiniteMeasure (Q A • ν) := ν.smul_finite (measure_ne_top _ _)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    rw [integral_map hYA g.continuous.aestronglyMeasurable, integral_smul_measure]
    have hg (ω : Ω) (f : Ω → E) : |A.indicator (fun ω ↦ g (f ω)) ω| ≤ ‖g‖ := by
      by_cases h : ω ∈ A
      · simpa [h] using g.norm_coe_le_norm (f ω)
      · simp [h]
    have hgm {f : Ω → E} (hf : AEMeasurable f P) :
        AEStronglyMeasurable (A.indicator fun ω ↦ g (f ω)) P :=
      (g.continuous.measurable.comp_aemeasurable hf).aestronglyMeasurable.indicator (hm A hA)
    have h1 := tendsto_integral_smul_of_tendsto_integral (.of_forall hZ) hZ₀ (.of_forall hZ0) hlim
      (by simp [hint, hint₀]) (f := fun n ↦ A.indicator fun ω ↦ g (Y n ω))
      (F := A.indicator fun ω ↦ g (Y₀ ω)) (.of_forall fun n ↦ hgm (hY n))
      (.of_forall fun n ↦ .of_forall fun ω ↦ hg ω _) (by
        filter_upwards [hYlim] with ω h
        by_cases hω : ω ∈ A
        · simpa [hω, Function.comp_def] using (g.continuous.tendsto _).comp h
        · simp [hω])
    have h2 := tendsto_integral_smul_of_tendsto_integral (.of_forall hZ) hZ₀ (.of_forall hZ0) hlim
      (by simp [hint, hint₀]) (f := fun _ ↦ A.indicator (1 : Ω → ℝ)) (F := A.indicator 1) (C := 1)
      (.of_forall fun n ↦ aestronglyMeasurable_const.indicator (hm A hA))
      (.of_forall fun n ↦ .of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω])
      (.of_forall fun _ ↦ tendsto_const_nhds)
    have hQi {Z : Ω → ℝ} (hZ : Integrable Z P) (h0 : 0 ≤ᵐ[P] Z) (f : Ω → ℝ) :
        ∫ ω, Z ω • A.indicator f ω ∂P =
          ∫ ω in A, f ω ∂P.withDensity fun ω ↦ ENNReal.ofReal (Z ω) := by
      rw [← integral_indicator (hm A hA), integral_withDensity_ofReal hZ.aemeasurable h0]
    simp only [hQi (hZ _) (hZ0 _), hQi hZ₀ hZ₀0] at h1 h2
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one] at h2
    refine tendsto_nhds_unique (h1.congr fun n ↦ ?_) (h2.mul_const (∫ x, g x ∂ν))
    have h := Indep.hasLaw_restrict (hind n) (hlaw n) hA
    rw [← integral_map h.aemeasurable g.continuous.aestronglyMeasurable, h.map_eq,
      integral_smul_measure]
    rw [measureReal_def, smul_eq_mul]
  exact ⟨by simpa using key univ .univ, indep_comap_of_forall_hasLaw_restrict key⟩

end ProbabilityTheory
