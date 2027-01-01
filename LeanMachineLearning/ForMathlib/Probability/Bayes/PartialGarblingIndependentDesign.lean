/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Bayes.ObservationExchange
public import LeanMachineLearning.ForMathlib.Probability.Kernel.PartialGarbling
public import Mathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Probability.Bayes.PartialGarblingFreeEntropy
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt

/-!
# Garbled observations with independent design rows

The observation `j` has a design row `ω j`, which is known, and the density `p (ω j) · x` given the
parameter `x`. The rows are independent with a common law. Then the information of one observation
given all others is the same for every observation. So the comparison of the free entropies for
partly garbled observations is a bound by the information of one new observation, for a statistician
who knows the other observations without any garbling.

## Main results

* `MeasureTheory.MeasurePreserving.observationInformation_comp`: the information does not change if
  the data are renamed.
* `ProbabilityTheory.integral_evidenceEntropy_option_sub_le`: the comparison.

## References

No source found for this form. The use of a small number of additional observations is from
J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395,
Section 5.1.
-/

public section

open MeasureTheory Real Set ProbabilityTheory

/-- The information of an additional observation does not change if the data are renamed. -/
theorem MeasureTheory.MeasurePreserving.observationInformation_comp {X W R R' : Type*}
    [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace R] [MeasurableSpace R']
    {τ : Measure R} {τ' : Measure R'} {T : R → R'} (hT : MeasurePreserving T τ τ')
    (hTe : MeasurableEmbedding T) (μ : Measure X) (ρ : Measure W) (A : R' → X → ℝ)
    (q : W → X → ℝ) :
    observationInformation τ μ ρ (fun r => A (T r)) q = observationInformation τ' μ ρ A q := by
  simp only [observationInformation_def]
  exact hT.integral_comp hTe fun r => (∫ x, A r x ∂μ) * ∫ w, (∫ x, q w x * A r x ∂μ) /
    (∫ x, A r x ∂μ) * log ((∫ x, q w x * A r x ∂μ) / ∫ x, A r x ∂μ) ∂ρ

namespace ProbabilityTheory

variable {Ω X Y W J : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace W] [Fintype J] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X}
  {ν : Measure Y} {ρ : Measure W}
  {p : Ω → Y → X → ℝ} {g : W → Y → ℝ} {m M : Y → ℝ} {ε a b : ℝ}

/-- The information of the observation `i`, averaged over the design, does not depend on `i`. -/
private theorem integral_observationInformation_ne_eq {K : Type*} [Fintype K] [DecidableEq K]
    (i : K) (e : J ≃ {j // j ≠ i}) (q : Ω → W → X → ℝ) :
    ∫ ω : K → Ω, observationInformation (Measure.pi fun _ : {j // j ≠ i} => ν) μ ρ
        (fun y x => ∏ j : {j // j ≠ i}, p (ω j) (y j) x) (q (ω i)) ∂(Measure.pi fun _ => P) =
      ∫ z : Ω × (J → Ω), observationInformation (Measure.pi fun _ : J => ν) μ ρ
        (fun y x => ∏ j, p (z.2 j) (y j) x) (q z.1) ∂P.prod (Measure.pi fun _ => P) := by
  have h1 := TauCeti.measurePreserving_piSplitAt (fun _ : K => P) i
  have h2 := (MeasurePreserving.id P).prod
    (TauCeti.measurePreserving_pi_comp_equiv (fun _ : {j // j ≠ i} => P) e)
  have h3 := TauCeti.measurePreserving_pi_comp_equiv (fun _ : {j // j ≠ i} => ν) e
  rw [← h2.integral_comp (MeasurableEmbedding.id.prodMap
      (MeasurableEquiv.arrowCongr' e.symm (.refl Ω)).measurableEmbedding),
    ← h1.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [MeasurableEquiv.piSplitAt_apply, Prod.map_fst, Prod.map_snd, id]
  rw [← h3.observationInformation_comp (MeasurableEquiv.arrowCongr' e.symm
    (.refl Y)).measurableEmbedding]
  congr 1
  ext y x
  exact (e.prod_comp fun j : {j // j ≠ i} => p (ω j) (y j) x).symm

/-- **The comparison for independent design rows.** Each of the observations, which are indexed by
`J` and one further element, is kept with probability `1 - ε`. With probability `ε` it is replaced
by a variable `w` with the density `g · y`, where `y` is the true observation, or in the reference
model by pure noise. The free entropies of the two models differ by at most `ε (|J| + 1)` times the
information of one new garbled observation, given `|J|` true observations. -/
theorem integral_evidenceEntropy_option_sub_le [IsProbabilityMeasure μ] [SigmaFinite ν]
    [IsProbabilityMeasure ρ]
    (hp : Measurable (Function.uncurry fun (y : Y) (z : Ω × X) => p z.1 y z.2))
    (hmm : Measurable m) (hMm : Measurable M) (hm : ∀ y, 0 < m y)
    (hpm : ∀ ω y x, p ω y x ∈ Icc (m y) (M y)) (hp1 : ∀ ω x, ∫ y, p ω y x ∂ν = 1)
    (hi : Integrable (fun y => M y * (1 + |log (m y)| + |log (M y)|)) ν) (hε : ε ∈ Ioo 0 1)
    (ha : 0 < a) (hg : Measurable (Function.uncurry g)) (hab : ∀ w y, g w y ∈ Icc a b)
    (hg1 : ∀ y, ∫ w, g w y ∂ρ = 1) :
    ∫ ω : Option J → Ω, evidenceEntropy (Measure.pi fun _ => ν.map Sum.inl + ρ.map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity ν ε g (fun y => p (ω j) y x) (z j))
          ∂(Measure.pi fun _ => P) -
      ∫ ω : Option J → Ω, evidenceEntropy (Measure.pi fun _ => ν.map Sum.inl + ρ.map Sum.inr) μ
        (fun z x => ∏ j, partialGarblingDensity ν ε (fun _ _ => 1) (fun y => p (ω j) y x) (z j))
          ∂(Measure.pi fun _ => P) ≤
      ε * ((Fintype.card J + 1) * ∫ z : Ω × (J → Ω), observationInformation
        (Measure.pi fun _ : J => ν) μ ρ (fun y x => ∏ j, p (z.2 j) (y j) x)
        (fun w x => ∫ y, g w y * p z.1 y x ∂ν) ∂P.prod (Measure.pi fun _ => P)) := by
  classical
  refine (integral_evidenceEntropy_partialGarbling_sub_le (J := Option J) (ν := fun _ => ν)
    (ρ := fun _ => ρ) (P := Measure.pi fun _ => P) (p := fun ω j => p (ω j)) (g := fun _ => g)
    (m := fun _ => m) (M := fun _ => M)
    (fun j => hp.comp (f := fun z : Y × ((Option J → Ω) × X) => (z.1, z.2.1 j, z.2.2))
      (by fun_prop))
    (fun _ => hmm) (fun _ => hMm) (fun _ => hm) (fun ω j => hpm (ω j)) (fun ω j => hp1 (ω j))
    (fun _ => hi) hε ha (fun _ => hg) (fun _ => hab) fun _ => hg1).trans_eq ?_
  congr 1
  have h (i : Option J) := integral_observationInformation_ne_eq (P := P) (μ := μ) (ν := ν)
    (ρ := ρ) (p := p) i
    (Fintype.equivOfCardEq (by simp) : J ≃ {j // j ≠ i})
    fun ω₀ w x => ∫ y, g w y * p ω₀ y x ∂ν
  rw [Finset.sum_congr rfl fun i _ => h i]
  simp

end ProbabilityTheory
