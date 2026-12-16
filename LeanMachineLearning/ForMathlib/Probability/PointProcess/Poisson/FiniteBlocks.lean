/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.IntensityUniqueness
public import LeanMachineLearning.ForMathlib.Probability.Independence.IndepFunFinPadding

/-!
# Point clouds of finitely many independent Poisson blocks

Panchenko's equivalence theorem (`identDistrib_poissonCountingMeasure_of_intensity_eq`) compares
two *countable* families of independent Poisson blocks.  For finite families indexed by arbitrary
finite types `C` and `C'`, as arise when a Poisson cloud is split over a finite set of classes, we
pad by blocks of rate zero (`exists_padded_poissonBlocks`) and obtain
`identDistrib_sum_poissonBlocks`: the point clouds `∑_c ∑_{l < N_c} δ_{x_{c,l}}` of two finite
independent families have the same law whenever the intensities `∑_c r_c μ_c` agree.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}

/-- A finite family of independent Poisson blocks is a countable family of independent Poisson
blocks, padded by blocks with rate zero. -/
theorem exists_padded_poissonBlocks {C : Type*} [Fintype C] [Nonempty S]
    [IsProbabilityMeasure P] (μ : C → Measure S) [∀ c, IsProbabilityMeasure (μ c)] (r : C → ℝ≥0)
    {X : C → Ω → ℕ × (ℕ → S)} (hXm : ∀ c, Measurable (X c)) (hX : iIndepFun X P)
    (hlaw : ∀ c, HasLaw (X c) ((Po(r c)).prod (Measure.infinitePi fun _ : ℕ => μ c)) P) :
    ∃ (ν' : ℕ → Measure S) (_ : ∀ n, IsProbabilityMeasure (ν' n)) (r' : ℕ → ℝ≥0)
      (B : ℕ → Ω → ℕ × (ℕ → S)), (∀ n, Measurable (B n)) ∧ iIndepFun B P ∧
      (∀ n, HasLaw (B n) ((Po(r' n)).prod (Measure.infinitePi fun _ : ℕ => ν' n)) P) ∧
      (Measure.sum fun n => (r' n : ℝ≥0∞) • ν' n) = ∑ c, (r c : ℝ≥0∞) • μ c ∧
      ∀ ω, poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) =
        ∑ c, ∑ l ∈ Finset.range (X c ω).1, Measure.dirac ((X c ω).2 l) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let e := Fintype.equivFin C
  let K := Fintype.card C
  let ι : Fin K → C := e.symm
  let X' : Fin K → Ω → ℕ × (ℕ → S) := fun i => X (ι i)
  have hX' : iIndepFun X' P := hX.precomp e.symm.injective
  have hsum : ∀ f : ℕ → Measure S, (∀ n, K ≤ n → f n = 0) →
      Measure.sum f = ∑ c, f (e c) := by
    intro f hf
    ext T hT
    rw [Measure.sum_apply _ hT, tsum_eq_sum (s := Finset.range K),
      Finset.sum_range]
    · simp only [FunLike.coe_sum, Finset.sum_apply]
      exact (Equiv.sum_comp e fun i : Fin K => f i T).symm
    · intro n hn
      simp [hf n (by simpa using hn)]
  let z : ℕ × (ℕ → S) := (0, fun _ => s₀)
  let B : ℕ → Ω → ℕ × (ℕ → S) := fun n ω => if h : n < K then X' ⟨n, h⟩ ω else z
  let r' : ℕ → ℝ≥0 := fun n => if h : n < K then r (ι ⟨n, h⟩) else 0
  let ν' : ℕ → Measure S := fun n => if h : n < K then μ (ι ⟨n, h⟩) else Measure.dirac s₀
  have hν' : ∀ n, IsProbabilityMeasure (ν' n) := fun n => by
    by_cases h : n < K <;> simp only [ν', h, dite_true, dite_false] <;> infer_instance
  refine ⟨ν', hν', r', B, fun n => ?_, iIndepFun_dite_const hX' z, fun n => ?_, ?_, fun ω => ?_⟩
  · by_cases h : n < K <;> simp only [B, h, dite_true, dite_false]
    · exact hXm _
    · exact measurable_const
  · by_cases h : n < K <;> simp only [B, r', ν', h, dite_true, dite_false]
    · exact hlaw _
    · refine ⟨aemeasurable_const, ?_⟩
      simp [poissonMeasure_zero, Measure.infinitePi_dirac, Measure.dirac_prod_dirac, z]
  · rw [hsum _ fun n hn => by simp [r', ν', not_lt.2 hn]]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hk : ((e c : Fin K) : ℕ) < K := (e c).2
    simp [r', ν', ι, hk]
  · simp only [poissonCountingMeasure, B]
    rw [hsum _ fun n hn => by simp [not_lt.2 hn, z]]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hk : ((e c : Fin K) : ℕ) < K := (e c).2
    simp [X', ι, hk]

/-- **Merging independent Poisson clouds (Panchenko, Theorem 2.4, finite form).** Let
`X c = (N_c, (x_{c,l})_l)` be independent blocks with `N_c ~ Po(r c)` and i.i.d. points of law
`μ c`, and let `X' c'` be another independent finite family of this kind, on another probability
space. If the intensities `∑_c r_c μ_c` and `∑_{c'} r'_{c'} μ'_{c'}` agree, the point clouds
`∑_c ∑_{l < N_c} δ_{x_{c,l}}` and `∑_{c'} ∑_{l < N'_{c'}} δ_{x'_{c',l}}` have the same law as random
measures. -/
theorem identDistrib_sum_poissonBlocks {Ω' C C' : Type*} [MeasurableSpace Ω'] [Fintype C]
    [Fintype C'] {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (μ : C → Measure S) [∀ c, IsProbabilityMeasure (μ c)] (r : C → ℝ≥0)
    {X : C → Ω → ℕ × (ℕ → S)} (hXm : ∀ c, Measurable (X c)) (hX : iIndepFun X P)
    (hlaw : ∀ c, HasLaw (X c) ((Po(r c)).prod (Measure.infinitePi fun _ : ℕ => μ c)) P)
    (μ' : C' → Measure S) [∀ c, IsProbabilityMeasure (μ' c)] (r' : C' → ℝ≥0)
    {X' : C' → Ω' → ℕ × (ℕ → S)} (hXm' : ∀ c, Measurable (X' c)) (hX' : iIndepFun X' Q)
    (hlaw' : ∀ c, HasLaw (X' c) ((Po(r' c)).prod (Measure.infinitePi fun _ : ℕ => μ' c)) Q)
    (hμ : ∑ c, (r c : ℝ≥0∞) • μ c = ∑ c, (r' c : ℝ≥0∞) • μ' c) :
    IdentDistrib (fun ω => ∑ c, ∑ l ∈ Finset.range (X c ω).1, Measure.dirac ((X c ω).2 l))
      (fun ω => ∑ c, ∑ l ∈ Finset.range (X' c ω).1, Measure.dirac ((X' c ω).2 l)) P Q := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have hsub : Subsingleton (Measure S) :=
      ⟨fun a b => Measure.ext fun t _ => by simp [Set.eq_empty_of_isEmpty t]⟩
    have h1 : (fun ω => ∑ c, ∑ l ∈ Finset.range (X c ω).1, Measure.dirac ((X c ω).2 l)) =
        fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    have h2 : (fun ω => ∑ c, ∑ l ∈ Finset.range (X' c ω).1, Measure.dirac ((X' c ω).2 l)) =
        fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    rw [h1, h2]
    exact ⟨aemeasurable_const, aemeasurable_const, by simp [Measure.map_const]⟩
  obtain ⟨ν, hν, rr, B, hBm, hB, hBlaw, hBμ, hBc⟩ := exists_padded_poissonBlocks μ r hXm hX hlaw
  obtain ⟨ν', hν', rr', B', hBm', hB', hBlaw', hBμ', hBc'⟩ :=
    exists_padded_poissonBlocks μ' r' hXm' hX' hlaw'
  have := identDistrib_poissonCountingMeasure_of_intensity_eq ν rr ν' rr' hBm hB hBlaw hBm' hB'
    hBlaw' (hBμ.trans (hμ.trans hBμ'.symm))
  simpa only [hBc, hBc'] using this

end ProbabilityTheory
