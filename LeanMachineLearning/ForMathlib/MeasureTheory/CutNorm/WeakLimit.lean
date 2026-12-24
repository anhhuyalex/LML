/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.CutNorm.ContinuousTestFunctions
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MeasurePreservingMatching
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The cut norm and weak limits of coded functions

Consider functions `W i (x, y)` of two variables on probability spaces `α i × β i` that depend on
`i`. Suppose that the variables are coded by points `A i x` and `B i y` of fixed spaces `S` and
`S'`, and that the laws of the triples `(A i x, B i y, W i (x, y))` converge weakly. This file
contains the three steps from the weak convergence to the convergence of the functions themselves in
the cut norm after measure preserving changes of the two variables.

## Main results

* `eventually_exists_measurePreserving_measure_ne_lt`: there are measure preserving maps from
  `S × [0, 1]` to `α i` that respect a given finite code outside a small set.
* `cutNorm_sub_integral_le_of_tendsto`: a bound of the distance in the cut norm between `h ∘ W i`
  and a continuous function of the codes is preserved in the limit.
* `cutNorm_coe_unitInterval_sub_le`: two functions with values in `[0, 1]` that agree outside small
  sets of `x` and `y` are close in the cut norm.
* `cutNorm_comp_sub_comp_fst_le`: the distance in the cut norm between two functions on different
  spaces after a change of variables.

## References

* [L. Lovász, B. Szegedy, *Szemerédi's lemma for the analyst*, GAFA 17, 2007].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Appendix A.1.
-/

@[expose] public section

open Filter ProbabilityTheory TopologicalSpace
open scoped unitInterval Topology ENNReal

namespace MeasureTheory

/-- **Weak convergence and maps that respect a finite code.** Let the laws of the variables `A i` on
the probability spaces `α i` converge weakly to `P`, and let `r` be a continuous function with
finitely many values. For all large `i` there is a measure preserving map `T` from `S × [0, 1]` to
`α i` such that `r s = r (A i (T (s, u)))` outside a set of small measure. -/
theorem eventually_exists_measurePreserving_measure_ne_lt {ι S F : Type*} {l : Filter ι}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [HasOuterApproxClosed S]
    [Finite F] [TopologicalSpace F] [DiscreteTopology F] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)] {μ : ∀ i, Measure (α i)}
    [∀ i, IsProbabilityMeasure (μ i)] {A : ∀ i, α i → S} (hA : ∀ i, Measurable (A i))
    {Q : ι → ProbabilityMeasure S} (hQ : ∀ i, (Q i : Measure S) = (μ i).map (A i))
    {P : ProbabilityMeasure S} (hlim : Tendsto Q l (𝓝 P)) {r : S → F} (hr : Continuous r)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ T : S × I → α i, MeasurePreserving T ((P : Measure S).prod volume) (μ i) ∧
      (P : Measure S).prod volume {q | r q.1 ≠ r (A i (T q))} < ε := by
  have := Fintype.ofFinite F
  let _ : MeasurableSpace F := ⊤
  have : MeasurableSingletonClass F := ⟨fun _ => trivial⟩
  have hc : ∀ f, IsClopen (r ⁻¹' {f}) := fun f => (isClopen_discrete _).preimage hr
  have hrm : Measurable r := measurable_to_countable' fun f => (hc f).isOpen.measurableSet
  have h1 : Tendsto (fun i => ∑ f, ((P : Measure S) (r ⁻¹' {f}) -
      min ((P : Measure S) (r ⁻¹' {f})) ((μ i) ((r ∘ A i) ⁻¹' {f})))) l (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.univ (α := F))]
    refine tendsto_finsetSum _ fun f _ => ?_
    have h2 : Tendsto (fun i => (Q i : Measure S) (r ⁻¹' {f})) l
        (𝓝 ((P : Measure S) (r ⁻¹' {f}))) :=
      ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim (by
        rw [(hc f).frontier_eq, measure_empty])
    have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (P : Measure S) (r ⁻¹' {f})))
      ((tendsto_const_nhds (x := (P : Measure S) (r ⁻¹' {f}))).min h2) (.inl (measure_ne_top _ _))
    rw [min_self, tsub_self] at h3
    refine h3.congr fun i => ?_
    rw [hQ, Measure.map_apply (hA i) (hc f).isOpen.measurableSet]
    rfl
  filter_upwards [h1.eventually_lt_const hε] with i hi
  exact exists_measurePreserving_measure_ne_lt hrm (hrm.comp (hA i)) hi

/-- The averages of a measurable function with values in `[0, 1]` over the measures of a Markov
kernel are integrable for every finite measure. -/
theorem integrable_integral_kernel_coe_unitInterval {Y X : Type*} [MeasurableSpace Y]
    [MeasurableSpace X] (κ : Kernel Y X) [IsMarkovKernel κ] (ρ : Measure Y) [IsFiniteMeasure ρ]
    {h : X → I} (hh : Measurable h) : Integrable (fun y => ∫ x, (h x : ℝ) ∂κ y) ρ :=
  .of_bound (StronglyMeasurable.integral_kernel_prod_right' (f := fun y : Y × X => (h y.2 : ℝ))
    (by fun_prop)).aestronglyMeasurable 1 (.of_forall fun y => by
      simpa using norm_integral_le_of_norm_le_const (μ := κ y) (f := fun x => (h x : ℝ)) (C := 1)
        (.of_forall fun x => by simpa using unitInterval.abs_sub_le_one (h x) 0))

/-- **A bound of the cut norm in the weak limit.** Let the laws of the triples
`(A i x, B i y, W i (x, y))` converge weakly to a law on `(S × S') × X` that has the form
`(p ⊗ q) ⊗ κ`. If the distance in the cut norm between `h (W i (x, y))` and `G (A i x, B i y)` is
asymptotically at most `c`, then the distance between `G` and the function
`(s, t) ↦ ∫ h dκ(s, t)` is at most `c`. -/
theorem cutNorm_sub_integral_le_of_tendsto {ι S S' X : Type*} {l : Filter ι} [l.NeBot]
    [TopologicalSpace S] [PseudoMetrizableSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] [TopologicalSpace S'] [PseudoMetrizableSpace S'] [SecondCountableTopology S']
    [MeasurableSpace S'] [BorelSpace S'] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] {μ : ∀ i, Measure (α i)}
    {ν : ∀ i, Measure (β i)} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {A : ∀ i, α i → S} (hA : ∀ i, Measurable (A i)) {B : ∀ i, β i → S'}
    (hB : ∀ i, Measurable (B i)) {W : ∀ i, α i × β i → X} (hW : ∀ i, Measurable (W i))
    {L : ι → ProbabilityMeasure ((S × S') × X)}
    (hL : ∀ i, (L i : Measure ((S × S') × X)) =
      ((μ i).prod (ν i)).map fun z => ((A i z.1, B i z.2), W i z))
    {P : ProbabilityMeasure ((S × S') × X)} (hlim : Tendsto L l (𝓝 P)) {p : Measure S}
    {q : Measure S'} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {κ : Kernel (S × S') X}
    [IsMarkovKernel κ] (hP : (P : Measure ((S × S') × X)) = (p.prod q) ⊗ₘ κ) (h : C(X, I))
    (G : C(S × S', I)) {c : ℝ} (hc : ∀ δ > 0, ∀ᶠ i in l, cutNorm (μ i) (ν i)
      (fun z => (h (W i z) : ℝ) - G (A i z.1, B i z.2)) ≤ c + δ) :
    cutNorm p q (fun z => (G z : ℝ) - ∫ x, (h x : ℝ) ∂κ z) ≤ c := by
  have hhi : ∀ z, Integrable (fun x => (h x : ℝ)) (κ z) := fun z =>
    integrable_coe_unitInterval h.continuous.measurable
  have hI : ∀ z, (∫ x, (h x : ℝ) ∂κ z) ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    ⟨integral_nonneg fun x => (h x).property.1, by
      simpa using integral_mono (hhi z) (integrable_const (1 : ℝ)) fun x => (h x).property.2⟩
  refine cutNorm_le_of_forall_continuousMap (C := 1)
    ((integrable_coe_unitInterval G.continuous.measurable).sub
      (integrable_integral_kernel_coe_unitInterval κ _ h.continuous.measurable)).1
    (fun z => unitInterval.abs_sub_le_one (G z) ⟨_, hI z⟩) fun φ ψ => ?_
  let f : BoundedContinuousFunction ((S × S') × X) ℝ := .ofNormedAddCommGroup
    (fun y => (φ y.1.1 * ψ y.1.2 : ℝ) * (G y.1 - h y.2)) (by fun_prop) 1 fun y => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul ?_ (unitInterval.abs_sub_le_one _ _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
      simpa using unitInterval.abs_sub_le_one (φ y.1.1 * ψ y.1.2) 0
  have h1 : ∫ z, ((φ z.1 : ℝ) * ψ z.2) • ((G z : ℝ) - ∫ x, (h x : ℝ) ∂κ z) ∂p.prod q =
      ∫ y, f y ∂(P : Measure ((S × S') × X)) := by
    rw [hP, Measure.integral_compProd (by rw [← hP]; exact f.integrable _)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [integral_const_mul, integral_sub (integrable_const _) (hhi z)]
    simp
  rw [h1]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine le_of_tendsto
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f).norm) ?_
  filter_upwards [hc δ hδ] with i hi
  refine le_trans ?_ hi
  have h2 : ∫ y, f y ∂(L i : Measure ((S × S') × X)) = -∫ z, ((φ (A i z.1) : ℝ) * ψ (B i z.2)) •
      ((h (W i z) : ℝ) - G (A i z.1, B i z.2)) ∂(μ i).prod (ν i) := by
    rw [hL, integral_map (by fun_prop) f.continuous.stronglyMeasurable.aestronglyMeasurable,
      ← integral_neg]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul]
    ring
  rw [h2, norm_neg]
  exact norm_integral_smul_le_cutNorm (φ := φ ∘ A i) (ψ := ψ ∘ B i)
    ((integrable_coe_unitInterval (h.continuous.measurable.comp (hW i))).sub
      (integrable_coe_unitInterval (G.continuous.measurable.comp (by fun_prop))))
    (φ.continuous.measurable.comp (hA i)) (ψ.continuous.measurable.comp (hB i))

/-- The distance in the cut norm between two functions with values in `[0, 1]` that agree at the
points `(x, y)` with `x ∉ s` and `y ∉ t` is at most the sum of the probabilities of `s` and `t`. -/
theorem cutNorm_coe_unitInterval_sub_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F F' : α × β → I} (hF : Measurable F) (hF' : Measurable F') {s : Set α} {t : Set β}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : ∀ z, z.1 ∉ s → z.2 ∉ t → F z = F' z) :
    cutNorm μ ν (fun z => (F z : ℝ) - F' z) ≤ μ.real s + ν.real t := by
  have hi := (integrable_coe_unitInterval (μ := μ.prod ν) hF).sub (integrable_coe_unitInterval hF')
  have hj := (integrable_indicator_iff hs).2 (integrable_const (μ := μ) (1 : ℝ)).integrableOn
  have hj' := (integrable_indicator_iff ht).2 (integrable_const (μ := ν) (1 : ℝ)).integrableOn
  refine (cutNorm_le_integral_norm hi).trans ((integral_mono hi.norm
    ((hj.comp_fst ν).add (hj'.comp_snd μ)) fun z => ?_).trans_eq ?_)
  · by_cases h3 : z.1 ∉ s ∧ z.2 ∉ t
    · simp [h3.1, h3.2, h z h3.1 h3.2]
    · refine (unitInterval.abs_sub_le_one _ _).trans ?_
      by_cases h1 : z.1 ∈ s <;> by_cases h2 : z.2 ∈ t <;> simp_all
  · simp only [Pi.add_apply]
    rw [integral_add (hj.comp_fst _) (hj'.comp_snd _), integral_fun_fst, integral_fun_snd]
    simp [integral_indicator_const _ hs, integral_indicator_const _ ht]

/-- **The distance after a change of variables.** Let `f` be a function on `α × β`, and `g` a
function on `S × S'`. Let `G` be a function on `S × S'` that depends only on the codes `r s` and
`r' t`. The maps `T` and `T'` move `f` to a function on `(S × [0, 1]) × (S' × [0, 1])`. Its distance
from `g` in the cut norm is at most the sum of the distance from `f` to `G (A x, B y)`, the distance
from `G` to `g`, and the probabilities that the maps do not respect the codes. -/
theorem cutNorm_comp_sub_comp_fst_le {α β S S' F F' : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSpace F]
    [MeasurableEq F] [MeasurableSpace F'] [MeasurableEq F'] {μ : Measure α} {ν : Measure β}
    {p : Measure S} {q : Measure S'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {A : α → S} {B : β → S'}
    (hA : Measurable A) (hB : Measurable B) {f : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    {g : S × S' → ℝ} (hg : Integrable g (p.prod q)) {G : S × S' → I} (hG : Measurable G) {r : S → F}
    {r' : S' → F'} (hr : Measurable r) (hr' : Measurable r')
    (hGr : ∀ s s' t t', r s = r s' → r' t = r' t' → G (s, t) = G (s', t')) {T : S × I → α}
    {T' : S' × I → β} (hT : MeasurePreserving T (p.prod volume) μ)
    (hT' : MeasurePreserving T' (q.prod volume) ν) :
    cutNorm (p.prod volume) (q.prod volume) (fun z => f (T z.1, T' z.2) - g (z.1.1, z.2.1)) ≤
      cutNorm μ ν (fun z => f z - G (A z.1, B z.2)) + cutNorm p q (fun z => (G z : ℝ) - g z) +
        ((p.prod volume).real {x | r x.1 ≠ r (A (T x))} +
          (q.prod volume).real {y | r' y.1 ≠ r' (B (T' y))}) := by
  have hTm := hT.measurable
  have hTm' := hT'.measurable
  have hGi : Integrable (fun z => (G z : ℝ)) (p.prod q) := integrable_coe_unitInterval hG
  have hGi' : Integrable (fun z => (G (A z.1, B z.2) : ℝ)) (μ.prod ν) :=
    integrable_coe_unitInterval (hG.comp (by fun_prop))
  have hfst : MeasurePreserving (Prod.map Prod.fst Prod.fst)
      ((p.prod (volume : Measure I)).prod (q.prod (volume : Measure I))) (p.prod q) :=
    measurePreserving_fst.prod measurePreserving_fst
  have hTT : MeasurePreserving (Prod.map T T')
      ((p.prod (volume : Measure I)).prod (q.prod (volume : Measure I))) (μ.prod ν) := hT.prod hT'
  have h1 : cutNorm (p.prod volume) (q.prod volume) (fun z : (S × I) × (S' × I) =>
      f (T z.1, T' z.2) - G (A (T z.1), B (T' z.2))) =
        cutNorm μ ν fun z => f z - G (A z.1, B z.2) :=
    cutNorm_comp_prodMap hT hT' (hf.sub hGi')
  have h2 : cutNorm (p.prod volume) (q.prod volume) (fun z : (S × I) × (S' × I) =>
      (G (z.1.1, z.2.1) : ℝ) - g (z.1.1, z.2.1)) = cutNorm p q fun z => (G z : ℝ) - g z :=
    cutNorm_comp_prodMap measurePreserving_fst measurePreserving_fst (hGi.sub hg)
  have hi1 : Integrable (fun z : (S × I) × (S' × I) => f (T z.1, T' z.2) -
      G (A (T z.1), B (T' z.2))) ((p.prod volume).prod (q.prod volume)) :=
    hTT.integrable_comp_of_integrable (hf.sub hGi')
  have hi2 : Integrable (fun z : (S × I) × (S' × I) => (G (A (T z.1), B (T' z.2)) : ℝ) -
      G (z.1.1, z.2.1)) ((p.prod volume).prod (q.prod volume)) :=
    (integrable_coe_unitInterval (by fun_prop)).sub (integrable_coe_unitInterval (by fun_prop))
  have hi3 : Integrable (fun z : (S × I) × (S' × I) => (G (z.1.1, z.2.1) : ℝ) - g (z.1.1, z.2.1))
      ((p.prod volume).prod (q.prod volume)) :=
    hfst.integrable_comp_of_integrable (hGi.sub hg)
  have h3 : cutNorm (p.prod volume) (q.prod volume) (fun z : (S × I) × (S' × I) =>
      (G (A (T z.1), B (T' z.2)) : ℝ) - G (z.1.1, z.2.1)) ≤
      (p.prod volume).real {x | r x.1 ≠ r (A (T x))} +
        (q.prod volume).real {y | r' y.1 ≠ r' (B (T' y))} := by
    refine cutNorm_coe_unitInterval_sub_le (by fun_prop) (by fun_prop)
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl fun z h4 h5 => ?_
    exact (hGr _ _ _ _ (not_not.1 h4) (not_not.1 h5)).symm
  have e : (fun z : (S × I) × (S' × I) => f (T z.1, T' z.2) - g (z.1.1, z.2.1)) =
      (fun z => f (T z.1, T' z.2) - G (A (T z.1), B (T' z.2))) +
        ((fun z => (G (A (T z.1), B (T' z.2)) : ℝ) - G (z.1.1, z.2.1)) +
          fun z => (G (z.1.1, z.2.1) : ℝ) - g (z.1.1, z.2.1)) := by
    ext z
    simp only [Pi.add_apply]
    ring
  rw [e]
  have h4 := cutNorm_add_le hi1 (hi2.add hi3)
  have h5 := cutNorm_add_le hi2 hi3
  linarith

end MeasureTheory
