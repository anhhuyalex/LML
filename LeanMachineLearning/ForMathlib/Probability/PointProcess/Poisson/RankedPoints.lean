/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.AlmostSurePoints
import LeanMachineLearning.ForMathlib.Probability.PointProcess.RankedSequenceLaw
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.ProcessLaw
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureLaw
import LeanMachineLearning.ForMathlib.Topology.Order.CountableThresholds
import Mathlib.Order.Interval.Set.Nat
import TauCeti.MeasureTheory.Measure.Count.Enumeration

/-!
# The points of a Poisson process with marks, in decreasing order

Let `E` be a linear order with a second countable order topology, for example the real line or
`[0, ∞]`, and let `μ` be a measure on `E`. Suppose that the points of the Poisson process with
intensity `μ` can be put in strictly decreasing order, and let `R` be the law of this sequence. The
two hypotheses `hR` and `hRμ` of this file say this. They are all that is needed about `μ`: they
imply that the intensity above almost every point is finite and that the total intensity is
infinite.

The theorems of this file start from random points `x a` with marks `y a`, indexed by any countable
type in any order, which form a Poisson process with intensity `μ ⊗ τ`. They construct a random
enumeration of the index type that puts the points in decreasing order, and compute the joint law of
the ranked points and their marks.

## Main results

* `ProbabilityTheory.exists_equiv_hasLaw_ranked_poissonProcess`: in decreasing order, the points
  have the law `R`, and the marks are i.i.d. with law `τ` and independent of the points.
* `ProbabilityTheory.exists_equiv_hasLaw_ranked_poissonProcess_compProd`: the same for a process
  that depends on a random parameter, where the law `τ` of the marks can also depend on the
  parameter. The points are independent of the parameter and the marks together.

The intensity `ζ x ^ (-1 - ζ) dx` of the Poisson-Dirichlet distribution is the main example.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω T α E : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} [LinearOrder E]
  [TopologicalSpace E] [OrderTopology E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [SFinite μ] {R : Measure (ℕ → E)}

/-- If the points of a Poisson process can be put in strictly decreasing order, the total intensity
is infinite, and the intensity above almost every point is finite. -/
theorem measure_univ_eq_top_and_ae_measure_Ici_lt_top (hR : ∀ᵐ s ∂R, StrictAnti s)
    (hRμ : HasLaw (fun s : ℕ → E => Measure.sum fun n => Measure.dirac (s n))
      (poissonProcessLaw μ) R) :
    μ univ = ∞ ∧ ∀ᵐ t ∂μ, μ (Ici t) < ∞ := by
  have := hRμ.isProbabilityMeasure
  constructor
  · by_contra h
    obtain ⟨s, hs⟩ := (hRμ.ae_poissonProcessLaw_apply_lt_top h).exists
    rw [TauCeti.sum_dirac_apply _ .univ] at hs
    simp [encard_eq_top_iff.2 infinite_univ] at hs
  obtain ⟨D, hDc, hD⟩ := exists_countable_forall_lt_exists_le_lt E
  have hU : MeasurableSet {t | μ (Ici t) < ∞} := by
    refine OrdConnected.measurableSet (ordConnected_iff.2 fun a ha b _ _ t ht => ?_)
    exact (measure_mono (Ici_subset_Ici.2 ht.1)).trans_lt ha
  have hlevel : ∀ᵐ s ∂R, ∀ q ∈ D, μ (Ioi q) = ∞ →
      (Measure.sum fun n => Measure.dirac (s n)) (Ioi q) = ∞ :=
    (ae_ball_iff hDc).2 fun q _ => by
      by_cases hq : μ (Ioi q) = ∞
      · exact (hRμ.ae_poissonProcessLaw_apply_eq_top measurableSet_Ioi hq).mono fun s hs _ => hs
      · exact .of_forall fun s h => absurd h hq
  have hzero : ∀ᵐ s ∂R, (Measure.sum fun n => Measure.dirac (s n)) {t | μ (Ici t) < ∞}ᶜ = 0 := by
    filter_upwards [hlevel, hR] with s h1 h2
    rw [TauCeti.sum_dirac_apply _ hU.compl]
    suffices h : ∀ n, μ (Ici (s n)) < ∞ by simp [h]
    intro n
    obtain ⟨q, hqD, hq1, hq2⟩ := hD _ _ (h2 n.lt_succ_self)
    refine (measure_mono (Ici_subset_Ioi.2 hq2)).trans_lt (lt_top_iff_ne_top.2 fun h => ?_)
    have h3 := h1 q hqD h
    rw [TauCeti.sum_dirac_apply _ measurableSet_Ioi] at h3
    have h4 := setOf_lt_eq_Iio_of_le_of_lt (h := id) h2 hq1 hq2
    rw [show s ⁻¹' Ioi q = Iio (n + 1) from h4, ← (finite_Iio _).cast_ncard_eq] at h3
    exact absurd h3 (by simp)
  have hint := hRμ.lintegral_lintegral_poissonProcessLaw (measurable_one.indicator hU.compl)
  simp only [lintegral_indicator_one hU.compl] at hint
  rw [lintegral_congr_ae hzero, lintegral_zero] at hint
  exact hint.symm

/-- A random family of points with marks, which form a Poisson process with intensity `μ ⊗ τ`, is
infinite, and finitely many points are as high as any given one. -/
theorem infinite_and_ae_finite_of_hasLaw_sum_dirac [Countable α] (hR : ∀ᵐ s ∂R, StrictAnti s)
    (hRμ : HasLaw (fun s : ℕ → E => Measure.sum fun n => Measure.dirac (s n))
      (poissonProcessLaw μ) R) {τ : Measure T} [IsProbabilityMeasure τ] {x : Ω → α → E}
    {y : Ω → α → T} (h : HasLaw (fun ω => Measure.sum fun a => Measure.dirac (x ω a, y ω a))
      (poissonProcessLaw (μ.prod τ)) P) :
    Infinite α ∧ ∀ᵐ ω ∂P, ∀ a, {b | x ω a ≤ x ω b}.Finite := by
  have := h.isProbabilityMeasure
  obtain ⟨htop, hfin⟩ := measure_univ_eq_top_and_ae_measure_Ici_lt_top hR hRμ
  constructor
  · obtain ⟨ω, hω⟩ := (h.ae_poissonProcessLaw_apply_eq_top .univ (by
      rw [← univ_prod_univ, Measure.prod_prod, htop]
      simp)).exists
    rw [TauCeti.sum_dirac_apply _ .univ] at hω
    simpa [encard_eq_top_iff, infinite_univ_iff] using hω
  obtain ⟨D, hDc, hD⟩ := exists_countable_forall_lt_exists_le_lt E
  -- countably many levels of finite intensity are below all points of `U`
  obtain ⟨D', hD'c, hD'μ, hD'⟩ : ∃ D' : Set E, D'.Countable ∧ (∀ q ∈ D', μ (Ici q) < ∞) ∧
      ∀ t, μ (Ici t) < ∞ → ∃ q ∈ D', q ≤ t := by
    by_cases hmin : ∃ m, μ (Ici m) < ∞ ∧ ∀ t, μ (Ici t) < ∞ → m ≤ t
    · obtain ⟨m, hm, hle⟩ := hmin
      exact ⟨{m}, countable_singleton m, by simpa using hm, fun t ht => ⟨m, rfl, hle t ht⟩⟩
    · push Not at hmin
      refine ⟨D ∩ {q | μ (Ici q) < ∞}, hDc.mono inter_subset_left, fun q hq => hq.2,
        fun t ht => ?_⟩
      obtain ⟨t', ht', hlt⟩ := hmin t ht
      obtain ⟨q, hqD, h1, h2⟩ := hD _ _ hlt
      exact ⟨q, ⟨hqD, (measure_mono (Ici_subset_Ici.2 h1)).trans_lt ht'⟩, h2.le⟩
  have hlevel : ∀ᵐ ω ∂P, ∀ q ∈ D',
      (Measure.sum fun a => Measure.dirac (x ω a, y ω a)) (Ici q ×ˢ univ) < ∞ :=
    (ae_ball_iff hD'c).2 fun q hq => h.ae_poissonProcessLaw_apply_lt_top (by
      rw [Measure.prod_prod, measure_univ (μ := τ), mul_one]; exact (hD'μ q hq).ne)
  filter_upwards [hlevel, h.ae_ae_poissonProcessLaw (p := fun z => ∃ q ∈ D', q ≤ z.1)
    (Measure.quasiMeasurePreserving_fst.ae (hfin.mono hD'))] with ω h1 h2 a
  rw [Measure.ae_sum_iff] at h2
  have hmeas : MeasurableSet {z : E × T | ∃ q ∈ D', q ≤ z.1} := by
    have : {z : E × T | ∃ q ∈ D', q ≤ z.1} = ⋃ q ∈ D', Prod.fst ⁻¹' Ici q := by ext; simp
    rw [this]
    exact .biUnion hD'c fun q _ => measurable_fst measurableSet_Ici
  obtain ⟨q, hq, hqa⟩ := (ae_dirac_iff hmeas).1 (h2 a)
  have h3 := h1 q hq
  rw [TauCeti.sum_dirac_apply _ (measurableSet_Ici.prod .univ)] at h3
  have h4 : {b | (x ω b, y ω b) ∈ Ici q ×ˢ univ}.Finite :=
    encard_lt_top_iff.1 (by exact_mod_cast h3)
  exact h4.subset fun b hb => ⟨hqa.trans hb, trivial⟩

/-- For a measurable random family of points, it is a measurable event that finitely many points are
as high as any given one. -/
private theorem measurableSet_forall_finite_setOf_le [Countable α] {β : Type*} [MeasurableSpace β]
    {x : β → α → E} (hx : Measurable x) :
    MeasurableSet {p : β | ∀ a, {b | x p a ≤ x p b}.Finite} := by
  have hxa (a : α) : Measurable fun p => x p a := (measurable_pi_apply a).comp hx
  have hcard (p : β) (a : α) : {b | x p a ≤ x p b}.Finite ↔
      ∑' b, {p | x p a ≤ x p b}.indicator (1 : β → ℝ≥0∞) p < ∞ := by
    rw [← encard_lt_top_iff, ← ENat.toENNReal_lt_top, ← ENNReal.tsum_set_one,
      tsum_subtype _ fun _ => (1 : ℝ≥0∞)]
    rfl
  simp only [hcard, ofPred_forall]
  exact .iInter fun a => measurableSet_lt (.tsum fun b => measurable_one.indicator
    (measurableSet_le (hxa a) (hxa b))) measurable_const

/-- **The points with marks of a Poisson process that depends on a parameter, in decreasing order.**
Let `D` be a random parameter with law `ν`, and let `V` be independent of it. For almost every value
`d` of the parameter, let the points `(x d V a, y d V a)`, `a ∈ α`, form a Poisson process with
intensity `μ ⊗ τ d`. Let `R` be the law of the points of the process with intensity `μ` in strictly
decreasing order. There is a random enumeration `e` of `α` that puts the points `x D V a` in
decreasing order. In this order they have the law `R`, and they are independent of the parameter and
the marks together. Given the parameter `d`, the marks are i.i.d. with law `τ d`. -/
theorem exists_equiv_hasLaw_ranked_poissonProcess_compProd [Countable α]
    (hR : ∀ᵐ s ∂R, StrictAnti s)
    (hRμ : HasLaw (fun s : ℕ → E => Measure.sum fun n => Measure.dirac (s n))
      (poissonProcessLaw μ) R)
    {𝒟 𝒱 : Type*} [MeasurableSpace 𝒟] [MeasurableSpace 𝒱] {ν : Measure 𝒟} {ρ : Measure 𝒱}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] {D : Ω → 𝒟} {V : Ω → 𝒱}
    (hDV : HasLaw (fun ω => (D ω, V ω)) (ν.prod ρ) P) {x : 𝒟 → 𝒱 → α → E} {y : 𝒟 → 𝒱 → α → T}
    (hx : Measurable fun p : 𝒟 × 𝒱 => x p.1 p.2) (hy : Measurable fun p : 𝒟 × 𝒱 => y p.1 p.2)
    {τ : 𝒟 → Measure T} [∀ d, IsProbabilityMeasure (τ d)] {K : Kernel 𝒟 (ℕ → T)} [IsMarkovKernel K]
    (hK : ∀ d, K d = Measure.infinitePi fun _ : ℕ => τ d)
    (h : ∀ᵐ d ∂ν, HasLaw (fun v => Measure.sum fun a => Measure.dirac (x d v a, y d v a))
      (poissonProcessLaw (μ.prod (τ d))) ρ) :
    ∃ e : Ω → ℕ ≃ α, (∀ n a, MeasurableSet {ω | e ω n = a}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => x (D ω) (V ω) (e ω n)) ∧
      HasLaw (fun ω => (fun n => x (D ω) (V ω) (e ω n), (D ω, fun n => y (D ω) (V ω) (e ω n))))
        (R.prod (ν ⊗ₘ K)) P := by
  have := hRμ.isProbabilityMeasure
  have hxa (a : α) : Measurable fun p : 𝒟 × 𝒱 => x p.1 p.2 a := (measurable_pi_apply a).comp hx
  have hya (a : α) : Measurable fun p : 𝒟 × 𝒱 => y p.1 p.2 a := (measurable_pi_apply a).comp hy
  -- the points with the parameter as an additional mark, and the model for their ranked sequence
  let F : 𝒟 × 𝒱 → Measure (E × T × 𝒟) := fun p =>
    Measure.sum fun a => Measure.dirac (x p.1 p.2 a, (y p.1 p.2 a, p.1))
  let F' : (ℕ → E) × 𝒟 × (ℕ → T) → Measure (E × T × 𝒟) := fun w =>
    Measure.sum fun n => Measure.dirac (w.1 n, (w.2.2 n, w.2.1))
  have hF : Measurable F := TauCeti.MeasureTheory.measurable_sum_dirac.comp
    (measurable_pi_iff.2 fun a => (hxa a).prodMk ((hya a).prodMk measurable_fst))
  have hF' : Measurable F' := TauCeti.MeasureTheory.measurable_sum_dirac.comp (by fun_prop)
  have hlaw : (ν.prod ρ).map F = (R.prod (ν ⊗ₘ K)).map F' := by
    ext A hA
    refine ((Measure.map_apply hF hA).trans (Measure.prod_apply (hF hA))).trans ?_
    rw [Measure.map_apply hF' hA, Measure.prod_apply_symm (hF' hA),
      Measure.lintegral_compProd (measurable_measure_prodMk_right (hF' hA))]
    refine lintegral_congr_ae (h.mono fun d hd => ?_)
    have hm : Measurable fun q : E × T => (q.1, (q.2, d)) := by fun_prop
    have hu := (hasLaw_fst_prod R (K d))
    have hY : HasLaw Prod.snd (Measure.infinitePi fun _ : ℕ => τ d)
      (R.prod (K d)) := hK d ▸ hasLaw_snd_prod _ _
    have hmodel := hasLaw_sum_dirac_marks hu.aemeasurable
      (hRμ.comp hu) hY
      ((indepFun_iff_hasLaw_prodMk_prod hu hY).2 (hK d ▸ HasLaw.id))
    have h1 := ((hd.identDistrib hmodel).comp (Measure.measurable_map _ hm)).measure_mem_eq hA
    simp only [Function.comp_def, Measure.map_sum_dirac hm] at h1
    refine h1.trans (Measure.prod_apply_symm ?_)
    exact (hF'.comp (f := fun w : (ℕ → E) × (ℕ → T) => (w.1, (d, w.2))) (by fun_prop)) hA
  -- finitely many points are as high as a given one
  have hfin : ∀ᵐ ω ∂P, ∀ a, {b | x (D ω) (V ω) a ≤ x (D ω) (V ω) b}.Finite :=
    (hDV.ae_iff (measurableSet_setOfPred.1 (measurableSet_forall_finite_setOf_le hx))).2
      ((Measure.ae_prod_iff_ae_ae (measurableSet_forall_finite_setOf_le hx)).2 (h.mono fun d hd =>
        (infinite_and_ae_finite_of_hasLaw_sum_dirac hR hRμ hd).2))
  have : Infinite α := by
    obtain ⟨d, hd⟩ := h.exists
    exact (infinite_and_ae_finite_of_hasLaw_sum_dirac hR hRμ hd).1
  have hanti : ∀ᵐ w ∂R.prod (ν ⊗ₘ K), StrictAnti w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hR
  obtain ⟨e, he, hanti, hlaw⟩ := exists_equiv_identDistrib_of_identDistrib_sum_dirac
    (h := Prod.fst) (z := fun a ω => (x (D ω) (V ω) a, (y (D ω) (V ω) a, D ω)))
    (z' := fun n (w : (ℕ → E) × 𝒟 × (ℕ → T)) => (w.1 n, (w.2.2 n, w.2.1)))
    measurable_fst (fun a => ((hxa a).prodMk ((hya a).prodMk measurable_fst)).comp_aemeasurable
      hDV.aemeasurable) (fun n => by fun_prop) hfin hanti
    (((hasLaw_map hF.aemeasurable).comp hDV).identDistrib (hlaw ▸ hasLaw_map hF'.aemeasurable))
  have hunzip : Measurable fun w : ℕ → E × T × 𝒟 =>
      (fun n => (w n).1, ((w 0).2.2, fun n => (w n).2.1)) := by fun_prop
  have hQ : HasLaw (fun w : (ℕ → E) × 𝒟 × (ℕ → T) => (fun n => w.1 n, (w.2.1, fun n => w.2.2 n)))
      (R.prod (ν ⊗ₘ K)) (R.prod (ν ⊗ₘ K)) := HasLaw.id
  exact ⟨e, he, hanti, (hlaw.comp hunzip).symm.hasLaw hQ⟩

/-- **The points with marks of a Poisson process, in decreasing order.** Let `(x a, y a)`, `a ∈ α`,
be random points with marks, which form a Poisson process with intensity `μ ⊗ τ`. Let `R` be the law
of the points of the process with intensity `μ` in strictly decreasing order. There is a random
enumeration `e` of `α` that puts the points `x a` in decreasing order. In this order they have the
law `R`, and the marks are i.i.d. with law `τ` and independent of them. -/
theorem exists_equiv_hasLaw_ranked_poissonProcess [Countable α] (hR : ∀ᵐ s ∂R, StrictAnti s)
    (hRμ : HasLaw (fun s : ℕ → E => Measure.sum fun n => Measure.dirac (s n))
      (poissonProcessLaw μ) R) {τ : Measure T} [IsProbabilityMeasure τ] {x : Ω → α → E}
    {y : Ω → α → T} (hx : AEMeasurable x P) (hy : AEMeasurable y P)
    (h : HasLaw (fun ω => Measure.sum fun a => Measure.dirac (x ω a, y ω a))
      (poissonProcessLaw (μ.prod τ)) P) :
    ∃ e : Ω → ℕ ≃ α, (∀ n a, MeasurableSet {ω | e ω n = a}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => x ω (e ω n)) ∧
      HasLaw (fun ω => (fun n => x ω (e ω n), fun n => y ω (e ω n)))
        (R.prod (Measure.infinitePi fun _ : ℕ => τ)) P := by
  have := h.isProbabilityMeasure
  have hxy := hx.prodMk hy
  have := (Measure.isProbabilityMeasure_map_iff hxy).2 ‹_›
  obtain ⟨e, he, hanti, hlaw⟩ := exists_equiv_hasLaw_ranked_poissonProcess_compProd hR hRμ
    (ν := Measure.dirac ()) (ρ := P.map fun ω => (x ω, y ω)) (D := fun _ => ())
    (V := fun ω => (x ω, y ω)) ⟨by fun_prop, by
      rw [Measure.dirac_prod, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hxy]; rfl⟩
    (x := fun _ v => v.1) (y := fun _ v => v.2) (by fun_prop) (by fun_prop)
    (K := Kernel.const _ (Measure.infinitePi fun _ : ℕ => τ)) (fun _ => rfl)
    (.of_forall fun _ => HasLaw.comp_of_hasLaw_comp (Y := id)
      (f := fun v : (α → E) × (α → T) => Measure.sum fun a => Measure.dirac (v.1 a, v.2 a))
      (TauCeti.MeasureTheory.measurable_sum_dirac.comp (by fun_prop)).aemeasurable
        (hasLaw_map hxy) HasLaw.id h)
  refine ⟨e, he, hanti, HasLaw.comp (Y := Prod.map id Prod.snd) ⟨by fun_prop, ?_⟩ hlaw⟩
  rw [Measure.compProd_const, ← Measure.map_prod_map _ _ measurable_id measurable_snd,
    Measure.map_id, (hasLaw_snd_prod _ _).map_eq]

end ProbabilityTheory
