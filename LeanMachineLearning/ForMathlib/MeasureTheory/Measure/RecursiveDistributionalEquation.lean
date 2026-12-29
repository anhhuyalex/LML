/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostContraction
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost

/-!
# Recursive distributional equations which contract on average

A recursive distributional equation asks for a law `μ` which is preserved when a random map `F ω`
is applied to independent copies of a variable of law `μ`:
`μ = law (F ω (u₀, u₁, ...))` with `ω ∼ ρ` and `u i ∼ μ` i.i.d. If `F ω` is Lipschitz on average,
`∫ edist (F ω u) (F ω v) ∂ρ ≤ ∑' i, q i * edist (u i) (v i)` with `∑' i, q i < 1`, the map on
laws contracts the transport cost, hence has exactly one fixed point, reached by iteration
("population dynamics"). Only the average over `ω` enters: individual maps `F ω` need not contract.

No definition is introduced for the map on laws: it is
`(ρ.prod (Measure.infinitePi fun _ => μ)).map fun p => F p.1 p.2`.

## Main results

* `MeasureTheory.transportCost_map_prod_infinitePi_le`: the contraction estimate;
* `MeasureTheory.existsUnique_isFixedPt_map_prod_infinitePi`: existence and uniqueness of the
  solution among the laws concentrated on a compact invariant set;
* `MeasureTheory.transportCost_iterate_map_prod_infinitePi_le`: geometric convergence.
-/

@[expose] public section

open TauCeti

open ProbabilityTheory Function
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Countable ι] [MeasurableSpace E]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {F : Ω → (ι → E) → E} {K : Set E}

/-- If `F` maps inputs in `K` to `K'`, then the law of `F` applied to i.i.d. copies of a law on
`K` is concentrated on `K'`. -/
theorem map_prod_infinitePi_apply_eq_one {E' : Type*} [MeasurableSpace E']
    {F : Ω → (ι → E) → E'} {K' : Set E'} (hF : Measurable fun p : Ω × (ι → E) => F p.1 p.2)
    (hK : MeasurableSet K) (hK' : MeasurableSet K') (hFK : ∀ ω u, (∀ i, u i ∈ K) → F ω u ∈ K')
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ K = 1) :
    (ρ.prod (Measure.infinitePi fun _ : ι => μ)).map (fun p => F p.1 p.2) K' = 1 := by
  have hae : ∀ᵐ u ∂Measure.infinitePi fun _ : ι => μ, ∀ i, u i ∈ K :=
    ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ι => μ) i).quasiMeasurePreserving.ae
        ((mem_ae_iff_prob_eq_one hK).2 hμ)
  rw [Measure.map_apply hF hK', ← mem_ae_iff_prob_eq_one (hF hK')]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae] with p hp using hFK _ _ hp

omit [Countable ι] [IsProbabilityMeasure ρ] in
/-- Applying `F` to the images `f (w i)` of i.i.d. copies is the same, in law, as applying it to
i.i.d. copies of the image law. This identifies the marginals of a coupled recursion. -/
theorem map_prod_infinitePi_map_comp {E' G : Type*} [MeasurableSpace E'] [MeasurableSpace G]
    {F : Ω → (ι → E) → G} (hF : Measurable fun p : Ω × (ι → E) => F p.1 p.2) {f : E' → E}
    (hf : Measurable f) (π : Measure E') [IsProbabilityMeasure π] :
    (ρ.prod (Measure.infinitePi fun _ : ι => π.map f)).map (fun p => F p.1 p.2) =
      (ρ.prod (Measure.infinitePi fun _ : ι => π)).map (fun p => F p.1 fun i => f (p.2 i)) := by
  have : IsProbabilityMeasure (π.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hg : Measurable fun w : ι → E' => fun i => f (w i) :=
    .of_eval fun i => hf.comp (measurable_pi_apply i)
  have hmap : (Measure.infinitePi fun _ : ι => π).map (fun w i => f (w i)) =
      Measure.infinitePi fun _ : ι => π.map f := by
    rw [Measure.infinitePi_map_pi _ (f := fun _ => f) fun _ => hf]
  have : ρ.prod (Measure.infinitePi fun _ : ι => π.map f) =
      (ρ.prod (Measure.infinitePi fun _ : ι => π)).map (Prod.map id fun w i => f (w i)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, hmap]
  rw [this, Measure.map_map hF (measurable_id.prodMap hg)]
  rfl

variable [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] {q : ι → ℝ≥0∞}

/-- **Contraction on average.** The law of `F` applied to i.i.d. copies depends on the law of the
copies in a Lipschitz way for the transport cost of the distance, with constant `∑' i, q i`. -/
theorem transportCost_map_prod_infinitePi_le
    (hF : Measurable fun p : Ω × (ι → E) => F p.1 p.2) (hK : MeasurableSet K)
    (hFL : ∀ u v, (∀ i, u i ∈ K) → (∀ i, v i ∈ K) →
      ∫⁻ ω, edist (F ω u) (F ω v) ∂ρ ≤ ∑' i, q i * edist (u i) (v i))
    (hq : ∑' i, q i ≠ ∞) (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ K = 1) (hν : ν K = 1) :
    transportCost (fun z => edist z.1 z.2)
        ((ρ.prod (Measure.infinitePi fun _ : ι => μ)).map fun p => F p.1 p.2)
        ((ρ.prod (Measure.infinitePi fun _ : ι => ν)).map fun p => F p.1 p.2) ≤
      (∑' i, q i) * transportCost (fun z => edist z.1 z.2) μ ν := by
  refine le_mul_transportCost_of_forall_coupling hq fun π ⟨h1, h2⟩ => ?_
  have : IsProbabilityMeasure π := IsCoupling.isProbabilityMeasure ⟨h1, h2⟩
  set P := ρ.prod (Measure.infinitePi fun _ : ι => π) with hP
  -- each of the two images is a function of the coupled copies
  have hlaw : ∀ (f : E × E → E) (hf : Measurable f) (κ : Measure E) [IsProbabilityMeasure κ],
      π.map f = κ → HasLaw (fun p : Ω × (ι → E × E) => F p.1 fun i => f (p.2 i))
        ((ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2) P := by
    rintro f hf κ _ rfl
    refine ⟨(hF.comp (measurable_fst.prodMk (.of_eval fun i =>
      hf.comp ((measurable_pi_apply i).comp measurable_snd)))).aemeasurable, ?_⟩
    rw [map_prod_infinitePi_map_comp hF hf π]
  refine (transportCost_le_lintegral_of_hasLaw_of_hasLaw (hlaw _ measurable_fst μ h1)
      (hlaw _ measurable_snd ν h2)
    continuous_edist.measurable).trans ?_
  have hmemK : ∀ᵐ z ∂π, z.1 ∈ K ∧ z.2 ∈ K := by
    have h3 : ∀ᵐ x ∂π.map Prod.fst, x ∈ K := by
      rw [show π.map Prod.fst = μ from h1]
      exact (mem_ae_iff_prob_eq_one hK).2 hμ
    have h4 : ∀ᵐ x ∂π.map Prod.snd, x ∈ K := by
      rw [show π.map Prod.snd = ν from h2]
      exact (mem_ae_iff_prob_eq_one hK).2 hν
    exact (ae_of_ae_map measurable_fst.aemeasurable h3).and
      (ae_of_ae_map measurable_snd.aemeasurable h4)
  have hae : ∀ᵐ w ∂Measure.infinitePi fun _ : ι => π, ∀ i, (w i).1 ∈ K ∧ (w i).2 ∈ K :=
    ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ι => π) i).quasiMeasurePreserving.ae hmemK
  have hdist : Measurable fun z : E × E => edist z.1 z.2 := continuous_edist.measurable
  have hterm : ∀ i, Measurable fun w : ι → E × E => edist (w i).1 (w i).2 := fun i =>
    hdist.comp (measurable_pi_apply i)
  have hm : Measurable fun p : Ω × (ι → E × E) =>
      edist (F p.1 fun i => (p.2 i).1) (F p.1 fun i => (p.2 i).2) := by
    refine Measurable.edist (hF.comp (measurable_fst.prodMk ?_)) (hF.comp
      (measurable_fst.prodMk ?_))
    · exact .of_eval fun i => measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
    · exact .of_eval fun i => measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  calc ∫⁻ p, edist (F p.1 fun i => (p.2 i).1) (F p.1 fun i => (p.2 i).2) ∂P
      = ∫⁻ w, ∫⁻ ω, edist (F ω fun i => (w i).1) (F ω fun i => (w i).2) ∂ρ
          ∂Measure.infinitePi fun _ : ι => π := lintegral_prod_symm' _ hm
    _ ≤ ∫⁻ w, ∑' i, q i * edist (w i).1 (w i).2 ∂Measure.infinitePi fun _ : ι => π :=
        lintegral_mono_ae <| hae.mono fun w hw =>
          hFL _ _ (fun i => (hw i).1) fun i => (hw i).2
    _ = ∑' i, q i * ∫⁻ z, edist z.1 z.2 ∂π := by
        rw [lintegral_tsum fun i => ((hterm i).const_mul (q i)).aemeasurable]
        refine tsum_congr fun i => ?_
        rw [lintegral_const_mul _ (hterm i),
          (measurePreserving_eval_infinitePi (fun _ : ι => π) i).lintegral_comp hdist]
    _ = (∑' i, q i) * ∫⁻ z, edist z.1 z.2 ∂π := ENNReal.tsum_mul_right

variable [StandardBorelSpace E]

/-- **A recursive distributional equation which contracts on average has a unique solution**
among the probability measures concentrated on a compact set preserved by the recursion. -/
theorem existsUnique_isFixedPt_map_prod_infinitePi
    (hF : Measurable fun p : Ω × (ι → E) => F p.1 p.2) (hK : IsCompact K) (hKm : MeasurableSet K)
    (hKne : K.Nonempty) (hFK : ∀ ω u, (∀ i, u i ∈ K) → F ω u ∈ K)
    (hFL : ∀ u v, (∀ i, u i ∈ K) → (∀ i, v i ∈ K) →
      ∫⁻ ω, edist (F ω u) (F ω v) ∂ρ ≤ ∑' i, q i * edist (u i) (v i))
    (hq : ∑' i, q i < 1) :
    ∃! μ : Measure E, (IsProbabilityMeasure μ ∧ μ K = 1) ∧
      (ρ.prod (Measure.infinitePi fun _ : ι => μ)).map (fun p => F p.1 p.2) = μ := by
  have hqtop : ∑' i, q i ≠ ∞ := ne_top_of_lt hq
  refine existsUnique_isFixedPt_of_transportCost_contraction hK hKne
    (q := (∑' i, q i).toNNReal)
    (by rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hqtop, ENNReal.coe_one])
    (fun μ _ hμ => ⟨inferInstance,
      map_prod_infinitePi_apply_eq_one hF hKm hKm hFK μ hμ⟩) fun μ ν _ _ hμ hν => ?_
  rw [ENNReal.coe_toNNReal hqtop]
  exact transportCost_map_prod_infinitePi_le hF hKm hFL hqtop μ ν hμ hν

omit [StandardBorelSpace E] in
/-- **Population dynamics converges geometrically**: the `n`-th iterate of the recursion, started
from any law on the invariant set, is within `q ^ n` times the initial transport cost of the
solution. -/
theorem transportCost_iterate_map_prod_infinitePi_le
    (hF : Measurable fun p : Ω × (ι → E) => F p.1 p.2) (hK : MeasurableSet K)
    (hFK : ∀ ω u, (∀ i, u i ∈ K) → F ω u ∈ K)
    (hFL : ∀ u v, (∀ i, u i ∈ K) → (∀ i, v i ∈ K) →
      ∫⁻ ω, edist (F ω u) (F ω v) ∂ρ ≤ ∑' i, q i * edist (u i) (v i))
    (hq : ∑' i, q i ≠ ∞) {μs : Measure E} [IsProbabilityMeasure μs] (hμs : μs K = 1)
    (hfix : (ρ.prod (Measure.infinitePi fun _ : ι => μs)).map (fun p => F p.1 p.2) = μs)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ K = 1) (n : ℕ) :
    transportCost (fun z => edist z.1 z.2)
        ((fun κ => (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2)^[n] μ)
        μs ≤
      (∑' i, q i) ^ n * transportCost (fun z => edist z.1 z.2) μ μs := by
  set T := fun κ : Measure E =>
    (ρ.prod (Measure.infinitePi fun _ : ι => κ)).map fun p => F p.1 p.2 with hT
  have hinv : ∀ n, IsProbabilityMeasure (T^[n] μ) ∧ T^[n] μ K = 1 := fun n => by
    induction n with
    | zero => exact ⟨‹_›, hμ⟩
    | succ n ih =>
      have := ih.1
      rw [iterate_succ_apply']
      exact ⟨inferInstance,
        map_prod_infinitePi_apply_eq_one hF hK hK hFK _ ih.2⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have := (hinv n).1
    have h := transportCost_map_prod_infinitePi_le hF hK hFL hq (T^[n] μ) μs (hinv n).2 hμs
    rw [hfix] at h
    rw [iterate_succ_apply', pow_succ', mul_assoc]
    exact h.trans (by gcongr)

end MeasureTheory
