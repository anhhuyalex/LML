/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.DeFinetti.Coding -- shake: keep
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel
import TauCeti.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import TauCeti.GroupTheory.Perm.Basic

/-!
# Exchangeable sequences and de Finetti's theorem (Panchenko §1.4)

A sequence `s : ℕ → Ω → E` is **exchangeable** if `(s (e l))_l =_d (s l)_l` for every permutation
`e` of `ℕ` which moves finitely many indices.  Invariance under every injection of `ℕ`,
`(s (ι l))_l =_d (s l)_l` (Eq. (1.84)), follows:
`ProbabilityTheory.identDistrib_comp_injective_of_finite_perm`.
No structure is introduced: the hypothesis is the `IdentDistrib` statement itself, which is the form
in which exchangeability is produced by mixtures of i.i.d. sequences
(`MeasureTheory.Measure.measurePreserving_comp_bind_infinitePi`) and in which it is consumed
downstream. The index set of the family may be any infinite type.

## Main declarations

* `ProbabilityTheory.condExp_comp_ae_eq_condExp_compl`: Lemma 1.5.
* `ProbabilityTheory.condExp_prod_comp_eq_prod_condExp_of_exchangeable`: Eq. (1.88).
* `ProbabilityTheory.exists_de_finetti_representation`: Theorem 1.6, for any infinite index type.
* `ProbabilityTheory.identDistrib_deFinetti_comp_injective`: the converse (the representation is
  exchangeable).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4, Lemma 1.5,
  Theorem 1.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function TauCeti.Probability
open scoped Topology unitInterval

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

section ConditionalNorms

/-- **Lemma 1.5** [Panchenko, 2013]. For an exchangeable family with a countable index set `T`, an
infinite set `J` of indices and `j ∉ J`, knowing the coordinates in `J` is as good as knowing all
other coordinates for predicting `s j`: `P[f (s j) | F_J] = P[f (s j) | F_{T ∖ {j}}]` almost surely,
for every measurable `f` with `f (s j)` integrable. The variables take values in an arbitrary
measurable space, and no continuity of `f` is needed.

The law is invariant under an injection of `T` with range `J ∪ {j}` which fixes `j`, so
`ProbabilityTheory.condExp_comp_ae_eq_compl_of_identDistrib` applies. -/
theorem condExp_comp_ae_eq_condExp_compl [IsFiniteMeasure P] {T : Type*} [Countable T]
    {s : T → Ω → E} (hs : ∀ l, Measurable (s l))
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l => s (e l) ω) (fun ω l => s l ω) P P)
    {J : Set T} (hI : J.Infinite) {j : T} (hj : j ∉ J) {f : E → ℝ} (hf : Measurable f)
    (hfi : Integrable (fun ω => f (s j ω)) P) :
    P[fun ω => f (s j ω) | ⨆ l ∈ J, mE.comap (s l)] =ᵐ[P]
      P[fun ω => f (s j ω) | ⨆ l ∈ ({j}ᶜ : Set T), mE.comap (s l)] := by
  obtain ⟨ι, hι, hιj, hιJ⟩ := hI.exists_injective_apply_eq j
  exact condExp_comp_ae_eq_compl_of_identDistrib hs
    (identDistrib_comp_injective_of_finite_perm hs hexch hι) hιj (hιJ.trans sdiff_subset) hj hf hfi

/-- Conditionally on the coordinates in `K`, two coordinates outside `K` are identically
distributed: `P[f (s i) | F_K] = P[f (s i') | F_K]` for `i, i' ∉ K` (swap `i` and `i'`, which fixes
`K` pointwise). The index type `T` and the measurable space `E` are arbitrary. -/
theorem condExp_comp_ae_eq_of_exchangeable {T : Type*}
    {s : T → Ω → E} [IsFiniteMeasure P] (hs : ∀ l, Measurable (s l))
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l => s (e l) ω) (fun ω l => s l ω) P P)
    {K : Set T} {i i' : T} (hi : i ∉ K) (hi' : i' ∉ K) {f : E → ℝ} (hf : Measurable f)
    (hfi : Integrable (fun ω => f (s i ω)) P) :
    P[fun ω => f (s i ω) | ⨆ k ∈ K, mE.comap (s k)] =ᵐ[P]
      P[fun ω => f (s i' ω) | ⨆ k ∈ K, mE.comap (s k)] := by
  classical
  have hcomap : (⨆ k ∈ K, mE.comap (s k)) =
      MeasurableSpace.pi.comap (fun ω (k : K) => s k ω) :=
    (MeasurableSpace.comap_pi_subtype s).symm
  rw [hcomap]
  have hfin : {l | Equiv.swap i i' l ≠ l}.Finite := (toFinite {i, i'}).subset fun l hl => by
    by_contra h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact hl (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  have hid := (hexch _ hfin).comp
    (u := fun ξ : T → E => (fun k : K => ξ k, f (ξ i'))) (by fun_prop)
  have hfix : ∀ k : K, Equiv.swap i i' k = k := fun k =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ k.property)) fun h => hi' (h ▸ k.property)
  simp only [Function.comp_def, hfix, Equiv.swap_apply_right] at hid
  exact condExp_ae_eq_of_identDistrib (by fun_prop) hfi hid

/-- **Eq. (1.88).** Let `K` be an infinite set of indices and `l i ∉ K` distinct indices.  For an
exchangeable sequence the coordinates `s (l i)` are conditionally independent given `F_K`:
`P[∏ f i (s (l i)) | F_K] = ∏ P[f i (s (l i)) | F_K]` almost surely, for bounded measurable
`f i`. -/
theorem condExp_prod_comp_eq_prod_condExp_of_exchangeable [IsFiniteMeasure P] {T : Type*}
    [Countable T] {s : T → Ω → E} (hs : ∀ l, Measurable (s l))
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l => s (e l) ω) (fun ω l => s l ω) P P)
    {K : Set T} (hK : K.Infinite) {ι : Type*} (t : Finset ι) (l : ι → T) (hl : Set.InjOn l t)
    (hlK : ∀ i ∈ t, l i ∉ K) (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i))
    (hfb : ∀ i, ∃ C, ∀ x, |f i x| ≤ C) :
    P[fun ω => ∏ i ∈ t, f i (s (l i) ω) | ⨆ k ∈ K, mE.comap (s k)] =ᵐ[P]
      fun ω => ∏ i ∈ t, P[fun ω' => f i (s (l i) ω') | ⨆ k ∈ K, mE.comap (s k)] ω :=
  condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib hs t l hl hlK (fun i _ => by
    obtain ⟨ι', hι', hιi, hιK⟩ := hK.exists_injective_apply_eq (l i)
    exact ⟨ι', identDistrib_comp_injective_of_finite_perm hs hexch hι', hιi,
      hιK.trans sdiff_subset⟩) f hf hfb

end ConditionalNorms

section Representation

/-- **The converse of de Finetti's theorem.** The family `(g (w, u_l))_l`, with `w ∼ μ` and `(u_l)`
i.i.d. with law `ν`, independent of `w`, keeps its law when it is re-indexed along an injection
`b : ι' → ι` of index types. For a permutation `b` of `ι` this says that the family is exchangeable.
The index types and the two laws are arbitrary; Panchenko's statement is the case of `ℕ` and uniform
`w, u_l`. -/
theorem identDistrib_deFinetti_comp_injective {α γ ι ι' : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {μ : Measure α} [SFinite μ] {ν : Measure γ} [IsProbabilityMeasure ν]
    {g : α × γ → E} (hg : Measurable g) {b : ι' → ι} (hb : Injective b) :
    IdentDistrib (fun (p : α × (ι → γ)) l => g (p.1, p.2 (b l)))
      (fun (p : α × (ι' → γ)) l => g (p.1, p.2 l)) (μ.prod (Measure.infinitePi fun _ : ι => ν))
      (μ.prod (Measure.infinitePi fun _ : ι' => ν)) :=
  ((MeasurePreserving.id μ).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν) hb)).identDistrib_comp
    (T := fun (p : α × (ι' → γ)) l => g (p.1, p.2 l)) (by fun_prop)

/-- **de Finetti's theorem** [Panchenko, 2013, Theorem 1.6, Eq. (1.82)]. An exchangeable family
with values in a standard Borel space is, in law, a function `g` of one uniform variable `w` (the
mixing parameter) and i.i.d. uniform variables `u_l`: `(s l)_l =_d (g (w, u_l))_l`, with
`w, (u_l)` independent and uniform on `[0, 1]`.

The index type `T` is any infinite type; the book has `T = ℕ`. For `T = ℕ` this is Tau Ceti's
`TauCeti.Probability.ExchangeableLaw.exists_eq_map_unitIntervalCoding`, where a random probability
measure on `E` replaces `w`; this measure is a function of a uniform variable. The representation of
the coordinates along a copy of `ℕ` inside `T` represents the whole family, because the laws of both
families are invariant under permutations that move a given finite set of indices into this copy
(`ProbabilityTheory.identDistrib_of_identDistrib_comp`). For a finite index type the theorem is
false. -/
theorem exists_de_finetti_representation [StandardBorelSpace E] [Nonempty E]
    [IsProbabilityMeasure P] {T : Type*} [Infinite T] {s : T → Ω → E} (hs : ∀ l, Measurable (s l))
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l => s (e l) ω) (fun ω l => s l ω) P P) :
    ∃ g : I × I → E, Measurable g ∧
      IdentDistrib (fun ω l => s l ω) (fun (p : I × (T → I)) l => g (p.1, p.2 l)) P
        ((volume : Measure I).prod (Measure.infinitePi fun _ : T => (volume : Measure I))) := by
  let a := Infinite.natEmbedding T
  have ha : (range a).Infinite := infinite_range_of_injective a.injective
  -- the law of the sequence along a copy of `ℕ` is exchangeable, and Tau Ceti codes it
  have hsm : Measurable fun ω n => s (a n) ω := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hsm.aemeasurable).2 ‹_›
  obtain ⟨π, hπ⟩ := (ExchangeableLaw.intro (ρ := P.map fun ω n => s (a n) ω) fun e => by
    obtain ⟨e', he'⟩ := TauCeti.exists_perm_apply_eq a.injective e
    rw [show permReindex e = fun (x : ℕ → E) n => x (e n) by ext; simp,
      Measure.map_map (by fun_prop) hsm]
    simpa only [Function.comp_def, he'] using
      ((identDistrib_comp_injective_of_finite_perm hs hexch e'.injective).comp
        (u := fun (x : T → E) n => x (a n)) (by fun_prop)).map_eq).exists_eq_map_unitIntervalCoding
  -- code the random law by a uniform variable
  have : Nonempty (ProbabilityMeasure E) :=
    ⟨⟨Measure.dirac (Classical.arbitrary E), inferInstance⟩⟩
  obtain ⟨φ, hφ, hφπ⟩ := Measure.exists_measurable_map_eq (π : Measure (ProbabilityMeasure E))
  have hc := measurable_uncurry_unitIntervalCoding E
  have hg : Measurable fun p : I × I => unitIntervalCoding E (φ p.1) p.2 :=
    hc.comp (hφ.prodMap measurable_id)
  have hid : IdentDistrib (fun ω n => s (a n) ω)
      (fun (p : I × (ℕ → I)) n => unitIntervalCoding E (φ p.1) (p.2 n)) P
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) := by
    have hm : Measurable fun (p : ProbabilityMeasure E × (ℕ → I)) n =>
        unitIntervalCoding E p.1 (p.2 n) := measurable_pi_iff.2 fun n =>
      hc.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
    have h := (MeasurePreserving.mk hφ hφπ).prod
      (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))
    refine ⟨hsm.aemeasurable, (hm.comp h.measurable).aemeasurable, ?_⟩
    rw [hπ, ← h.map_eq, Measure.map_map hm h.measurable]
    rfl
  refine ⟨_, hg, identDistrib_of_identDistrib_comp hs (fun l =>
      hg.comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)))
    (hid.trans (identDistrib_deFinetti_comp_injective hg a.injective).symm) fun J => ?_⟩
  obtain ⟨e, he, hJ⟩ := ha.exists_perm_finite_mapsTo J
  exact ⟨e, hJ, hexch e he, identDistrib_deFinetti_comp_injective hg e.injective⟩

end Representation

end ProbabilityTheory
