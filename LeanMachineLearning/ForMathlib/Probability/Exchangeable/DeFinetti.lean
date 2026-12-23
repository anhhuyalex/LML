/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.DefinitionalFormulas
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.IdentDistrib
public import LeanMachineLearning.ForMathlib.Probability.ConditionallyIID
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Probability.ProductMeasure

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

open MeasureTheory ProbabilityTheory Set Filter Function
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

/-- De Finetti's theorem for sequences indexed by `ℕ`; `exists_de_finetti_representation` is the
statement for every infinite index type.

The proof follows the book.  Conditioning on the even coordinates `X`, Lemma 1.5 makes the odd
coordinates conditionally independent (Eq. (1.88)), and exchangeability makes them conditionally
identically distributed; they are therefore a mixture of i.i.d. sequences
(`ProbabilityTheory.map_eq_bind_infinitePi_condDistrib`).  The odd coordinates have the law of the
whole sequence by Eq. (1.84).  Finally `X` and the common conditional law are coded by uniform
variables (`MeasureTheory.Measure.exists_measurable_map_eq`,
`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`). -/
private theorem exists_de_finetti_representation_nat [StandardBorelSpace E] [Nonempty E]
    [IsProbabilityMeasure P] {s : ℕ → Ω → E} (hs : ∀ l, Measurable (s l))
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l => s (e l) ω) (fun ω l => s l ω) P P) :
    ∃ g : I × I → E, Measurable g ∧
      IdentDistrib (fun ω l => s l ω) (fun (p : I × (ℕ → I)) l => g (p.1, p.2 l)) P
        ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))) := by
  let X : Ω → ℕ → E := fun ω m => s (2 * m) ω
  have hX : Measurable X := measurable_pi_iff.2 fun m => hs _
  have hK : (range fun m : ℕ => 2 * m).Infinite :=
    infinite_range_of_injective fun a b h => by simpa using h
  have hF : MeasurableSpace.pi.comap X = ⨆ k ∈ range fun m : ℕ => 2 * m, mE.comap (s k) :=
    MeasurableSpace.comap_pi_range (fun m : ℕ => 2 * m) s
  have hodd : ∀ i : ℕ, 2 * i + 1 ∉ range fun m : ℕ => 2 * m := by
    rintro i ⟨m, hm⟩
    have : 2 * m = 2 * i + 1 := hm
    omega
  have hinj : Injective fun i : ℕ => 2 * i + 1 := fun a b h => by simpa using h
  let Y : ℕ → Ω → E := fun i => s (2 * i + 1)
  have hmix : P.map (fun ω i => Y i ω) = (P.map X).bind fun x =>
      Measure.infinitePi fun _ : ℕ => condDistrib (Y 0) X P x := by
    refine map_eq_bind_infinitePi_condDistrib 0 hX (fun i => hs _) (fun i f hf hfb => ?_)
      (fun t f hf hfb => ?_)
    · rw [hF]
      exact condExp_comp_ae_eq_of_exchangeable hs hexch (hodd i) (hodd 0) hf
        (integrable_of_measurable_bound (hf.comp (hs _)) fun _ => hfb.choose_spec _)
    · rw [hF]
      exact condExp_prod_comp_eq_prod_condExp_of_exchangeable hs hexch hK t (fun i => 2 * i + 1)
        (hinj.injOn) (fun i _ => hodd i) f hf hfb
  have hsub : IdentDistrib (fun ω i => Y i ω) (fun ω l => s l ω) P P :=
    identDistrib_comp_injective_of_finite_perm hs hexch hinj
  obtain ⟨φ, hφ, hφX⟩ := Measure.exists_measurable_map_eq (P.map X)
  obtain ⟨h, hh, hhκ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib (Y 0) X P)
  have hg : Measurable fun p : I × I => h (φ p.1) p.2 :=
    hh.comp ((hφ.comp measurable_fst).prodMk measurable_snd)
  have hν : Measurable fun x => Measure.infinitePi fun _ : ℕ => condDistrib (Y 0) X P x :=
    Measure.measurable_infinitePi_const (Kernel.measurable _)
  refine ⟨fun p => h (φ p.1) p.2, hg, ?_⟩
  refine ⟨(measurable_pi_iff.2 fun l => hs l).aemeasurable,
    (Measure.measurable_pi_curry (ι := ℕ) hg).aemeasurable, ?_⟩
  rw [← hsub.map_eq, hmix, Measure.map_prod_infinitePi_eq_bind hg, ← hφX]
  rw [Measure.bind_def]
  rw [Measure.map_map hν hφ]
  congr 2
  funext w
  simp only [hhκ]
  rfl

/-- **de Finetti's theorem** [Panchenko, 2013, Theorem 1.6, Eq. (1.82)]. An exchangeable family
with values in a standard Borel space is, in law, a function `g` of one uniform variable `w` (the
mixing parameter) and i.i.d. uniform variables `u_l`: `(s l)_l =_d (g (w, u_l))_l`, with
`w, (u_l)` independent and uniform on `[0, 1]`.

The index type `T` is any infinite type; the book has `T = ℕ`. The representation of the
coordinates along a copy of `ℕ` inside `T` represents the whole family, because the laws of both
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
  obtain ⟨g, hg, hid⟩ := exists_de_finetti_representation_nat (s := fun n => s (a n))
    (fun _ => hs _) fun e _ => by
      obtain ⟨e', he'⟩ := a.injective.exists_perm_comp_eq e
      simpa only [Function.comp_def, he'] using
        (identDistrib_comp_injective_of_finite_perm hs hexch e'.injective).comp
          (u := fun (x : T → E) n => x (a n)) (by fun_prop)
  refine ⟨g, hg, identDistrib_of_identDistrib_comp hs (fun l => by fun_prop)
    (hid.trans (identDistrib_deFinetti_comp_injective hg a.injective).symm) fun J => ?_⟩
  obtain ⟨e, he, hJ⟩ := ha.exists_perm_finite_mapsTo J
  exact ⟨e, hJ, hexch e he, identDistrib_deFinetti_comp_injective hg e.injective⟩

end Representation

end ProbabilityTheory
