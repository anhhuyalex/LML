/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.IdentDistrib
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Separate.Representation -- shake: keep
import TauCeti.Probability.Process.Array.AldousHoover.NoiseSplit
import TauCeti.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import TauCeti.GroupTheory.Perm.Basic

/-!
# Separately exchangeable arrays and the Aldous–Hoover theorem (Panchenko §1.4, Theorem 1.4)

An array `s : T₁ × T₂ → Ω → E` is **separately exchangeable** if
`(s (e₁ l, e₂ l'))_{l, l'} =_d (s (l, l'))_{l, l'}` for every pair of permutations `e₁` of `T₁` and
`e₂` of `T₂` which move finitely many indices (Eq. (1.76)).  The book has `T₁ = T₂ = ℕ`; the
representation theorem and its converse hold for all infinite `T₁` and `T₂`.  Sub-arrays along
injections of the rows and of the columns have the same law:
`ProbabilityTheory.identDistrib_prodMap_injective_of_finite_perm`.  As
for sequences and weakly exchangeable arrays no structure is introduced: the hypothesis is the
`IdentDistrib` statement itself.

## Main declarations

* `ProbabilityTheory.condExp_comp_ae_eq_condExp_compl_of_separately_exchangeable`: the analogue of
  Lemma 1.6 for rectangles of cells;
  `ProbabilityTheory.condExp_comp_ae_eq_compl_of_separately_exchangeable_pi` is the same statement
  for arrays with any number of axes.
* `ProbabilityTheory.condExp_prod_comp_eq_prod_condExp_of_separately_exchangeable`: the analogue of
  Eq. (1.94).
* `ProbabilityTheory.exists_aldousHoover_representation_separately`: Theorem 1.4.
* `ProbabilityTheory.identDistrib_aldousHoover_separately_comp_injective`: the converse
  (Eq. (1.77)).

## Implementation notes

The first two results reuse the shared statements of the weakly exchangeable case: the invariance
principle `ProbabilityTheory.condExp_comp_ae_eq_compl_of_identDistrib` and the cell decoupling
`ProbabilityTheory.condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib`. The book uses them to
prove Theorem 1.4. Here the theorem for arrays indexed by `ℕ` comes from Tau Ceti.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4, Theorem 1.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function TauCeti.Probability
  TauCeti.Probability.AldousHoover
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

section Lemma16

/-- **The analogue of Lemma 1.6 for separately exchangeable arrays.**  Let `V₁, V₂` be infinite sets
of rows and columns which contain the row and the column of the cell `t`, and let `C` be a set of
cells which contains all the cells of `V₁ × V₂` other than `t` but not `t` itself.  Then knowing the
entries in `C` is as good as knowing all the other entries for predicting `s t`:
`P[f (s t) | F_C] = P[f (s t) | F_{c ≠ t}]` almost surely, for every measurable `f` with
`f (s t)` integrable. The rows and the columns may be indexed by two different countable types, and
the entries take values in an arbitrary measurable space. -/
theorem condExp_comp_ae_eq_condExp_compl_of_separately_exchangeable [IsFiniteMeasure P]
    {T₁ T₂ : Type*} [Countable T₁] [Countable T₂]
    {s : T₁ × T₂ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {V₁ : Set T₁} {V₂ : Set T₂} (hV₁ : V₁.Infinite) (hV₂ : V₂.Infinite) {t : T₁ × T₂}
    (h₁ : t.1 ∈ V₁) (h₂ : t.2 ∈ V₂) {C : Set (T₁ × T₂)}
    (hC : {c | c ≠ t ∧ c.1 ∈ V₁ ∧ c.2 ∈ V₂} ⊆ C) (hC' : t ∉ C)
    {f : E → ℝ} (hf : Measurable f) (hfi : Integrable (fun ω => f (s t ω)) P) :
    P[fun ω => f (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => f (s t ω) | ⨆ c ∈ ({t}ᶜ : Set (T₁ × T₂)), mE.comap (s c)] := by
  obtain ⟨ι₁, ι₂, hι₁, hι₂, hιt, hιC⟩ := hV₁.exists_injective_prodMap_eq hV₂ h₁ h₂
  exact condExp_comp_ae_eq_compl_of_identDistrib hs (a := fun p => (ι₁ p.1, ι₂ p.2))
    (identDistrib_prodMap_injective_of_finite_perm hs hexch hι₁ hι₂) hιt (hιC.trans hC) hC' hf hfi

/-- **Lemma 1.6 for arrays with any number of axes.**  Let the cells of the array `s` be the
families `c : ∀ i, T i`, where `i` runs over an arbitrary set `d` of axes, and let the law of `s` be
invariant under permutations of the axes, one for each axis, each of which moves finitely many
indices.  Let `V i` be an infinite set of indices of the axis `i` that contains the coordinate `t i`
of the cell `t`, and let `C` be a set of cells which contains all the cells of the box `∏ i, V i`
other than `t`, but not `t` itself.  Then knowing the entries in `C` is as good as knowing all the
other entries for predicting `s t`. -/
theorem condExp_comp_ae_eq_compl_of_separately_exchangeable_pi [IsFiniteMeasure P] {d : Type*}
    {T : d → Type*} [∀ i, Countable (T i)] {s : (∀ i, T i) → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ e : ∀ i, Equiv.Perm (T i), (∀ i, {v | e i v ≠ v}.Finite) →
      IdentDistrib (fun ω c => s (fun i => e i (c i)) ω) (fun ω c => s c ω) P P)
    {V : ∀ i, Set (T i)} (hV : ∀ i, (V i).Infinite) {t : ∀ i, T i} (ht : ∀ i, t i ∈ V i)
    {C : Set (∀ i, T i)} (hC : {c | c ≠ t ∧ ∀ i, c i ∈ V i} ⊆ C) (hC' : t ∉ C)
    {f : E → ℝ} (hf : Measurable f) (hfi : Integrable (fun ω => f (s t ω)) P) :
    P[fun ω => f (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => f (s t ω) | ⨆ c ∈ ({t}ᶜ : Set (∀ i, T i)), mE.comap (s c)] := by
  obtain ⟨ι, hι, hιt, hιC⟩ := Set.Infinite.exists_injective_piMap_eq hV ht
  exact condExp_comp_ae_eq_compl_of_identDistrib hs (a := fun c i => ι i (c i))
    (identDistrib_piMap_injective_of_finite_perm hs hexch hι) hιt (hιC.trans hC) hC' hf hfi

end Lemma16

section Decoupling

/-- **The analogue of Eq. (1.94) for separately exchangeable arrays.**  Let `K` be a set of cells
and `l i ∉ K` distinct cells such that each `l i` is a corner `(j, j')` of a rectangle `V₁ × V₂`
with infinite sides all of whose other cells lie in `K`.  Then the entries `s (l i)` are
conditionally independent given `F_K = σ(s c : c ∈ K)`:
`P[∏ f i (s (l i)) | F_K] = ∏ P[f i (s (l i)) | F_K]` almost surely, for bounded measurable
`f i`. -/
theorem condExp_prod_comp_eq_prod_condExp_of_separately_exchangeable [IsFiniteMeasure P]
    {T₁ T₂ : Type*} [Countable T₁] [Countable T₂]
    {s : T₁ × T₂ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P)
    {K : Set (T₁ × T₂)} {ι : Type*} (t : Finset ι) (l : ι → T₁ × T₂) (hl : InjOn l t)
    (hlK : ∀ i ∈ t, l i ∉ K)
    (hrich : ∀ i ∈ t, ∃ (V₁ : Set T₁) (V₂ : Set T₂), V₁.Infinite ∧ V₂.Infinite ∧ (l i).1 ∈ V₁ ∧
      (l i).2 ∈ V₂ ∧ {c | c ≠ l i ∧ c.1 ∈ V₁ ∧ c.2 ∈ V₂} ⊆ K)
    (f : ι → E → ℝ) (hf : ∀ i, Measurable (f i)) (hfb : ∀ i, ∃ C, ∀ x, |f i x| ≤ C) :
    P[fun ω => ∏ i ∈ t, f i (s (l i) ω) | ⨆ c ∈ K, mE.comap (s c)] =ᵐ[P]
      fun ω => ∏ i ∈ t, P[fun ω' => f i (s (l i) ω') | ⨆ c ∈ K, mE.comap (s c)] ω := by
  refine condExp_finset_prod_comp_eq_prod_condExp_of_identDistrib hs t l hl hlK
    (fun i hi => ?_) f hf hfb
  obtain ⟨V₁, V₂, hV₁, hV₂, hj, hj', hVK⟩ := hrich i hi
  obtain ⟨ι₁, ι₂, hι₁, hι₂, hιi, hιV⟩ := hV₁.exists_injective_prodMap_eq hV₂ hj hj'
  exact ⟨fun p => (ι₁ p.1, ι₂ p.2), identDistrib_prodMap_injective_of_finite_perm hs hexch hι₁ hι₂,
    hιi, hιV.trans hVK⟩

end Decoupling

section Representation

/-- **The converse of the Aldous–Hoover theorem for separately exchangeable arrays** [Panchenko,
2013, Eq. (1.77)]. The array `(l, l') ↦ τ (w, u_l, v_{l'}, x_{l, l'})`, with `w ∼ μ`, `u_l ∼ ν₁`,
`v_{l'} ∼ ν₂` and `x_{l, l'} ∼ ρ` all independent, keeps its law when its rows and its columns are
relabelled along injections `b₁` and `b₂`. For permutations `b₁` and `b₂` this says that the array
is separately exchangeable: relabelling the rows and columns relabels the noise `(u_l)`, `(v_{l'})`
and `(x_{l, l'})`, whose law is invariant
(`TauCeti.measurePreserving_infinitePi_comp_of_injective`). The row and column index types and the
four laws are arbitrary (`μ` s-finite, the others probability measures); Panchenko's statement is
the case of `ℕ` and uniform noise. -/
theorem identDistrib_aldousHoover_separately_comp_injective {α γ₁ γ₂ δ ι₁ ι₁' ι₂ ι₂' : Type*}
    [MeasurableSpace α] [MeasurableSpace γ₁] [MeasurableSpace γ₂] [MeasurableSpace δ]
    {μ : Measure α} [SFinite μ] {ν₁ : Measure γ₁} [IsProbabilityMeasure ν₁] {ν₂ : Measure γ₂}
    [IsProbabilityMeasure ν₂] {ρ : Measure δ} [IsProbabilityMeasure ρ] {τ : α × γ₁ × γ₂ × δ → E}
    (hτ : Measurable τ) {b₁ : ι₁' → ι₁} (hb₁ : Injective b₁) {b₂ : ι₂' → ι₂} (hb₂ : Injective b₂) :
    IdentDistrib
      (fun (η : (α × ((ι₁ → γ₁) × (ι₂ → γ₂))) × (ι₁ × ι₂ → δ)) (p : ι₁' × ι₂') =>
        τ (η.1.1, η.1.2.1 (b₁ p.1), η.1.2.2 (b₂ p.2), η.2 (b₁ p.1, b₂ p.2)))
      (fun (η : (α × ((ι₁' → γ₁) × (ι₂' → γ₂))) × (ι₁' × ι₂' → δ)) (p : ι₁' × ι₂') =>
        τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p))
      ((μ.prod ((Measure.infinitePi fun _ : ι₁ => ν₁).prod
        (Measure.infinitePi fun _ : ι₂ => ν₂))).prod (Measure.infinitePi fun _ : ι₁ × ι₂ => ρ))
      ((μ.prod ((Measure.infinitePi fun _ : ι₁' => ν₁).prod
        (Measure.infinitePi fun _ : ι₂' => ν₂))).prod
        (Measure.infinitePi fun _ : ι₁' × ι₂' => ρ)) :=
  (((MeasurePreserving.id μ).prod
    ((TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν₁) hb₁).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν₂) hb₂))).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ρ)
      (hb₁.prodMap hb₂))).identDistrib_comp
    (T := fun (η : (α × ((ι₁' → γ₁) × (ι₂' → γ₂))) × (ι₁' × ι₂' → δ)) (p : ι₁' × ι₂') =>
      τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) (by fun_prop)

/-- **Aldous–Hoover representation of separately exchangeable arrays** [Panchenko, 2013,
Theorem 1.4, Eq. (1.77)].  A separately exchangeable array with values in a standard Borel space
is, in law, `τ (w, u_l, v_{l'}, x_{l, l'})` for a measurable `τ`, where `w`, `(u_l)`, `(v_{l'})`,
`(x_{l, l'})` are independent and uniform on `[0, 1]`.

The rows and the columns are indexed by any two infinite types `T₁` and `T₂`; the book has
`T₁ = T₂ = ℕ`, and this case is Tau Ceti's theorem
`TauCeti.Probability.separatelyExchangeable_iff_exists_map_separateArray_eq`. The representation of
the sub-array on a copy of `ℕ` inside `T₁` and one inside `T₂` represents the whole array, because
both laws are invariant under permutations that move given finite sets of rows and columns into
these copies (`ProbabilityTheory.identDistrib_of_identDistrib_comp`). -/
theorem exists_aldousHoover_representation_separately [IsProbabilityMeasure P]
    [StandardBorelSpace E] {T₁ T₂ : Type*} [Infinite T₁] [Infinite T₂]
    {s : T₁ × T₂ → Ω → E} (hs : ∀ c, Measurable (s c))
    (hexch : ∀ (e₁ : Equiv.Perm T₁) (e₂ : Equiv.Perm T₂), {l | e₁ l ≠ l}.Finite →
      {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun ω (p : T₁ × T₂) => s (e₁ p.1, e₂ p.2) ω) (fun ω p => s p ω) P P) :
    ∃ τ : I × I × I × I → E, Measurable τ ∧
      IdentDistrib (fun ω (p : T₁ × T₂) => s p ω)
        (fun (η : (I × ((T₁ → I) × (T₂ → I))) × (T₁ × T₂ → I)) (p : T₁ × T₂) =>
          τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) P
        (((volume : Measure I).prod ((Measure.infinitePi fun _ : T₁ => (volume : Measure I)).prod
          (Measure.infinitePi fun _ : T₂ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : T₁ × T₂ => (volume : Measure I))) := by
  classical
  let a₁ := Infinite.natEmbedding T₁
  let a₂ := Infinite.natEmbedding T₂
  -- the sub-array on two copies of `ℕ`
  obtain ⟨τ, hτ, hτρ⟩ := (separatelyExchangeable_iff_exists_map_separateArray_eq
    (μ := P) (X := fun p => s (a₁ p.1, a₂ p.2)) fun p => (hs _).aemeasurable).1
    (separatelyExchangeable_iff.2 fun e₁ e₂ => by
      obtain ⟨e₁', h₁⟩ := TauCeti.exists_perm_apply_eq a₁.injective e₁
      obtain ⟨e₂', h₂⟩ := TauCeti.exists_perm_apply_eq a₂.injective e₂
      have h := (identDistrib_prodMap_injective_of_finite_perm hs hexch e₁'.injective
        e₂'.injective).comp (u := fun (x : T₁ × T₂ → E) (p : ℕ × ℕ) => x (a₁ p.1, a₂ p.2))
          (by fun_prop)
      simpa only [comp_def, h₁, h₂] using h.map_eq)
  have hm : Measurable fun (η : (I × ((ℕ → I) × (ℕ → I))) × (ℕ × ℕ → I)) (p : ℕ × ℕ) =>
      τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p) := by fun_prop
  have hid : IdentDistrib (fun ω (p : ℕ × ℕ) => s (a₁ p.1, a₂ p.2) ω) _ P
      (((volume : Measure I).prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => (volume : Measure I))) :=
    ⟨by fun_prop, hm.aemeasurable, by
      rw [← map_splitSeparateNoise_noiseMeasure, Measure.map_map hm measurable_splitSeparateNoise,
        ← hτρ]
      exact congrArg (Measure.map · _) (funext fun u => funext fun p => by simp)⟩
  refine ⟨τ, hτ, identDistrib_of_identDistrib_comp
    (A := fun p : ℕ × ℕ => (a₁ p.1, a₂ p.2)) hs (fun p => by fun_prop)
    (hid.trans (identDistrib_aldousHoover_separately_comp_injective hτ a₁.injective
      a₂.injective).symm) fun J => ?_⟩
  obtain ⟨e₁, he₁, hJ₁⟩ := (infinite_range_of_injective a₁.injective).exists_perm_finite_mapsTo
    (J.image Prod.fst)
  obtain ⟨e₂, he₂, hJ₂⟩ := (infinite_range_of_injective a₂.injective).exists_perm_finite_mapsTo
    (J.image Prod.snd)
  refine ⟨fun p => (e₁ p.1, e₂ p.2), fun p hp => ?_, hexch e₁ e₂ he₁ he₂,
    identDistrib_aldousHoover_separately_comp_injective hτ e₁.injective e₂.injective⟩
  obtain ⟨m, hm⟩ := hJ₁ p.1 (Finset.mem_image_of_mem _ hp)
  obtain ⟨n, hn⟩ := hJ₂ p.2 (Finset.mem_image_of_mem _ hp)
  exact ⟨(m, n), Prod.ext hm hn⟩

end Representation

end ProbabilityTheory
