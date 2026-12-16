/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Paulo Rauber
-/
module

public import LeanMachineLearning.ForMathlib.Probability.HasLaw

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.InfinitePi

/-! # Lemmas about independence and infinite products

## Main statements

* `indepFun_proj_infinitePi_infinitePi`: under a product of product measures, two distinct
  columns of coordinates are independent.
* `iIndepFun_map_iff`: independence of a family of random variables under an image measure.
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory Set Function

namespace ProbabilityTheory

section Proj

variable {ι κ : Type*} {𝓧 : ι → κ → Type*} [m𝓧 : ∀ i j, MeasurableSpace (𝓧 i j)]
    {μ : (i : ι) → (j : κ) → Measure (𝓧 i j)} [∀ i j, IsProbabilityMeasure (μ i j)]

lemma indepFun_proj_infinitePi_infinitePi {a b : κ} (h : a ≠ b) :
    IndepFun (fun ω i ↦ ω i a) (fun ω i ↦ ω i b) (infinitePi (fun i ↦ infinitePi (μ i))) := by
  simp_rw [IndepFun_iff_Indep, MeasurableSpace.comap_pi]
  have hd : Disjoint (range fun i : ι ↦ (i, a)) (range fun i ↦ (i, b)) := by
    simp [disjoint_range_iff, h]
  convert indep_iSup_of_disjoint (fun _ ↦ Measurable.comap_le (by fun_prop))
    (iIndepFun_uncurry_infinitePi' (X := fun _ _ x ↦ x) μ (by fun_prop)) hd
  all_goals rw [iSup_range]

end Proj

section Map

variable {Ω Ω' E ι : Type*} [Countable ι] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mE : MeasurableSpace E} {μ : Measure Ω}

lemma iIndepFun_map_iff [IsProbabilityMeasure μ] {X : ι → Ω' → E} {f : Ω → Ω'}
    (hf : AEMeasurable f μ) (hX : ∀ n, AEMeasurable (X n) (μ.map f)) :
    iIndepFun X (μ.map f) ↔ iIndepFun (fun n ↦ X n ∘ f) μ := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hX,
    iIndepFun_iff_map_fun_eq_infinitePi_map₀' (by fun_prop)]
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hf]
  congr! 3
  rw [AEMeasurable.map_map_of_aemeasurable (hX _) hf]

end Map

/-- The `(i, j)` coordinate of a doubly indexed infinite product has the `(i, j)` factor law. -/
lemma hasLaw_eval_infinitePi_infinitePi {ι κ : Type*} {α : Type*} [MeasurableSpace α]
    (μ : ι → κ → Measure α) [∀ i j, IsProbabilityMeasure (μ i j)] (i : ι) (j : κ) :
    HasLaw (fun f : ι → κ → α => f i j) (μ i j) (infinitePi fun i => infinitePi (μ i)) :=
  (hasLaw_eval_infinitePi (μ i) j).comp
    (hasLaw_eval_infinitePi (fun i => infinitePi (μ i)) i)

/-- Two distinct coordinates of an infinite product of probability measures have the product law.
The measures and the state spaces can depend on the coordinate. -/
lemma measurePreserving_eval_pair_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun σ : ∀ k, X k => (σ i, σ j)) (infinitePi μ) ((μ i).prod (μ j)) := by
  refine ⟨by fun_prop, ?_⟩
  have hind : IndepFun (fun σ : ∀ k, X k => σ i) (fun σ => σ j) (infinitePi μ) :=
    (iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id).indepFun hij
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 hind, (hasLaw_eval_infinitePi μ i).map_eq,
    (hasLaw_eval_infinitePi μ j).map_eq]

/-- If for each `i` the property `p i` holds `μ i`-almost everywhere, then almost every point of the
countable product of the probability measures `μ i` has the property `p i` in every coordinate. -/
lemma _root_.MeasureTheory.Measure.ae_forall_infinitePi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {p : ∀ i, X i → Prop} (h : ∀ i, ∀ᵐ x ∂μ i, p i x) : ∀ᵐ σ ∂infinitePi μ, ∀ i, p i (σ i) :=
  ae_all_iff.2 fun i => (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae (h i)

section curry

variable {ι κ : Type*} {𝓧 : ι → κ → Type*}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Converse of `iIndepFun_uncurry`: if the doubly indexed family `(Xᵢⱼ)` is independent, then the
random vectors `(Xᵢⱼ)ⱼ`, indexed by `i`, are independent. -/
lemma iIndepFun.curry {κ : ι → Type*} {𝓧 : (i : ι) → κ i → Type*}
    {m𝓧 : ∀ i j, MeasurableSpace (𝓧 i j)} {X : (i : ι) → (j : κ i) → Ω → 𝓧 i j}
    (mX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun (p : (i : ι) × κ i) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun i ω ↦ (X i · ω)) P := by
  have := h.isProbabilityMeasure
  have e : (MeasurableEquiv.piCurry 𝓧) ∘ (fun ω p ↦ X p.1 p.2 ω) = fun ω i j ↦ X i j ω := by
    ext; simp [Sigma.curry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have h2 : ∀ i, P.map (fun ω j ↦ X i j ω) = infinitePi fun j ↦ P.map (X i j) := fun i =>
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j => mX i j)).1
      (h.precomp (g := fun j => (⟨i, j⟩ : (i : ι) × κ i)) (fun a b hab => by simpa using hab))
  have h3 := (iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)).1 h
  have h4 := congrArg (Measure.map (MeasurableEquiv.piCurry 𝓧)) h3
  rw [infinitePi_map_piCurry (fun i j ↦ P.map (X i j)), map_map (by fun_prop) (by fun_prop),
    e] at h4
  rw [h4]
  congrm infinitePi fun i ↦ ?_
  exact (h2 i).symm

/-- Non-dependent version of `iIndepFun.curry`. -/
lemma iIndepFun.curry' [∀ i j, MeasurableSpace (𝓧 i j)] {X : (i : ι) → (j : κ) → Ω → 𝓧 i j}
    (mX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun (p : ι × κ) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun i ω ↦ (X i · ω)) P :=
  iIndepFun.curry mX (h.precomp (Equiv.sigmaEquivProd ι κ).injective)

end curry

/-- Vectors indexed by disjoint index sets of an independent family are independent. -/
lemma iIndepFun.indepFun_set_of_disjoint {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : (i : ι) → Ω → β i}
    (hf : iIndepFun f P) (hfm : ∀ i, Measurable (f i)) (S T : Set ι) (hST : Disjoint S T) :
    IndepFun (fun ω (i : S) => f i ω) (fun ω (i : T) => f i ω) P := by
  have hind := indep_iSup_of_disjoint (fun i => (hfm i).comap_le)
    (show iIndep (fun i => MeasurableSpace.comap (f i) inferInstance) P from hf) hST
  rw [IndepFun_iff_Indep, MeasurableSpace.comap_pi_subtype, MeasurableSpace.comap_pi_subtype]
  exact hind

/-- A member of an independent family is independent of every subfamily that does not contain it. -/
lemma iIndepFun.indepFun_of_notMem {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : (i : ι) → Ω → β i}
    (hf : iIndepFun f P) (hfm : ∀ i, Measurable (f i)) {i : ι} {T : Set ι} (hi : i ∉ T) :
    IndepFun (f i) (fun ω (j : T) => f j ω) P :=
  (hf.indepFun_set_of_disjoint hfm {i} T (Set.disjoint_singleton_left.2 hi)).comp
    (measurable_pi_apply (⟨i, rfl⟩ : ({i} : Set ι))) measurable_id

/-- A member of an independent family is independent of the whole family with this member
replaced by a constant. -/
lemma iIndepFun.indepFun_update {Ω ι : Type*} [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : (i : ι) → Ω → β i}
    (hf : iIndepFun f P) (hfm : ∀ i, Measurable (f i)) (i : ι) (c : β i) :
    IndepFun (f i) (fun ω => Function.update (fun j => f j ω) i c) P := by
  refine ((hf.indepFun_of_notMem hfm (T := {i}ᶜ) (by simp)).comp measurable_id
    (ψ := fun v j => if h : j = i then h ▸ c else v ⟨j, h⟩) (measurable_pi_iff.2 fun j => ?_)).congr
    .rfl (.of_forall fun ω => funext fun j => ?_)
  · by_cases h : j = i
    · simp only [h, dite_true]; exact measurable_const
    · simp only [h, dite_false]; exact measurable_pi_apply _
  · rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]

/-- Two subfamilies of an independent family are independent, if the maps `a` and `b` that choose
the indices have disjoint ranges. The maps need not be injective. -/
lemma iIndepFun.indepFun_precomp_of_disjoint_range {Ω ι α κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {f : (i : ι) → Ω → β i}
    (hf : iIndepFun f P) (hfm : ∀ i, Measurable (f i)) {a : α → ι} {b : κ → ι}
    (h : Disjoint (Set.range a) (Set.range b)) :
    IndepFun (fun ω i => f (a i) ω) (fun ω j => f (b j) ω) P :=
  (hf.indepFun_set_of_disjoint hfm _ _ h).comp (φ := fun y i => y ⟨a i, i, rfl⟩)
    (ψ := fun y j => y ⟨b j, j, rfl⟩)
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
    (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

/-- If the vector `ω ↦ (Xᵢ ω)ᵢ` has the infinite product law, its coordinates are independent with
the factor laws. -/
lemma iIndepFun_hasLaw_of_hasLaw_infinitePi {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)] {X : Ω → (i : ι) → E i}
    (hX : HasLaw X (infinitePi μ) P) :
    iIndepFun (fun i ω => X ω i) P ∧ ∀ i, HasLaw (fun ω => X ω i) (μ i) P := by
  have hl : ∀ i, HasLaw (fun ω => X ω i) (μ i) P := fun i =>
    (hasLaw_eval_infinitePi μ i).comp hX
  have := hX.isProbabilityMeasure
  refine ⟨?_, hl⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ hX.aemeasurable]
  simp only [fun i => (hl i).map_eq]
  exact hX.map_eq

/-- Apply a map `g i` to each coordinate of a random family with independent coordinates. If `g i`
maps the law `μ i` of the coordinate `i` to `μ' i`, the new family has the product law of the `μ'
i`. -/
lemma HasLaw.infinitePi_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E F : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (F i)] {μ : (i : ι) → Measure (E i)}
    [∀ i, IsProbabilityMeasure (μ i)] {μ' : (i : ι) → Measure (F i)} {X : Ω → (i : ι) → E i}
    (hX : HasLaw X (infinitePi μ) P) {g : (i : ι) → E i → F i} (hg : ∀ i, Measurable (g i))
    (h : ∀ i, HasLaw (g i) (μ' i) (μ i)) :
    HasLaw (fun ω i => g i (X ω i)) (infinitePi μ') P :=
  HasLaw.comp (Y := fun (x : (i : ι) → E i) i => g i (x i)) ⟨(measurable_pi_iff.2 fun i =>
    (hg i).comp (measurable_pi_apply i)).aemeasurable, by
      rw [infinitePi_map_pi _ hg]; exact congrArg infinitePi (funext fun i => (h i).map_eq)⟩ hX

/-- If the first component of `X` has an infinite product law and is independent of the second
component, its coordinates are independent with the factor laws. -/
lemma iIndepFun_hasLaw_of_hasLaw_infinitePi_prod {Ω ι F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace F] {P : Measure Ω} {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    {μ : (i : ι) → Measure (E i)} [∀ i, IsProbabilityMeasure (μ i)] {ρ : Measure F}
    [IsProbabilityMeasure ρ] {X : Ω → ((i : ι) → E i) × F}
    (hX : HasLaw X ((infinitePi μ).prod ρ) P) :
    iIndepFun (fun i ω => (X ω).1 i) P ∧ ∀ i, HasLaw (fun ω => (X ω).1 i) (μ i) P :=
  iIndepFun_hasLaw_of_hasLaw_infinitePi ((hasLaw_fst_prod _ _).comp hX)

/-- **Coordinates of a finite product measure.** The coordinates of `Measure.pi μ` are independent
with the factor laws. -/
lemma iIndepFun_hasLaw_eval_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun i (a : ι → Ω) => a i) (Measure.pi μ) ∧
      ∀ i, HasLaw (fun a : ι → Ω => a i) (μ i) (Measure.pi μ) :=
  ⟨iIndepFun_pi (X := fun _ (x : Ω) => x) fun _ => aemeasurable_id,
    fun i => (measurePreserving_eval μ i).hasLaw⟩

end ProbabilityTheory
