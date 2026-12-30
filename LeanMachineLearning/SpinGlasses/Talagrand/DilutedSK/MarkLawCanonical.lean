/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MapProdInfinitePiComp
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceSymmetric
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceTheorem

/-!
# The quenched quantities only depend on the law of the function-valued mark

The Gibbs measure of the diluted model depends on the marks `t` of the clauses only through the
functions `θ t`. Relabelling the marks by a measurable map `f : T → T'` with `θ = θ' ∘ f` therefore
transports the disorder `dilutedDisorder ι p ν lam` to `dilutedDisorder ι p (ν.map f) lam` and
does not change any quenched Gibbs quantity (`coupledAt`, `decoupledAt`). Applying this to the
*canonical model* `T' = {f // f is concave, Lipschitz, nonpositive}`, `ν' = ν.map θ`, `θ' = val`,
the coupling form of the symmetry of the marks (`MarkLawSymmetric`: a `ν`-preserving map `Φ` of
the parameter space realising every slot permutation) is replaced by its function law form
`ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ`, which is what the book uses ("by symmetry").

## Main declarations

* `SpinGlasses.map_dilutedDisorder_comp_marks`: the effect on the law of the disorder of applying
  a map `f` to every mark (`Prod.map id (f ∘ ·) ∘ ω`).
* `SpinGlasses.coupledAt_eq_of_comp`, `SpinGlasses.decoupledAt_eq_of_comp`: invariance of the
  quenched quantities under relabelling the marks.
* `SpinGlasses.markLawSymmetric_subtype`: the function law form of the symmetry gives the coupling
  form on the canonical model, for any set of functions closed under the slot permutations.
* `SpinGlasses.exists_abs_coupledAt_sub_decoupledAt_le_of_law`: **Theorem 6.7.8 (6.193)** for
  fixed distinct sites under the function law form of the symmetry.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Function
open scoped NNReal

universe u1

namespace SpinGlasses

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ} {T T' : Type*}

omit [Fintype ι] [LinearOrder ι] in
/-- Applying a measurable map `f` to every mark of the disorder is measurable. -/
theorem measurable_prodMap_comp_disorder [MeasurableSpace T] [MeasurableSpace T'] {f : T → T'}
    (hf : Measurable f) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => Prod.map id (f ∘ ·) ∘ ω :=
  measurable_pi_iff.2 fun I => (measurable_fst.comp (measurable_pi_apply I)).prodMk
    (measurable_pi_iff.2 fun k => hf.comp
      ((measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply I))))

omit [LinearOrder ι] in
/-- **Relabelling the marks transports the law of the disorder**: the image of
`dilutedDisorder ι p ν lam` under `ω ↦ Prod.map id (f ∘ ·) ∘ ω` (apply `f` to every mark) is the
disorder with marks of law `ν.map f`. -/
theorem map_dilutedDisorder_comp_marks [MeasurableSpace T] [MeasurableSpace T'] {f : T → T'}
    (hf : Measurable f) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) :
    (dilutedDisorder ι p ν lam).map (fun ω => Prod.map id (f ∘ ·) ∘ ω) =
      dilutedDisorder ι p (ν.map f) lam := by
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  rw [dilutedDisorder_def, dilutedDisorder_def]
  exact (Measure.pi_map_pi (μ := fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))
    (f := fun _ => Prod.map id (f ∘ ·))
    fun _ => (measurable_id.prodMap (measurable_pi_iff.2 fun k => hf.comp
      (measurable_pi_apply k))).aemeasurable).trans
    (congrArg Measure.pi (funext fun _ => Measure.map_prod_infinitePi_comp _ _ hf))

/-- The Gibbs measure only depends on the marks through the functions `θ t`. -/
theorem dilutedGibbs_comp_marks {θ : T → (Fin p → ℝ) → ℝ} {θ' : T' → (Fin p → ℝ) → ℝ}
    {f : T → T'} (hθ : ∀ t, θ t = θ' (f t)) (w : ℝ≥0)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    dilutedGibbs p θ w ω = dilutedGibbs p θ' w (Prod.map id (f ∘ ·) ∘ ω) := by
  simp only [dilutedGibbs, Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
  congr 1
  funext σ
  simp only [dilutedEnergy, Function.comp_apply, hθ]

section Quantities

variable [MeasurableSpace T] [MeasurableSpace T'] {J S : Type*} {θ : T → (Fin p → ℝ) → ℝ}
  {θ' : T' → (Fin p → ℝ) → ℝ} {f : T → T'}

/-- **The quenched quantity only depends on the law of the marks through `θ`**: relabelling the
marks by a measurable map `f` with `θ = θ' ∘ f` and `θ'` jointly measurable transports `coupledAt`
to the image of the disorder. -/
theorem coupledAt_eq_of_comp (hf : Measurable f) (hθ : ∀ t, θ t = θ' (f t))
    (hθ'm : Measurable (uncurry θ')) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) {U : J → (S → ℝ) → ℝ}
    (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ} (hV : Measurable V) (i : S → ι) :
    coupledAt p θ w P U V i =
      coupledAt p θ' w (P.map fun ω => Prod.map id (f ∘ ·) ∘ ω) U V i := by
  have hG : Measurable fun ω' : {I : Finset ι // I.card = p} → ℕ × (ℕ → T') =>
      V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ' w ω') :=
    hV.comp (measurable_pi_iff.2 fun j => measurable_integral_dilutedGibbs hθ'm
      ((hU j).comp (measurable_pi_iff.2 fun s => measurable_pi_apply (i s))))
  rw [coupledAt, coupledAt, integral_map (measurable_prodMap_comp_disorder hf).aemeasurable
    hG.aestronglyMeasurable]
  simp only [dilutedGibbs_comp_marks hθ]

/-- **The decoupled quantity only depends on the law of the marks through `θ`.** -/
theorem decoupledAt_eq_of_comp [Fintype S] (hf : Measurable f) (hθ : ∀ t, θ t = θ' (f t))
    (hθ'm : Measurable (uncurry θ')) (w : ℝ≥0)
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsProbabilityMeasure P]
    {U : J → (S → ℝ) → ℝ} (hU : ∀ j, Measurable (U j)) {V : (J → ℝ) → ℝ} (hV : Measurable V)
    (i : S → ι) :
    decoupledAt p θ w P U V i =
      decoupledAt p θ' w (P.map fun ω => Prod.map id (f ∘ ·) ∘ ω) U V i := by
  have hF := measurable_prodMap_comp_disorder (ι := ι) (p := p) hf
  have : IsProbabilityMeasure (P.map fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      Prod.map id (f ∘ ·) ∘ ω) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have hG : Measurable fun ω' : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T') =>
      V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ' w (ω' s)) :=
    hV.comp (measurable_pi_iff.2 fun j => measurable_integral_pi_dilutedGibbs hθ'm
      ((hU j).comp (measurable_pi_iff.2 fun s => (measurable_pi_apply (i s)).comp
        (measurable_pi_apply s))))
  have hF' : Measurable fun (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) s =>
      Prod.map id (f ∘ ·) ∘ ω s := measurable_pi_iff.2 fun s => hF.comp (measurable_pi_apply s)
  have hmap := Measure.pi_map_pi (μ := fun _ : S => P)
    (f := fun _ => fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      Prod.map id (f ∘ ·) ∘ ω)
    fun _ => hF.aemeasurable
  rw [decoupledAt, decoupledAt, ← hmap, integral_map hF'.aemeasurable hG.aestronglyMeasurable]
  simp only [dilutedGibbs_comp_marks hθ]

end Quantities

section Canonical

variable [MeasurableSpace T] {X : Type*} {θ : T → (Fin p → X) → ℝ} {ν : Measure T}

/-- **The function law form of the symmetry gives the coupling form on the canonical model**, for
a set `K` of functions closed under the slot permutations (for example the concave, Lipschitz,
nonpositive ones): the marks `f ∈ K` with the law `ν.map θ` and the evaluation `θ' = val` satisfy
`MarkLawSymmetric`, provided the marks `θ t` lie in `K`. -/
theorem markLawSymmetric_subtype (hθm : Measurable θ) (K : Set ((Fin p → X) → ℝ))
    (hK : ∀ ρ : Equiv.Perm (Fin p), ∀ f ∈ K, (fun s => f (s ∘ ρ)) ∈ K) (hθK : ∀ t, θ t ∈ K)
    (hsym : ∀ ρ : Equiv.Perm (Fin p), ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ) :
    MarkLawSymmetric p (fun f : K => f.val) (ν.map fun t => (⟨θ t, hθK t⟩ : K)) := by
  intro ρ
  have hθS : Measurable fun t => (⟨θ t, hθK t⟩ : K) := hθm.subtype_mk
  have hpre : Measurable fun f : (Fin p → X) → ℝ => fun s => f (s ∘ ρ) := by fun_prop
  have hpK : Measurable fun f : K => (⟨fun s => f.val (s ∘ ρ), hK ρ f.val f.property⟩ : K) :=
    (hpre.comp measurable_subtypeVal).subtype_mk
  refine ⟨fun f => ⟨fun s => f.val (s ∘ ρ), hK ρ f.val f.property⟩, ⟨hpK, ?_⟩, fun _ _ => rfl⟩
  ext s hs
  obtain ⟨B, hB, rfl⟩ := hs
  have hBs : MeasurableSet ((Subtype.val : K → (Fin p → X) → ℝ) ⁻¹' B) := measurable_subtypeVal hB
  have hθ2 : Measurable fun t s => θ t (s ∘ (ρ : Fin p → Fin p)) := hpre.comp hθm
  have h1 := congrArg (fun m : Measure ((Fin p → X) → ℝ) => m B) (hsym ρ)
  simp only [Measure.map_apply hθ2 hB, Measure.map_apply hθm hB] at h1
  rw [Measure.map_apply hpK hBs, Measure.map_apply hθS (hpK hBs), Measure.map_apply hθS hBs]
  exact h1

end Canonical

section Theorem678

variable [MeasurableSpace T] {J S : Type*} [Fintype S]

/-- The set of concave, `A`-Lipschitz (6.173), nonpositive functions of `p` spins: the marks `θ t`
of Theorem 6.7.8 lie in it. -/
def ConcaveLipschitzMarks (p : ℕ) (A : ℝ≥0) : Set ((Fin p → ℝ) → ℝ) :=
  {f | ConcaveOn ℝ Set.univ f ∧ (∀ s s' : Fin p → ℝ, |f s - f s'| ≤ A * ∑ j, dist (s j) (s' j)) ∧
    ∀ s, f s ≤ 0}

/-- The set `ConcaveLipschitzMarks` is closed under the permutations of the slots. -/
theorem ConcaveLipschitzMarks.comp_perm {A : ℝ≥0} (ρ : Equiv.Perm (Fin p)) {f : (Fin p → ℝ) → ℝ}
    (hf : f ∈ ConcaveLipschitzMarks p A) : (fun s => f (s ∘ ρ)) ∈ ConcaveLipschitzMarks p A := by
  refine ⟨?_, fun s s' => ?_, fun s => hf.2.2 _⟩
  · have h := hf.1.comp_linearMap (LinearMap.funLeft ℝ ℝ ρ)
    rw [Set.preimage_univ] at h
    exact h
  · refine (hf.2.1 _ _).trans (le_of_eq ?_)
    exact congrArg ((A : ℝ) * ·) (Equiv.sum_comp ρ fun j => dist (s j) (s' j))

/-- Realize a slot-invariant law on the subtype of concave Lipschitz marks, keeping its
second moment at the origin. -/
theorem exists_measurable_concaveLipschitzMarks {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0}
    (hθm : ∀ s, Measurable fun t => θ t s) (hθK : ∀ t, θ t ∈ ConcaveLipschitzMarks p A)
    (ν : Measure T) (hM : Integrable (fun t => θ t 0 ^ 2) ν)
    (hsym : ∀ ρ : Equiv.Perm (Fin p), ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ) :
    ∃ f : T → ConcaveLipschitzMarks p A, Measurable f ∧ (∀ t, θ t = (f t).val) ∧
      Integrable (fun m => m.val 0 ^ 2) (ν.map f) ∧
      MarkLawSymmetric p (fun m : ConcaveLipschitzMarks p A => m.val) (ν.map f) := by
  have hm : Measurable θ := measurable_pi_iff.2 hθm
  refine ⟨fun t => ⟨θ t, hθK t⟩, hm.subtype_mk, fun _ => rfl, ?_,
    markLawSymmetric_subtype hm _ (fun ρ _ h => ConcaveLipschitzMarks.comp_perm ρ h) hθK hsym⟩
  exact (integrable_map_measure (((measurable_pi_apply 0).comp
    measurable_subtypeVal).pow_const 2).aestronglyMeasurable hm.subtype_mk.aemeasurable).2 hM

/-- **Theorem 6.7.8 (6.193) for fixed distinct sites, under the function law form of the
symmetry.** The hypothesis of `MarkLawSymmetric.exists_abs_coupledAt_sub_decoupledAt_le` (a
`ν`-preserving map of the parameter space realising each slot permutation) is replaced by the
invariance `ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ` of the law of the function-valued mark `θ`
under the permutations `ρ` of the slots. The proof passes to the canonical model of the marks
`f ∈ ConcaveLipschitzMarks p A` with the law `ν.map θ`, on which the symmetry holds in coupling
form (`markLawSymmetric_subtype`), and the quenched quantities are unchanged
(`coupledAt_eq_of_comp`, `decoupledAt_eq_of_comp`). -/
theorem exists_abs_coupledAt_sub_decoupledAt_le_of_law [Finite J] {p : ℕ}
    (hp : 1 ≤ p) {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν)
    (hsym : ∀ ρ : Equiv.Perm (Fin p), ν.map (fun t s => θ t (s ∘ ρ)) = ν.map θ) {w : ℝ≥0}
    (hw : w ≠ 0) {U : J → (S → ℝ) → ℝ} (hUc : ∀ j, Continuous (U j)) {C : ℝ}
    (hUb : ∀ j x, |U j x| ≤ C) {V : (J → ℝ) → ℝ} (hV : Continuous V) {γ₀ : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], N₀ ≤ Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      ∀ i : S → ι, Function.Injective i →
      |coupledAt p θ w (dilutedDisorder ι p ν lam) U V i -
        decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i| ≤ ε := by
  let K := ConcaveLipschitzMarks p A
  obtain ⟨θK, hθKm, hθK, hM', hsymK⟩ := exists_measurable_concaveLipschitzMarks
    hθm (fun t => ⟨hθc t, hA t, hθ0 t⟩) ν hM hsym
  have : IsProbabilityMeasure (ν.map θK) :=
    (Measure.isProbabilityMeasure_map_iff hθKm.aemeasurable).2 inferInstance
  have hθm' : ∀ s, Measurable fun f : K => f.val s := fun s =>
    (measurable_pi_apply s).comp measurable_subtypeVal
  have hA' : ∀ (f : K) (s s' : Fin p → ℝ), |f.val s - f.val s'| ≤ A * ∑ j, dist (s j) (s' j) :=
    fun f => f.property.2.1
  obtain ⟨N₀, hN₀⟩ := MarkLawSymmetric.exists_abs_coupledAt_sub_decoupledAt_le (T := K) hp
    (θ := fun f : K => f.val) (A := A) hθm' (fun f => f.property.1) hA' (fun f => f.property.2.2)
        (ν.map θK) hM'
    hsymK hw hUc hUb hV hε (γ₀ := γ₀)
  refine ⟨N₀, fun ι _ _ hN lam hlam i hi => ?_⟩
  have hjoint := measurable_uncurry_of_abs_sub_le hθm' hA'
  have hU : ∀ j, Measurable (U j) := fun j => (hUc j).measurable
  rw [coupledAt_eq_of_comp hθKm hθK hjoint w _ hU hV.measurable i,
    decoupledAt_eq_of_comp hθKm hθK hjoint w _ hU hV.measurable i,
    map_dilutedDisorder_comp_marks hθKm ν lam]
  exact hN₀ ι hN lam hlam i hi

end Theorem678

end SpinGlasses
