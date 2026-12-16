/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Process.Basic

/-!
# Vertex data of a Ruelle cascade

The children of a vertex are labelled by an arbitrary type `V` (`V = ℕ` for the Ruelle cascade).
The data at the vertex `(p, γ)` of the tree is one random element `D (p, γ)` of a fixed space,
for example the Poisson blocks of the vertex together with the labels of its children.
Independence of the vertex data gives: the data at the root, and the data below the different
root children, are independent, the latter being i.i.d. copies of the shifted cascade.
-/

@[expose] public section

namespace SpinGlasses

open MeasureTheory ProbabilityTheory

variable {V Ω 𝒟 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒟] {P : Measure Ω}

/-- The vertex of the whole tree that is the vertex `v` of the subtree below the child `n` of
the root. -/
theorem cascadeSubtreeVertex_injective :
    Function.Injective (fun nv : V × (Σ p : ℕ, Fin p → V) =>
      (⟨nv.2.1 + 1, Fin.cons nv.1 nv.2.2⟩ : Σ p : ℕ, Fin p → V)) := by
  rintro ⟨n, ⟨p, γ⟩⟩ ⟨m, ⟨q, δ⟩⟩ h
  have hp : p = q := Nat.succ.inj (congrArg Sigma.fst h)
  subst hp
  have hcons : (Fin.cons n γ : Fin (p + 1) → V) = Fin.cons m δ := eq_of_heq (Sigma.mk.inj h).2
  have hn : n = m := congrArg (fun f => f 0) hcons
  have hg : γ = δ := (Fin.cons_inj.mp hcons).2
  subst hn hg
  rfl

/-- The vertices of the subtree below one child of the root embed injectively in the tree. -/
theorem cascadeChildVertex_injective (n : V) :
    Function.Injective fun v : Σ p : ℕ, Fin p → V =>
      (⟨v.1 + 1, Fin.cons n v.2⟩ : Σ p : ℕ, Fin p → V) :=
  fun a b h => by simpa using cascadeSubtreeVertex_injective (a₁ := (n, a)) (a₂ := (n, b)) h

/-- The data below distinct children of the root are independent. -/
theorem iIndepFun_cascadeSubtreeData
    (D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟) (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) :
    iIndepFun (fun n ω (v : Σ p : ℕ, Fin p → V) => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω) P := by
  let X : V → (Σ p : ℕ, Fin p → V) → Ω → 𝒟 := fun n v => D ⟨v.1 + 1, Fin.cons n v.2⟩
  change iIndepFun (fun n ω v => X n v ω) P
  apply iIndepFun.curry' (X := X) (fun n v => hDm _)
  exact hD.precomp (g := fun x : V × (Σ p : ℕ, Fin p → V) =>
    (⟨x.2.1 + 1, Fin.cons x.1 x.2.2⟩ : Σ p : ℕ, Fin p → V)) cascadeSubtreeVertex_injective

/-- The data at the root is independent of the data below all root children. -/
theorem indepFun_cascadeRoot_subtreeData
    (D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟) (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) :
    IndepFun (D ⟨0, fun i => i.elim0⟩)
      (fun ω n (v : Σ p : ℕ, Fin p → V) => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω) P := by
  let root : Set (Σ p : ℕ, Fin p → V) := {⟨0, fun i => i.elim0⟩}
  let below : Set (Σ p : ℕ, Fin p → V) := {v | 0 < v.1}
  have hd : Disjoint root below := Set.disjoint_left.2 fun v hr hb => by
    have h0 : v = ⟨0, fun i => i.elim0⟩ := hr
    have : 0 < v.1 := hb
    rw [h0] at this
    exact lt_irrefl _ this
  have h := hD.indepFun_set_of_disjoint hDm root below hd
  have hmem : (⟨0, fun i => i.elim0⟩ : Σ p : ℕ, Fin p → V) ∈ root := rfl
  have f1 : Measurable fun x : root → 𝒟 => x ⟨⟨0, fun i => i.elim0⟩, hmem⟩ :=
    measurable_pi_apply _
  have f2 : Measurable fun y : below → 𝒟 => fun (n : V) (v : Σ p : ℕ, Fin p → V) =>
      y ⟨⟨v.1 + 1, Fin.cons n v.2⟩, Nat.succ_pos _⟩ :=
    measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun v => measurable_pi_apply _
  exact h.comp f1 f2

/-- The data below one child of the root has the law of the shifted cascade. -/
theorem hasLaw_cascadeSubtreeData
    (D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟) (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P)
    (𝔡 : ℕ → Measure 𝒟) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P) (n : V) :
    HasLaw (fun ω (v : Σ p : ℕ, Fin p → V) => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω)
      (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)) P :=
  (hD.precomp (cascadeChildVertex_injective n)).hasLaw_infinitePi (fun _ => hDlaw _)
    (measurable_pi_iff.2 fun _ => hDm _).aemeasurable

/-- Joint law of the root data and the vector of subtree data. -/
theorem hasLaw_cascadeRoot_subtreeData [IsProbabilityMeasure P]
    (D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟) (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P)
    (𝔡 : ℕ → Measure 𝒟) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P) :
    HasLaw (fun ω => (D ⟨0, fun i => i.elim0⟩ ω,
        fun n (v : Σ p : ℕ, Fin p → V) => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω))
      ((𝔡 0).prod (Measure.infinitePi fun _ : V =>
        Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1))) P := by
  have hSm : Measurable fun ω n (v : Σ p : ℕ, Fin p → V) => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω :=
    measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun v => hDm _
  have hS := (iIndepFun_cascadeSubtreeData D hDm hD).hasLaw_infinitePi
    (fun n => hasLaw_cascadeSubtreeData D hDm hD 𝔡 hDlaw n) hSm.aemeasurable
  have hind := indepFun_cascadeRoot_subtreeData D hDm hD
  refine ⟨((hDm _).prodMk hSm).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map (hDm _).aemeasurable hSm.aemeasurable).1 hind,
    hS.map_eq, (hDlaw ⟨0, fun i => i.elim0⟩).map_eq]

/-- Joint law of a function `G` of the root data and of the same function `F` of the data below
every child of the root. The values of `F` are i.i.d. and independent of the root data. -/
theorem hasLaw_cascadeRoot_subtreeMap [IsProbabilityMeasure P]
    {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟) (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P)
    (𝔡 : ℕ → Measure 𝒟) [∀ p, IsProbabilityMeasure (𝔡 p)] (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    {G : 𝒟 → E} (hG : Measurable G) {F : ((Σ p : ℕ, Fin p → V) → 𝒟) → W} (hF : Measurable F) :
    HasLaw (fun ω => (G (D ⟨0, fun i => i.elim0⟩ ω),
        fun n => F fun v : Σ p : ℕ, Fin p → V => D ⟨v.1 + 1, Fin.cons n v.2⟩ ω))
      (((𝔡 0).map G).prod (Measure.infinitePi fun _ : V =>
        (Measure.infinitePi fun v : Σ p : ℕ, Fin p → V => 𝔡 (v.1 + 1)).map F)) P := by
  have hF' : Measurable fun (s : V → (Σ p : ℕ, Fin p → V) → 𝒟) n => F (s n) := by fun_prop
  refine HasLaw.comp (Y := Prod.map G fun (s : V → (Σ p : ℕ, Fin p → V) → 𝒟) n => F (s n))
    ⟨(hG.prodMap hF').aemeasurable, ?_⟩ (hasLaw_cascadeRoot_subtreeData D hDm hD 𝔡 hDlaw)
  rw [← Measure.map_prod_map _ _ hG hF', Measure.infinitePi_map_pi _ fun _ => hF]

/-- The data of the subtree below one child of the root is again an independent family. -/
theorem iIndepFun_cascadeChildData
    (D : (Σ p : ℕ, Fin p → V) → Ω → 𝒟) (hD : iIndepFun D P) (n : V) :
    iIndepFun (fun (v : Σ p : ℕ, Fin p → V) => D ⟨v.1 + 1, Fin.cons n v.2⟩) P :=
  hD.precomp (cascadeChildVertex_injective n)

end SpinGlasses
