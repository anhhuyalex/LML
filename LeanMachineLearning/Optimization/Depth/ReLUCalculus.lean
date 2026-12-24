/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Network

/-!
# Building ReLU networks from smaller ones

The size bounds of Chapter 5 of Telgarsky's notes come from explicit networks, which are composed of
smaller ones. This file contains the rules for such constructions, with exact widths.

## Main definitions

* `IsAffineFunctional f` : `f x = ∑ i, w i * x i + b`.
* `IsReLUNetwork ws F` : `F` is the function of a ReLU network with the hidden widths `ws`. The
  coordinates of the input and of the output are indexed by arbitrary finite types, which keeps the
  constructions free of arithmetic with indices.

## Main results

* `isReLUNetwork_iff` : for coordinates in `Fin m` and `Fin n` this means that `F` is the evaluation
  of a `NeuralNetwork.MLP` with the hidden widths `ws`.
* `IsReLUNetwork.comp`, `IsReLUNetwork.sumMap`, `IsReLUNetwork.prodMap`, `IsReLUNetwork.pi` :
  composition, two networks side by side, and networks of one shape side by side, with separate
  inputs or with a common input.
* `IsReLUNetwork.of_forall₂_le` : the hidden layers can be made wider.
-/

@[expose] public section

open Finset NeuralNetwork

namespace Depth

variable {ι κ μ : Type} [Fintype ι]

/-! ### Affine functionals -/

/-- The function `f` of the coordinates `x i` is affine. -/
def IsAffineFunctional (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (w : ι → ℝ) (b : ℝ), ∀ x, f x = ∑ i, w i * x i + b

namespace IsAffineFunctional

theorem const (b : ℝ) : IsAffineFunctional fun _ : ι → ℝ => b := ⟨0, b, by simp⟩

theorem apply (i : ι) : IsAffineFunctional fun x : ι → ℝ => x i := by
  classical
  exact ⟨Pi.single i 1, 0, fun x => by simp [Pi.single_apply]⟩

theorem add {f g : (ι → ℝ) → ℝ} (hf : IsAffineFunctional f) (hg : IsAffineFunctional g) :
    IsAffineFunctional fun x => f x + g x := by
  obtain ⟨w, b, hf⟩ := hf
  obtain ⟨v, c, hg⟩ := hg
  refine ⟨w + v, b + c, fun x => ?_⟩
  simp only [hf, hg, Pi.add_apply, add_mul, sum_add_distrib]
  ring

theorem const_mul {f : (ι → ℝ) → ℝ} (c : ℝ) (hf : IsAffineFunctional f) :
    IsAffineFunctional fun x => c * f x := by
  obtain ⟨w, b, hf⟩ := hf
  refine ⟨fun i => c * w i, c * b, fun x => ?_⟩
  simp only [hf, mul_add, mul_sum, mul_assoc]

theorem sub {f g : (ι → ℝ) → ℝ} (hf : IsAffineFunctional f) (hg : IsAffineFunctional g) :
    IsAffineFunctional fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem sum {α : Type*} {s : Finset α} {f : α → (ι → ℝ) → ℝ}
    (hf : ∀ a ∈ s, IsAffineFunctional (f a)) : IsAffineFunctional fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

theorem comp [Fintype κ] {f : (κ → ℝ) → ℝ} (hf : IsAffineFunctional f) {g : (ι → ℝ) → κ → ℝ}
    (hg : ∀ j, IsAffineFunctional fun x => g x j) : IsAffineFunctional fun x => f (g x) := by
  obtain ⟨w, b, hf⟩ := hf
  simp only [hf]
  exact (sum fun j _ => (hg j).const_mul (w j)).add (const b)

end IsAffineFunctional

/-! ### Functions of ReLU networks -/

/-- The map `F` is the function of a ReLU network with the hidden widths `ws`. -/
def IsReLUNetwork : (ws : List ℕ) → {ι : Type} → [Fintype ι] → ((ι → ℝ) → κ → ℝ) → Prop
  | [], _, _, F => ∀ j, IsAffineFunctional fun x => F x j
  | k :: ws, _, _, F => ∃ (A : _ → Fin k → ℝ) (G : (Fin k → ℝ) → κ → ℝ),
      (∀ l, IsAffineFunctional fun x => A x l) ∧ IsReLUNetwork ws G ∧
        ∀ x, F x = G fun l => relu (A x l)

theorem isReLUNetwork_nil {F : (ι → ℝ) → κ → ℝ} :
    IsReLUNetwork [] F ↔ ∀ j, IsAffineFunctional fun x => F x j := Iff.rfl

theorem isReLUNetwork_cons {k : ℕ} {ws : List ℕ} {F : (ι → ℝ) → κ → ℝ} :
    IsReLUNetwork (k :: ws) F ↔ ∃ (A : (ι → ℝ) → Fin k → ℝ) (G : (Fin k → ℝ) → κ → ℝ),
      (∀ l, IsAffineFunctional fun x => A x l) ∧ IsReLUNetwork ws G ∧
        ∀ x, F x = G fun l => relu (A x l) := Iff.rfl

/-- `IsReLUNetwork` describes the functions of the networks `NeuralNetwork.MLP`. -/
theorem isReLUNetwork_iff {ws : List ℕ} {m n : ℕ} {F : (Fin m → ℝ) → Fin n → ℝ} :
    IsReLUNetwork ws F ↔ ∃ N : MLP relu m n, N.hiddenWidths = ws ∧ N.eval = F := by
  have layer {m k : ℕ} {A : (Fin m → ℝ) → Fin k → ℝ}
      (hA : ∀ l, IsAffineFunctional fun x => A x l) :
      ∃ L : DenseLayer (Fin m) (Fin k), L.preactivation = A := by
    choose W b h using hA
    exact ⟨⟨W, b⟩, by ext x l; simp [h, add_comm]⟩
  have affine {m k : ℕ} (L : DenseLayer (Fin m) (Fin k)) (l : Fin k) :
      IsAffineFunctional fun x => L.preactivation x l :=
    ⟨L.weight l, L.bias l, fun x => by simp [add_comm]⟩
  constructor
  · induction ws generalizing m with
    | nil =>
      intro h
      obtain ⟨L, rfl⟩ := layer h
      exact ⟨.output L, rfl, rfl⟩
    | cons k ws ih =>
      rintro ⟨A, G, hA, hG, hF⟩
      obtain ⟨L, rfl⟩ := layer hA
      obtain ⟨N, rfl, rfl⟩ := ih hG
      exact ⟨.hidden L N, rfl, funext fun x => (hF x).symm⟩
  · rintro ⟨N, rfl, rfl⟩
    induction N with
    | output L => exact affine L
    | hidden L N ih => exact ⟨L.preactivation, N.eval, affine L, ih, fun _ => rfl⟩

namespace IsReLUNetwork

variable {ws vs : List ℕ}

/-- An affine map before a network does not change the hidden widths. -/
theorem comp_affine [Fintype κ] {G : (κ → ℝ) → μ → ℝ} (hG : IsReLUNetwork ws G)
    {A : (ι → ℝ) → κ → ℝ} (hA : ∀ j, IsAffineFunctional fun x => A x j) :
    IsReLUNetwork ws fun x => G (A x) := by
  cases ws with
  | nil => exact fun j => (hG j).comp hA
  | cons k ws =>
    obtain ⟨B, H, hB, hH, hGH⟩ := hG
    exact ⟨fun x => B (A x), H, fun l => (hB l).comp hA, hH, fun x => hGH (A x)⟩

/-- The hidden widths of a composition are the concatenation of the hidden widths. -/
theorem comp [Fintype κ] {G : (κ → ℝ) → μ → ℝ} (hG : IsReLUNetwork vs G) {F : (ι → ℝ) → κ → ℝ}
    (hF : IsReLUNetwork ws F) : IsReLUNetwork (ws ++ vs) fun x => G (F x) := by
  induction ws generalizing ι with
  | nil => exact hG.comp_affine hF
  | cons k ws ih =>
    obtain ⟨A, H, hA, hH, hFH⟩ := hF
    exact ⟨A, fun y => G (H y), hA, ih hH, fun x => congrArg G (hFH x)⟩

/-- An affine map after a network does not change the hidden widths. -/
theorem affine_comp [Fintype κ] {F : (ι → ℝ) → κ → ℝ} (hF : IsReLUNetwork ws F)
    {A : (κ → ℝ) → μ → ℝ} (hA : ∀ j, IsAffineFunctional fun x => A x j) :
    IsReLUNetwork ws fun x => A (F x) := by
  simpa using comp (vs := []) hA hF

/-- A network with one hidden layer, whose nodes are indexed by a finite type. -/
theorem of_layer [Fintype κ] {A : (ι → ℝ) → κ → ℝ} (hA : ∀ j, IsAffineFunctional fun x => A x j)
    {B : (κ → ℝ) → μ → ℝ} (hB : ∀ j, IsAffineFunctional fun x => B x j) :
    IsReLUNetwork [Fintype.card κ] fun x => B fun j => relu (A x j) :=
  ⟨fun x l => A x ((Fintype.equivFin κ).symm l), fun y => B fun j => y (Fintype.equivFin κ j),
    fun l => hA _, fun j => (hB j).comp fun i => .apply _, fun x => by simp⟩

/-- Two networks with the same number of layers, side by side on the coordinates `ι ⊕ ι'`. -/
theorem sumMap {ι' κ' : Type} [Fintype ι'] {F : (ι → ℝ) → κ → ℝ}
    (hF : IsReLUNetwork ws F) {G : (ι' → ℝ) → κ' → ℝ} (hG : IsReLUNetwork vs G)
    (h : ws.length = vs.length) :
    IsReLUNetwork (List.zipWith (· + ·) ws vs) fun (x : ι ⊕ ι' → ℝ) =>
      Sum.elim (F fun i => x (.inl i)) (G fun i => x (.inr i)) := by
  induction ws generalizing vs ι ι' with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h.symm
    rintro (j | j)
    · exact (hF j).comp fun i => .apply _
    · exact (hG j).comp fun i => .apply _
  | cons k ws ih =>
    obtain _ | ⟨l, vs⟩ := vs
    · simp at h
    obtain ⟨A, F', hA, hF', hF⟩ := hF
    obtain ⟨B, G', hB, hG', hG⟩ := hG
    have key := ih hF' hG' (by simpa using h)
    refine ⟨fun x => Fin.append (A fun i => x (.inl i)) (B fun i => x (.inr i)),
      fun y => Sum.elim (F' fun i => y (Fin.castAdd l i)) (G' fun i => y (Fin.natAdd k i)),
      fun j => ?_, key.comp_affine (A := fun y => Sum.elim (fun i => y (Fin.castAdd l i))
        fun i => y (Fin.natAdd k i)) ?_, fun x => ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using (hA j).comp fun i => .apply _
      · simpa using (hB j).comp fun i => .apply _
    · rintro (j | j) <;> exact .apply _
    · simp [hF, hG]

/-- Networks with the same hidden widths, side by side. -/
theorem prodMap {τ : Type} [Fintype τ] {F : τ → (ι → ℝ) → κ → ℝ}
    (hF : ∀ t, IsReLUNetwork ws (F t)) :
    IsReLUNetwork (ws.map (Fintype.card τ * ·)) fun (x : τ × ι → ℝ) (p : τ × κ) =>
      F p.1 (fun i => x (p.1, i)) p.2 := by
  induction ws generalizing ι with
  | nil => exact fun p => (hF p.1 p.2).comp fun i => .apply _
  | cons k ws ih =>
    choose A G hA hG hAG using hF
    have e : τ × Fin k ≃ Fin (Fintype.card τ * k) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun x l => A (e.symm l).1 (fun i => x ((e.symm l).1, i)) (e.symm l).2,
      fun y p => G p.1 (fun l => y (e (p.1, l))) p.2, fun l => ?_, ?_, fun x => ?_⟩
    · exact (hA _ _).comp fun i => .apply _
    · exact (ih hG).comp_affine (A := fun y p => y (e p)) fun p => .apply _
    · ext p
      simp [hAG]

/-- Networks with the same hidden widths and the same input, side by side. -/
theorem pi {τ : Type} [Fintype τ] {F : τ → (ι → ℝ) → κ → ℝ} (hF : ∀ t, IsReLUNetwork ws (F t)) :
    IsReLUNetwork (ws.map (Fintype.card τ * ·)) fun (x : ι → ℝ) (p : τ × κ) => F p.1 x p.2 :=
  (prodMap hF).comp_affine (A := fun x p => x p.2) fun p => .apply p.2

/-- The hidden layers of a network can be made wider. -/
theorem of_forall₂_le (h : List.Forall₂ (· ≤ ·) ws vs) {F : (ι → ℝ) → κ → ℝ}
    (hF : IsReLUNetwork ws F) : IsReLUNetwork vs F := by
  induction h generalizing ι with
  | nil => exact hF
  | @cons a b ws vs hab _ ih =>
    obtain ⟨A, G, hA, hG, hFG⟩ := hF
    refine ⟨fun x l => if hl : l.val < a then A x ⟨l, hl⟩ else 0,
      fun y => G fun l => y (Fin.castLE hab l), fun l => ?_,
      (ih hG).comp_affine fun l => .apply _, fun x => by simp [hFG]⟩
    by_cases hl : l.val < a
    · simpa only [hl, dite_true] using hA ⟨l, hl⟩
    · simpa only [hl, dite_false] using IsAffineFunctional.const 0

/-- A network of width `card ι` in each of `n` layers passes nonnegative inputs on. -/
theorem exists_eq_self_of_nonneg (n : ℕ) : ∃ F : (ι → ℝ) → ι → ℝ,
    IsReLUNetwork (List.replicate n (Fintype.card ι)) F ∧ ∀ x, (∀ i, 0 ≤ x i) → F x = x := by
  induction n with
  | zero => exact ⟨fun x => x, fun j => .apply j, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨F, hF, h⟩ := ih
    refine ⟨_, comp hF (of_layer (A := fun x : ι → ℝ => x) (B := fun x => x) (fun j => .apply j)
      fun j => .apply j), fun x hx => ?_⟩
    rw [funext fun j => max_eq_left (hx j)]
    exact h x hx

end IsReLUNetwork

end Depth

end
