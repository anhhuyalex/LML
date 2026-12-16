/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Weak
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw

/-!
# The Aldous–Hoover representation of curried symmetric arrays

`ProbabilityTheory.exists_aldousHoover_representation` is stated for arrays indexed by unordered
pairs. An array of overlaps is instead a *curried* array `A : T → T → E`, which is only almost
surely symmetric, with a law `Λ` invariant under `A ↦ (A (e l) (e l'))_{l, l'}`. This file bridges
the two and records the consequence for arrays with constant diagonal, such as the arrays of
normalized overlaps, the input of the Dovbysh–Sudakov theorem (§1.5).

## Main declarations

* `ProbabilityTheory.exists_aldousHoover_representation_of_curried`: Theorem 1.5 for a random
  curried array `R : Ω → T → T → E` which is a.s. symmetric and whose law is invariant under the
  diagonal action of the permutations of `T` which move finitely many indices.
* `ProbabilityTheory.exists_aldousHoover_representation_of_diag_eq`: a law `Λ` on `T → T → E` which
  is exchangeable and concentrated on symmetric arrays with constant diagonal `c` is the law of
  `(if l = l' then c else f (w, u_l, u_{l'}, x_{l, l'}))_{l, l'}`, with `f` symmetric in its two
  middle arguments.

## Implementation notes

* The cell array is `s c ω = R ω a b` for a chosen orientation `c = {a, b}` of every cell `c`.  On
  symmetric arrays the orientation does not matter, so `s` is a.s. the original array, and the
  diagonal action on `Sym2 T` becomes the curried diagonal action.
* Positive semidefiniteness of `A` is not used here.  That `f` does not depend on the cell noise
  `x_{l, l'}` for positive semidefinite arrays is the content of §1.5.
* The theorem for arrays that are not symmetric is
  `ProbabilityTheory.exists_aldousHoover_representation_jointly`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4–1.5, Theorem 1.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω E T : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

/-- **Theorem 1.5 for a curried array.**  Let `R : Ω → T → T → E` be a random array with values in a
standard Borel space, with an infinite index type `T`, which is almost surely symmetric and whose
law is invariant under `R ↦ (R (e l) (e l'))_{l, l'}` for every permutation `e` of `T` which moves
finitely many indices.  Then, as an array indexed by `T × T`, `R` has the law of `g (w, u_l)` on the
diagonal and `f (w, u_l, u_{l'}, x_{l, l'})` off it, with `f` symmetric in its middle arguments and
`w`, `(u_l)`, `(x_c)` independent and uniform. -/
theorem exists_aldousHoover_representation_of_curried [IsProbabilityMeasure P]
    [StandardBorelSpace E] [Nonempty E] [Infinite T] [DecidableEq T] {R : Ω → T → T → E}
    (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hsymm : ∀ᵐ ω ∂P, ∀ l l', R ω l l' = R ω l' l)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ (g : I × I → E) (f : I × I × I × I → E), Measurable g ∧ Measurable f ∧
      (∀ w u₁ u₂ y, f (w, u₁, u₂, y) = f (w, u₂, u₁, y)) ∧
      IdentDistrib (fun ω (p : T × T) => R ω p.1 p.2)
        (fun (η : (I × (T → I)) × (Sym2 T → I)) (p : T × T) =>
          if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
          else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2))) P
        (((volume : Measure I).prod (Measure.infinitePi fun _ : T => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 T => (volume : Measure I))) := by
  -- an orientation `o c` of every cell `c`
  obtain ⟨o, ho⟩ : ∃ o : Sym2 T → T × T, ∀ c, s((o c).1, (o c).2) = c := ⟨Quot.out, Quot.out_eq⟩
  have hs : ∀ A : T → T → E, (∀ l l', A l l' = A l' l) → ∀ a b,
      A (o s(a, b)).1 (o s(a, b)).2 = A a b :=
    fun A hA a b => by
      rcases Sym2.eq_iff.1 (ho s(a, b)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, h₂]
      · rw [h₁, h₂, hA]
  obtain ⟨g, f, hg, hf, hfs, hid⟩ := exists_aldousHoover_representation (P := P)
    (s := fun c ω => R ω (o c).1 (o c).2) (fun c => hR _ _) fun e he => by
      refine (IdentDistrib.of_ae_eq (Measurable.aemeasurable (by fun_prop)) ?_).trans
        ((hexch e he).comp (u := fun (A : T → T → E) (c : Sym2 T) => A (o c).1 (o c).2)
          (by fun_prop))
      filter_upwards [hsymm] with ω h
      funext c
      induction c using Sym2.ind with
      | _ a b =>
        exact (hs _ h _ _).trans
          (hs (fun l l' => R ω (e l) (e l')) (fun _ _ => h _ _) a b).symm
  refine ⟨g, f, hg, hf, hfs, (IdentDistrib.of_ae_eq (Measurable.aemeasurable (by fun_prop))
    ?_).trans hid⟩
  filter_upwards [hsymm] with ω h
  exact funext fun p => (hs _ h p.1 p.2).symm

/-- **Aldous–Hoover representation of an exchangeable law on symmetric arrays with constant
diagonal** (the form needed for the Dovbysh–Sudakov theorem).  Let `Λ` be a probability measure on
`T → T → E`, for an infinite countable type `T`, concentrated on symmetric arrays with `A l l = c`,
and invariant under `A ↦ (A (e l) (e l'))_{l, l'}` for every permutation `e` of `T` which moves
finitely many indices.  Then `Λ` is the law of
`(if l = l' then c else f (w, u_l, u_{l'}, x_{l, l'}))_{l, l'}` for a measurable `f` which is
symmetric in its two middle arguments, with `w`, `(u_l)`, `(x_c)` independent and uniform: the
function `g` of Theorem 1.5 is the constant `c`.

The hypotheses hold, with `c = 1`, for every exchangeable law concentrated on positive semidefinite
arrays with unit diagonal, such as the limits of
`ProbabilityTheory.exists_tendsto_exchangeable_arrays`. -/
theorem exists_aldousHoover_representation_of_diag_eq [StandardBorelSpace E] [Nonempty E]
    [Infinite T] [Countable T] [DecidableEq T] {Λ : Measure (T → T → E)} [IsProbabilityMeasure Λ]
    {c : E} (hΛ : ∀ᵐ A ∂Λ, (∀ l l', A l l' = A l' l) ∧ ∀ l, A l l = c)
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      Λ.map (fun A l l' => A (e l) (e l')) = Λ) :
    ∃ f : I × I × I × I → E, Measurable f ∧ (∀ w u₁ u₂ y, f (w, u₁, u₂, y) = f (w, u₂, u₁, y)) ∧
      Λ = Measure.map (fun (η : (I × (T → I)) × (Sym2 T → I)) (l l' : T) =>
          if l = l' then c else f (η.1.1, η.1.2 l, η.1.2 l', η.2 s(l, l')))
        (((volume : Measure I).prod (Measure.infinitePi fun _ : T => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 T => (volume : Measure I))) := by
  obtain ⟨g, f, -, hf, hfs, hid⟩ := exists_aldousHoover_representation_of_curried (P := Λ)
    (R := id) (fun l l' => by fun_prop) (hΛ.mono fun A h => h.1) fun e he =>
    MeasurePreserving.identDistrib ⟨by fun_prop, hexch e he⟩
  refine ⟨f, hf, hfs, (eq_map_ite_of_identDistrib (hΛ.mono fun A h => h.2) hid).trans ?_⟩
  refine congrArg (Measure.map · _) (funext fun η => funext fun l => funext fun l' => ?_)
  by_cases h : l = l' <;> simp [h]

end ProbabilityTheory
