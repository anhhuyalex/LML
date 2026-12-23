/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Curried
public import LeanMachineLearning.ForMathlib.Probability.Independence.Nonatomic
import TauCeti.Probability.ProductMeasure

/-!
# The Aldous–Hoover representation of jointly exchangeable arrays without symmetry

A random array `R = (R l l')_{l, l'}` is **jointly exchangeable** if its law is invariant under
`R ↦ (R (e l) (e l'))_{l, l'}` for every permutation `e` which moves finitely many indices.  The
array need not be symmetric: an example is the adjacency matrix of an exchangeable random directed
graph.  This file proves that `R` has the law of `g (w, u_l)` on the diagonal and
`f (w, u_l, u_{l'}, x_{l, l'})` off it, with `w`, `(u_l)` and `(x_c)` independent and uniform, where
`x_{l, l'} = x_{l', l}` is one variable for every unordered pair.  For symmetric arrays the function
`f` can be taken symmetric in `u_l` and `u_{l'}`
(`ProbabilityTheory.exists_aldousHoover_representation_of_curried`).

## Main declarations

* `ProbabilityTheory.exists_aldousHoover_representation_jointly`: the representation, for every
  infinite index type.

## Proof

Attach an independent uniform label to every index. The labels are almost surely distinct
(`TauCeti.Probability.ae_injective_infinitePi`), so they orient every pair of indices. For every
pair `{l, l'}` record the value of `R` in the order of the labels, the value in the reverse order,
and the smaller label. This array is symmetric and exchangeable, so the theorem for symmetric arrays
represents it. Its diagonal contains the labels, and from the labels and the two recorded values one
reads off `R l l'`.

The converse, that an array of this form is jointly exchangeable, is
`ProbabilityTheory.identDistrib_aldousHoover_comp_injective`.

## References

* [D. J. Aldous, *Representations for partially exchangeable arrays of random variables*,
  J. Multivariate Anal. 11 (1981)].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

/-- The representation of jointly exchangeable arrays indexed by `ℕ`;
`exists_aldousHoover_representation_jointly` is the statement for every infinite index type. -/
private theorem exists_aldousHoover_representation_jointly_nat [IsProbabilityMeasure P]
    [StandardBorelSpace E] [Nonempty E] {R : Ω → ℕ → ℕ → E} (hR : Measurable R)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ (g : I × I → E) (f : I × I × I × I → E), Measurable g ∧ Measurable f ∧
      IdentDistrib (fun ω (p : ℕ × ℕ) => R ω p.1 p.2)
        (fun (η : (I × (ℕ → I)) × (Sym2 ℕ → I)) (p : ℕ × ℕ) =>
          if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
          else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2))) P
        (((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 ℕ => (volume : Measure I))) := by
  set γ := Measure.infinitePi fun _ : ℕ => (volume : Measure I) with hγ
  -- orient every pair of indices by the labels `z.2`
  let Φ : (ℕ → ℕ → E) × (ℕ → I) → ℕ → ℕ → (E × E) × I := fun z a b =>
    (if z.2 a ≤ z.2 b then (z.1 a b, z.1 b a) else (z.1 b a, z.1 a b), min (z.2 a) (z.2 b))
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b =>
    (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop)
      (by fun_prop)).prodMk (by fun_prop)
  have hpair : Measurable fun z : Ω × (ℕ → I) => (R z.1, z.2) := by fun_prop
  have hinj : ∀ᵐ z ∂P.prod γ, Injective z.2 :=
    Measure.quasiMeasurePreserving_snd.ae
      (TauCeti.Probability.ae_injective_infinitePi fun _ => (volume : Measure I))
  obtain ⟨g, f, hg, hf, -, hid⟩ := exists_aldousHoover_representation_of_curried (P := P.prod γ)
    (R := fun z => Φ (R z.1, z.2)) (fun l l' => (measurable_pi_apply l').comp
      ((measurable_pi_apply l).comp (hΦ.comp hpair))) (by
        filter_upwards [hinj] with z hz l l'
        rcases lt_trichotomy (z.2 l) (z.2 l') with h | h | h
        · simp [Φ, h.le, h.not_ge]
        · rw [hz h]
        · simp [Φ, h.le, h.not_ge]) (fun e he => by
        have h1 : IdentDistrib (fun z : Ω × (ℕ → I) => ((fun l l' => R z.1 (e l) (e l')), z.2 ∘ e))
            (fun z => (R z.1, z.2)) (P.prod γ) (P.prod γ) := by
          refine ⟨Measurable.aemeasurable (by fun_prop), hpair.aemeasurable, ?_⟩
          have e1 := Measure.map_prod_map P γ (f := fun ω l l' => R ω (e l) (e l')) (by fun_prop)
            (g := fun u : ℕ → I => u ∘ e) (by fun_prop)
          have e2 := Measure.map_prod_map P γ (f := R) hR (g := id) measurable_id
          rw [Measure.map_id] at e2
          have e3 : MeasurePreserving (fun u : ℕ → I => u ∘ e) γ γ :=
            TauCeti.measurePreserving_infinitePi_comp_of_injective
              (fun _ => (volume : Measure I)) e.injective
          rw [(hexch e he).map_eq, e3.map_eq] at e1
          exact e1.symm.trans e2
        exact h1.comp hΦ)
  -- read the original array off the oriented one
  let Ψ : (ℕ × ℕ → (E × E) × I) → ℕ × ℕ → E := fun y p =>
    if p.1 = p.2 then (y p).1.1
    else if (y (p.1, p.1)).2 ≤ (y (p.2, p.2)).2 then (y p).1.1 else (y p).1.2
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun p =>
    Measurable.ite (.const _) (by fun_prop)
      (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))
  refine ⟨fun q => (g q).1.1, fun q => if (g (q.1, q.2.1)).2 ≤ (g (q.1, q.2.2.1)).2
    then (f q).1.1 else (f q).1.2, by fun_prop, Measurable.ite (measurableSet_le (by fun_prop)
      (by fun_prop)) (by fun_prop) (by fun_prop), ?_⟩
  have h0 := (measurePreserving_fst (μ := P) (ν := γ)).identDistrib_comp
    (T := fun ω (p : ℕ × ℕ) => R ω p.1 p.2) (by fun_prop)
  have h1 := hid.comp hΨ
  have e1 : (Ψ ∘ fun (z : Ω × (ℕ → I)) (p : ℕ × ℕ) => Φ (R z.1, z.2) p.1 p.2) =
      (fun ω (p : ℕ × ℕ) => R ω p.1 p.2) ∘ Prod.fst := by
    funext z p
    by_cases h : p.1 = p.2
    · simp [Ψ, Φ, h]
    · by_cases h' : z.2 p.1 ≤ z.2 p.2 <;> simp [Ψ, Φ, h, h']
  rw [e1] at h1
  refine h0.symm.trans (h1.trans (.of_ae_eq h1.aemeasurable_snd (ae_of_all _ fun η => ?_)))
  funext p
  by_cases h : p.1 = p.2 <;> simp [Ψ, h]

/-- **Aldous–Hoover representation of jointly exchangeable arrays.**  Let `R` be a random array with
values in a standard Borel space, indexed by pairs of elements of an infinite type `T`, whose law is
invariant under `R ↦ (R (e l) (e l'))_{l, l'}` for every permutation `e` of `T` which moves finitely
many indices.  Then `R` has the law of `g (w, u_l)` on the diagonal and
`f (w, u_l, u_{l'}, x_{l, l'})` off it, with measurable `g` and `f` and with `w`, `(u_l)`, `(x_c)`
independent and uniform.  The array need not be symmetric, and `f` need not be symmetric in `u_l`
and `u_{l'}`; the noise `x_{l, l'}` is the same for `(l, l')` and `(l', l)`. -/
theorem exists_aldousHoover_representation_jointly [IsProbabilityMeasure P]
    [StandardBorelSpace E] [Nonempty E] {T : Type*} [Infinite T] [DecidableEq T]
    {R : Ω → T → T → E} (hR : ∀ l l', Measurable fun ω => R ω l l')
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ (g : I × I → E) (f : I × I × I × I → E), Measurable g ∧ Measurable f ∧
      IdentDistrib (fun ω (p : T × T) => R ω p.1 p.2)
        (fun (η : (I × (T → I)) × (Sym2 T → I)) (p : T × T) =>
          if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
          else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2))) P
        (((volume : Measure I).prod (Measure.infinitePi fun _ : T => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 T => (volume : Measure I))) := by
  let a := Infinite.natEmbedding T
  have ha : (range a).Infinite := infinite_range_of_injective a.injective
  obtain ⟨g, f, hg, hf, hid⟩ := exists_aldousHoover_representation_jointly_nat
    (R := fun ω l l' => R ω (a l) (a l')) (by fun_prop) fun e _ => by
      obtain ⟨e', he'⟩ := a.injective.exists_perm_comp_eq e
      have h := (identDistrib_diag_injective_of_finite_perm hR hexch e'.injective).comp
        (u := fun (x : T → T → E) (l l' : ℕ) => x (a l) (a l')) (by fun_prop)
      simpa only [Function.comp_def, he'] using h
  refine ⟨g, f, hg, hf, identDistrib_of_identDistrib_comp
    (X := fun (p : T × T) ω => R ω p.1 p.2) (A := fun p : ℕ × ℕ => (a p.1, a p.2))
    (fun p => hR _ _) (fun p => by split_ifs <;> fun_prop)
    (hid.trans (identDistrib_aldousHoover_comp_injective hg hf a.injective).symm) fun J => ?_⟩
  obtain ⟨e, he, hJ⟩ := ha.exists_perm_finite_mapsTo (J.image Prod.fst ∪ J.image Prod.snd)
  refine ⟨fun p => (e p.1, e p.2), fun p hp => ?_, (hexch e he).comp
    (u := fun (x : T → T → E) (p : T × T) => x p.1 p.2) (by fun_prop),
    identDistrib_aldousHoover_comp_injective hg hf e.injective⟩
  obtain ⟨m, hm⟩ := hJ p.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  obtain ⟨n, hn⟩ := hJ p.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  exact ⟨(m, n), Prod.ext hm hn⟩

end ProbabilityTheory
