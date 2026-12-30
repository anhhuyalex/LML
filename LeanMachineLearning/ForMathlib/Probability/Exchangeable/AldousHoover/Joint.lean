/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Joint.Representation -- shake: keep
import Mathlib.Order.Sym2
import Mathlib.Probability.Kernel.Representation
import TauCeti.Probability.Process.Array.AldousHoover.NoiseSplit
import TauCeti.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import TauCeti.GroupTheory.Perm.Basic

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
* `ProbabilityTheory.identDistrib_aldousHoover_comp_injective`: the converse, an array of this form
  is jointly exchangeable.

## Proof

For arrays indexed by `ℕ` this is Tau Ceti's theorem
`TauCeti.Probability.JointlyExchangeable.exists_map_jointArray_eq`. Tau Ceti's coding has one
function `F` for all the entries, and its diagonal entries `F (w, u_l, u_l, x_{l, l})` use the noise
of the cell `{l, l}`. Here the diagonal entries are functions of `w` and `u_l` only, as in the book:
write `u_l` as a function of two independent uniform variables, and use the second one in place of
`x_{l, l}`. The step from `ℕ` to an infinite index type uses that both laws are invariant under
permutations that move finitely many indices.

## References

* [D. J. Aldous, *Representations for partially exchangeable arrays of random variables*,
  J. Multivariate Anal. 11 (1981)].
* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.4.
-/

@[expose] public section

open MeasureTheory Set Function TauCeti.Probability TauCeti.Probability.AldousHoover
open scoped unitInterval

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω}

/-- **The converse of the Aldous–Hoover theorem.**  The array
`(l, l') ↦ if l = l' then g (w, u_l) else f (w, u_l, u_{l'}, x_{l, l'})`, with `w ∼ μ`, `u_l ∼ ν`
and `x_c ∼ ρ` all independent, keeps its law when its vertices are relabelled along an injection
`b : ι' → ι`. For a permutation `b` of `ι` this says that the array is weakly exchangeable:
relabelling the vertices relabels the noise `(u_l)` and `(x_c)`, whose law is invariant
(`TauCeti.measurePreserving_infinitePi_comp_of_injective`). The vertex types and the three laws are
arbitrary (`μ` s-finite, `ν` and `ρ` probability measures), and `f` need not be symmetric;
Panchenko's statement is the case of `ℕ` and uniform noise. -/
theorem identDistrib_aldousHoover_comp_injective {α γ δ ι ι' : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace δ] [DecidableEq ι] [DecidableEq ι'] {μ : Measure α}
    [SFinite μ] {ν : Measure γ} [IsProbabilityMeasure ν] {ρ : Measure δ} [IsProbabilityMeasure ρ]
    {g : α × γ → E} {f : α × γ × γ × δ → E} (hg : Measurable g) (hf : Measurable f)
    {b : ι' → ι} (hb : Injective b) :
    IdentDistrib
      (fun (η : (α × (ι → γ)) × (Sym2 ι → δ)) (p : ι' × ι') =>
        if b p.1 = b p.2 then g (η.1.1, η.1.2 (b p.1))
        else f (η.1.1, η.1.2 (b p.1), η.1.2 (b p.2), η.2 s(b p.1, b p.2)))
      (fun (η : (α × (ι' → γ)) × (Sym2 ι' → δ)) (p : ι' × ι') =>
        if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
        else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2)))
      ((μ.prod (Measure.infinitePi fun _ : ι => ν)).prod (Measure.infinitePi fun _ : Sym2 ι => ρ))
      ((μ.prod (Measure.infinitePi fun _ : ι' => ν)).prod
        (Measure.infinitePi fun _ : Sym2 ι' => ρ)) := by
  simp only [hb.eq_iff]
  exact (((MeasurePreserving.id μ).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ν) hb)).prod
    (TauCeti.measurePreserving_infinitePi_comp_of_injective (fun _ => ρ)
      (Sym2.map.injective hb))).identDistrib_comp
    (T := fun (η : (α × (ι' → γ)) × (Sym2 ι' → δ)) (p : ι' × ι') =>
      if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
      else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2)))
    (measurable_pi_iff.2 fun p => by split_ifs <;> fun_prop)

/-- The place of the noise variables of a joint coding in a noise family with two variables for
every vertex: the noise of the diagonal cell `{l, l}` is the second variable of the vertex `l`. -/
private noncomputable def diagonalNoiseIndex :
    NoiseIndex Unit (Sym2 ℕ) → NoiseIndex Bool (Sym2 ℕ)
  | .global => .global
  | .vertex _ l => .vertex false l
  | .cell c => if c.IsDiag then .vertex true c.inf else .cell c

private theorem injective_diagonalNoiseIndex : Injective diagonalNoiseIndex := by
  have hd : ∀ c : Sym2 ℕ, c.IsDiag → c = s(c.inf, c.inf) := fun c hc => by
    induction c using Sym2.ind with
    | _ a b => simp_all
  rintro (_ | ⟨_, l⟩ | c) (_ | ⟨_, l'⟩ | c') h <;> simp only [diagonalNoiseIndex] at h <;>
    try split_ifs at h
  all_goals try first | (cases h; done) | (cases h; rfl)
  rename_i h1 h2
  rw [hd c h1, hd c' h2, (NoiseIndex.vertex.inj h).2]

/-- One uniform variable gives two independent ones: there is a measurable `φ` such that the family
`φ (u_l) i`, for `l : ℕ` and `i : Bool`, is independent and uniform when `(u_l)` is. -/
private theorem exists_measurePreserving_splitUniform : ∃ φ : I → Bool → I, Measurable φ ∧
    MeasurePreserving (fun (u : ℕ → I) (q : ℕ × Bool) => φ (u q.1) q.2)
      (Measure.infinitePi fun _ : ℕ => (volume : Measure I))
      (Measure.infinitePi fun _ : ℕ × Bool => (volume : Measure I)) := by
  obtain ⟨φ, hφ, hφv⟩ :=
    Measure.exists_measurable_map_eq (Measure.infinitePi fun _ : Bool => (volume : Measure I))
  refine ⟨φ, hφ, by fun_prop, ?_⟩
  have h1 := Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure I)) (f := fun _ => φ)
    fun _ => hφ
  simp only [hφv] at h1
  rw [← Measure.infinitePi_map_curry_symm (fun (_ : ℕ) (_ : Bool) => (volume : Measure I)), ← h1,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The representation of jointly exchangeable arrays indexed by `ℕ`;
`exists_aldousHoover_representation_jointly` is the statement for every infinite index type. Tau
Ceti's coding `F (w, u_l, u_{l'}, x_{l, l'})` also uses the noise `x_{l, l}` on the diagonal. Here
this noise is taken from `u_l`, because one uniform variable gives two independent ones. -/
private theorem exists_aldousHoover_representation_jointly_nat [IsProbabilityMeasure P]
    [StandardBorelSpace E] {R : Ω → ℕ → ℕ → E} (hR : Measurable R)
    (hexch : ∀ e : Equiv.Perm ℕ,
      IdentDistrib (fun ω l l' => R ω (e l) (e l')) R P P) :
    ∃ (g : I × I → E) (f : I × I × I × I → E), Measurable g ∧ Measurable f ∧
      IdentDistrib (fun ω (p : ℕ × ℕ) => R ω p.1 p.2)
        (fun (η : (I × (ℕ → I)) × (Sym2 ℕ → I)) (p : ℕ × ℕ) =>
          if p.1 = p.2 then g (η.1.1, η.1.2 p.1)
          else f (η.1.1, η.1.2 p.1, η.1.2 p.2, η.2 s(p.1, p.2))) P
        (((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I))).prod
          (Measure.infinitePi fun _ : Sym2 ℕ => (volume : Measure I))) := by
  have hRm : Measurable fun ω (p : ℕ × ℕ) => R ω p.1 p.2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hRm.aemeasurable).2 ‹_›
  obtain ⟨F, hF, hFρ⟩ := ((jointlyExchangeable_map_iff (μ := P) (X := fun p ω => R ω p.1 p.2)
    fun p => by fun_prop).2 (jointlyExchangeable_iff.2 fun e =>
      ((hexch e).comp (u := fun (x : ℕ → ℕ → E) (p : ℕ × ℕ) => x p.1 p.2)
        (by fun_prop)).map_eq)).exists_map_jointArray_eq
  obtain ⟨φ, hφ, hsplit⟩ := exists_measurePreserving_splitUniform
  let Y : (I × (ℕ × Bool → I)) × (Sym2 ℕ → I) → ℕ × ℕ → E := fun η p =>
    if p.1 = p.2 then F (η.1.1, η.1.2 (p.1, false), η.1.2 (p.1, false), η.1.2 (p.1, true))
    else F (η.1.1, η.1.2 (p.1, false), η.1.2 (p.2, false), η.2 s(p.1, p.2))
  have hY : Measurable Y := measurable_pi_iff.2 fun p => by
    simp only [Y]; split_ifs <;> fun_prop
  refine ⟨fun q => F (q.1, φ q.2 false, φ q.2 false, φ q.2 true),
    fun q => F (q.1, φ q.2.1 false, φ q.2.2.1 false, q.2.2.2), by fun_prop, by fun_prop, ?_⟩
  have h1 : MeasurePreserving
      (fun (z : NoiseIndex Bool (Sym2 ℕ) → I) i => z (diagonalNoiseIndex i))
      (noiseMeasure Bool (Sym2 ℕ)) (noiseMeasure Unit (Sym2 ℕ)) := by
    simpa only [noiseMeasure_def] using TauCeti.measurePreserving_infinitePi_comp_of_injective
      (fun _ => (volume : Measure I)) injective_diagonalNoiseIndex
  have h2 := map_global_vertex_cell_noiseMeasure (v := (Prod.swap : ℕ × Bool → Bool × ℕ))
    (c := (id : Sym2 ℕ → Sym2 ℕ)) Prod.swap_injective injective_id
  have h3 := (((MeasurePreserving.id (volume : Measure I)).prod hsplit).prod
    (MeasurePreserving.id (Measure.infinitePi fun _ : Sym2 ℕ => (volume : Measure I)))).map_eq
  refine ⟨hRm.aemeasurable, ?_, ?_⟩
  · exact (hY.comp (((measurable_id (α := I)).prodMap hsplit.measurable).prodMap
      (measurable_id (α := Sym2 ℕ → I)))).aemeasurable
  rw [← hFρ, ← h1.map_eq, Measure.map_map (measurable_jointArray F hF) h1.measurable]
  trans Measure.map Y (((volume : Measure I).prod
    (Measure.infinitePi fun _ : ℕ × Bool => (volume : Measure I))).prod
      (Measure.infinitePi fun _ : Sym2 ℕ => (volume : Measure I)))
  · rw [← h2, Measure.map_map hY (by fun_prop)]
    refine congrArg (Measure.map · _) (funext fun z => funext fun p => ?_)
    by_cases h : p.1 = p.2 <;> simp [Y, diagonalNoiseIndex, h]
  · rw [← h3, Measure.map_map hY (((measurable_id (α := I)).prodMap hsplit.measurable).prodMap
      (measurable_id (α := Sym2 ℕ → I)))]
    rfl

/-- **Aldous–Hoover representation of jointly exchangeable arrays.**  Let `R` be a random array with
values in a standard Borel space, indexed by pairs of elements of an infinite type `T`, whose law is
invariant under `R ↦ (R (e l) (e l'))_{l, l'}` for every permutation `e` of `T` which moves finitely
many indices.  Then `R` has the law of `g (w, u_l)` on the diagonal and
`f (w, u_l, u_{l'}, x_{l, l'})` off it, with measurable `g` and `f` and with `w`, `(u_l)`, `(x_c)`
independent and uniform.  The array need not be symmetric, and `f` need not be symmetric in `u_l`
and `u_{l'}`; the noise `x_{l, l'}` is the same for `(l, l')` and `(l', l)`. -/
theorem exists_aldousHoover_representation_jointly [IsProbabilityMeasure P]
    [StandardBorelSpace E] {T : Type*} [Infinite T] [DecidableEq T]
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
    (R := fun ω l l' => R ω (a l) (a l')) (by fun_prop) fun e => by
      obtain ⟨e', he'⟩ := TauCeti.exists_perm_apply_eq a.injective e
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
