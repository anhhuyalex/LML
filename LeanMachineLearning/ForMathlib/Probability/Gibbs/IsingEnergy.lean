/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.PiecewiseSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GriffithsInequalities
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Logic.Function.DependsOn
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The energy of the Ising model on a finite graph

The Ising model on a finite graph `G` with fields `h : V → ℝ` and couplings `J : Sym2 V → ℝ` has
the configurations `x : V → ℤˣ`, weighted by `exp (G.isingEnergy h J x)` with
`G.isingEnergy h J x = ∑ v, h v x v + ∑ e ∈ E(G), J e ∏_{v ∈ e} x v`
(Krzakala–Zdeborová, Section 4.2; there with the sign `-H`). Couplings on unordered pairs make
the energy well defined without a symmetry hypothesis.

## Main results

* `SimpleGraph.abs_integral_tilted_isingEnergy_le`: **Ginibre's comparison** for the Ising model:
  every correlation function is bounded in absolute value by the one of a ferromagnet with larger
  fields, larger couplings and more edges.
* `SimpleGraph.abs_integral_tilted_isingEnergy_cross_le`: Ginibre's inequality for two models;
* `SimpleGraph.integral_tilted_isingEnergy_mul_integral_le`: Griffiths' second inequality, and
  `SimpleGraph.integral_spin_mul_integral_spin_le` for two spins;
* `SimpleGraph.integral_tilted_isingEnergy_mul_le`: in a ferromagnet, the rest of the graph acts
  on a set of spins at most like raised boundary fields.
-/

@[expose] public section

open MeasureTheory Finset Real

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The energy of the Ising model on `G` with fields `h` and couplings `J`: the configuration `x`
has the weight `exp (G.isingEnergy h J x)`. -/
noncomputable def isingEnergy (h : V → ℝ) (J : Sym2 V → ℝ) (x : V → ℤˣ) : ℝ :=
  (∑ v, h v * (x v : ℝ)) + ∑ e ∈ G.edgeFinset, J e * (e.map fun v => (x v : ℝ)).mul

theorem isingEnergy_apply (h : V → ℝ) (J : Sym2 V → ℝ) (x : V → ℤˣ) :
    G.isingEnergy h J x = (∑ v, h v * (x v : ℝ)) +
      ∑ e ∈ G.edgeFinset, J e * (e.map fun v => (x v : ℝ)).mul := rfl

/-- The average of an observable in a finite Ising model is continuous in any continuous family of
fields and couplings. -/
theorem continuous_integral_tilted_isingEnergy {X : Type*} [TopologicalSpace X] {h : X → V → ℝ}
    {J : X → Sym2 V → ℝ} (hh : Continuous h) (hJ : Continuous J) (f : (V → ℤˣ) → ℝ) :
    Continuous fun t ↦ ∫ x, f x ∂Measure.count.tilted (G.isingEnergy (h t) (J t)) := by
  classical
  have hE (x : V → ℤˣ) : Continuous fun t ↦ exp (G.isingEnergy (h t) (J t) x) := by
    simp only [isingEnergy_apply]
    fun_prop
  simp only [integral_tilted, integral_count, smul_eq_mul]
  refine continuous_finsetSum _ fun x _ ↦
    ((hE x).div (continuous_finsetSum _ fun y _ ↦ hE y) fun t ↦ ?_).mul continuous_const
  exact (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty).ne'

/-- Equal graphs have the same energy, whatever the instances for the edges (they are arguments,
so that the lemma rewrites every instance). -/
theorem isingEnergy_congr {A B : SimpleGraph V} {_ : Fintype A.edgeSet} {_ : Fintype B.edgeSet}
    (hAB : A = B) (h : V → ℝ) (J : Sym2 V → ℝ) : A.isingEnergy h J = B.isingEnergy h J := by
  subst hAB
  congr
  exact Subsingleton.elim _ _

/-- The product of the spins at the two ends of an edge, as a character. -/
def edgeCharacter (e : Sym2 V) : (V → ℤˣ) →* ℤˣ :=
  e.lift ⟨fun a b => Pi.evalMonoidHom (fun _ => ℤˣ) a * Pi.evalMonoidHom (fun _ => ℤˣ) b,
    fun _ _ => mul_comm _ _⟩

omit [Fintype V] in
theorem intCast_edgeCharacter (e : Sym2 V) (x : V → ℤˣ) :
    ((edgeCharacter e x : ℤ) : ℝ) = (e.map fun v => (x v : ℝ)).mul := by
  induction e with
  | _ a b => simp [edgeCharacter]

/-- The Ising energy is a combination of characters of the group of configurations. -/
theorem isingEnergy_eq_sum_character [DecidableEq V] (h : V → ℝ) (J : Sym2 V → ℝ) :
    G.isingEnergy h J = fun x => ∑ c : V ⊕ Sym2 V,
      Sum.elim h (fun e => if e ∈ G.edgeFinset then J e else 0) c *
        ((Sum.elim (fun v => Pi.evalMonoidHom (fun _ => ℤˣ) v) edgeCharacter c x : ℤ) : ℝ) := by
  funext x
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, sum_ite_mem, univ_inter,
    intCast_edgeCharacter, Pi.evalMonoidHom_apply, isingEnergy_apply]

/-- **Ginibre's comparison inequality for the Ising model.** If `G' ≤ G`, `|h'| ≤ h` and
`|J'| ≤ J` on the edges of `G'`, with `J ≥ 0` on the edges of `G`, then every correlation function
of the model `(G', h', J')` is at most that of the ferromagnet `(G, h, J)` in absolute value. -/
theorem abs_integral_tilted_isingEnergy_le {G G' : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype G'.edgeSet] {h h' : V → ℝ} {J J' : Sym2 V → ℝ} (hG : G' ≤ G)
    (hh : ∀ v, |h' v| ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (hJ' : ∀ e ∈ G'.edgeSet, |J' e| ≤ J e) (ψ : (V → ℤˣ) →* ℤˣ) :
    |∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G'.isingEnergy h' J')| ≤
      ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) := by
  classical
  rw [isingEnergy_eq_sum_character G h J, isingEnergy_eq_sum_character G' h' J']
  refine abs_integral_tilted_character_le (measurable_of_finite _)
    (fun _ => measurable_of_finite _) fun c => ?_
  rcases c with v | e
  · exact hh v
  · simp only [Sum.elim_inr, mem_edgeFinset]
    split_ifs with h' h
    · exact hJ' e h'
    · exact absurd (edgeSet_mono hG h') h
    · simpa using hJ e ‹_›
    · simp

/-- **Ginibre's inequality for two Ising models** on the same graph. If `|h'| ≤ h` and `|J'| ≤ J`
on the edges, then `|⟨ψ⟩ ⟨φ⟩' + s ⟨φ⟩ ⟨ψ⟩'| ≤ ⟨ψ φ⟩ + s ⟨ψ φ⟩'` for `s = ±1`, where `⟨·⟩` has
the data `(h, J)` and `⟨·⟩'` the data `(h', J')`. -/
theorem abs_integral_tilted_isingEnergy_cross_le {h h' : V → ℝ} {J J' : Sym2 V → ℝ}
    (hh : ∀ v, |h' v| ≤ h v) (hJ : ∀ e ∈ G.edgeSet, |J' e| ≤ J e) (ψ φ : (V → ℤˣ) →* ℤˣ)
    {s : ℝ} (hs : |s| = 1) :
    |(∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J)) *
          (∫ x, ((φ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h' J')) +
        s * ((∫ x, ((φ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J)) *
          ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h' J'))| ≤
      (∫ x, (((ψ * φ) x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J)) +
        s * ∫ x, (((ψ * φ) x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h' J') := by
  classical
  rw [isingEnergy_eq_sum_character G h J, isingEnergy_eq_sum_character G h' J']
  refine abs_integral_tilted_character_cross_le (measurable_of_finite _) (measurable_of_finite _)
    (fun _ => measurable_of_finite _) (fun c => ?_) hs
  rcases c with v | e
  · exact hh v
  · simp only [Sum.elim_inr, mem_edgeFinset]
    split_ifs with he
    exacts [hJ e he, by simp]

/-- **A bond is at least as correlated as if it were alone**, in a ferromagnet with nonnegative
fields. -/
theorem tanh_le_integral_spin_mul_spin {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {a b : V} (hab : G.Adj a b) :
    tanh (J s(a, b)) ≤ ∫ x, ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ)
      ∂Measure.count.tilted (G.isingEnergy h J) := by
  classical
  rw [isingEnergy_eq_sum_character G h J]
  have hne : edgeCharacter s(a, b) ≠ 1 := fun he ↦ by
    have := DFunLike.congr_fun he (Pi.mulSingle a (-1) : V → ℤˣ)
    simp [edgeCharacter, Pi.mulSingle_eq_of_ne hab.ne'] at this
  have key := tanh_le_integral_tilted_character (μ := Measure.count)
    (χ := Sum.elim (fun v ↦ Pi.evalMonoidHom (fun _ ↦ ℤˣ) v) edgeCharacter)
    (K := Sum.elim h fun e ↦ if e ∈ G.edgeFinset then J e else 0)
    (fun _ ↦ measurable_of_finite _) (fun c ↦ ?_) (c := .inr s(a, b)) hne
  · simpa [edgeCharacter, hab] using key
  · rcases c with v | e
    · exact hh v
    · simp only [Sum.elim_inr, mem_edgeFinset]
      split_ifs with he
      exacts [hJ e he, le_rfl]

/-- **Griffiths' first inequality** for the Ising model: in a ferromagnet with nonnegative fields,
every correlation function is nonnegative. -/
theorem integral_tilted_isingEnergy_nonneg {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (ψ : (V → ℤˣ) →* ℤˣ) :
    0 ≤ ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) :=
  (abs_nonneg _).trans (G.abs_integral_tilted_isingEnergy_le (G' := G) (h' := h) (J' := J) le_rfl
    (fun v ↦ (abs_of_nonneg (hh v)).le) hJ (fun e he ↦ (abs_of_nonneg (hJ e he)).le) ψ)

/-- **Griffiths' second inequality** for the Ising model: in a ferromagnet with nonnegative fields,
spin products are positively correlated. -/
theorem integral_tilted_isingEnergy_mul_integral_le {h : V → ℝ} {J : Sym2 V → ℝ}
    (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (ψ φ : (V → ℤˣ) →* ℤˣ) :
    (∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J)) *
        ∫ x, ((φ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) ≤
      ∫ x, ((ψ x : ℤ) : ℝ) * ((φ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) := by
  classical
  rw [isingEnergy_eq_sum_character G h J]
  refine (integral_tilted_character_mul_le (measurable_of_finite _) (measurable_of_finite _)
    (fun _ => measurable_of_finite _) fun c => ?_).trans_eq (integral_congr_ae <| .of_forall
      fun x => by simp)
  rcases c with v | e
  · exact hh v
  · simp only [Sum.elim_inr, mem_edgeFinset]
    split_ifs with he
    exacts [hJ e he, le_rfl]

/-- Griffiths' second inequality for two spins: their covariance is nonnegative. -/
theorem integral_spin_mul_integral_spin_le {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (a b : V) :
    (∫ x, ((x a : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J)) *
        ∫ x, ((x b : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) ≤
      ∫ x, ((x a : ℤˣ) : ℝ) * ((x b : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) :=
  G.integral_tilted_isingEnergy_mul_integral_le hh hJ (Pi.evalMonoidHom (fun _ => ℤˣ) a)
    (Pi.evalMonoidHom (fun _ => ℤˣ) b)

/-- With one coupling `J` on all edges, the energy is linear in `J`. -/
theorem isingEnergy_const (h : V → ℝ) (J : ℝ) (x : V → ℤˣ) :
    G.isingEnergy h (fun _ => J) x =
      G.isingEnergy h (fun _ => 0) x + J * ∑ e ∈ G.edgeFinset, (e.map fun v => (x v : ℝ)).mul := by
  simp only [isingEnergy_apply, zero_mul, sum_const_zero, add_zero, mul_sum]

/-- Adding the edge `s(a, b)` adds the energy `J x a x b`. -/
theorem isingEnergy_sup_edge {a b : V} (hab : a ≠ b) (hne : ¬G.Adj a b) (h : V → ℝ)
    (J : Sym2 V → ℝ) (x : V → ℤˣ) [Fintype (G ⊔ fromEdgeSet {s(a, b)}).edgeSet] :
    (G ⊔ fromEdgeSet {s(a, b)}).isingEnergy h J x =
      G.isingEnergy h J x + J s(a, b) * ((x a : ℝ) * (x b : ℝ)) := by
  classical
  have hE : (G ⊔ fromEdgeSet {s(a, b)}).edgeFinset = insert s(a, b) G.edgeFinset := by
    rw [← coe_inj, coe_edgeFinset, coe_insert, coe_edgeFinset]
    refine (edgeSet_sup _ _).trans ((Set.union_comm _ _).trans
      (congrArg (· ∪ G.edgeSet) (?_ : _ = {s(a, b)})))
    simpa using hab
  simp only [isingEnergy_apply, hE, sum_insert (show s(a, b) ∉ G.edgeFinset by simpa using hne),
    Sym2.map_mk, Sym2.mul_mk]
  ring

/-- Relabelling the vertices does not change the energy. -/
theorem isingEnergy_comap {W : Type*} [Fintype W] (τ : W ≃ V) (h : V → ℝ) (J : Sym2 V → ℝ)
    (x : V → ℤˣ) [Fintype (G.comap τ).edgeSet] :
    (G.comap τ).isingEnergy (h ∘ τ) (J ∘ Sym2.map τ) (x ∘ τ) = G.isingEnergy h J x := by
  classical
  simp only [isingEnergy_apply]
  congr 1
  · exact Equiv.sum_comp τ fun v => h v * (x v : ℝ)
  · refine sum_nbij' (Sym2.map τ) (Sym2.map τ.symm) (fun e he => ?_) (fun e he => ?_)
      (fun e _ => ?_) (fun e _ => ?_) fun e _ => ?_
    · induction e with | _ a b => simpa using he
    · induction e with | _ a b => simpa using he
    · induction e with | _ a b => simp
    · induction e with | _ a b => simp
    · induction e with | _ a b => simp

/-- **A Gibbs average is measurable in the random fields.** -/
theorem measurable_integral_tilted_isingEnergy {Ω : Type*} [MeasurableSpace Ω] {h : Ω → V → ℝ}
    (hh : ∀ v, Measurable fun ω => h ω v) (J : Sym2 V → ℝ) (g : (V → ℤˣ) → ℝ) :
    Measurable fun ω => ∫ x, g x ∂Measure.count.tilted (G.isingEnergy (h ω) J) :=
  measurable_integral_count_tilted _ (fun x => by simp only [isingEnergy_apply]; fun_prop) g

/-- The edges of a graph lie inside `S`, or join `S` to its complement, or lie outside `S`. -/
private theorem sum_edgeFinset_eq_inside_add_crossing_add_outside {M : Type*} [AddCommMonoid M]
    [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (f : Sym2 V → M) :
    ∑ e ∈ G.edgeFinset, f e = ∑ e ∈ G.edgeFinset with e ∈ S.sym2, f e +
      (∑ i ∈ S, ∑ k ∈ G.neighborFinset i with k ∉ S, f s(i, k)) +
      ∑ e ∈ G.edgeFinset with ∀ a ∈ e, a ∉ S, f e := by
  set C := (S.sigma fun i => {k ∈ G.neighborFinset i | k ∉ S}).image fun p => s(p.1, p.2)
    with hC
  have hcross : ∑ i ∈ S, ∑ k ∈ G.neighborFinset i with k ∉ S, f s(i, k) = ∑ e ∈ C, f e := by
    rw [hC, sum_image, sum_sigma]
    rintro ⟨i, k⟩ hp ⟨i', k'⟩ hp' h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter] at hp hp'
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp.1 hp'.2.2
  have hsplit : G.edgeFinset = {e ∈ G.edgeFinset | e ∈ S.sym2} ∪ C ∪
      {e ∈ G.edgeFinset | ∀ a ∈ e, a ∉ S} := by
    ext e
    induction e with
    | _ a b =>
      simp only [hC, mem_union, mem_filter, mem_image, mem_sigma, mem_neighborFinset,
        mk_mem_sym2_iff, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
        Sigma.exists]
      constructor
      · intro hab
        by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
        · exact .inl (.inl ⟨hab, ha, hb⟩)
        · exact .inl (.inr ⟨a, b, ⟨ha, hab, hb⟩, rfl⟩)
        · exact .inl (.inr ⟨b, a, ⟨hb, hab.symm, ha⟩, Sym2.eq_swap⟩)
        · exact .inr ⟨hab, ha, hb⟩
      · rintro ((⟨hab, -⟩ | ⟨i, k, ⟨-, hik, -⟩, h⟩) | ⟨hab, -⟩)
        · exact hab
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hik, hik.symm]
        · exact hab
  rw [hcross]
  conv_lhs => rw [hsplit]
  rw [sum_union, sum_union]
  · refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨⟨i, k⟩, hp, rfl⟩ := mem_image.1 he'
    simp only [mem_filter, mk_mem_sym2_iff] at he
    exact (mem_filter.1 (mem_sigma.1 hp).2).2 he.2.2
  · refine Finset.disjoint_left.2 fun e he he' => ?_
    rcases mem_union.1 he with he | he
    · induction e with
      | _ a b =>
        exact (mem_filter.1 he').2 a (Sym2.mem_mk_left a b)
          (mk_mem_sym2_iff.1 (mem_filter.1 he).2).1
    · obtain ⟨⟨i, k⟩, hp, rfl⟩ := mem_image.1 he
      exact (mem_filter.1 he').2 i (Sym2.mem_mk_left i k) (mem_sigma.1 hp).1

/-- The energy seen from the spins in `S`: the energy of the edges inside `S`, with fields which
collect the couplings to the spins outside `S`, plus the energy of the rest of the graph. -/
private theorem isingEnergy_eq_inside_add_outside [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (h : V → ℝ) (J : Sym2 V → ℝ) (x : V → ℤˣ) :
    G.isingEnergy h J x = G.isingEnergy
        (fun i => if i ∈ S then
          h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (x k : ℝ) else 0)
        (fun e => if e ∈ S.sym2 then J e else 0) x +
      ((∑ i ∈ Sᶜ, h i * (x i : ℝ)) +
        ∑ e ∈ G.edgeFinset with ∀ a ∈ e, a ∉ S, J e * (e.map fun v => (x v : ℝ)).mul) := by
  have hfield : ∑ i, h i * (x i : ℝ) =
      ∑ i ∈ S, h i * (x i : ℝ) + ∑ i ∈ Sᶜ, h i * (x i : ℝ) := (sum_add_sum_compl S _).symm
  have hin : ∑ i, (if i ∈ S then
          h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (x k : ℝ) else 0) * (x i : ℝ) =
      ∑ i ∈ S, h i * (x i : ℝ) +
        ∑ i ∈ S, ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * ((x i : ℝ) * (x k : ℝ)) := by
    simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, add_mul, sum_add_distrib, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hedge : ∑ e ∈ G.edgeFinset, (if e ∈ S.sym2 then J e else 0) *
        (e.map fun v => (x v : ℝ)).mul =
      ∑ e ∈ G.edgeFinset with e ∈ S.sym2, J e * (e.map fun v => (x v : ℝ)).mul := by
    rw [sum_filter]
    exact sum_congr rfl fun e _ => by simp only [ite_mul, zero_mul]
  simp only [isingEnergy_apply]
  rw [hedge, hin, hfield, G.sum_edgeFinset_eq_inside_add_crossing_add_outside S]
  simp only [Sym2.map_mk, Sym2.mul_mk]
  ring

/-- In a ferromagnet, whatever the spins `z` outside `S`, the fields they create are dominated by
the plus boundary condition, so that the correlations inside `S` are too. The bound is stated for
the unnormalized sums. -/
private theorem sum_sub_mul_exp_isingEnergy_boundary_nonpos [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (ψ : (V → ℤˣ) →* ℤˣ) (z : V → ℤˣ) :
    ∑ x, (((ψ x : ℤ) : ℝ) - ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy
        (fun i => if i ∈ S then h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) else 0)
        (fun e => if e ∈ S.sym2 then J e else 0))) * exp (G.isingEnergy
        (fun i => if i ∈ S then
          h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (z k : ℝ) else 0)
        (fun e => if e ∈ S.sym2 then J e else 0) x) ≤ 0 := by
  set M := ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy
    (fun i => if i ∈ S then h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) else 0)
    (fun e => if e ∈ S.sym2 then J e else 0))
  set E := G.isingEnergy (fun i => if i ∈ S then
    h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (z k : ℝ) else 0)
    (fun e => if e ∈ S.sym2 then J e else 0)
  suffices hle : ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted E ≤ M by
    have h' := mul_le_mul_of_nonneg_left hle (sum_nonneg (s := univ) fun x _ => (exp_pos (E x)).le)
    rw [mul_integral_count_tilted, sum_mul] at h'
    simpa only [sub_mul, sum_sub_distrib, sub_nonpos, mul_comm (((ψ _ : ℤˣ) : ℤ) : ℝ),
      mul_comm M] using h'
  refine (le_abs_self _).trans (abs_integral_tilted_isingEnergy_le le_rfl (fun i => ?_)
    (fun e he => ?_) (fun e he => ?_) ψ)
  · split_ifs with hi
    · refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg (hh i)).le
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)))
      have hadj : G.Adj i k := (mem_neighborFinset ..).1 (mem_filter.1 hk).1
      rcases Int.units_eq_one_or (z k) with h1 | h1 <;>
        simp [h1, abs_of_nonneg (hJ s(i, k) hadj)]
    · simp
  · split_ifs
    exacts [hJ e he, le_rfl]
  · split_ifs
    exacts [(abs_of_nonneg (hJ e he)).le, abs_zero.le]

/-- An energy with fields and couplings inside `S` only does not depend on the spins outside. -/
private theorem isingEnergy_congr_of_forall_mem (S : Finset V) {h : V → ℝ}
    {J : Sym2 V → ℝ} (hh : ∀ i ∉ S, h i = 0) (hJ : ∀ e ∉ S.sym2, J e = 0) {x y : V → ℤˣ}
    (hxy : ∀ i ∈ S, x i = y i) : G.isingEnergy h J x = G.isingEnergy h J y := by
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun e _ => ?_)
  · by_cases hi : i ∈ S
    · rw [hxy i hi]
    · rw [hh i hi, zero_mul, zero_mul]
  · by_cases he : e ∈ S.sym2
    · have : e.map (fun v => (x v : ℝ)) = e.map fun v => (y v : ℝ) :=
        Sym2.map_congr rfl fun a ha => by rw [hxy a (mem_sym2_iff.1 he a ha)]
      rw [this]
    · rw [hJ e he, zero_mul, zero_mul]

/-- **Boundary fields bound the influence of the rest of the graph.** In a ferromagnet, let `ψ` be
a correlation function of the spins in `S`, and `φ ≥ 0` a function of the spins outside `S`. Then
`⟨ψ φ⟩ ≤ ⟨ψ⟩_S⁺ ⟨φ⟩`, where `⟨·⟩_S⁺` is the ferromagnet with the edges inside `S` only, whose
fields are increased by the couplings of the edges leaving `S`. -/
theorem integral_tilted_isingEnergy_mul_le [DecidableEq V] [DecidableRel G.Adj] (S : Finset V)
    {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {ψ : (V → ℤˣ) →* ℤˣ} (hψ : DependsOn ψ S) {φ : (V → ℤˣ) → ℝ} (hφ : DependsOn φ (↑S)ᶜ)
    (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, ((ψ x : ℤ) : ℝ) * φ x ∂Measure.count.tilted (G.isingEnergy h J) ≤
      (∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy
          (fun i => if i ∈ S then h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) else 0)
          (fun e => if e ∈ S.sym2 then J e else 0))) *
        ∫ x, φ x ∂Measure.count.tilted (G.isingEnergy h J) := by
  set JS : Sym2 V → ℝ := fun e => if e ∈ S.sym2 then J e else 0 with hJS
  set hb : V → ℝ := fun i =>
    if i ∈ S then h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) else 0 with hhb
  set M := ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy hb JS) with hM
  -- the fields felt inside `S` when the outer spins are those of `x`, and the rest of the energy
  set hz : (V → ℤˣ) → V → ℝ := fun x i =>
    if i ∈ S then h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (x k : ℝ) else 0
    with hhz
  set R : (V → ℤˣ) → ℝ := fun x => (∑ i ∈ Sᶜ, h i * (x i : ℝ)) +
    ∑ e ∈ G.edgeFinset with ∀ a ∈ e, a ∉ S, J e * (e.map fun v => (x v : ℝ)).mul with hR
  have hE : ∀ x, G.isingEnergy h J x = G.isingEnergy (hz x) JS x + R x := fun x =>
    G.isingEnergy_eq_inside_add_outside S h J x
  have hhz' : ∀ x y : V → ℤˣ, (∀ i ∉ S, x i = y i) → hz x = hz y := fun x y hxy => by
    funext i
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    exact congrArg (h i + ·) (sum_congr rfl fun k hk => by rw [hxy k (mem_filter.1 hk).2])
  have hRdep : ∀ x y : V → ℤˣ, (∀ i ∉ S, x i = y i) → R x = R y := fun x y hxy => by
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => by rw [hxy i (mem_compl.1 hi)])
      (sum_congr rfl fun e he => ?_)
    have : e.map (fun v => (x v : ℝ)) = e.map fun v => (y v : ℝ) :=
      Sym2.map_congr rfl fun a ha => by rw [hxy a ((mem_filter.1 he).2 a ha)]
    rw [this]
  have hin (z x y : V → ℤˣ) (hxy : ∀ i ∈ S, x i = y i) :
      G.isingEnergy (hz z) JS x = G.isingEnergy (hz z) JS y :=
    G.isingEnergy_congr_of_forall_mem S (fun i hi => ite_eq_right hi) (fun e he => ite_eq_right he)
      hxy
  -- the inner model is dominated by the one with plus boundary conditions
  have hinner (z : V → ℤˣ) :
      ∑ x, (((ψ x : ℤ) : ℝ) - M) * exp (G.isingEnergy (hz z) JS x) ≤ 0 :=
    G.sum_sub_mul_exp_isingEnergy_boundary_nonpos S hh hJ ψ z
  -- exchange the outer spins of two independent configurations
  have hsum : ∑ x, (((ψ x : ℤ) : ℝ) - M) * φ x * exp (G.isingEnergy h J x) ≤ 0 := by
    set F : (V → ℤˣ) → ℝ := fun x =>
      (((ψ x : ℤ) : ℝ) - M) * φ x * exp (G.isingEnergy h J x) with hF
    have h2 : ∀ x z, F (S.piecewise x z) = φ z * exp (R z) *
        ((((ψ x : ℤ) : ℝ) - M) * exp (G.isingEnergy (hz z) JS x)) := fun x z => by
      have hout : ∀ i ∉ S, S.piecewise x z i = z i := fun i hi => S.piecewise_eq_of_notMem _ _ hi
      have hins : ∀ i ∈ S, S.piecewise x z i = x i := fun i hi => S.piecewise_eq_of_mem _ _ hi
      simp only [hF]
      rw [hψ fun i hi => hins i hi, hφ fun i hi => hout i (by simpa using hi), hE]
      simp only [hhz' _ _ hout, hRdep _ _ hout, hin z _ _ hins, exp_add]
      ring
    refine sum_nonpos_of_forall_sum_piecewise_nonpos S F fun z => ?_
    simp only [h2 _ z, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ0 z) (exp_pos _).le) (hinner z)
  refine le_of_mul_le_mul_left (sub_nonpos.1 (le_of_eq_of_le ?_ hsum))
    (sum_pos (fun x _ => exp_pos (G.isingEnergy h J x)) univ_nonempty)
  rw [mul_left_comm]
  simp only [mul_integral_count_tilted, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- If the fields vanish outside `S` and only the couplings of the edges inside `S` are kept,
the energy is that of the induced graph. -/
theorem isingEnergy_eq_induce [DecidableEq V] [DecidableRel G.Adj] (S : Finset V)
    {h : V → ℝ} (J : Sym2 V → ℝ) (hh : ∀ v ∉ S, h v = 0) (x : V → ℤˣ) :
    G.isingEnergy h (fun e => if e ∈ S.sym2 then J e else 0) x =
      (G.induce (S : Set V)).isingEnergy (fun i => h i) (fun e => J (e.map Subtype.val))
        (fun i => x i) := by
  rw [isingEnergy_apply, isingEnergy_apply]
  congr 1
  · refine (sum_subset (subset_univ S) fun v _ hv => by rw [hh v hv, zero_mul]).symm.trans ?_
    exact (sum_coe_sort S fun i => h i * (x i : ℝ)).symm
  · have hS := map_edgeFinset_induce (G := G) (s := (S : Set V))
    rw [toFinset_coe] at hS
    simp only [ite_mul, zero_mul, sum_ite_mem]
    refine (sum_congr (by convert hS.symm) fun _ _ => rfl).trans ((sum_map _ _ _).trans ?_)
    refine sum_congr (by congr!) fun e _ => ?_
    rw [Function.Embedding.sym2Map_apply, Sym2.map_map]
    rfl

/-- **Restricting to the spins of `S`.** If the fields vanish outside `S` and only the couplings
of the edges inside `S` are kept, the spins in `S` form the Ising model on the induced graph. -/
theorem integral_tilted_isingEnergy_induce [DecidableEq V] [DecidableRel G.Adj] (S : Finset V)
    {h : V → ℝ} (J : Sym2 V → ℝ) (hh : ∀ v ∉ S, h v = 0) (f : (↥(S : Set V) → ℤˣ) → ℝ) :
    ∫ x, f (fun i => x i) ∂Measure.count.tilted
        (G.isingEnergy h (fun e => if e ∈ S.sym2 then J e else 0)) =
      ∫ y, f y ∂Measure.count.tilted ((G.induce (S : Set V)).isingEnergy (fun i => h i)
        (fun e => J (e.map Subtype.val))) := by
  have hE := G.isingEnergy_eq_induce S J hh
  have hsplit : ∀ p : ({v // v ∈ S} → ℤˣ) × ({v // v ∉ S} → ℤˣ),
      (fun i : (S : Set V) => (Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) fun _ => ℤˣ).symm p i) =
        p.1 := fun p => funext fun i => dite_eq_left i.property
  rw [integral_count_tilted_equiv
    (Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) fun _ => ℤˣ).symm]
  simp only [hE, hsplit]
  exact integral_count_tilted_prod_fst _ f

/-- The energy is invariant under isomorphisms of graphs. -/
theorem isingEnergy_iso {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (φ : H ≃g G) (h : V → ℝ) (J : Sym2 V → ℝ) (x : V → ℤˣ) :
    G.isingEnergy h J x =
      H.isingEnergy (fun w => h (φ w)) (fun e => J (e.map φ)) (fun w => x (φ w)) := by
  rw [isingEnergy_apply, isingEnergy_apply]
  congr 1
  · exact (Equiv.sum_comp φ.toEquiv fun v => h v * (x v : ℝ)).symm
  refine (sum_bij (fun e _ => e.map φ) (fun e he => ?_)
    (fun _ _ _ _ he => Sym2.map.injective φ.injective he) (fun e he => ?_) fun e _ => ?_).symm
  · rw [mem_edgeFinset] at he ⊢
    exact φ.map_mem_edgeSet_iff.2 he
  · have hmap : (e.map φ.symm).map φ = e := by
      rw [Sym2.map_map]
      simp
    refine ⟨e.map φ.symm, mem_edgeFinset.2 (φ.map_mem_edgeSet_iff.1 ?_), hmap⟩
    rw [hmap]
    exact mem_edgeFinset.1 he
  · rw [Sym2.map_map]
    rfl

/-- **The partition function is invariant under isomorphisms of graphs.** -/
theorem integral_exp_isingEnergy_iso {W : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype H.edgeSet] (φ : H ≃g G) (h : V → ℝ) (J : Sym2 V → ℝ) :
    ∫ x, exp (G.isingEnergy h J x) ∂Measure.count =
      ∫ y, exp (H.isingEnergy (fun w => h (φ w)) (fun e => J (e.map φ)) y) ∂Measure.count := by
  classical
  rw [integral_count, integral_count]
  refine (Fintype.sum_equiv (φ.toEquiv.arrowCongr (Equiv.refl ℤˣ)) _ _ fun y => ?_).symm
  have hy : (fun w => (φ.toEquiv.arrowCongr (Equiv.refl ℤˣ)) y (φ w)) = y :=
    funext fun w => congrArg y (φ.symm_apply_apply w)
  rw [G.isingEnergy_iso φ, hy]

/-- **Relabelling the sites along an isomorphism of graphs** relabels the Gibbs averages. -/
theorem integral_tilted_isingEnergy_iso {W E : Type*} [Fintype W] {H : SimpleGraph W}
    [Fintype H.edgeSet] [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : H ≃g G) (h : V → ℝ)
    (J : Sym2 V → ℝ) (f : (V → ℤˣ) → E) :
    ∫ x, f x ∂Measure.count.tilted (G.isingEnergy h J) =
      ∫ y, f (fun v => y (φ.symm v)) ∂Measure.count.tilted
        (H.isingEnergy (fun w => h (φ w)) fun e => J (e.map φ)) := by
  classical
  rw [integral_count_tilted_equiv (φ.toEquiv.arrowCongr (Equiv.refl ℤˣ)) (G.isingEnergy h J) f]
  have hE : ∀ y : W → ℤˣ, G.isingEnergy h J (φ.toEquiv.arrowCongr (Equiv.refl ℤˣ) y) =
      H.isingEnergy (fun w => h (φ w)) (fun e => J (e.map φ)) y := fun y => by
    rw [G.isingEnergy_iso φ]
    congr
    funext w
    exact congrArg y (φ.symm_apply_apply w)
  simp only [hE]
  rfl

/-- **Boundary conditions are boundary fields.** Fixing the spins outside `S` to `z` gives, up to
a constant factor, the Ising model on the graph induced on `S`, whose field at `i` is increased by
`∑ J s(i, k) z k` over the neighbours `k` of `i` outside `S`. -/
theorem exists_sum_piFinset_exp_isingEnergy_eq [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) (h : V → ℝ) (J : Sym2 V → ℝ) (z : V → ℤˣ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (↥(S : Set V) → ℤˣ) → ℝ,
      ∑ x ∈ Fintype.piFinset (fun i => if i ∈ S then univ else {z i}),
          f (fun i => x i) * exp (G.isingEnergy h J x) =
        C * ∑ y, f y * exp ((G.induce (S : Set V)).isingEnergy
          (fun i => h i + ∑ k ∈ G.neighborFinset i.val with k ∉ S, J s(i.val, k) * (z k : ℝ))
          (fun e => J (e.map Subtype.val)) y) := by
  set hz : V → ℝ := fun i => if i ∈ S then
    h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (z k : ℝ) else 0 with hhz
  set R := (∑ i ∈ Sᶜ, h i * (z i : ℝ)) +
    ∑ e ∈ G.edgeFinset with ∀ a ∈ e, a ∉ S, J e * (e.map fun v => (z v : ℝ)).mul with hR
  refine ⟨exp R, exp_pos _, fun f => ?_⟩
  set X : (↥(S : Set V) → ℤˣ) → V → ℤˣ :=
    fun y i => if hi : i ∈ S then y ⟨i, hi⟩ else z i with hX
  have hXin (y) (i : ↥(S : Set V)) : X y i = y i := dite_eq_left i.property
  have hXout (y) (i : V) (hi : i ∉ S) : X y i = z i := dite_eq_right hi
  have henergy (y : ↥(S : Set V) → ℤˣ) : G.isingEnergy h J (X y) =
      (G.induce (S : Set V)).isingEnergy (fun i => hz i)
        (fun e => J (e.map Subtype.val)) y + R := by
    have h1 : (fun i => if i ∈ S then
        h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) * (X y k : ℝ) else 0) = hz := by
      funext i
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      exact congrArg (h i + ·) (sum_congr rfl fun k hk => by rw [hXout y k (mem_filter.1 hk).2])
    have h2 : G.isingEnergy hz (fun e => if e ∈ S.sym2 then J e else 0) (X y) =
        (G.induce (S : Set V)).isingEnergy (fun i => hz i)
          (fun e => J (e.map Subtype.val)) y := by
      have := G.isingEnergy_eq_induce S J (h := hz) (fun v hv => ite_eq_right hv) (X y)
      simpa only [hXin] using this
    rw [G.isingEnergy_eq_inside_add_outside S h J (X y), h1, h2, hR]
    refine congrArg _ (congrArg₂ (· + ·) (sum_congr rfl fun i hi => by
      rw [hXout y i (mem_compl.1 hi)]) (sum_congr rfl fun e he => ?_))
    rw [show e.map (fun v => (X y v : ℝ)) = e.map fun v => (z v : ℝ) from
      Sym2.map_congr rfl fun a ha => by rw [hXout y a ((mem_filter.1 he).2 a ha)]]
  rw [mul_sum]
  refine (sum_bij (fun y _ => X y) (fun y _ => Fintype.mem_piFinset.2 fun i => ?_)
    (fun y _ y' _ he => funext fun i => ?_) (fun x hx => ?_) fun y _ => ?_).symm
  · split_ifs with hi
    exacts [mem_univ _, mem_singleton.2 (hXout y i hi)]
  · simpa only [hXin] using congrFun he i
  · refine ⟨fun i => x i, mem_univ _, funext fun i => ?_⟩
    by_cases hi : i ∈ S
    · exact dite_eq_left hi
    have := Fintype.mem_piFinset.1 hx i
    rw [ite_eq_right hi, mem_singleton] at this
    exact (hXout (fun i => x i) i hi).trans this.symm
  · have hS : (fun i : (S : Set V) => hz i) = fun i : (S : Set V) =>
        h i + ∑ k ∈ G.neighborFinset i.val with k ∉ S, J s(i.val, k) * (z k : ℝ) :=
      funext fun i => ite_eq_left i.property
    simp only [hXin, henergy, hS, exp_add]
    ring

/-- **Two graphs that agree on a part** give the same averages there. Let `e` embed `V` into `W` so
that `G` and `H` agree on `S`, and let fields and couplings agree there. Then the model on `G` with
its fields and couplings kept inside `S` only is the model on the subgraph of `H` induced on the
image of `S`. -/
theorem integral_tilted_isingEnergy_indicator_eq_comap {W : Type*}
    (S : Finset V) (H : SimpleGraph W) (e : V ↪ W)
    (hadj : ∀ v ∈ S, ∀ w ∈ S, (H.Adj (e v) (e w) ↔ G.Adj v w)) {T : Finset W}
    (hT : S.map e = T) [Fintype (H.comap (Subtype.val : T → W)).edgeSet]
    {h : V → ℝ} {J : Sym2 V → ℝ} {h' : W → ℝ} {J' : Sym2 W → ℝ} (hh : ∀ v ∈ S, h' (e v) = h v)
    (hJ : ∀ f ∈ S.sym2, J' (f.map e) = J f) (g : (V → ℤˣ) → ℝ) (f : (T → ℤˣ) → ℝ)
    (hgf : ∀ (x : V → ℤˣ) (y : T → ℤˣ), (∀ v ∈ S, ∀ hv : e v ∈ T, y ⟨e v, hv⟩ = x v) →
      g x = f y) :
    ∫ x, g x ∂Measure.count.tilted
        (G.isingEnergy (Set.indicator S h) (Set.indicator (SetLike.coe S.sym2) J)) =
      ∫ y, f y ∂Measure.count.tilted ((H.comap (Subtype.val : T → W)).isingEnergy
        (fun w ↦ h' w) fun a ↦ J' (a.map Subtype.val)) := by
  classical
  subst hT
  have hmem : ∀ v : (S : Set V), e v ∈ S.map e := fun v ↦ mem_map_of_mem e v.property
  let φ : G.induce (S : Set V) ≃g H.comap (Subtype.val : ↥(S.map e) → W) :=
    { toEquiv := Equiv.ofBijective (fun v ↦ ⟨e v, hmem v⟩)
        ⟨fun v w h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
          obtain ⟨v, hv, rfl⟩ := mem_map.1 hy
          exact ⟨⟨v, hv⟩, rfl⟩⟩
      map_rel_iff' := fun {v w} ↦ hadj v v.property w w.property }
  have hJS : Set.indicator (SetLike.coe S.sym2) J = fun a ↦ if a ∈ S.sym2 then J a else 0 := by
    funext a
    simp only [Set.indicator_apply, mem_coe]
  have hg : g = fun x ↦ f (fun w ↦ x (φ.symm w).val) := funext fun x ↦ hgf x _ fun v hv _ ↦
    congrArg (fun u : (S : Set V) ↦ x u.val) (φ.symm_apply_apply ⟨v, hv⟩)
  rw [hg, hJS, G.integral_tilted_isingEnergy_induce S J
    (fun v hv ↦ Set.indicator_of_notMem (mt mem_coe.1 hv) _) (fun y ↦ f fun w ↦ y (φ.symm w)),
    (G.induce (S : Set V)).integral_tilted_isingEnergy_iso φ.symm]
  have hfield : (fun w ↦ (fun i : (S : Set V) ↦ Set.indicator (S : Set V) h i) (φ.symm w)) =
      fun w : ↥(S.map e) ↦ h' w := by
    funext w
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [φ.symm_apply_apply]
    dsimp only
    rw [Set.indicator_of_mem (mem_coe.2 v.property)]
    exact (hh v v.property).symm
  have hcoup : (fun a : Sym2 ↥(S.map e) ↦ J ((a.map φ.symm).map Subtype.val)) =
      fun a ↦ J' (a.map Subtype.val) := by
    funext a
    induction a using Sym2.ind with
    | _ x y =>
      obtain ⟨v, rfl⟩ := φ.surjective x
      obtain ⟨w, rfl⟩ := φ.surjective y
      simp only [Sym2.map_mk, φ.symm_apply_apply]
      exact (hJ s(v.val, w.val) (mk_mem_sym2_iff.2 ⟨v.property, w.property⟩)).symm
  rw [hfield, hcoup]
  refine integral_congr_ae (.of_forall fun y ↦ congrArg f (funext fun w ↦ ?_))
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact congrArg (fun u ↦ y (φ u)) (φ.symm_apply_apply v)

section Separated

variable [DecidableEq V] [DecidableRel G.Adj] {h : V → ℝ} {J : Sym2 V → ℝ}

/- The couplings inside `S`, and the fields of the model on `S` with plus boundary condition. -/
local notation "J[" S "]" => (Set.indicator (SetLike.coe (Finset.sym2 S)) J)
local notation "h[" S "]" =>
  (Set.indicator (SetLike.coe S) fun i ↦ h i + ∑ k ∈ neighborFinset G i with k ∉ S, J s(i, k))

omit [Fintype G.edgeSet] in
/-- The boundary fields of the plus model are nonnegative in a ferromagnet. -/
private lemma plusFields_nonneg (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (S : Finset V) (v : V) : 0 ≤ h[S] v :=
  Set.indicator_nonneg (fun i _ ↦ add_nonneg (hh i) (sum_nonneg fun k hk ↦
    hJ _ ((G.mem_neighborFinset i k).1 (mem_filter.1 hk).1))) v

omit [Fintype V] [DecidableEq V] [Fintype G.edgeSet] [DecidableRel G.Adj] in
/-- The couplings inside `S` are nonnegative in a ferromagnet. -/
private lemma inside_nonneg (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (S : Finset V) :
    ∀ e ∈ G.edgeSet, 0 ≤ J[S] e := fun e he ↦ Set.indicator_apply_nonneg fun _ ↦ hJ e he

omit [Fintype G.edgeSet] in
/-- If no edge leaves `T` inside `S`, the plus model of `T` inside the plus model of `S` is the plus
model of `T`. -/
private lemma plus_plus_eq_of_separated {S T : Finset V} (hT : T ⊆ S)
    (hTsep : ∀ v ∈ T, ∀ w ∈ S, G.Adj v w → w ∈ T) :
    (fun i ↦ if i ∈ T then h[S] i + ∑ k ∈ G.neighborFinset i with k ∉ T, J[S] s(i, k) else 0) =
        h[T] ∧ (fun e ↦ if e ∈ T.sym2 then J[S] e else 0) = J[T] := by
  constructor
  · funext i
    by_cases hi : i ∈ T
    swap
    · rw [ite_eq_right hi, Set.indicator_of_notMem (mt mem_coe.1 hi)]
    have h0 : ∑ k ∈ G.neighborFinset i with k ∉ T, J[S] s(i, k) = 0 := by
      refine sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
      obtain ⟨hk, hkT⟩ := mem_filter.1 hk
      exact hkT (hTsep i hi k (mem_sym2_iff.1 (mem_coe.1 h) k (Sym2.mem_mk_right _ _))
        ((G.mem_neighborFinset _ _).1 hk))
    rw [ite_eq_left hi, h0, add_zero, Set.indicator_of_mem (mem_coe.2 (hT hi)),
      Set.indicator_of_mem (mem_coe.2 hi)]
    refine congrArg _ (sum_congr (filter_congr fun k hk ↦ ?_) fun _ _ ↦ rfl)
    exact ⟨fun h hkT ↦ h (hT hkT), fun h hkS ↦
      h (hTsep i hi k hkS ((G.mem_neighborFinset _ _).1 hk))⟩
  · funext f
    by_cases hf : f ∈ T.sym2
    · rw [ite_eq_left hf, Set.indicator_of_mem (mem_coe.2 (sym2_mono hT hf)),
        Set.indicator_of_mem (mem_coe.2 hf)]
    · rw [ite_eq_right hf, Set.indicator_of_notMem (mt mem_coe.1 hf)]

/-- The inequality of `integral_tilted_isingEnergy_mul_le` inside the plus model of `S`, for a part
`T` that no edge leaves inside `S`. -/
private lemma integral_plus_mul_le_of_separated (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) {S T : Finset V} (hT : T ⊆ S)
    (hTsep : ∀ v ∈ T, ∀ w ∈ S, G.Adj v w → w ∈ T) {ψ : (V → ℤˣ) →* ℤˣ} (hψ : DependsOn ψ T)
    {φ : (V → ℤˣ) → ℝ} (hφ : DependsOn φ (↑T)ᶜ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, ((ψ x : ℤ) : ℝ) * φ x ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) ≤
      (∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[T] J[T])) *
        ∫ x, φ x ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) := by
  have := G.integral_tilted_isingEnergy_mul_le T (G.plusFields_nonneg hh hJ S)
    (G.inside_nonneg hJ S) hψ hφ hφ0
  rwa [(G.plus_plus_eq_of_separated hT hTsep).1, (G.plus_plus_eq_of_separated hT hTsep).2] at this

/-- **Correlations in the plus model increase with the region**, for a part that no edge leaves
inside the larger region. -/
private lemma integral_plus_le_of_separated (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {S T : Finset V} (hT : T ⊆ S) (hTsep : ∀ v ∈ T, ∀ w ∈ S, G.Adj v w → w ∈ T)
    (ψ : (V → ℤˣ) →* ℤˣ) :
    ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[T] J[T]) ≤
      ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) := by
  refine (le_abs_self _).trans (abs_integral_tilted_isingEnergy_le le_rfl (fun v ↦ ?_)
    (G.inside_nonneg hJ S) (fun f hf ↦ ?_) ψ)
  · rw [abs_of_nonneg (G.plusFields_nonneg hh hJ T v), ← (G.plus_plus_eq_of_separated hT hTsep).1]
    dsimp only
    split_ifs with hv
    · refine add_le_of_le_of_nonpos le_rfl (sum_nonpos fun k hk ↦
        le_of_eq (Set.indicator_of_notMem (fun h ↦ ?_) _))
      obtain ⟨hk, hkT⟩ := mem_filter.1 hk
      exact hkT (hTsep v hv k (mem_sym2_iff.1 (mem_coe.1 h) k (Sym2.mem_mk_right _ _))
        ((G.mem_neighborFinset _ _).1 hk))
    · exact G.plusFields_nonneg hh hJ S v
  · rw [abs_of_nonneg (G.inside_nonneg hJ T f hf)]
    by_cases hfT : f ∈ T.sym2
    · rw [Set.indicator_of_mem (mem_coe.2 hfT),
        Set.indicator_of_mem (mem_coe.2 (sym2_mono hT hfT))]
    · rw [Set.indicator_of_notMem (mt mem_coe.1 hfT)]
      exact G.inside_nonneg hJ S f hf

/-- Fixing the spins outside `S` to plus increases the correlation functions of the spins in `S`. -/
theorem integral_tilted_isingEnergy_le_plus (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (S : Finset V) {ψ : (V → ℤˣ) →* ℤˣ} (hψ : DependsOn ψ S) :
    ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) ≤
      ∫ x, ((ψ x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) := by
  have := G.integral_tilted_isingEnergy_mul_le S hh hJ hψ (φ := fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    (fun _ ↦ zero_le_one)
  have hfield : (fun i ↦ if i ∈ S then
      h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J s(i, k) else 0) = h[S] := by
    funext i
    simp only [Set.indicator_apply, mem_coe]
  have hcoup : (fun f ↦ if f ∈ S.sym2 then J f else 0) = J[S] := by
    funext f
    simp only [Set.indicator_apply, mem_coe]
  rw [hfield, hcoup] at this
  have hprob : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy h J)) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul] using this

/-- **The correlation of two separated regions.** In a ferromagnet with nonnegative fields, let `A`
and `B` be disjoint sets of sites without edges between them. Then the correlation of `a ∈ A` and
`b ∈ B` is at most the product of the magnetizations of `A` and of `B` with plus boundary
condition. (R. B. Griffiths, *Correlations in Ising ferromagnets*, J. Math. Phys. 8 (1967).) -/
theorem integral_spin_mul_spin_le_mul_plus (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    {A B : Finset V} (hAB : Disjoint A B) (hadj : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ)
        ∂Measure.count.tilted (G.isingEnergy h J) ≤
      (∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[A] J[A])) *
        ∫ x, (((x b : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[B] J[B]) := by
  set S := A ∪ B with hS
  have hAsep : ∀ v ∈ A, ∀ w ∈ S, G.Adj v w → w ∈ A := fun v hv w hw h ↦
    (mem_union.1 hw).resolve_right fun hwB ↦ hadj v hv w hwB h
  have hBsep : ∀ v ∈ B, ∀ w ∈ S, G.Adj v w → w ∈ B := fun v hv w hw h ↦
    (mem_union.1 hw).resolve_left fun hwA ↦ hadj w hwA v hv h.symm
  have hbA : b ∉ A := fun h ↦ Finset.disjoint_left.1 hAB h hb
  have hprob : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy h[S] J[S])) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  have h1 := G.integral_tilted_isingEnergy_le_plus hh hJ S
    (ψ := Pi.evalMonoidHom (fun _ ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ ↦ ℤˣ) b)
    (fun x y h ↦ by simp [h a (mem_union_left _ ha), h b (mem_union_right _ hb)])
  have h2 := G.integral_plus_mul_le_of_separated hh hJ (S := S) subset_union_left hAsep
    (ψ := Pi.evalMonoidHom (fun _ ↦ ℤˣ) a) (fun x y h ↦ h a ha)
    (φ := fun x ↦ 1 + (((x b : ℤˣ) : ℤ) : ℝ))
    (fun x y h ↦ congrArg (fun z : ℤˣ ↦ 1 + (((z : ℤ)) : ℝ)) (h b hbA))
    (fun x ↦ by rcases Int.units_eq_one_or (x b) with h | h <;> simp [h])
  have h3 := G.integral_plus_mul_le_of_separated hh hJ (S := S) subset_union_right hBsep
    (ψ := Pi.evalMonoidHom (fun _ ↦ ℤˣ) b) (fun x y h ↦ h b hb) (φ := fun _ ↦ 1)
    (fun _ _ _ ↦ rfl) (fun _ ↦ zero_le_one)
  have h4 := G.integral_plus_le_of_separated hh hJ (S := S) subset_union_left hAsep
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a)
  have hmA : 0 ≤ ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      (G.isingEnergy h[A] J[A]) :=
    (abs_nonneg _).trans (abs_integral_tilted_isingEnergy_le (G := G) (G' := G) le_rfl
      (h' := h[A]) (J' := J[A])
      (fun v ↦ (abs_of_nonneg (G.plusFields_nonneg hh hJ A v)).le) (G.inside_nonneg hJ A)
      (fun f hf ↦ (abs_of_nonneg (G.inside_nonneg hJ A f hf)).le)
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a))
  have e₁ : ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (1 + (((x b : ℤˣ) : ℤ) : ℝ))
        ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) =
      (∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[S] J[S])) +
        ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x b : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) := by
    rw [← integral_add Integrable.of_finite Integrable.of_finite]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have e₂ : ∫ x, (1 + (((x b : ℤˣ) : ℤ) : ℝ))
        ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) =
      1 + ∫ x, (((x b : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h[S] J[S]) := by
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul]
  simp only [Pi.evalMonoidHom_apply, mul_apply, Units.val_mul, Int.cast_mul] at h1 h2 h3 h4
  rw [e₁, e₂] at h2
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h3
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 hmA))
  linarith

end Separated

section Resample

variable [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (h : V → ℝ) (J : Sym2 V → ℝ)

set_option quotPrecheck false in
/-- The energy of the spins in `S`, in the fields created by the spins `x` outside `S`. -/
local notation "ℰ[" x "]" => (SimpleGraph.isingEnergy G
  (fun i ↦ if i ∈ S then
    h i + ∑ k ∈ SimpleGraph.neighborFinset G i with k ∉ S, J s(i, k) * (((x) k : ℤˣ) : ℝ) else 0)
  fun e ↦ if e ∈ Finset.sym2 S then J e else 0)

/-- The fields created by the spins outside `S` do not depend on the spins in `S`. -/
private lemma boundaryEnergy_piecewise_left (x y : V → ℤˣ) : ℰ[S.piecewise y x] = ℰ[x] := by
  refine congrArg (fun a ↦ G.isingEnergy a _) (funext fun i ↦ ite_congr rfl (fun _ ↦ ?_)
    fun _ ↦ rfl)
  exact congrArg _ (sum_congr rfl fun k hk ↦ by
    rw [piecewise_eq_of_notMem _ _ _ (mem_filter.1 hk).2])

/-- The energy of the spins in `S` does not depend on the spins outside `S`. -/
private lemma boundaryEnergy_piecewise_right (x y z : V → ℤˣ) :
    ℰ[x] (S.piecewise y z) = ℰ[x] y := by
  simp only [isingEnergy_apply]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ ↦ ?_) (sum_congr rfl fun e _ ↦ ?_)
  · by_cases hi : i ∈ S
    · rw [piecewise_eq_of_mem _ _ _ hi]
    · simp only [ite_eq_right hi, zero_mul]
  · by_cases he : e ∈ S.sym2
    · induction e using Sym2.ind with
      | _ a b =>
        rw [mk_mem_sym2_iff] at he
        simp only [Sym2.map_mk, piecewise_eq_of_mem _ _ _ he.1, piecewise_eq_of_mem _ _ _ he.2]
    · simp only [ite_eq_right he, zero_mul]

/-- Replacing the spins in `S` changes the energy by the change of the energy of `S`. -/
private lemma isingEnergy_piecewise_add (x y : V → ℤˣ) :
    G.isingEnergy h J (S.piecewise y x) + ℰ[x] x = G.isingEnergy h J x + ℰ[x] y := by
  have h1 := G.isingEnergy_eq_inside_add_outside S h J (S.piecewise y x)
  have h2 := G.isingEnergy_eq_inside_add_outside S h J x
  change _ = ℰ[S.piecewise y x] (S.piecewise y x) + _ at h1
  change _ = ℰ[x] x + _ at h2
  have houtside : (∑ i ∈ Sᶜ, h i * (((S.piecewise y x) i : ℤˣ) : ℝ)) +
      ∑ e ∈ G.edgeFinset with ∀ a ∈ e, a ∉ S,
        J e * (e.map fun v ↦ (((S.piecewise y x) v : ℤˣ) : ℝ)).mul =
      (∑ i ∈ Sᶜ, h i * (x i : ℝ)) + ∑ e ∈ G.edgeFinset with ∀ a ∈ e, a ∉ S,
        J e * (e.map fun v ↦ (x v : ℝ)).mul := by
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun e he ↦ ?_)
    · rw [piecewise_eq_of_notMem _ _ _ (mem_compl.1 hi)]
    · have h0 := (mem_filter.1 he).2
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, piecewise_eq_of_notMem _ _ _ (h0 a (Sym2.mem_mk_left a b)),
          piecewise_eq_of_notMem _ _ _ (h0 b (Sym2.mem_mk_right a b))]
  rw [boundaryEnergy_piecewise_left, boundaryEnergy_piecewise_right, houtside] at h1
  rw [h1, h2]
  ring

/-- **Resampling the spins of a region.** Drawing new spins in `S` from the Ising model of `S` whose
fields collect the couplings to the spins outside `S` does not change the Gibbs measure. These are
the Dobrushin–Lanford–Ruelle equations in finite volume. -/
theorem integral_tilted_isingEnergy_resample (F : (V → ℤˣ) → ℝ) :
    ∫ x, F x ∂Measure.count.tilted (G.isingEnergy h J) =
      ∫ x, ∫ y, F (S.piecewise y x) ∂Measure.count.tilted ℰ[x]
        ∂Measure.count.tilted (G.isingEnergy h J) := by
  set H := G.isingEnergy h J
  set Z : (V → ℤˣ) → ℝ := fun x ↦ ∑ y, exp (ℰ[x] y)
  -- Exchanging the spins of two configurations inside `S` is an involution.
  let swap : Equiv.Perm ((V → ℤˣ) × (V → ℤˣ)) := Function.Involutive.toPerm
    (fun p ↦ (S.piecewise p.2 p.1, S.piecewise p.1 p.2)) fun p ↦ by
      ext v <;> by_cases hv : v ∈ S <;> simp [hv]
  have hsum : ∑ x, ∑ y, exp (H x) * (exp (ℰ[x] y) / Z x * F (S.piecewise y x)) =
      ∑ a, ∑ b, exp (H a) * F a * (exp (ℰ[a] b) / Z a) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp swap]
    refine sum_congr rfl fun p _ ↦ ?_
    obtain ⟨a, b⟩ := p
    have h1 : S.piecewise (S.piecewise a b) (S.piecewise b a) = a := by
      ext v; by_cases hv : v ∈ S <;> simp [hv]
    have h2 : exp (H (S.piecewise b a)) * exp (ℰ[a] (S.piecewise a b)) =
        exp (H a) * exp (ℰ[a] b) := by
      rw [← exp_add, ← exp_add, boundaryEnergy_piecewise_right, isingEnergy_piecewise_add]
    have hZ : Z (S.piecewise b a) = Z a := by simp only [Z, boundaryEnergy_piecewise_left]
    change exp (H (S.piecewise b a)) * (exp (ℰ[S.piecewise b a] (S.piecewise a b)) /
      Z (S.piecewise b a) * F (S.piecewise (S.piecewise a b) (S.piecewise b a))) = _
    rw [h1, boundaryEnergy_piecewise_left, hZ, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc,
      h2]
    ring
  have hone (a : V → ℤˣ) : ∑ b, exp (ℰ[a] b) / Z a = 1 := by
    rw [← sum_div]
    exact div_self (sum_pos (fun b _ ↦ exp_pos _) univ_nonempty).ne'
  have hrhs : ∑ a, ∑ b, exp (H a) * F a * (exp (ℰ[a] b) / Z a) = ∑ a, exp (H a) * F a :=
    sum_congr rfl fun a _ ↦ by rw [← mul_sum, hone, mul_one]
  rw [hrhs] at hsum
  simp only [integral_count_tilted_smul, smul_eq_mul]
  set Z0 := ∑ y, exp (H y)
  have hfac (G' : (V → ℤˣ) → ℝ) : ∑ x, exp (H x) / Z0 * G' x = (∑ x, exp (H x) * G' x) / Z0 := by
    rw [sum_div]
    exact sum_congr rfl fun x _ ↦ div_mul_eq_mul_div _ _ _
  rw [hfac, hfac, ← hsum]
  simp only [mul_sum]
  rfl

end Resample

end SimpleGraph
