/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.FirstExit
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrentCorrelation
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDifferentialInequality
public import Mathlib.Probability.Moments.Variance
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrent
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCurrent

/-!
# Correlation inequalities for the Ising model on a finite graph in a field

The inequalities of `IsingDifferentialInequality.lean` are proved with the field carried by
the edges to a ghost site. Here they are stated for the Ising energy
`∑ᵥ hᵥ σᵥ + ∑_{uv} J_{uv} σ_u σ_v` of a finite graph, with nonnegative couplings and fields.

## Main results

* `SimpleGraph.variance_sum_edges_isingEnergy_le`: a variance bound from the susceptibility.
* `SimpleGraph.lebowitz_inequality_isingEnergy`: the Lebowitz inequality.
* `SimpleGraph.ghs_inequality_isingEnergy`: the GHS inequality.
* `SimpleGraph.concaveOn_integral_spin_isingEnergy`: the magnetization is concave in the field.
* `SimpleGraph.sum_mul_truncated_le_isingEnergy`: the truncated correlations, weighted by a part
  `h'` of the field, are at most the increment of the magnetization.
* `SimpleGraph.mul_one_sub_sq_le_mul_deriv_isingEnergy`: the differential inequality of
  Duminil-Copin and Tassion, in which the correlations inside a set `S` are those of the model
  without field on the edges inside `S`.
* `SimpleGraph.integral_spin_mul_spin_le_sum_boundary_isingEnergy`,
  `integral_spin_le_sum_boundary_isingEnergy`: the Simon–Lieb inequality for correlations and for
  the magnetization.

## References

* R. B. Griffiths, C. A. Hurst, S. Sherman, *Concavity of magnetization of an Ising ferromagnet in
  a positive external field*, J. Math. Phys. 11 (1970), 790–795.
* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.6.
* B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Comm. Math.
  Phys. 77 (1980), 111–126, and E. H. Lieb, *A refinement of Simon's correlation inequality*,
  Comm. Math. Phys. 77 (1980), 127–135.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]

/-- The bonds of the graph, and an edge from every site to the ghost. -/
local notation "𝔉" =>
  Max.max (Finset.image (Sym2.map some) (SimpleGraph.edgeFinset G))
    (Finset.image (fun v : V ↦ s(some v, none)) Finset.univ)

omit [Fintype V] [DecidableEq V] in
private lemma coupling_symm (h : V → ℝ) (J : Sym2 V → ℝ) (a b : Option V) :
    Option.elim a (Option.elim b (0 : ℝ) h) (fun u ↦ Option.elim b (h u) fun v ↦ J s(u, v)) =
      Option.elim b (Option.elim a (0 : ℝ) h) fun u ↦ Option.elim a (h u) fun v ↦ J s(u, v) := by
  cases a <;> cases b <;> simp [Sym2.eq_swap]

/-- The coupling of an edge of the graph with ghost: `J` on the bonds and `h` on the edges to the
ghost. -/
local notation "Φ[" h ", " J "]" => Sym2.lift (Subtype.mk _ (coupling_symm h J))

/-- The spin at a site or at the ghost, as a character. -/
local notation "χ₁ " x:max =>
  Option.elim x (1 : (V → ℤˣ) →* ℤˣ) (Pi.evalMonoidHom fun _ : V ↦ ℤˣ)

/-- The character of an edge of the graph with ghost. -/
local notation "χE " e:max =>
  Sym2.lift (Subtype.mk (fun a b ↦ (χ₁ a) * χ₁ b) (fun _ _ ↦ mul_comm _ _)) e

/-- The Gibbs average for the couplings of the graph with ghost. -/
local notation "𝔾[" K "] " ψ:max => ∫ x, (((ψ : (V → ℤˣ) →* ℤˣ) x : ℤ) : ℝ)
  ∂Measure.count.tilted (fun x ↦ ∑ e : ↥𝔉, (K : ↥𝔉 → ℝ) e * (((χE (Subtype.val e)) x : ℤ) : ℝ))

/-- The Gibbs average of the Ising model with fields `h` and couplings `J`. -/
local notation "⟪" f "⟫[" h ", " J "]" =>
  ∫ x, f x ∂Measure.count.tilted (SimpleGraph.isingEnergy G h J)

/-- The spin at `u`. -/
local notation "σ " u:max => fun x : V → ℤˣ ↦ ((x u : ℤ) : ℝ)

/-- The product of the spins at `u` and `v`. -/
local notation "σσ " u:max v:max => fun x : V → ℤˣ ↦ ((x u : ℤ) : ℝ) * ((x v : ℤ) : ℝ)

/-- A sum over the edges of the graph with ghost splits into the sites and the bonds. -/
private lemma sum_ghost (h : V → ℝ) (J : Sym2 V → ℝ) (g : ((V → ℤˣ) →* ℤˣ) → ℝ) :
    ∑ e : ↥𝔉, Φ[h, J] e.val * g (χE e.val) =
      (∑ v, h v * g (χ₁ (some v))) + ∑ e ∈ G.edgeFinset, J e * g (χE (Sym2.map some e)) := by
  rw [sum_coe_sort 𝔉 (fun e ↦ Φ[h, J] e * g (χE e)), sum_union, sum_image,
    sum_image, add_comm]
  · refine congrArg₂ _ (sum_congr rfl fun v _ ↦ by simp) (sum_congr rfl fun e _ ↦ ?_)
    induction e using Sym2.ind with
    | _ a b => simp [Sym2.map_mk]
  · exact fun u _ v _ h ↦ by simpa using h
  · exact (Sym2.map.injective (Option.some_injective V)).injOn
  · refine Finset.disjoint_left.2 fun e h1 h2 ↦ ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨v, -, hv⟩ := mem_image.1 h2
    have : none ∈ Sym2.map some a := hv ▸ Sym2.mem_mk_right _ _
    simp [Sym2.mem_map] at this

/-- The energy of the graph with ghost is the Ising energy. -/
private lemma sum_ghost_eq_isingEnergy (h : V → ℝ) (J : Sym2 V → ℝ) (x : V → ℤˣ) :
    ∑ e : ↥𝔉, Φ[h, J] e.val * (((χE e.val) x : ℤ) : ℝ) = G.isingEnergy h J x := by
  rw [sum_ghost G h J fun ψ ↦ ((ψ x : ℤ) : ℝ), isingEnergy_apply]
  refine congrArg₂ _ (sum_congr rfl fun v _ ↦ by simp) (sum_congr rfl fun e _ ↦ ?_)
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.map_mk]

private lemma not_isDiag_of_mem : ∀ e ∈ 𝔉, ¬e.IsDiag := fun e he ↦ by
  rcases mem_union.1 he with h | h
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    rw [Sym2.isDiag_map (Option.some_injective V)]
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 ha)
  · obtain ⟨v, -, rfl⟩ := mem_image.1 h
    simp

private lemma coupling_nonneg {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (e : ↥𝔉) : 0 ≤ Φ[h, J] e.val := by
  obtain ⟨e, he⟩ := e
  rcases mem_union.1 he with h' | h'
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 h'
    induction a using Sym2.ind with
    | _ u v => simpa [Sym2.map_mk] using hJ _ (mem_edgeFinset.1 ha)
  · obtain ⟨v, -, rfl⟩ := mem_image.1 h'
    simpa using hh v

omit [Fintype V] [DecidableEq V] in
/-- The couplings move linearly. -/
private lemma coupling_add_mul (h h' : V → ℝ) (J J' : Sym2 V → ℝ) (t : ℝ) (e : Sym2 (Option V)) :
    Φ[h + t • h', J + t • J'] e = Φ[h, J] e + t * Φ[h', J'] e := by
  induction e using Sym2.ind with
  | _ a b => cases a <;> cases b <;> simp

omit [DecidableEq V] in
/-- **The GHS inequality** for the Ising model on a finite graph with nonnegative couplings and
fields. -/
theorem ghs_inequality_isingEnergy {h : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (o u v : V) :
    ⟪fun x ↦ ((x u : ℤ) : ℝ) * ((x v : ℤ) : ℝ) * ((x o : ℤ) : ℝ)⟫[h, J] -
        ⟪σσ u v⟫[h, J] * ⟪σ o⟫[h, J] ≤
      (⟪σσ u o⟫[h, J] - ⟪σ u⟫[h, J] * ⟪σ o⟫[h, J]) * ⟪σ v⟫[h, J] +
        (⟪σσ v o⟫[h, J] - ⟪σ v⟫[h, J] * ⟪σ o⟫[h, J]) * ⟪σ u⟫[h, J] := by
  classical
  have := Ising.ghs_inequality (fun e : ↥𝔉 ↦ Φ[h, J] e.val) (not_isDiag_of_mem G)
    (coupling_nonneg G hh hJ) (some o) (some u) (some v)
  simpa only [sum_ghost_eq_isingEnergy, Option.elim_some, mul_apply, Pi.evalMonoidHom_apply,
    Units.val_mul, Int.cast_mul] using this

omit [DecidableEq V] in
/-- **The magnetization is concave in the field.** -/
theorem concaveOn_integral_spin_isingEnergy {h h' : V → ℝ} {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v)
    (hh' : ∀ v, 0 ≤ h' v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (o : V) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ ⟪σ o⟫[h + t • h', J]) := by
  classical
  have key := Ising.concaveOn_magnetization (fun e : ↥𝔉 ↦ Φ[h, J] e.val) (not_isDiag_of_mem G)
    (coupling_nonneg G hh hJ) (fun e : ↥𝔉 ↦ Φ[h', 0] e.val)
    (coupling_nonneg G hh' (fun _ _ ↦ le_rfl)) (fun e he ↦ ?_) (some o)
  · refine key.congr fun t _ ↦ ?_
    have hE (x : V → ℤˣ) : ∑ e : ↥𝔉, (Φ[h, J] e.val + t * Φ[h', 0] e.val) *
        (((χE e.val) x : ℤ) : ℝ) = G.isingEnergy (h + t • h') J x := by
      rw [← sum_ghost_eq_isingEnergy]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← coupling_add_mul, smul_zero, add_zero]
    simp only [hE, Option.elim_some, Pi.evalMonoidHom_apply]
  · obtain ⟨e, he'⟩ := e
    rcases mem_union.1 he' with h1 | h1
    · obtain ⟨a, -, rfl⟩ := mem_image.1 h1
      induction a using Sym2.ind with
      | _ u v => exact absurd (by simp [Sym2.map_mk]) he
    · obtain ⟨v, -, rfl⟩ := mem_image.1 h1
      exact Sym2.mem_mk_right _ _

omit [DecidableEq V] in
/-- **The susceptibility bound.** For a part `h'` of the field, the truncated correlations weighted
by `h'` are at most the increment of the magnetization. -/
theorem sum_mul_truncated_le_isingEnergy {h h' : V → ℝ} {J : Sym2 V → ℝ} (hh' : ∀ v, 0 ≤ h' v)
    (hle : ∀ v, h' v ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (o : V) :
    ∑ v, h' v * (⟪σσ v o⟫[h, J] - ⟪σ o⟫[h, J] * ⟪σ v⟫[h, J]) ≤
      ⟪σ o⟫[h, J] - ⟪σ o⟫[h - h', J] := by
  classical
  have key := Ising.sum_mul_truncated_le (not_isDiag_of_mem G) (fun e : ↥𝔉 ↦ Φ[h, J] e.val)
    (fun e : ↥𝔉 ↦ Φ[h', 0] e.val) (coupling_nonneg G hh' fun _ _ ↦ le_rfl) (fun e ↦ ?_)
    (fun e he ↦ ?_) (some o)
  · have hsub : (fun e : ↥𝔉 ↦ Φ[h, J] e.val - Φ[h', 0] e.val) =
        fun e : ↥𝔉 ↦ Φ[h - h', J] e.val := funext fun e ↦ by
      have := coupling_add_mul h h' J 0 (-1) e.val
      simp only [neg_one_smul, neg_zero, add_zero, neg_one_mul, ← sub_eq_add_neg] at this
      exact this.symm
    rw [hsub] at key
    rw [sum_ghost G h' 0 fun ψ ↦
      (∫ x, ((((ψ * χ₁ (some o)) x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (fun x ↦ ∑ e : ↥𝔉, Φ[h, J] e.val * (((χE e.val) x : ℤ) : ℝ))) -
        (∫ x, ((((χ₁ (some o)) x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (fun x ↦ ∑ e : ↥𝔉, Φ[h, J] e.val * (((χE e.val) x : ℤ) : ℝ))) *
        ∫ x, (((ψ x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
          (fun x ↦ ∑ e : ↥𝔉, Φ[h, J] e.val * (((χE e.val) x : ℤ) : ℝ))] at key
    simpa only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sum_ghost_eq_isingEnergy,
      Option.elim_some, mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] using key
  all_goals
    obtain ⟨e, he'⟩ := e
    rcases mem_union.1 he' with h1 | h1
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
      induction a using Sym2.ind with
      | _ u v =>
        first
          | simpa [Sym2.map_mk] using hJ _ (mem_edgeFinset.1 ha)
          | exact absurd (by simp [Sym2.map_mk]) he
    · obtain ⟨v, -, rfl⟩ := mem_image.1 h1
      simp [hle v]

/-- The crossing terms of the graph with ghost, summed over the edges, are those of the graph. -/
private lemma sum_ghost_flux (S : Finset V) (J' : Sym2 V → ℝ) (A : Option V → ℝ)
    [DecidableRel G.Adj] :
    ∑ e : ↥𝔉, Φ[0, J'] e.val * ∑ x ∈ S.image some, ∑ y ∈ (S.image some)ᶜ,
        (if e.val = s(x, y) then A x else 0) =
      ∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then J' s(x, y) * A (some x) else 0 := by
  have hc : (S.image some)ᶜ = insert none (Sᶜ.image some) := by
    ext (_ | y) <;> simp
  have hmem (x y : V) : s(some x, some y) ∈ 𝔉 ↔ G.Adj x y := by
    rw [mem_union, ← Sym2.map_mk, (Sym2.map.injective (Option.some_injective V)).mem_finset_image
   ,
      mem_edgeFinset, mem_edgeSet, or_iff_left]
    simp
  have hterm (p : Sym2 (Option V)) (a : ℝ) :
      ∑ e : ↥𝔉, Φ[0, J'] e.val * (if e.val = p then a else 0) =
        if p ∈ 𝔉 then Φ[0, J'] p * a else 0 := by
    rw [sum_coe_sort 𝔉 (fun e ↦ Φ[0, J'] e * if e = p then a else 0)]
    simp only [mul_ite, mul_zero, sum_ite_eq']
  simp only [mul_sum]
  rw [sum_comm, sum_image (Option.some_injective V).injOn]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm, hc, sum_insert (by simp), sum_image (Option.some_injective V).injOn, hterm]
  have h0 : Φ[0, J'] s(some x, none) = 0 := by simp
  rw [h0, zero_mul, ite_self, zero_add]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [hterm]
  exact if_congr (hmem x y) (by simp) rfl

/-- The couplings inside a set of sites of the graph with ghost. -/
private lemma coupling_inside (h : V → ℝ) (J : Sym2 V → ℝ) (S : Finset V) (e : Sym2 (Option V)) :
    (if e ∈ (S.image some).sym2 then Φ[h, J] e else 0) =
      Φ[0, fun a ↦ if ∀ v ∈ a, v ∈ S then J a else 0] e := by
  induction e using Sym2.ind with
  | _ a b => cases a <;> cases b <;> simp [mem_sym2_iff]

/-- **The differential inequality of Duminil-Copin and Tassion** for the Ising model on a finite
graph. The couplings move along `J + t J'` in a fixed field `h`, `m` bounds the magnetizations at
the ends of the moving bonds, and `c` bounds from below the flux out of every set `S` containing
`o`, computed with the correlations of the model without field on the bonds inside `S`, up to the
boundary term `∑_{x ∈ S} b_x ⟨σ_x σ_o⟩_S`. -/
theorem mul_one_sub_sq_le_mul_deriv_isingEnergy [DecidableRel G.Adj] {h b : V → ℝ}
    {J J' : Sym2 V → ℝ} {c m : ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (hJ' : ∀ e ∈ G.edgeSet, 0 ≤ J' e) (hb : ∀ v, 0 ≤ b v) (o : V)
    (hm : ∀ u v, G.Adj u v → J' s(u, v) ≠ 0 → ⟪σ u⟫[h, J] ≤ m)
    (hc : ∀ S : Finset V, o ∈ S →
      c ≤ (∑ x ∈ S, ∑ y ∈ Sᶜ, if G.Adj x y then J' s(x, y) *
          ⟪σσ o x⟫[0, fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0] else 0) +
        ∑ x ∈ S, b x * ⟪σσ x o⟫[0, fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0]) :
    c * (1 - ⟪σ o⟫[h, J] ^ 2) ≤
      m * deriv (fun t : ℝ ↦ ⟪σ o⟫[h, J + t • J']) 0 +
        ∑ x, b x * (⟪σσ x o⟫[h, J] - ⟪σ x⟫[h, J] * ⟪σ o⟫[h, J]) := by
  have key := Ising.mul_one_sub_sq_le_mul_deriv (fun e : ↥𝔉 ↦ Φ[h, J] e.val)
    (not_isDiag_of_mem G) (fun e : ↥𝔉 ↦ Φ[0, J'] e.val) (coupling_nonneg G hh hJ)
    (coupling_nonneg G (fun _ ↦ le_rfl) hJ') (some o) (c := c) (m := m)
    (fun x ↦ Option.elim x 0 b) (fun x ↦ by cases x <;> simp [hb]) (fun e he x hx ↦ ?_)
    fun S' ho hg ↦ ?_
  · have hJt (t : ℝ) (x : V → ℤˣ) : ∑ e : ↥𝔉, (Φ[h, J] e.val + t * Φ[0, J'] e.val) *
        (((χE e.val) x : ℤ) : ℝ) = G.isingEnergy h (J + t • J') x := by
      rw [← sum_ghost_eq_isingEnergy]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← coupling_add_mul, smul_zero, add_zero]
    simpa only [hJt, sum_ghost_eq_isingEnergy, Fintype.sum_option, Option.elim_none,
      Option.elim_some, zero_mul, zero_add, mul_one, mul_apply, Pi.evalMonoidHom_apply,
      Units.val_mul, Int.cast_mul] using key
  · obtain ⟨e, he'⟩ := e
    rcases mem_union.1 he' with h1 | h1
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
      induction a using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := mem_edgeFinset.1 ha
        replace he : J' s(u, v) ≠ 0 := by simpa [Sym2.map_mk] using he
        rcases Sym2.mem_iff.1 (show x ∈ s(some u, some v) from hx) with rfl | rfl
        · simpa only [sum_ghost_eq_isingEnergy, Option.elim_some, Pi.evalMonoidHom_apply]
            using hm u v hadj he
        · simpa only [sum_ghost_eq_isingEnergy, Option.elim_some, Pi.evalMonoidHom_apply]
            using hm v u hadj.symm (by rwa [Sym2.eq_swap])
    · obtain ⟨v, -, rfl⟩ := mem_image.1 h1
      exact absurd (by simp) he
  · set S : Finset V := {v | some v ∈ S'} with hS
    have hS' : S' = S.image some := by
      ext (_ | v)
      · simp [hg]
      · simp [hS]
    have hin (x : V → ℤˣ) :
        ∑ e : ↥𝔉 with e.val ∈ S'.sym2, Φ[h, J] e.val * (((χE e.val) x : ℤ) : ℝ) =
          G.isingEnergy 0 (fun a ↦ if ∀ v ∈ a, v ∈ S then J a else 0) x := by
      rw [← sum_ghost_eq_isingEnergy, sum_filter, hS']
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← coupling_inside h, ite_mul, zero_mul]
    have h1 := hc S (by simpa [hS] using ho)
    simp only [hin]
    rw [hS', sum_ghost_flux, sum_image (Option.some_injective V).injOn]
    simpa only [Option.elim_some, mul_apply, Pi.evalMonoidHom_apply, Units.val_mul,
      Int.cast_mul] using h1

/-- A current with source `σ_a σ_z` leaves every set `S` around `a` along an edge with positive
current, before which it connects `a` to the inner end of the edge inside `S`. -/
private lemma exists_current_exit (S : Finset (Option V)) {a z : Option V} (ha : a ∈ S)
    (hz : z ∉ S) (n : ↥𝔉 → ℕ)
    (hn : ∏ e : ↥𝔉, (χE e.val) ^ n e = (χ₁ a) * χ₁ z) :
    ∃ x ∈ S, ∃ y ∉ S, (∃ e : ↥𝔉, e.val = s(x, y) ∧ n e ≠ 0) ∧
      ∃ k ∈ Iic fun e ↦ if e.val ∈ S.sym2 then n e else 0,
        ∏ e : ↥𝔉, (χE e.val) ^ k e = (χ₁ a) * χ₁ x := by
  classical
  have haz : a ≠ z := fun h ↦ hz (h ▸ ha)
  have h1 := (Ising.exists_le_prod_spinCharacter_eq_iff_reachable (not_isDiag_of_mem G) n haz).1
    ⟨n, le_rfl, hn⟩
  obtain ⟨x, hx, y, hy, hxy, hr⟩ := h1.exists_adj_boundary (S := (S : Set (Option V))) ha hz
  have hmem := (fromEdgeSet_adj _).1 hxy
  obtain ⟨e, he, hexy⟩ := mem_image.1 (mem_coe.1 hmem.1)
  refine ⟨x, hx, y, hy, ⟨e, hexy, (mem_filter.1 he).2⟩, ?_⟩
  rcases eq_or_ne a x with rfl | hax
  · refine ⟨0, mem_Iic.2 fun _ ↦ Nat.zero_le _, ?_⟩
    simp [MeasureTheory.Current.character_mul_self]
  refine (Ising.exists_le_prod_spinCharacter_eq_iff_reachable (not_isDiag_of_mem G) _ hax).2
    (hr.mono fun u v huv ↦ ?_) |>.imp fun k hk ↦ ⟨mem_Iic.2 hk.1, hk.2⟩
  obtain ⟨hG, hS⟩ := huv
  have h2 := (fromEdgeSet_adj _).1 hG
  obtain ⟨e, he, heuv⟩ := mem_image.1 (mem_coe.1 h2.1)
  have hin : e.val ∈ S.sym2 := by
    rw [heuv]
    exact mk_mem_sym2_iff.2 (Set.mk_mem_sym2_iff.1 ((fromEdgeSet_adj _).1 hS).1)
  refine (fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, ?_⟩, heuv⟩),
    h2.2⟩
  simpa only [ite_eq_left hin] using (mem_filter.1 he).2

/-- The sum over the pairs that leave the set of sites, in the graph with ghost, is the sum over
the fields and the bonds that leave `S`. -/
private lemma sum_ghost_exit [DecidableRel G.Adj] (h : V → ℝ) (J : Sym2 V → ℝ) (S : Finset V)
    (C : Option V → ℝ) (Z : Option V → ℝ) :
    ∑ p ∈ (S.image some ×ˢ (S.image some)ᶜ).subtype (fun p ↦ s(p.1, p.2) ∈ 𝔉),
        Φ[h, J] s(p.val.1, p.val.2) * C p.val.1 * Z p.val.2 =
      ∑ x ∈ S, C (some x) *
        (h x * Z none + ∑ y ∈ Sᶜ, if G.Adj x y then J s(x, y) * Z (some y) else 0) := by
  have hc : (S.image some)ᶜ = insert none (Sᶜ.image some) := by
    ext (_ | y) <;> simp
  have hnone (x : V) : s(some x, none) ∈ 𝔉 :=
    mem_union_right _ (mem_image_of_mem _ (mem_univ x))
  have hmem (x y : V) : s(some x, some y) ∈ 𝔉 ↔ G.Adj x y := by
    rw [mem_union, ← Sym2.map_mk, (Sym2.map.injective (Option.some_injective V)).mem_finset_image,
      mem_edgeFinset, mem_edgeSet, or_iff_left]
    simp
  rw [sum_subtype_eq_sum_filter (f := fun p : Option V × Option V ↦
    Φ[h, J] s(p.1, p.2) * C p.1 * Z p.2), sum_filter, sum_product,
    sum_image (Option.some_injective V).injOn]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hc, sum_insert (by simp), sum_image (Option.some_injective V).injOn, ite_eq_left (hnone x),
    mul_add, mul_sum]
  refine congrArg₂ _ (by simp; ring) (sum_congr rfl fun y _ ↦ ?_)
  rw [if_congr (hmem x y) rfl rfl, mul_ite, mul_zero]
  exact if_congr Iff.rfl (by simp; ring) rfl

omit [Fintype V] [DecidableEq V] in
/-- The source that remains after a boundary pair `xy` is removed. -/
private lemma exit_source (a z x y : (V → ℤˣ) →* ℤˣ) : a * z * (x * y) * (a * x) = y * z := by
  have h := MeasureTheory.Current.character_mul_self (M := V → ℤˣ)
  rw [show a * z * (x * y) * (a * x) = a * a * (x * x) * (y * z) by ac_rfl, h, h, one_mul, one_mul]

/-- The Simon–Lieb inequality for the graph with ghost, with `z` a site or the ghost. -/
private lemma integral_ghost_le_sum_boundary [DecidableRel G.Adj] {h : V → ℝ}
    {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (S : Finset V) {a : V}
    {z : Option V} (ha : a ∈ S) (hz : z ∉ S.image some) :
    ∫ x, ((((χ₁ (some a)) * χ₁ z) x : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J) ≤
      ∑ x ∈ S, ⟪σσ a x⟫[0, fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0] *
        (h x * (∫ y, ((((χ₁ none) * χ₁ z) y : ℤ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h J)) +
          ∑ y ∈ Sᶜ, if G.Adj x y then J s(x, y) *
            (∫ w, ((((χ₁ (some y)) * χ₁ z) w : ℤ) : ℝ)
              ∂Measure.count.tilted (G.isingEnergy h J)) else 0) := by
  classical
  have key := MeasureTheory.Current.integral_tilted_count_character_le_sum_boundary
    (fun e : ↥𝔉 ↦ χE e.val) (fun e : ↥𝔉 ↦ Φ[h, J] e.val) (coupling_nonneg G hh hJ)
    (A := {e : ↥𝔉 | e.val ∈ (S.image some).sym2})
    (B := (S.image some ×ˢ (S.image some)ᶜ).subtype (fun p ↦ s(p.1, p.2) ∈ 𝔉))
    (e := fun p ↦ ⟨s(p.val.1, p.val.2), p.property⟩) (fun p hp he ↦ ?_)
    ((χ₁ (some a)) * χ₁ z) (fun p ↦ (χ₁ (some a)) * χ₁ p.val.1) (fun n hn ↦ ?_)
  rotate_left
  · exact (mem_compl.1 (mem_product.1 (mem_subtype.1 hp)).2)
      (mk_mem_sym2_iff.1 (mem_filter.1 he).2).2
  · obtain ⟨x, hx, y, hy, ⟨e, he, hne⟩, k, hk, hk'⟩ := exists_current_exit G (S.image some)
      (a := some a) (z := z) (mem_image_of_mem _ ha) hz n hn
    refine ⟨⟨(x, y), he ▸ e.property⟩, mem_subtype.2 (mem_product.2 ⟨hx, mem_compl.2 hy⟩), ?_, k,
      mem_Iic.2 fun e' ↦ (mem_Iic.1 hk e').trans_eq (by simp), hk'⟩
    rwa [show (⟨s(x, y), he ▸ e.property⟩ : ↥𝔉) = e from Subtype.ext he.symm]
  have hE : (fun x : V → ℤˣ ↦ ∑ e : ↥𝔉, Φ[h, J] e.val * (((χE e.val) x : ℤ) : ℝ)) =
      G.isingEnergy h J := funext (sum_ghost_eq_isingEnergy G h J)
  have hA : (fun x : V → ℤˣ ↦ ∑ e : ↥𝔉,
      (if e ∈ ({e : ↥𝔉 | e.val ∈ (S.image some).sym2} : Finset ↥𝔉) then Φ[h, J] e.val else 0) *
        (((χE e.val) x : ℤ) : ℝ)) =
      G.isingEnergy 0 (fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0) := funext fun x ↦ by
    rw [← sum_ghost_eq_isingEnergy]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← coupling_inside h]
    exact congrArg (· * _) (if_congr (by simp) rfl rfl)
  have hsrc (x y : Option V) :
      (χ₁ (some a)) * (χ₁ z) * (χE s(x, y)) * ((χ₁ (some a)) * χ₁ x) = (χ₁ y) * χ₁ z := by
    rw [Sym2.lift_mk]
    exact exit_source _ _ _ _
  simp only [hE, hA, hsrc] at key
  rw [sum_ghost_exit G h J S (fun u ↦ ∫ x, ((((χ₁ (some a)) * χ₁ u) x : ℤ) : ℝ)
      ∂Measure.count.tilted (G.isingEnergy 0 fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0))
    (fun u ↦ ∫ x, ((((χ₁ u) * χ₁ z) x : ℤ) : ℝ)
      ∂Measure.count.tilted (G.isingEnergy h J))] at key
  simpa only [Option.elim_some, mul_apply, Pi.evalMonoidHom_apply, Units.val_mul,
    Int.cast_mul] using key

/-- **The Simon–Lieb inequality** for the Ising model on a finite graph with nonnegative
couplings and fields. A correlation of spins at `a ∈ S` and `z ∉ S` passes through the boundary of
`S`: along a bond `xy` that leaves `S`, or along the field at a site `x ∈ S`. The correlations
inside `S` are those of the model without field on the bonds inside `S`. -/
theorem integral_spin_mul_spin_le_sum_boundary_isingEnergy [DecidableRel G.Adj] {h : V → ℝ}
    {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (S : Finset V) {a z : V}
    (ha : a ∈ S) (hz : z ∉ S) :
    ⟪σσ a z⟫[h, J] ≤ ∑ x ∈ S, ⟪σσ a x⟫[0, fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0] *
      (h x * ⟪σ z⟫[h, J] + ∑ y ∈ Sᶜ, if G.Adj x y then J s(x, y) * ⟪σσ y z⟫[h, J] else 0) := by
  have key := integral_ghost_le_sum_boundary G hh hJ S (z := some z) ha (by simpa using hz)
  simpa only [Option.elim_none, Option.elim_some, mul_apply, one_apply, Pi.evalMonoidHom_apply,
    Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one, one_mul] using key

/-- **The Simon–Lieb inequality for the magnetization.** The magnetization at `a ∈ S` comes from
the field at the sites of `S`, or passes through a bond that leaves `S`. -/
theorem integral_spin_le_sum_boundary_isingEnergy [DecidableRel G.Adj] {h : V → ℝ}
    {J : Sym2 V → ℝ} (hh : ∀ v, 0 ≤ h v) (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (S : Finset V) {a : V}
    (ha : a ∈ S) :
    ⟪σ a⟫[h, J] ≤ ∑ x ∈ S, ⟪σσ a x⟫[0, fun e ↦ if ∀ v ∈ e, v ∈ S then J e else 0] *
      (h x + ∑ y ∈ Sᶜ, if G.Adj x y then J s(x, y) * ⟪σ y⟫[h, J] else 0) := by
  have key := integral_ghost_le_sum_boundary G hh hJ S (z := none) ha (by simp)
  have : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy h J)) :=
    isProbabilityMeasure_tilted .of_finite
  simpa only [Option.elim_none, Option.elim_some, mul_one, one_mul, one_apply,
    Pi.evalMonoidHom_apply, Units.val_one, Int.cast_one, integral_const, probReal_univ,
    one_smul] using key

omit [DecidableEq V] in
/-- Without field, in a ferromagnet, a correlation of two spins lies between `0` and `1`. -/
theorem integral_spin_mul_spin_mem_Icc_isingEnergy {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e) (u v : V) : ⟪σσ u v⟫[0, J] ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h0 := G.abs_integral_tilted_isingEnergy_le le_rfl (h := 0) (h' := 0) (J := J) (J' := J)
    (fun _ ↦ by simp) hJ (fun e he ↦ (abs_of_nonneg (hJ e he)).le)
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) u * Pi.evalMonoidHom (fun _ ↦ ℤˣ) v)
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at h0
  have : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy 0 J)) :=
    isProbabilityMeasure_tilted .of_finite
  refine ⟨(abs_nonneg _).trans h0, ?_⟩
  refine (integral_mono .of_finite (integrable_const 1) fun x ↦ ?_).trans_eq (by simp)
  rcases Int.units_eq_one_or (x u) with h1 | h1 <;>
    rcases Int.units_eq_one_or (x v) with h2 | h2 <;> simp [h1, h2]

/-- The spin at a site or at the ghost, as a character, for any type of sites. -/
local notation "χ₂ " x:max =>
  Option.elim x (1 : (_ → ℤˣ) →* ℤˣ) (Pi.evalMonoidHom fun _ ↦ ℤˣ)

/-- The character of an edge, for any type of sites. -/
local notation "χF " e:max =>
  Sym2.lift (Subtype.mk (fun a b ↦ (χ₂ a) * χ₂ b) (fun _ _ ↦ mul_comm _ _)) e

omit [DecidableEq V] in
/-- The energy of the model with no field, written on the sites of a graph with one of them
renamed to the ghost. -/
private lemma sum_renamed_eq_isingEnergy {W : Type*} [DecidableEq W] (J : Sym2 V → ℝ)
    (e : Option W ≃ V) (y : W → ℤˣ) :
    ∑ b : G.edgeFinset.image (Sym2.map e.symm), J (b.val.map e) * (((χF b.val) y : ℤ) : ℝ) =
      G.isingEnergy 0 J (fun a ↦ (χ₂ (e.symm a)) y) := by
  classical
  have hmap (b : Sym2 V) : (b.map e.symm).map e = b := by simp [Sym2.map_map]
  rw [sum_coe_sort (G.edgeFinset.image (Sym2.map e.symm))
      (fun b ↦ J (b.map e) * (((χF b) y : ℤ) : ℝ)),
    sum_image (Sym2.map.injective e.symm.injective).injOn, isingEnergy_apply]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add, hmap]
  refine sum_congr rfl fun b _ ↦ ?_
  induction b using Sym2.ind with
  | _ a c => simp [Sym2.map_mk]

omit [DecidableEq V] in
/-- **Lebowitz' inequality**, in the sharper form that the GHS inequality gives: without field, in
a ferromagnet, the truncated correlation of the pairs `u v` and `o w` is at most the sum of two
products of a truncated correlation and a correlation. The sites need not be distinct. -/
theorem lebowitz_inequality_isingEnergy {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeSet, 0 ≤ J e)
    (o u v w : V) :
    ⟪fun x ↦ ((x u : ℤ) : ℝ) * ((x v : ℤ) : ℝ) * ((x o : ℤ) : ℝ) * ((x w : ℤ) : ℝ)⟫[0, J] -
        ⟪σσ u v⟫[0, J] * ⟪σσ o w⟫[0, J] ≤
      (⟪σσ u o⟫[0, J] - ⟪σσ u w⟫[0, J] * ⟪σσ o w⟫[0, J]) * ⟪σσ v w⟫[0, J] +
        (⟪σσ v o⟫[0, J] - ⟪σσ v w⟫[0, J] * ⟪σσ o w⟫[0, J]) * ⟪σσ u w⟫[0, J] := by
  classical
  set e : Option {a // a ≠ w} ≃ V := Equiv.optionSubtypeNe w with he
  set F : Finset (Sym2 (Option {a // a ≠ w})) := G.edgeFinset.image (Sym2.map e.symm) with hF
  set J' : F → ℝ := fun b ↦ J (b.val.map e) with hJ'
  have hmap (b : Sym2 V) : (b.map e.symm).map e = b := by simp [Sym2.map_map]
  set ext : ({a // a ≠ w} → ℤˣ) → V → ℤˣ :=
    fun y a ↦ if h : a = w then 1 else y ⟨a, h⟩ with hext
  have hχ (a : V) (y : {a // a ≠ w} → ℤˣ) : (χ₂ (e.symm a)) y = ext y a := by
    by_cases h : a = w <;> simp [he, hext, h]
  have hE (y : {a // a ≠ w} → ℤˣ) : ∑ b : F, J' b * (((χF b.val) y : ℤ) : ℝ) =
      G.isingEnergy 0 J (ext y) :=
    (sum_renamed_eq_isingEnergy G J e y).trans <| congrArg _ <| funext fun a ↦ hχ a y
  have hflip (x : V → ℤˣ) (s : ℤˣ) :
      G.isingEnergy 0 J (fun a ↦ x a * s) = G.isingEnergy 0 J x := by
    simp only [isingEnergy_apply, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
    refine sum_congr rfl fun b _ ↦ congrArg _ ?_
    induction b using Sym2.ind with
    | _ a c => rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hpin (f : (V → ℤˣ) → ℝ) (hf : ∀ x s, f (fun a ↦ x a * s) = f x) :
      ⟪f⟫[0, J] = ∫ y, f (ext y)
        ∂Measure.count.tilted (fun y ↦ ∑ b : F, J' b * (((χF b.val) y : ℤ) : ℝ)) := by
    simp only [hE]
    exact integral_tilted_count_pin w f _ hf hflip
  have hF' : ∀ b ∈ F, ¬b.IsDiag := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    rw [Sym2.isDiag_map e.symm.injective]
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 ha)
  have hJ0 : ∀ b, 0 ≤ J' b := fun ⟨b, hb⟩ ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    simpa only [hJ', hmap] using hJ a (mem_edgeFinset.1 ha)
  have key := Ising.ghs_inequality J' hF' hJ0 (e.symm o) (e.symm u) (e.symm v)
  have h2 (a b : V) : ⟪σσ a b⟫[0, J] = ∫ y, ((((χ₂ (e.symm a)) * χ₂ (e.symm b)) y : ℤ) : ℝ)
      ∂Measure.count.tilted (fun y ↦ ∑ c : F, J' c * (((χF c.val) y : ℤ) : ℝ)) := by
    rw [hpin _ fun x s ↦ by rcases Int.units_eq_one_or s with rfl | rfl <;> simp]
    simp only [mul_apply, Units.val_mul, Int.cast_mul, hχ]
  have h1 (a : V) : ⟪σσ a w⟫[0, J] = ∫ y, (((χ₂ (e.symm a)) y : ℤ) : ℝ)
      ∂Measure.count.tilted (fun y ↦ ∑ c : F, J' c * (((χF c.val) y : ℤ) : ℝ)) := by
    rw [hpin _ fun x s ↦ by rcases Int.units_eq_one_or s with rfl | rfl <;> simp]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp [hχ, hext]
  have h4 : ⟪fun x ↦ ((x u : ℤ) : ℝ) * ((x v : ℤ) : ℝ) * ((x o : ℤ) : ℝ) *
        ((x w : ℤ) : ℝ)⟫[0, J] =
      ∫ y, ((((χ₂ (e.symm u)) * χ₂ (e.symm v) * χ₂ (e.symm o)) y : ℤ) : ℝ)
        ∂Measure.count.tilted (fun y ↦ ∑ c : F, J' c * (((χF c.val) y : ℤ) : ℝ)) := by
    rw [hpin _ fun x s ↦ by rcases Int.units_eq_one_or s with rfl | rfl <;> simp]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [mul_apply, Units.val_mul, Int.cast_mul, hχ]
    simp [hext]
  rw [h4, h2 u v, h2 u o, h2 v o, h1 u, h1 v, h1 o]
  exact key

/-- By Lebowitz' inequality the covariance of two bonds is at most the sum of the correlations of
an end of the first bond with the two ends of the second. -/
private lemma covariance_bond_le {β : ℝ} (hβ : 0 ≤ β) (e : Sym2 V) {e' : Sym2 V}
    (he' : e' ∈ G.edgeFinset) :
    covariance (fun x : V → ℤˣ ↦ (e.map fun v ↦ (x v : ℝ)).mul)
        (fun x ↦ (e'.map fun v ↦ (x v : ℝ)).mul)
        (Measure.count.tilted (G.isingEnergy 0 fun _ ↦ β)) ≤
      ∑ a, if a ∈ e' then ⟪σσ e.out.1 a⟫[0, fun _ ↦ β] else 0 := by
  have hJ : ∀ e ∈ G.edgeSet, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy 0 fun _ ↦ β)) :=
    isProbabilityMeasure_tilted .of_finite
  have hI := G.integral_spin_mul_spin_mem_Icc_isingEnergy hJ
  have hrep : e = s(e.out.1, e.out.2) := (Quot.out_eq e).symm
  induction e' using Sym2.ind with
  | _ o w =>
    have hne : o ≠ w := (G.mem_edgeSet.1 (mem_edgeFinset.1 he')).ne
    have hsum : (∑ a, if a ∈ s(o, w) then ⟪σσ e.out.1 a⟫[0, fun _ ↦ β] else 0) =
        ⟪σσ e.out.1 o⟫[0, fun _ ↦ β] + ⟪σσ e.out.1 w⟫[0, fun _ ↦ β] := by
      rw [← sum_filter, ← sum_pair (f := fun a ↦ ⟪σσ e.out.1 a⟫[0, fun _ ↦ β]) hne]
      exact sum_congr (by ext; simp) fun _ _ ↦ rfl
    rw [hsum]
    have hmap (x : V → ℤˣ) : (e.map fun v ↦ (x v : ℝ)).mul =
        (x e.out.1 : ℝ) * (x e.out.2 : ℝ) := by
      conv_lhs => rw [hrep]
      simp
    rw [covariance_eq_sub .of_discrete .of_discrete]
    simp only [Pi.mul_apply, hmap, Sym2.map_mk, Sym2.mul_mk, ← mul_assoc]
    have key := G.lebowitz_inequality_isingEnergy hJ o e.out.1 e.out.2 w
    have h1 := hI e.out.1 o
    have h2 := hI e.out.2 w
    have h3 := hI e.out.2 o
    have h4 := hI e.out.1 w
    have h5 := hI o w
    refine key.trans (add_le_add ?_ ?_)
    · refine (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg h4.1 h5.1)) h2.1).trans ?_
      exact mul_le_of_le_one_right h1.1 h2.2
    · refine (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg h2.1 h5.1)) h4.1).trans ?_
      exact mul_le_of_le_one_left h4.1 h3.2

omit [DecidableEq V] in
/-- **The variance of the number of agreeing bonds is linear in the volume.** Without field and
with coupling `β ≥ 0`, if the correlations of every site with all sites add up to at most `χ` and
every site has at most `D` neighbours, then the variance of `∑_{uv} σ_u σ_v` is at most
`D² χ |V|`. -/
theorem variance_sum_edges_isingEnergy_le [DecidableRel G.Adj] {β χ : ℝ} (hβ : 0 ≤ β) {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (hχ : ∀ u, ∑ z, ⟪σσ u z⟫[0, fun _ ↦ β] ≤ χ) :
    variance (fun x : V → ℤˣ ↦ ∑ e ∈ G.edgeFinset, (e.map fun v ↦ (x v : ℝ)).mul)
      (Measure.count.tilted (G.isingEnergy 0 fun _ ↦ β)) ≤ D ^ 2 * χ * Fintype.card V := by
  classical
  have hJ : ∀ e ∈ G.edgeSet, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have : IsProbabilityMeasure (Measure.count.tilted (G.isingEnergy 0 fun _ ↦ β)) :=
    isProbabilityMeasure_tilted .of_finite
  have hI := G.integral_spin_mul_spin_mem_Icc_isingEnergy hJ
  have hrow (e : Sym2 V) : ∑ e' ∈ G.edgeFinset,
      covariance (fun x : V → ℤˣ ↦ (e.map fun v ↦ (x v : ℝ)).mul)
        (fun x ↦ (e'.map fun v ↦ (x v : ℝ)).mul)
        (Measure.count.tilted (G.isingEnergy 0 fun _ ↦ β)) ≤ D * χ := by
    refine (sum_le_sum fun e' he' ↦ G.covariance_bond_le hβ e he').trans ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum fun a _ ↦ ?_) ((mul_sum univ
      (fun a ↦ ⟪σσ e.out.1 a⟫[0, fun _ ↦ β]) (D : ℝ)).symm.trans_le
      (mul_le_mul_of_nonneg_left (hχ _) (Nat.cast_nonneg _)))
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.incidenceFinset_eq_filter,
      G.card_incidenceFinset_eq_degree]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD a)) (hI _ _).1
  have hcard : #G.edgeFinset ≤ D * Fintype.card V := by
    have h := (G.sum_degrees_eq_twice_card_edges).symm.trans_le (sum_le_sum fun v _ ↦ hD v)
    rw [sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card V)] at h
    have h2 : 2 * #G.edgeFinset ≤ D * Fintype.card V := by convert h
    omega
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · have h0 : G.edgeFinset = ∅ := card_eq_zero.1 (by simpa using hcard)
    simp only [h0, sum_empty, Fintype.card_eq_zero, Nat.cast_zero, mul_zero]
    exact (variance_zero _).le
  have hχ0 : 0 ≤ χ := (sum_nonneg fun z _ ↦ (hI v z).1).trans (hχ v)
  rw [variance_fun_sum' fun _ _ ↦ .of_discrete]
  refine (sum_le_sum fun e _ ↦ hrow e).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard)
    (mul_nonneg (Nat.cast_nonneg _) hχ0)).trans_eq ?_
  push_cast
  ring

end SimpleGraph
