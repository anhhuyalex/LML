/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Topology.Algebra.Ring.Basic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Coefficients of polynomials converging on an infinite set

`TauCeti.tendsto_coeff_of_tendsto_eval` deduces the convergence of the coefficients of polynomials
of bounded degree from their convergence at every point. Interpolation only needs finitely many
points, so convergence on any infinite set suffices. A two-variable version follows.

## Main results

* `Polynomial.tendsto_coeff_of_tendsto_eval_of_infinite`
* `Polynomial.tendsto_coeff_coeff_of_tendsto_eval_of_infinite`
-/

public section

open Filter Topology

namespace Polynomial

variable {F κ : Type*} [Field F] [TopologicalSpace F] [IsSemitopologicalRing F] {l : Filter κ}

/-- Polynomials of bounded degree which converge at the points of an infinite set have convergent
coefficients. -/
theorem tendsto_coeff_of_tendsto_eval_of_infinite {p : κ → F[X]} {q : F[X]} {d : ℕ} {T : Set F}
    (hT : T.Infinite) (hp : ∀ᶠ i in l, (p i).natDegree ≤ d)
    (hc : ∀ s ∈ T, Tendsto (fun i ↦ (p i).eval s) l (𝓝 (q.eval s))) (k : ℕ) :
    Tendsto (fun i ↦ (p i).coeff k) l (𝓝 (q.coeff k)) := by
  classical
  set x : ℕ → F := fun n ↦ (hT.natEmbedding T n : F) with hx
  set s := Finset.range (max d q.natDegree + 1) with hs
  have hdeg {r : F[X]} (hr : r.natDegree ≤ max d q.natDegree) : r.degree < s.card := by
    rw [hs, Finset.card_range]
    exact mem_degreeLT.mp (mem_degreeLT_succ_iff_natDegree_le.mpr hr)
  have hinj : Set.InjOn x s :=
    (Subtype.val_injective.comp (hT.natEmbedding T).injective).injOn
  rw [← Lagrange.sum_coeff_basis_mul_eval hinj (hdeg (r := q) (le_max_right _ _)) k]
  refine (tendsto_finsetSum s fun i _ ↦
    (hc (x i) (hT.natEmbedding T i).property).const_mul ((Lagrange.basis s x i).coeff k)).congr' ?_
  filter_upwards [hp] with i hi
  exact Lagrange.sum_coeff_basis_mul_eval hinj (hdeg (r := p i) (hi.trans (le_max_left _ _))) k

/-- The two-variable version: polynomials `p i` in `Y` over `F[X]`, of bounded degree in `Y` and
with coefficients of bounded degree in `X`, which converge on a product of two infinite sets have
convergent coefficients. -/
theorem tendsto_coeff_coeff_of_tendsto_eval_of_infinite {p : κ → F[X][X]} {q : F[X][X]}
    {d D : ℕ} {S T : Set F} (hS : S.Infinite) (hT : T.Infinite)
    (hp : ∀ᶠ i in l, (p i).natDegree ≤ D) (hp' : ∀ᶠ i in l, ∀ j, ((p i).coeff j).natDegree ≤ d)
    (hc : ∀ x ∈ S, ∀ y ∈ T, Tendsto (fun i ↦ (p i).eval₂ (evalRingHom x) y) l
      (𝓝 (q.eval₂ (evalRingHom x) y))) (j k : ℕ) :
    Tendsto (fun i ↦ ((p i).coeff j).coeff k) l (𝓝 ((q.coeff j).coeff k)) := by
  refine tendsto_coeff_of_tendsto_eval_of_infinite hS (hp'.mono fun i hi ↦ hi j)
    (fun x hx ↦ ?_) k
  have h := tendsto_coeff_of_tendsto_eval_of_infinite (p := fun i ↦ (p i).map (evalRingHom x))
    (q := q.map (evalRingHom x)) (d := D) hT
    (hp.mono fun i hi ↦ natDegree_map_le.trans hi)
    (fun y hy ↦ by simpa only [eval_map] using hc x hx y hy) j
  simpa only [coeff_map, coe_evalRingHom] using h

end Polynomial
