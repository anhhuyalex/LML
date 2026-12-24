/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Weierstrass approximation by multivariate polynomials

The Stone-Weierstrass theorem for the subalgebra of polynomials in the coordinates of `S → ℝ`,
on any compact set (`ContinuousMap.exists_mvPolynomial_abs_sub_lt`), and the bound of a continuous
function on a cube (`Continuous.exists_abs_le_of_forall_abs_le`).
-/

@[expose] public section

open MvPolynomial

/-- A continuous function of finitely or infinitely many reals is bounded on the cube of the points
whose coordinates are all at most `C` in absolute value. -/
theorem _root_.Continuous.exists_abs_le_of_forall_abs_le {J : Type*} {V : (J → ℝ) → ℝ}
    (hV : Continuous V) (C : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : J → ℝ, (∀ j, |y j| ≤ C) → |V y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : J =>
    isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hV.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun y hy =>
    (hM y fun j _ => abs_le.1 (hy j)).trans (le_max_left _ _)⟩

namespace ContinuousMap

variable {S : Type*}

/-- **Weierstrass approximation by multivariate polynomials on a compact set.** A continuous
function on a finite-dimensional space `S → ℝ` is uniformly approximated on a compact set by
polynomials in the coordinates. -/
theorem exists_mvPolynomial_abs_sub_lt {f : (S → ℝ) → ℝ} (hf : Continuous f) {K : Set (S → ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial S ℝ, ∀ x ∈ K, |MvPolynomial.eval x P - f x| < ε := by
  let coord : S → C(S → ℝ, ℝ) := fun s => ⟨fun x => x s, continuous_apply s⟩
  have e : ∀ (x : S → ℝ) (Q : MvPolynomial S ℝ),
      (MvPolynomial.aeval coord Q) x = MvPolynomial.eval x Q := fun x Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp => simp [hp, coord]
  let A : Subalgebra ℝ C(S → ℝ, ℝ) := (MvPolynomial.aeval coord).range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hxy
    refine ⟨_, ⟨coord s, ⟨MvPolynomial.X s, by simp⟩, rfl⟩, ?_⟩
    simpa [coord] using hs
  obtain ⟨g, hgA, hg⟩ := exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (A := A) hsep ⟨f, hf⟩ hK hε
  obtain ⟨P, rfl⟩ := hgA
  refine ⟨P, fun x hx => ?_⟩
  have := hg x hx
  simpa [e x P, Real.norm_eq_abs] using this

end ContinuousMap
