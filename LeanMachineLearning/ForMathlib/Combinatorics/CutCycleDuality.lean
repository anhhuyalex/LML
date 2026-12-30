/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Cuts and cycles of a pair of dual incidences

Two incidences `p : E → V × V` and `d : E → W × W` on the same set `E` of bonds are *dual* when
their coboundaries are orthogonal over `ZMod 2`, both are connected, and Euler's formula
`|V| + |W| = |E| + 2` holds, as for a connected planar multigraph and its dual. Then a set of bonds
is a cut of `p` exactly when it is a cycle of `d`. No embedding in the plane is needed.

## Main results

* `exists_add_eq_iff_forall_sum_mul_add_eq_zero`: the cuts of `p` are the cycles of `d`.

This is the classical duality of cut and cycle spaces (H. Whitney, *Non-separable and planar
graphs*, Trans. Amer. Math. Soc. 34 (1932), 339–362).
-/

public section

open Finset Module

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]

/-- The coboundary of a connected incidence has rank one less than the number of vertices. -/
private lemma finrank_range_coboundary {E : Type*} [Nonempty V] (p : E → V × V)
    (hp : ∀ x : V → ZMod 2, (∀ e, x (p e).1 = x (p e).2) → ∀ a b, x a = x b) :
    finrank (ZMod 2) (LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) (fun e ↦ (p e).1) +
      LinearMap.funLeft (ZMod 2) (ZMod 2) fun e ↦ (p e).2)) + 1 = Fintype.card V := by
  set δ := LinearMap.funLeft (ZMod 2) (ZMod 2) (fun e ↦ (p e).1) +
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun e ↦ (p e).2 with hδ
  have hker : LinearMap.ker δ = Submodule.span (ZMod 2) {1} := by
    refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · obtain ⟨a⟩ := ‹Nonempty V›
      have h := hp x fun e ↦ CharTwo.add_eq_zero.1 (by
        simpa [hδ, LinearMap.funLeft_apply] using congrFun hx e)
      exact Submodule.mem_span_singleton.2 ⟨x a, funext fun b ↦ by simp [h a b]⟩
    · refine LinearMap.mem_ker.2 (funext fun e ↦ ?_)
      simp [hδ, LinearMap.funLeft_apply, CharTwo.add_self_eq_zero]
  have h := δ.finrank_range_add_finrank_ker
  rwa [hker, finrank_span_singleton (one_ne_zero' (V → ZMod 2)), finrank_fintype_fun_eq_card] at h

/-- **The cuts of a connected incidence are the cycles of its dual.** -/
theorem exists_add_eq_iff_forall_sum_mul_add_eq_zero [Nonempty V] [Nonempty W]
    (p : E → V × V) (d : E → W × W)
    (horth : ∀ (x : V → ZMod 2) (y : W → ZMod 2),
      ∑ e, (x (p e).1 + x (p e).2) * (y (d e).1 + y (d e).2) = 0)
    (hp : ∀ x : V → ZMod 2, (∀ e, x (p e).1 = x (p e).2) → ∀ a b, x a = x b)
    (hd : ∀ y : W → ZMod 2, (∀ e, y (d e).1 = y (d e).2) → ∀ a b, y a = y b)
    (hcard : Fintype.card V + Fintype.card W = Fintype.card E + 2) (ε : E → ZMod 2) :
    (∃ x : V → ZMod 2, ∀ e, x (p e).1 + x (p e).2 = ε e) ↔
      ∀ y : W → ZMod 2, ∑ e, ε e * (y (d e).1 + y (d e).2) = 0 := by
  classical
  set B : LinearMap.BilinForm (ZMod 2) (E → ZMod 2) := Matrix.toBilin' 1 with hB
  have hBapply (u v : E → ZMod 2) : B u v = ∑ e, u e * v e := by
    rw [hB, Matrix.toBilin'_apply', Matrix.one_mulVec, dotProduct]
  have hnd : B.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)
  set δp := LinearMap.funLeft (ZMod 2) (ZMod 2) (fun e ↦ (p e).1) +
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun e ↦ (p e).2 with hδp
  set δd := LinearMap.funLeft (ZMod 2) (ZMod 2) (fun e ↦ (d e).1) +
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun e ↦ (d e).2 with hδd
  have heq : LinearMap.range δp = B.orthogonal (LinearMap.range δd) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      change B _ _ = 0
      rw [hBapply]
      simpa [hδp, hδd, LinearMap.funLeft_apply, mul_comm] using horth x y
    · rw [LinearMap.BilinForm.finrank_orthogonal hnd, finrank_fintype_fun_eq_card]
      have h1 := finrank_range_coboundary p hp
      have h2 := finrank_range_coboundary d hd
      rw [← hδp] at h1
      rw [← hδd] at h2
      omega
  have h : ε ∈ LinearMap.range δp ↔ ε ∈ B.orthogonal (LinearMap.range δd) := by rw [heq]
  refine (Iff.trans ?_ h).trans ?_
  · exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, funext hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, congrFun hx⟩⟩
  · refine ⟨fun h y ↦ ?_, fun h _ ⟨y, hy⟩ ↦ ?_⟩
    · have := h (δd y) ⟨y, rfl⟩
      change B _ _ = 0 at this
      rw [hBapply] at this
      simpa [hδd, LinearMap.funLeft_apply, mul_comm] using this
    · change B _ _ = 0
      rw [hBapply, ← hy]
      simpa [hδd, LinearMap.funLeft_apply, mul_comm] using h y
