/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Derivations of algebras of functions with square roots

Let `A` be an algebra of real functions on a set `X` that contains `√f` with `f`, where `√r = 0` for
`r ≤ 0`. Every derivation of `A` is zero. Indeed `f - f x = a² - b²` with functions `a` and `b` in
`A` that vanish at `x`, and `D (a²) = 2 a D a` vanishes at `x`. Neither a topology on `A` nor the
continuity of the derivation is needed. Smooth functions have derivations because the square root of
a smooth function need not be smooth.

## Main results

* `Derivation.eq_zero_of_forall_exists_sqrt`: the general statement.
* `ContinuousMap.derivation_eq_zero`, `BoundedContinuousFunction.derivation_eq_zero`: the algebras
  of all and of all bounded continuous functions.
-/

public section

/-- **An algebra of real functions that is closed under square roots has no derivation but zero.**
The algebra is given by an injective homomorphism `Φ` to the functions on `X`. -/
theorem Derivation.eq_zero_of_forall_exists_sqrt {X A : Type*} [CommRing A] [Algebra ℝ A]
    {Φ : A →ₐ[ℝ] X → ℝ} (hΦ : Function.Injective Φ) (hs : ∀ f, ∃ g, ∀ x, Φ g x = √(Φ f x))
    (D : Derivation ℝ A A) : D = 0 := by
  ext f
  refine hΦ (funext fun x ↦ ?_)
  set g := f - algebraMap ℝ A (Φ f x) with hg
  have hgx : Φ g x = 0 := by simp [hg]
  obtain ⟨a, ha⟩ := hs g
  obtain ⟨b, hb⟩ := hs (-g)
  have hab : g = a * a - b * b := by
    refine hΦ (funext fun y ↦ ?_)
    rw [map_sub Φ (a * a)]
    simp only [map_mul, map_neg, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, ha, hb]
    rcases le_total 0 (Φ g y) with h | h
    · simp [Real.mul_self_sqrt h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]
    · simp [Real.mul_self_sqrt (neg_nonneg.2 h), Real.sqrt_eq_zero_of_nonpos h]
  have hD : D f = D g := by simp [hg]
  have hax : Φ a x = 0 := by simp [ha, hgx]
  have hbx : Φ b x = 0 := by simp [hb, hgx]
  simp [hD, hab, hax, hbx]

/-- Every derivation of the algebra of real continuous functions on a topological space is zero. -/
theorem ContinuousMap.derivation_eq_zero {X : Type*} [TopologicalSpace X]
    (D : Derivation ℝ C(X, ℝ) C(X, ℝ)) : D = 0 :=
  D.eq_zero_of_forall_exists_sqrt (Φ := FunLike.coeAlgHom ℝ C(X, ℝ)) DFunLike.coe_injective
    fun f ↦ ⟨⟨fun x ↦ √(f x), f.continuous.sqrt⟩, fun _ ↦ rfl⟩

open scoped BoundedContinuousFunction in
/-- Every derivation of the algebra of real bounded continuous functions on a topological space is
zero. -/
theorem BoundedContinuousFunction.derivation_eq_zero {X : Type*} [TopologicalSpace X]
    (D : Derivation ℝ (X →ᵇ ℝ) (X →ᵇ ℝ)) : D = 0 := by
  refine D.eq_zero_of_forall_exists_sqrt (Φ := FunLike.coeAlgHom ℝ (X →ᵇ ℝ))
    DFunLike.coe_injective fun f ↦
      ⟨.ofNormedAddCommGroup (fun x ↦ √(f x)) f.continuous.sqrt √‖f‖ fun x ↦ ?_, fun _ ↦ rfl⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self _).trans (f.norm_coe_le_norm x))
