/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Semigroups.BakryEmery
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.Derivation

/-!
# The chain rule for the carré du champ

Let `L` be a linear operator on a commutative real algebra and `Γ` its carré du champ. The chain
rule `Γ(f, φ ∘ g) = Γ(f, g) φ' ∘ g` for the single function `φ(x) = x²` already says that `Γ(f, ·)`
is a derivation. If zero is the only derivation of the algebra, then `Γ = 0`; hence `L` is a
derivation too, and `L = 0`.

This applies to the algebra of bounded continuous functions on any space, and in particular to all
functions on a finite set. So the generator of a Markov semigroup whose carré du champ satisfies the
chain rule is never defined on all bounded continuous functions, unless it is zero. The
proof of the logarithmic Sobolev inequality from the Bakry–Émery criterion and the chain rule needs
an unbounded generator.

## Main results

* `LinearMap.eq_zero_of_carreDuChamp_mul_self`: the statement for an algebra without derivations.
* `BoundedContinuousFunction.eq_zero_of_carreDuChamp_mul_self`: bounded continuous functions.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 3.19.
-/

public section

section

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- If the carré du champ of a linear operator satisfies the chain rule for squares, then it
satisfies the Leibniz rule. -/
theorem carreDuChamp_mul_right_of_mul_self {L : A →ₗ[ℝ] A}
    (h : ∀ f g, carreDuChamp L f (g * g) = (2 : ℝ) • (g * carreDuChamp L f g)) (f g k : A) :
    carreDuChamp L f (g * k) = g * carreDuChamp L f k + k * carreDuChamp L f g := by
  have hadd (a b : A) : carreDuChamp L f (a + b) = carreDuChamp L f a + carreDuChamp L f b := by
    simp only [carreDuChamp_def, mul_add, add_mul, map_add, ← smul_add]
    congr 1
    ring
  have h1 := h f (g + k)
  have hsq : (g + k) * (g + k) = g * g + (g * k + g * k) + k * k := by ring
  simp only [hsq, hadd, h f g, h f k] at h1
  refine smul_right_injective A (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at h1 ⊢
  linear_combination h1

/-- **The chain rule forces the operator to vanish on an algebra without derivations.** -/
theorem LinearMap.eq_zero_of_carreDuChamp_mul_self (hA : ∀ D : Derivation ℝ A A, D = 0)
    {L : A →ₗ[ℝ] A}
    (h : ∀ f g, carreDuChamp L f (g * g) = (2 : ℝ) • (g * carreDuChamp L f g)) : L = 0 := by
  have hΓ (f g : A) : carreDuChamp L f g = 0 := by
    let Γ : A →ₗ[ℝ] A := (2⁻¹ : ℝ) • (L ∘ₗ LinearMap.mulLeft ℝ f - LinearMap.mulLeft ℝ f ∘ₗ L -
      LinearMap.mulRight ℝ (L f))
    have hΓ (k : A) : Γ k = carreDuChamp L f k := by simp [Γ, carreDuChamp_def]
    rw [← hΓ]
    exact DFunLike.congr_fun (hA (.mk' Γ fun a b ↦ by
      simpa [hΓ] using carreDuChamp_mul_right_of_mul_self h f a b)) g
  ext f
  refine DFunLike.congr_fun (hA (.mk' L fun a b ↦ ?_)) f
  have h2 := hΓ a b
  rw [carreDuChamp_def, smul_eq_zero_iff_right (by norm_num)] at h2
  simp only [smul_eq_mul]
  linear_combination h2

end

open scoped BoundedContinuousFunction in
/-- **No nonzero operator on all bounded continuous functions satisfies the chain rule** (a remark
on van Handel, Problem 3.19): if the carré du champ of a linear operator `L` on the bounded
continuous functions satisfies `Γ(f, g²) = 2 g Γ(f, g)`, then `L = 0`. The operator is not assumed
to be bounded. -/
theorem BoundedContinuousFunction.eq_zero_of_carreDuChamp_mul_self {X : Type*} [TopologicalSpace X]
    {L : (X →ᵇ ℝ) →ₗ[ℝ] X →ᵇ ℝ}
    (h : ∀ f g, carreDuChamp L f (g * g) = (2 : ℝ) • (g * carreDuChamp L f g)) : L = 0 :=
  LinearMap.eq_zero_of_carreDuChamp_mul_self derivation_eq_zero h
