/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# Covariances of the Gaussian reference for centered overlaps

The pair coordinate and the two endpoint coordinates form a centered Gaussian
linear form. Its covariance counts common pair and endpoint labels. This calculation
does not use the SK model or an ordering on the replica set.

* `ProbabilityTheory.gaussian_overlap_reference`: `U_xy + U_x + U_y` (with variances `a`, `b`) is a
  centered Gaussian family, with covariance `a 1[p = q] + b · #(common endpoint labels)`.
* `ProbabilityTheory.gaussian_overlap_covariance_of_lt`: for ordered pairs, the three cases of
  Talagrand's discussion after (1.295).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real Matrix

namespace ProbabilityTheory

variable {R : Type*} [Fintype R]

/-- The Gaussian variable `U_xy + U_x + U_y` of the pair `p = (x, y)`, where `z` contains the
standard Gaussian variables of all pairs and of all labels. -/
local notation "U[" a ", " b ", " p ", " z "]" =>
  Real.sqrt a * z (Sum.inl p) + Real.sqrt b * z (Sum.inr (Prod.fst p)) +
    Real.sqrt b * z (Sum.inr (Prod.snd p))

/-- The law of the independent standard Gaussian variables of all pairs and of all labels. -/
local notation "P" => Measure.pi fun _ : (R × R) ⊕ R => gaussianReal 0 1

/-- The centered Gaussian family `U_xy + U_x + U_y` and its covariance, including
repeated endpoint labels. No replica order or spin-glass hypothesis is needed. -/
theorem gaussian_overlap_reference [DecidableEq R] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasGaussianLaw (fun z (p : R × R) => U[a, b, p, z]) P ∧
      (∀ p : R × R, ∫ z, U[a, b, p, z] ∂P = 0) ∧ ∀ p q : R × R,
        ∫ z, U[a, b, p, z] * U[a, b, q, z] ∂P = (if p = q then a else 0) + b *
          ((if p.1 = q.1 then 1 else 0) + (if p.1 = q.2 then 1 else 0) +
            (if p.2 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0)) := by
  let c := fun p : R × R =>
    (Pi.single (.inl p) (Real.sqrt a) : (R × R) ⊕ R → ℝ) +
      Pi.single (.inr p.1) (Real.sqrt b) + Pi.single (.inr p.2) (Real.sqrt b)
  have hlin (p : R × R) (z : (R × R) ⊕ R → ℝ) : U[a, b, p, z] = c p ⬝ᵥ z := by
    simp [c, add_dotProduct]
  refine ⟨?_, ?_, fun p q => ?_⟩
  · simpa only [hlin] using hasGaussianLaw_dotProduct_family c
  · intro p
    simp_rw [hlin]
    exact integral_dotProduct_pi_gaussianReal (c p)
  simp_rw [hlin]
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
  simp [c, dotProduct_add, Pi.single_apply, add_mul, mul_add, ite_mul, mul_ite, ← sq,
    Real.sq_sqrt ha, Real.sq_sqrt hb, eq_comm]
  ring

/-- For ordered distinct pairs, the covariance has the three cases in Talagrand's
discussion after (1.295): identical pairs, one common endpoint, or disjoint pairs. -/
theorem gaussian_overlap_covariance_of_lt [LinearOrder R] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (p q : R × R) (hp : p.1 < p.2) (hq : q.1 < q.2) :
    ∫ z, U[a, b, p, z] * U[a, b, q, z] ∂P =
      if p = q then a + 2 * b else
        if (({p.1, p.2} : Finset R) ∩ {q.1, q.2}).Nonempty then b else 0 := by
  rw [(gaussian_overlap_reference ha hb).2.2 p q]
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  dsimp only at hp hq ⊢
  have hne : (({x, y} : Finset R) ∩ {u, v}).Nonempty ↔ x = u ∨ x = v ∨ y = u ∨ y = v := by
    refine ⟨fun ⟨z, hz⟩ => ?_, ?_⟩
    · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      grind
    · rintro (h | h | h | h)
      exacts [⟨x, by simp [h]⟩, ⟨x, by simp [h]⟩, ⟨y, by simp [h]⟩, ⟨y, by simp [h]⟩]
  simp only [Prod.mk.injEq, hne]
  grind

end ProbabilityTheory
