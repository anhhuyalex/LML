/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Finpartition
public import TauCeti.MeasureTheory.Integral.OddSymmetric
public import Mathlib.Probability.Moments.Basic

/-!
# Joint moments and centering

This file defines finite joint moments independently of cumulants and Gaussianity.  Indexing by an
arbitrary finite type keeps repeated observables distinct and makes reindexing explicit.

The external declarations used here are verified in `Renormalization/APIAudit.lean`.

Deferred proof reference: Mathlib's Bochner-integral API is documented in
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/Bochner/Basic.html>.
Every deferred theorem below also gives its informal proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Renormalization

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The moment of the observables indexed by a finite block `B`. -/
def blockMoment (μ : Measure Ω) (X : ι → Ω → ℝ) (B : Finset ι) : ℝ :=
  ∫ ω, ∏ i ∈ B, X i ω ∂μ

/-- The defining formula of `blockMoment`, for rewriting. -/
theorem blockMoment_def (μ : Measure Ω) (X : ι → Ω → ℝ) (B : Finset ι) :
    blockMoment μ X B =
      ∫ ω, ∏ i ∈ B, X i ω ∂μ := rfl

/-- The joint moment of a family indexed by a finite type. -/
def jointMoment [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ :=
  blockMoment μ X Finset.univ

/-- The defining formula of `jointMoment`, for rewriting. -/
theorem jointMoment_def [Fintype ι] (μ : Measure Ω) (X : ι → Ω → ℝ) :
    jointMoment μ X =
      blockMoment μ X Finset.univ := rfl

/-- All finite products drawn from `X` are integrable.  This is the reusable hypothesis for
multilinearity and independence arguments. -/
def HasFiniteJointMoments (μ : Measure Ω) (X : ι → Ω → ℝ) : Prop :=
  ∀ B : Finset ι, Integrable (fun ω ↦ ∏ i ∈ B, X i ω) μ

/-- The centered version of a real-valued observable. -/
def center (μ : Measure Ω) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ X ω - ∫ x, X x ∂μ

/-- The empty joint moment is one under a probability measure; the index type is any empty finite
type.

Informal proof: the product over an empty index type is the constant one function, whose integral
is the mass of the whole space; that mass is one for a probability measure. -/
@[simp]
theorem jointMoment_zero [Fintype ι] [IsEmpty ι] [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) :
    jointMoment μ X = 1 := by
  dsimp [jointMoment, blockMoment]
  simp

/-- A one-variable joint moment is its expectation; the index type is any one-element type.

Informal proof: `Finset.univ` of a one-element type is the singleton of its default element, so
the product reduces to `X default`. -/
theorem jointMoment_one [Fintype ι] [Unique ι] (X : ι → Ω → ℝ) :
    jointMoment μ X = ∫ ω, X default ω ∂μ := by
  dsimp [jointMoment, blockMoment]
  simp

/-- Reindexing a joint moment by an equivalence does not change it.

Informal proof: map `Finset.univ` along `e`, use `Finset.prod_equiv`, and observe that the two
integrands agree pointwise. -/
theorem jointMoment_perm [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (X : ι → Ω → ℝ) :
    jointMoment μ (fun j ↦ X (e.symm j)) = jointMoment μ X := by
  dsimp [jointMoment, blockMoment]
  congr 1
  ext ω
  exact Finset.prod_equiv e.symm (by simp) (by simp)

/-- Replacing every observable by an almost-everywhere equal one preserves the joint moment.

Informal proof: intersect the finitely many full-measure sets on which `X i = Y i`; on that
intersection the finite products, hence their integrals, agree. -/
theorem jointMoment_congr_ae [Fintype ι] {X Y : ι → Ω → ℝ}
    (hXY : ∀ i, X i =ᵐ[μ] Y i) :
    jointMoment μ X = jointMoment μ Y := by
  dsimp [jointMoment, blockMoment]
  apply MeasureTheory.integral_congr_ae
  have h : ∀ᵐ ω ∂μ, ∀ i, X i ω = Y i ω := ae_all_iff.mpr hXY
  filter_upwards [h] with ω hω
  apply Finset.prod_congr rfl
  intro i _
  exact hω i

/-- A block moment of an odd number of odd observables vanishes under a negation-invariant law.
No integrability is needed (`MeasureTheory.integral_eq_zero_of_odd`).

Informal proof: under `z ↦ -z` the product of the `|B|` odd factors changes by `(-1)^|B| = -1`,
and the law is invariant, so the integral equals its own negative. -/
theorem blockMoment_eq_zero_of_odd {E : Type*} [MeasurableSpace E] [InvolutiveNeg E]
    [MeasurableNeg E] (ν : Measure E) [ν.IsNegInvariant] {X : ι → E → ℝ}
    (hX : ∀ i, Function.Odd (X i)) {B : Finset ι} (hB : Odd B.card) :
    blockMoment ν X B = 0 :=
  integral_eq_zero_of_odd (μ := ν) <| ae_of_all _ fun z => by
    rw [Finset.prod_congr rfl fun i _ => hX i z, Finset.prod_neg, hB.neg_one_pow, neg_one_mul]

/-- A joint moment of an odd number of odd observables vanishes under a negation-invariant law. -/
theorem jointMoment_eq_zero_of_odd [Fintype ι] {E : Type*} [MeasurableSpace E] [InvolutiveNeg E]
    [MeasurableNeg E] (ν : Measure E) [ν.IsNegInvariant] {X : ι → E → ℝ}
    (hX : ∀ i, Function.Odd (X i)) (hι : Odd (Fintype.card ι)) :
    jointMoment ν X = 0 :=
  blockMoment_eq_zero_of_odd ν hX (by simpa using hι)

/-- An integrable observable has centered expectation zero.

Informal proof: split the integral of the difference, integrate the constant using the probability
mass one, and cancel the two copies of the expectation. -/
theorem integral_center [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) :
    ∫ ω, center μ X ω ∂μ = 0 := by
  dsimp [center]
  have h_const : Integrable (fun _ : Ω ↦ ∫ x, X x ∂μ) μ := integrable_const _
  rw [integral_sub hX h_const]
  simp [integral_const]

end Renormalization

end

end
