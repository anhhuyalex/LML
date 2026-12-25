/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Basic
public import LeanMachineLearning.Optimization.Renormalization.FinpartitionMatching
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Joint cumulants and connected correlators

Joint cumulants are defined by the Möbius transform of block moments.  The finite-partition layer
therefore contains all combinatorial coefficients, while this file only supplies probability and
integrability hypotheses.

Deferred proof references:

* G.-C. Rota, Möbius inversion: <https://doi.org/10.1007/BF00531932>.
* Mathlib's analytic MGF theorem:
  <https://github.com/leanprover-community/mathlib4/blob/abb22825db7e020c94f38a007ae3fffe6c3a7532/Mathlib/Probability/Moments/MGFAnalytic.lean>.

Each deferred theorem includes an informal proof specialized to its statement.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Renormalization

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The cumulant associated with a block of positions.  The Möbius transform makes sense for an
arbitrary measure; probability normalization is imposed only by the theorems that need it. -/
def blockCumulant [DecidableEq ι] (μ : Measure Ω)
    (X : ι → Ω → ℝ) (B : Finset ι) : ℝ :=
  Finpartition.cumulantTransform (blockMoment μ X) B

/-- The joint cumulant, or connected correlator, of a finite family of observables. -/
def jointCumulant [Fintype ι] [DecidableEq ι] (μ : Measure Ω) (X : ι → Ω → ℝ) : ℝ :=
  blockCumulant μ X Finset.univ

/-- The zeroth joint cumulant is zero; the index type is any empty finite type.

Informal proof: `jointCumulant` evaluates `cumulantTransform` on the empty set, where its defining
convention is zero. -/
@[simp]
theorem jointCumulant_zero [Fintype ι] [IsEmpty ι] [DecidableEq ι] (X : ι → Ω → ℝ) :
    jointCumulant μ X = 0 := by
  simp [jointCumulant, blockCumulant, Finpartition.cumulantTransform, Finset.univ_eq_empty]

/-- The cumulant transform on a finite set `B` is the cumulant transform on the full subtype `B`.
This is `Finpartition.cumulantTransform_map` for the inclusion of `B`. -/
lemma cumulantTransform_subtype [DecidableEq ι] (B : Finset ι) {R : Type*} [CommRing R]
    (f : Finset ι → R) :
    Finpartition.cumulantTransform f B =
      Finpartition.cumulantTransform
        (fun s : Finset B ↦ f (s.map (Function.Embedding.subtype _))) Finset.univ := by
  rw [← Finpartition.cumulantTransform_map (Function.Embedding.subtype (· ∈ B)) f Finset.univ,
    Finset.univ_eq_attach, Finset.attach_map_val]

/-- The block moment of a family `X` on a subset of `B` equals the block moment of the
restricted family `X|_B`.

Informal proof: The product of `X i` over a subset is the same whether indexed in `ι` or in the
subtype `B`. -/
lemma blockMoment_subtype (X : ι → Ω → ℝ) (B : Finset ι) (s : Finset B) :
    blockMoment μ X (s.map (Function.Embedding.subtype (· ∈ B))) =
      blockMoment μ (fun i : B ↦ X i.val) s := by
  -- Both sides are integrals over `ω` of a pointwise product, so compare the integrands.
  dsimp [blockMoment]
  congr 1
  ext ω
  -- A product over the mapped block reindexes to `s` by `Finset.prod_map`.
  exact Finset.prod_map s (Function.Embedding.subtype (· ∈ B)) (fun i : ι ↦ X i ω)

theorem blockCumulant_eq_jointCumulant_subtype [DecidableEq ι]
    (X : ι → Ω → ℝ) (B : Finset ι) :
    blockCumulant μ X B = jointCumulant μ (fun i : B ↦ X i.val) := by
  dsimp [blockCumulant, jointCumulant]
  rw [cumulantTransform_subtype B]
  congr 1
  ext s
  rw [blockMoment_subtype]

/-- A joint moment is the block moment on the universal set.

Informal proof: The joint moment is defined as the integral of the product of all `X i`, which
matches `blockMoment` on `univ`. -/
lemma jointMoment_eq_blockMoment_univ [Fintype ι] (X : ι → Ω → ℝ) :
    jointMoment μ X = blockMoment μ X Finset.univ := by
  rfl

/-- The block moment of an empty set is 1.

Informal proof: The product over an empty set is 1, and the integral of 1 is 1 since `μ` is a
probability measure. -/
lemma blockMoment_empty [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) :
    blockMoment μ X ∅ = 1 := by
  simp [blockMoment]

/-- Applying the partition transform to the cumulant transform recovers the original block
function at `univ`.

Informal proof: By `Finpartition.partitionTransform_cumulantTransform`, Möbius inversion on the
partition lattice is an involution. -/
lemma partitionTransform_cumulantTransform_univ [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    (f : Finset ι → R) (h_empty : f ∅ = 1) :
    Finpartition.partitionTransform (Finpartition.cumulantTransform f) Finset.univ =
      f Finset.univ := by
  have h := Finpartition.partitionTransform_cumulantTransform (R := R) f h_empty
  simpa using congrFun h Finset.univ

/-- A joint moment is the sum over partitions of products of connected correlators.

Informal proof: apply `Finpartition.partitionTransform_cumulantTransform` to the block-moment
function.  Its empty value is one by the probability-measure assumption; rewrite each block
cumulant with `blockCumulant_eq_jointCumulant_subtype`.  No partition is enumerated. -/
theorem jointMoment_eq_sum_partition_jointCumulant [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) :
    jointMoment μ X =
      ∑ P : Finpartition (Finset.univ : Finset ι),
        ∏ B ∈ P.parts, jointCumulant μ (fun i : B ↦ X i.val) := by
  rw [jointMoment_eq_blockMoment_univ]
  have h_empty : blockMoment μ X ∅ = 1 := blockMoment_empty X
  have h_inv := partitionTransform_cumulantTransform_univ (blockMoment μ X) h_empty
  dsimp [Finpartition.partitionTransform] at h_inv
  rw [← h_inv]
  dsimp [Finpartition.blockProduct]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.prod_congr rfl
  intro B _
  rw [← blockCumulant_eq_jointCumulant_subtype]
  rfl

/-- A nonempty subset of a singleton is the singleton itself. -/
private lemma singleton_part_eq {α : Type*} {x : α} {B : Finset α}
    (hB_sub : B ⊆ ({x} : Finset α)) (hB_ne : B ≠ ∅) : B = {x} := by
  apply le_antisymm hB_sub
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  rcases Finset.ne_empty_iff_nonempty.mp hB_ne with ⟨x0, hx0⟩
  have hx0_x : x0 = x := Finset.mem_singleton.mp (hB_sub hx0)
  simpa [hx0_x] using hx0

/-- The parts of any partition of a singleton are exactly the singleton of that singleton. -/
private lemma singleton_parts_eq {α : Type*} [DecidableEq α] {x : α}
    (P : Finpartition ({x} : Finset α)) : P.parts = {{x}} := by
  ext B
  constructor
  · intro hB
    rw [Finset.mem_singleton]
    exact singleton_part_eq (P.le hB) (P.ne_empty hB)
  · intro hB
    rw [Finset.mem_singleton] at hB
    rw [hB]
    have hne : P.parts.Nonempty := Finpartition.parts_nonempty P (by simp)
    rcases hne with ⟨C, hC⟩
    have hC_eq : C = {x} := Finset.mem_singleton.mp (by
      rw [Finset.mem_singleton]
      exact singleton_part_eq (P.le hC) (P.ne_empty hC))
    rwa [hC_eq] at hC

/-- The sum over partitions of a singleton evaluates to the value at `⊤`.
Informal proof: There is only one partition of a singleton, which is `⊤`. -/
lemma sum_Finpartition_singleton {α : Type*} [DecidableEq α] (x : α)
    {R : Type*} [AddCommMonoid R]
    (f : Finpartition ({x} : Finset α) → R) :
    ∑ P, f P = f ⊤ := by
  rw [Fintype.sum_eq_single ⊤]
  · intro P hP
    exfalso
    apply hP
    apply Finpartition.ext
    rw [singleton_parts_eq P, Finpartition.parts_top (by simp : ({x} : Finset α) ≠ ∅)]

/-- The cumulant coefficient of the top partition is 1.

Informal proof: The top partition has 1 block, so the formula `(-1)^(1-1) * (1-1)!` gives 1. -/
lemma cumulantCoefficient_top {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) :
    (Finpartition.cumulantCoefficient (⊤ : Finpartition s) : ℝ) = 1 := by
  dsimp [Finpartition.cumulantCoefficient]
  rw [Finpartition.parts_top (Finset.ne_empty_iff_nonempty.mpr hs)]
  simp

/-- The first cumulant is the expectation; the index type is any one-element type.

Informal proof: the only partition of a singleton has one block, whose Möbius coefficient is one. -/
theorem jointCumulant_one [Fintype ι] [Unique ι] [DecidableEq ι] (X : ι → Ω → ℝ) :
    jointCumulant μ X = ∫ ω, X default ω ∂μ := by
  dsimp [jointCumulant, blockCumulant, Finpartition.cumulantTransform]
  rw [Finset.univ_unique]
  rw [sum_Finpartition_singleton default]
  rw [cumulantCoefficient_top (Finset.singleton_nonempty default)]
  rw [Finpartition.blockProduct_top (Finset.singleton_nonempty default)]
  dsimp [blockMoment]
  simp

/-- The sum over partitions of a two-element set evaluates to the value at `⊤` plus the value at
`⊥`.

Informal proof: There are exactly two partitions of a two-element set: the discrete partition `⊥`
and the indiscrete partition `⊤`. -/
lemma sum_Finpartition_pair {α : Type*} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    {R : Type*} [AddCommMonoid R]
    (f : Finpartition ({x, y} : Finset α) → R) :
    ∑ P, f P = f ⊤ + f ⊥ := by
  have huniv : (Finset.univ : Finset (Finpartition ({x, y} : Finset α))) = {⊤, ⊥} := by
    ext P
    simpa [or_comm] using P.eq_bot_or_eq_top_of_card_le_two Finset.card_le_two
  have hne : (⊤ : Finpartition ({x, y} : Finset α)) ≠ ⊥ := fun h ↦ by
    have hcard := congrArg (fun P : Finpartition ({x, y} : Finset α) ↦ P.parts.card) h
    simp [Finpartition.parts_top, hxy] at hcard
  rw [huniv, Finset.sum_pair hne]

/-- The cumulant coefficient of the discrete partition of a two-element set is -1.

Informal proof: The discrete partition has 2 blocks, so the formula `(-1)^(2-1) * (2-1)!` gives
`-1`. -/
lemma cumulantCoefficient_bot_pair {α : Type*} [DecidableEq α] (x y : α) (hxy : x ≠ y) :
    (Finpartition.cumulantCoefficient (⊥ : Finpartition ({x, y} : Finset α)) : ℝ) = -1 := by
  dsimp [Finpartition.cumulantCoefficient]
  rw [Finset.card_map]
  simp [hxy]

/-- The block product of a function on the discrete partition of a two-element set is the product
of the function on the singletons.

Informal proof: The discrete partition has exactly two blocks, `{x}` and `{y}`. The product over
its parts is `f {x} * f {y}`. -/
lemma blockProduct_bot_pair {α : Type*} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    {R : Type*} [CommMonoid R]
    (f : Finset α → R) :
    (⊥ : Finpartition ({x, y} : Finset α)).blockProduct f = f {x} * f {y} := by
  dsimp [Finpartition.blockProduct]
  rw [Finset.prod_map]
  exact Finset.prod_pair hxy

/-- The second cumulant is the second moment minus the product of the means.

Informal proof: the two partitions of two positions are the indiscrete partition and the partition
into singletons.  Their Möbius coefficients are `1` and `-1`; this can be obtained by specializing
the generic partition transform rather than expanding later probability proofs. -/
theorem jointCumulant_two (X : Fin 2 → Ω → ℝ) :
    jointCumulant μ X =
      (∫ ω, X 0 ω * X 1 ω ∂μ) - (∫ ω, X 0 ω ∂μ) * ∫ ω, X 1 ω ∂μ := by
  dsimp [jointCumulant, blockCumulant, Finpartition.cumulantTransform]
  have h_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  rw [h_univ]
  rw [sum_Finpartition_pair 0 1 (by decide)]
  have h_ne : ({0, 1} : Finset (Fin 2)).Nonempty := by simp
  rw [cumulantCoefficient_top h_ne, Finpartition.blockProduct_top h_ne]
  rw [cumulantCoefficient_bot_pair 0 1 (by decide)]
  rw [blockProduct_bot_pair 0 1 (by decide)]
  dsimp [blockMoment]
  simp
  ring

/-- Under square-integrability, the second cumulant is Mathlib's covariance.

Informal proof: combine `jointCumulant_two` with `ProbabilityTheory.covariance_eq_sub`. -/
theorem jointCumulant_two_eq_covariance [IsProbabilityMeasure μ] (X : Fin 2 → Ω → ℝ)
    (h0 : MemLp (X 0) 2 μ) (h1 : MemLp (X 1) 2 μ) :
    jointCumulant μ X = covariance (X 0) (X 1) μ := by
  rw [jointCumulant_two, covariance_eq_sub h0 h1]
  rfl

/-- If a block weight vanishes on singletons, its cumulant transform on a pair is its value. -/
private lemma cumulantTransform_pair_of_singleton_vanish {R : Type*} [CommRing R]
    [DecidableEq ι] {f : Finset ι → R} (hsingle : ∀ i, f {i} = 0) (a b : ι) :
    Finpartition.cumulantTransform f {a, b} = f {a, b} := by
  rw [← Finpartition.cumulantTransform_add_sum_powerset f {a, b} a (by simp),
    Finset.sum_eq_zero, add_zero]
  intro B hB
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  have hbB : b ∉ B := fun hb =>
    hB.2.2 (hB.1.antisymm (by simp [Finset.insert_subset_iff, hB.2.1, hb]))
  have hdiff : {a, b} \ B = {b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_left fun hx => h.2 (hx ▸ hB.2.1), fun h => ⟨.inr h, h ▸ hbB⟩⟩
  rw [hdiff, hsingle, mul_zero]

/-- Fourth-order cumulant expansion for any block weight whose singleton weights vanish.

This is the purely finite combinatorial core of the centered fourth-cumulant formula.  Informal
proof: apply the recursion `Finpartition.cumulantTransform_add_sum_powerset` with the fixed element
`0`.  The complement of a three-element block is a singleton, and the transform of `{0}` is
`f {0} = 0`, so only the blocks `{0, 1}`, `{0, 2}` and `{0, 3}` contribute; on them the transform
equals `f`, by the same recursion.

References for the coefficient and partition expansion: Rota's Möbius-function formula for the
partition lattice, <https://doi.org/10.1007/BF00531932>, and McCullagh--Kolassa, "Cumulants",
Scholarpedia 4(3):4699 (2009), <http://www.scholarpedia.org/article/Cumulants>. -/
lemma cumulantTransform_fin_four_of_singleton_vanish {R : Type*} [CommRing R]
    (f : Finset (Fin 4) → R) (hsingle : ∀ i : Fin 4, f {i} = 0) :
    Finpartition.cumulantTransform f Finset.univ =
      f {0, 1, 2, 3}
      - f {0, 1} * f {2, 3}
      - f {0, 2} * f {1, 3}
      - f {0, 3} * f {1, 2} := by
  have h := Finpartition.cumulantTransform_add_sum_powerset f Finset.univ (0 : Fin 4)
    (Finset.mem_univ 0)
  have hblocks : (Finset.univ : Finset (Fin 4)).powerset.filter
      (fun B => 0 ∈ B ∧ B ≠ Finset.univ) =
        {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by decide
  have h₀ : Finpartition.cumulantTransform f {(0 : Fin 4)} = 0 := by
    have hfilter : ({0} : Finset (Fin 4)).powerset.filter (fun B => 0 ∈ B ∧ B ≠ {0}) = ∅ := by
      decide
    simpa [hfilter, hsingle] using
      Finpartition.cumulantTransform_add_sum_powerset f {(0 : Fin 4)} 0 (by simp)
  rw [hblocks] at h
  iterate 6 rw [Finset.sum_insert (by decide)] at h
  -- the complements of the seven blocks; three of them are single points
  have hcompl : (Finset.univ \ {0, 1} = ({2, 3} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 2} = ({1, 3} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 3} = ({1, 2} : Finset (Fin 4))) ∧
      Finset.univ \ {0, 1, 2} = ({3} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 1, 3} = ({2} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 2, 3} = ({1} : Finset (Fin 4)) := by decide
  simp only [Finset.sum_singleton, h₀, cumulantTransform_pair_of_singleton_vanish hsingle, hcompl,
    hsingle] at h
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide]
  linear_combination h

/-- A partition of a 4-element set without singletons must be either the indiscrete partition, or
one of the 3 pairings.

Informal proof: Split the sum into partitions with and without a singleton. For a centered family,
a singleton block moment is zero, so its block product vanishes. Thus only `⊤` (coefficient one)
and the three pairings (coefficient negative one) remain. -/
lemma jointCumulant_four_of_centered_combinatorics
    (X : Fin 4 → Ω → ℝ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    Finpartition.cumulantTransform (blockMoment μ X) Finset.univ =
      blockMoment μ X {0, 1, 2, 3}
      - blockMoment μ X {0, 1} * blockMoment μ X {2, 3}
      - blockMoment μ X {0, 2} * blockMoment μ X {1, 3}
      - blockMoment μ X {0, 3} * blockMoment μ X {1, 2} := by
  have hsingle : ∀ i : Fin 4, blockMoment μ X {i} = 0 :=
    fun i => by simpa [blockMoment] using hcenter i
  simpa using cumulantTransform_fin_four_of_singleton_vanish (blockMoment μ X) hsingle

lemma blockMoment_four_eq (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {0, 1, 2, 3} = ∫ ω, X 0 ω * X 1 ω * X 2 ω * X 3 ω ∂μ := by
  dsimp [blockMoment]
  congr 1
  ext ω
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide, Fin.prod_univ_four]

lemma blockMoment_pair_eq_01 (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {0, 1} = ∫ ω, X 0 ω * X 1 ω ∂μ := by
  simp [blockMoment, Finset.prod_insert, Finset.prod_singleton]

lemma blockMoment_pair_eq_23 (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {2, 3} = ∫ ω, X 2 ω * X 3 ω ∂μ := by
  simp [blockMoment, Finset.prod_insert, Finset.prod_singleton]

lemma blockMoment_pair_eq_02 (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {0, 2} = ∫ ω, X 0 ω * X 2 ω ∂μ := by
  simp [blockMoment, Finset.prod_insert, Finset.prod_singleton]

lemma blockMoment_pair_eq_13 (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {1, 3} = ∫ ω, X 1 ω * X 3 ω ∂μ := by
  simp [blockMoment, Finset.prod_insert, Finset.prod_singleton]

lemma blockMoment_pair_eq_03 (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {0, 3} = ∫ ω, X 0 ω * X 3 ω ∂μ := by
  simp [blockMoment, Finset.prod_insert, Finset.prod_singleton]

lemma blockMoment_pair_eq_12 (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {1, 2} = ∫ ω, X 1 ω * X 2 ω ∂μ := by
  simp [blockMoment, Finset.prod_insert, Finset.prod_singleton]

/-- Exact centered fourth-cumulant formula.

Informal proof: specialize the generic Möbius formula to four positions.  Every partition with a
singleton block vanishes by `hcenter`; the remaining partitions are the one four-element block and
the three partitions into two pairs.  The classification should be proved once as a finite-
partition lemma, not by enumerating terms in this probability theorem. -/
theorem jointCumulant_four_of_centered (X : Fin 4 → Ω → ℝ)
    (hcenter : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    jointCumulant μ X =
      (∫ ω, X 0 ω * X 1 ω * X 2 ω * X 3 ω ∂μ)
        - (∫ ω, X 0 ω * X 1 ω ∂μ) * (∫ ω, X 2 ω * X 3 ω ∂μ)
        - (∫ ω, X 0 ω * X 2 ω ∂μ) * (∫ ω, X 1 ω * X 3 ω ∂μ)
        - (∫ ω, X 0 ω * X 3 ω ∂μ) * (∫ ω, X 1 ω * X 2 ω ∂μ) := by
  dsimp [jointCumulant, blockCumulant]
  rw [jointCumulant_four_of_centered_combinatorics X hcenter, blockMoment_four_eq,
    blockMoment_pair_eq_01, blockMoment_pair_eq_23, blockMoment_pair_eq_02,
    blockMoment_pair_eq_13, blockMoment_pair_eq_03, blockMoment_pair_eq_12]

lemma cumulantTransform_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {R : Type*} [CommRing R]
    (e : ι ≃ κ) (f : Finset ι → R) :
    Finpartition.cumulantTransform (fun s : Finset κ ↦ f (s.map e.symm.toEmbedding)) Finset.univ =
      Finpartition.cumulantTransform f Finset.univ := by
  rw [← Finpartition.cumulantTransform_map, Finset.map_univ_equiv]

lemma blockMoment_map_equiv
    (e : ι ≃ κ) (X : ι → Ω → ℝ) (s : Finset κ) :
    blockMoment μ (fun j ↦ X (e.symm j)) s = blockMoment μ X (s.map e.symm.toEmbedding) := by
  dsimp [blockMoment]
  congr 1
  ext ω
  exact (Finset.prod_map s e.symm.toEmbedding (fun i : ι ↦ X i ω)).symm

/-- Joint cumulants are invariant under equivalences of their position types.

Informal proof: use `Finpartition.cumulantTransform_map` and `jointMoment_perm` on every block. -/
theorem jointCumulant_perm [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (X : ι → Ω → ℝ) :
    jointCumulant μ (fun j ↦ X (e.symm j)) = jointCumulant μ X := by
  dsimp [jointCumulant, blockCumulant]
  have h := cumulantTransform_equiv e (blockMoment μ X)
  rw [← h]
  congr 1
  ext s
  rw [blockMoment_map_equiv]

lemma Finpartition.blockProduct_eq_part_mul_rest [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommMonoid R]
    (P : Finpartition (Finset.univ : Finset ι)) (f : Finset ι → R) (i : ι) :
    P.blockProduct f = f (P.part i) * ∏ B ∈ P.parts.erase (P.part i), f B := by
  dsimp [Finpartition.blockProduct]
  have ha_mem : P.part i ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
  conv_lhs => rw [← Finset.insert_erase ha_mem]
  exact Finset.prod_insert (Finset.notMem_erase (P.part i) P.parts)

lemma blockProduct_add [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (P : Finpartition (Finset.univ : Finset ι)) (f g h : Finset ι → R) (i : ι)
    (h_add : ∀ s, f s = if i ∈ s then g s + h s else g s)
    (h_id : ∀ s, i ∉ s → h s = g s) :
    P.blockProduct f = P.blockProduct g + P.blockProduct h := by
  let a : Finset ι := P.part i
  have ha_mem : a ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
  have hi_mem_a : i ∈ a := P.mem_part (Finset.mem_univ i)
  let rest : R := ∏ B ∈ P.parts.erase a, g B
  have hf : P.blockProduct f = (g a + h a) * rest := by
    rw [Finpartition.blockProduct_eq_part_mul_rest P f i, h_add a]
    rw [ite_eq_left hi_mem_a]
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    have hiB : i ∉ B := fun hiB => (Finset.mem_erase.mp hB).1 (P.eq_of_mem_parts
      (Finset.mem_erase.mp hB).2 ha_mem hiB hi_mem_a)
    simp [h_add B, hiB]
  have hg : P.blockProduct g = g a * rest := by
    rw [Finpartition.blockProduct_eq_part_mul_rest P g i]
  have hh : P.blockProduct h = h a * rest := by
    rw [Finpartition.blockProduct_eq_part_mul_rest P h i]
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    have hiB : i ∉ B := fun hiB => (Finset.mem_erase.mp hB).1 (P.eq_of_mem_parts
      (Finset.mem_erase.mp hB).2 ha_mem hiB hi_mem_a)
    exact h_id B hiB
  calc
    P.blockProduct f = (g a + h a) * rest := hf
    _ = g a * rest + h a * rest := by ring
    _ = P.blockProduct g + P.blockProduct h := by rw [hg, hh]

lemma cumulantTransform_add [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (f g h : Finset ι → R) (i : ι)
    (h_add : ∀ s, f s = if i ∈ s then g s + h s else g s)
    (h_id : ∀ s, i ∉ s → h s = g s) :
    Finpartition.cumulantTransform f Finset.univ =
      Finpartition.cumulantTransform g Finset.univ +
        Finpartition.cumulantTransform h Finset.univ := by
  by_cases huniv : (Finset.univ : Finset ι) = ∅
  · simp [Finpartition.cumulantTransform, huniv]
  · simp only [Finpartition.cumulantTransform, ite_eq_right huniv]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro P hP
    rw [blockProduct_add P f g h i h_add h_id, mul_add]

lemma blockMoment_eq_integral_mul_prod_erase [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (s : Finset ι) (hi : i ∈ s) :
    ∫ ω, ∏ j ∈ s, X j ω ∂μ = ∫ ω, X i ω * ∏ j ∈ s.erase i, X j ω ∂μ := by
  congr 1
  ext ω
  exact (Finset.mul_prod_erase s (fun j => X j ω) hi).symm

lemma blockMoment_update_not_mem [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (Y : Ω → ℝ)
    (s : Finset ι) (hi : i ∉ s) :
    blockMoment μ (Function.update X i Y) s = blockMoment μ X s := by
  dsimp [blockMoment]
  congr 1
  ext ω
  apply Finset.prod_congr rfl
  intro j hj
  have hj_ne : j ≠ i := by
    intro hji
    exact hi (by simpa [hji] using hj)
  simp [hj_ne]

lemma blockMoment_add_update [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (Y : Ω → ℝ)
    (hX : HasFiniteJointMoments μ X)
    (hY : HasFiniteJointMoments μ (Function.update X i Y))
    (s : Finset ι) :
    blockMoment μ (Function.update X i (X i + Y)) s =
      if i ∈ s then blockMoment μ X s + blockMoment μ (Function.update X i Y) s
      else blockMoment μ X s := by
  split_ifs with hi
  · have hupd (Z : Ω → ℝ) (ω : Ω) : ∏ j ∈ s, Function.update X i Z j ω =
        Z ω * ∏ j ∈ s.erase i, X j ω := by
      rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [blockMoment, blockMoment, blockMoment, ← integral_add (hX s) (hY s)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hupd, Pi.add_apply, add_mul, ← Finset.mul_prod_erase s (fun j => X j ω) hi]
  · exact blockMoment_update_not_mem X i _ s hi

/-- Joint cumulants are additive in one argument when all needed moments are integrable.

Informal proof: split each block moment containing `i` with integral additivity, then distribute
through the finite Möbius sum.  Blocks not containing `i` occur identically on both sides and their
coefficients cancel by the same partition identity. -/
theorem jointCumulant_add [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (Y : Ω → ℝ)
    (hX : HasFiniteJointMoments μ X)
    (hY : HasFiniteJointMoments μ (Function.update X i Y)) :
    jointCumulant μ (Function.update X i (X i + Y)) =
      jointCumulant μ X + jointCumulant μ (Function.update X i Y) := by
  dsimp [jointCumulant, blockCumulant]
  apply cumulantTransform_add _ _ _ i
  · intro s
    exact blockMoment_add_update X i Y hX hY s
  · intro s hs
    exact blockMoment_update_not_mem X i Y s hs

lemma blockProduct_smul [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (P : Finpartition (Finset.univ : Finset ι)) (f : Finset ι → R) (c : R) (i : ι) :
    P.blockProduct (fun s => if i ∈ s then c * f s else f s) =
      c * P.blockProduct f := by
  let a : Finset ι := P.part i
  have ha_mem : a ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
  have hi_mem_a : i ∈ a := P.mem_part (Finset.mem_univ i)
  let rest : R := ∏ B ∈ P.parts.erase a, f B
  have hf : P.blockProduct (fun s => if i ∈ s then c * f s else f s) = (c * f a) * rest := by
    rw [Finpartition.blockProduct_eq_part_mul_rest P _ i]
    simp only [P.mem_part (Finset.mem_univ i), ↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    have hiB : i ∉ B := fun hiB => (Finset.mem_erase.mp hB).1 (P.eq_of_mem_parts
      (Finset.mem_erase.mp hB).2 ha_mem hiB hi_mem_a)
    simp only [hiB, ↓reduceIte]
  have hg : P.blockProduct f = f a * rest := by
    rw [Finpartition.blockProduct_eq_part_mul_rest P f i]
  calc
    P.blockProduct (fun s => if i ∈ s then c * f s else f s) = (c * f a) * rest := hf
    _ = c * (f a * rest) := by ring
    _ = c * P.blockProduct f := by rw [hg]

lemma cumulantTransform_smul [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (f : Finset ι → R) (c : R) (i : ι) :
    Finpartition.cumulantTransform (fun s => if i ∈ s then c * f s else f s) Finset.univ =
      c * Finpartition.cumulantTransform f Finset.univ := by
  classical
  by_cases huniv : (Finset.univ : Finset ι) = ∅
  · simp [Finpartition.cumulantTransform, huniv]
  · simp only [Finpartition.cumulantTransform, ite_eq_right huniv]
    rw [show (∑ P : Finpartition (Finset.univ : Finset ι),
          (P.cumulantCoefficient : R) * P.blockProduct (fun s => if i ∈ s then c * f s else f s)) =
        (∑ P : Finpartition (Finset.univ : Finset ι),
          c * ((P.cumulantCoefficient : R) * P.blockProduct f)) by
      apply Finset.sum_congr rfl
      intro P hP
      rw [blockProduct_smul P f c i]
      ring]
    rw [← Finset.mul_sum Finset.univ (fun P : Finpartition (Finset.univ : Finset ι) =>
      (P.cumulantCoefficient : R) * P.blockProduct f)]

lemma blockMoment_smul_update [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (c : ℝ)
    (s : Finset ι) :
    blockMoment μ (Function.update X i (c • X i)) s =
      if i ∈ s then c * blockMoment μ X s
      else blockMoment μ X s := by
  dsimp [blockMoment]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    rw [blockMoment_eq_integral_mul_prod_erase (Function.update X i (c • X i)) i s hi,
        blockMoment_eq_integral_mul_prod_erase X i s hi]
    calc
      ∫ ω, (Function.update X i (c • X i)) i ω *
          ∏ j ∈ s.erase i, (Function.update X i (c • X i)) j ω ∂μ
          = ∫ ω, (c • X i ω) * ∏ j ∈ s.erase i, X j ω ∂μ := by
            congr 1
            ext ω
            have hrest : (∏ j ∈ s.erase i, (Function.update X i (c • X i)) j ω) =
                ∏ j ∈ s.erase i, X j ω := by
              apply Finset.prod_congr rfl
              intro j hj
              simp [(Finset.mem_erase.mp hj).1]
            rw [hrest]
            simp [Function.update_self]
      _ = c * ∫ ω, X i ω * ∏ j ∈ s.erase i, X j ω ∂μ := by
            rw [← smul_eq_mul]
            rw [← MeasureTheory.integral_smul]
            congr 1
            ext ω
            simp [smul_eq_mul, mul_assoc]
  · rw [ite_eq_right hi]
    exact blockMoment_update_not_mem X i (c • X i) s hi

/-- Joint cumulants are homogeneous in one argument.

Informal proof: every block containing `i` acquires one factor `c`; finite integral and product
linearity pull that factor through the Möbius sum. -/
theorem jointCumulant_smul [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (c : ℝ) :
    jointCumulant μ (Function.update X i (c • X i)) = c * jointCumulant μ X := by
  dsimp [jointCumulant, blockCumulant]
  have h := cumulantTransform_smul (blockMoment μ X) c i
  rw [← h]
  congr 1
  ext s
  exact blockMoment_smul_update X i c s

omit [MeasurableSpace Ω] in
/-- Replacing one row of the coefficient matrix replaces one member of the family of linear
combinations. -/
private lemma sum_update_mul [DecidableEq ι] [Fintype κ] (X : κ → Ω → ℝ) (A : ι → κ → ℝ) (i : ι)
    (x : κ → ℝ) :
    (fun r ω ↦ ∑ j, Function.update A i x r j * X j ω) =
      Function.update (fun r ω ↦ ∑ j, A r j * X j ω) i fun ω ↦ ∑ j, x j * X j ω := by
  ext r ω
  obtain rfl | hri := eq_or_ne r i
  · simp
  · simp [hri]

/-- Joint cumulant of linear combinations of the observables `X`, viewed as a multilinear map in
the coefficient vectors.

The hypothesis is deliberately stated for every coefficient matrix: `jointCumulant_add` needs
integrability both before and after replacing one row.  Exponential moments of all scalar linear
combinations imply this hypothesis by finite Hölder; see
`hasFiniteJointMoments_sum_mul_of_integrable_exp` in `Gaussian.lean`. -/
def jointCumulantMultilinearMap [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : κ → Ω → ℝ)
    (hfinite : ∀ A : ι → κ → ℝ, HasFiniteJointMoments μ fun i ω ↦ ∑ j, A i j * X j ω) :
    (ι → κ → ℝ) →ₘₗ[ℝ] ℝ :=
  MultilinearMap.mk'
    (fun A ↦ jointCumulant μ fun i ω ↦ ∑ j, A i j * X j ω)
    (fun A i x y ↦ by
      have hx := hfinite (Function.update A i x)
      have hy := hfinite (Function.update A i y)
      simp only [sum_update_mul] at hx hy ⊢
      have hadd := jointCumulant_add _ i (fun ω ↦ ∑ j, y j * X j ω) hx
        (by rwa [Function.update_idem])
      rw [Function.update_idem, Function.update_idem, Function.update_self] at hadd
      rw [← hadd]
      congr 2
      ext ω
      simp [add_mul, Finset.sum_add_distrib])
    (fun A i c x ↦ by
      simp only [sum_update_mul]
      have hsmul := jointCumulant_smul (μ := μ)
        (Function.update (fun r ω ↦ ∑ j, A r j * X j ω) i fun ω ↦ ∑ j, x j * X j ω) i c
      rw [Function.update_idem, Function.update_self] at hsmul
      refine Eq.trans ?_ hsmul
      congr 2
      ext ω
      simp [Finset.mul_sum, mul_assoc])

/-- Polarization for joint cumulants: if every repeated-variable cumulant in the linear span of
`X` vanishes, then the mixed cumulant vanishes.

Informal proof.  Under `hfinite`, `jointCumulantMultilinearMap X hfinite` is a symmetric
multilinear form.  The polarization identity for a symmetric `n`-linear form over a
characteristic-zero field expresses its value at `(x₁, …, xₙ)` as `1 / n!` times an alternating
sum of diagonal values at sums of subsets of the `xᵢ`.  Every diagonal value is zero by `hdiag`.
Symmetry is `jointCumulant_perm`, and multilinearity is packaged by
`jointCumulantMultilinearMap`.  The polarization step is Tau Ceti's
`MultilinearMap.eq_zero_of_apply_const_eq_zero`.

Reference: Erik G. F. Thomas, *A polarization identity for multilinear maps*, Theorem 1,
<https://arxiv.org/abs/1309.1275>.  The paper proves the finite-difference formula over any field
whose characteristic does not divide `n!`, hence in particular over `ℝ`. -/
theorem jointCumulant_eq_zero_of_diagonal_linearCombination [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ)
    (hfinite : ∀ A : ι → ι → ℝ, HasFiniteJointMoments μ fun i ω ↦ ∑ j, A i j * X j ω)
    (hdiag : ∀ a : ι → ℝ,
      jointCumulant μ (fun _ : ι ↦ fun ω ↦ ∑ j : ι, a j * X j ω) = 0) :
    jointCumulant μ X = 0 := by
  -- the identity matrix gives back the family `X`
  have hid : (fun i ω ↦ ∑ j, (if i = j then (1 : ℝ) else 0) * X j ω) = X := by
    ext i ω
    simp
  exact hid ▸ DFunLike.congr_fun (MultilinearMap.eq_zero_of_apply_const_eq_zero
    (f := jointCumulantMultilinearMap (μ := μ) X hfinite)
    (fun A e ↦ jointCumulant_perm e.symm fun i ω ↦ ∑ j, A i j * X j ω) (by apply hdiag)) _

-- Independence of the restrictions of `X` to `A` and to its complement factors the integral of
-- the product over `s` into the product of the integrals over `s ∩ A` and `s \ A`.  The two
-- products are measurable functions of the two independent families, so they are independent
-- (`IndepFun.comp` needs no measurability of the families themselves); only a.e. strong
-- measurability of the factors is used, for the integral of the product.
private lemma indepFun_split_integral [DecidableEq ι]
    (X : ι → Ω → ℝ) (A : Finset ι) (hmeas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hindep : IndepFun (fun ω (i : A) ↦ X i.val ω)
      (fun ω (i : {i : ι // i ∉ A}) ↦ X i.val ω) μ) (s : Finset ι) :
    (∫ ω, (∏ i ∈ s ∩ A, X i ω) * (∏ i ∈ s \ A, X i ω) ∂μ) =
      (∫ ω, ∏ i ∈ s ∩ A, X i ω ∂μ) * (∫ ω, ∏ i ∈ s \ A, X i ω ∂μ) := by
  -- `φ` and `ψ` evaluate a tuple of observables into the product over the corresponding part.
  let φ : (A → ℝ) → ℝ :=
    fun y ↦ ∏ i : {i // i ∈ s ∩ A}, y ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
  let ψ : ({i : ι // i ∉ A} → ℝ) → ℝ :=
    fun y ↦ ∏ i : {i // i ∈ s \ A}, y ⟨i.val, (Finset.mem_sdiff.mp i.property).2⟩
  have hφ : Measurable φ :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_pi_apply (⟨i.val, (Finset.mem_inter.mp i.property).2⟩ : A)
  have hψ : Measurable ψ :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      measurable_pi_apply (⟨i.val, (Finset.mem_sdiff.mp i.property).2⟩ : {i : ι // i ∉ A})
  -- Evaluating the functionals on the restrictions recovers the plain products.
  have hφ_eval : (φ ∘ fun ω (i : A) ↦ X i.val ω) = fun ω ↦ ∏ i ∈ s ∩ A, X i ω := by
    funext ω
    simpa [φ] using (Finset.prod_attach (s ∩ A) (fun i ↦ X i ω))
  have hψ_eval : (ψ ∘ fun ω (i : {i : ι // i ∉ A}) ↦ X i.val ω) =
      fun ω ↦ ∏ i ∈ s \ A, X i ω := by
    funext ω
    simpa [ψ] using (Finset.prod_attach (s \ A) (fun i ↦ X i ω))
  have hindep' := hindep.comp hφ hψ
  rw [hφ_eval, hψ_eval] at hindep'
  exact hindep'.integral_mul_eq_mul_integral
    (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hmeas i)
    (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hmeas i)

lemma blockMoment_indepFun_split [DecidableEq ι]
    (X : ι → Ω → ℝ) (A : Finset ι)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) μ) (hindep : IndepFun (fun ω (i : A) ↦ X i.val ω)
      (fun ω (i : {i : ι // i ∉ A}) ↦ X i.val ω) μ) (s : Finset ι) :
    blockMoment μ X s = blockMoment μ X (s ∩ A) * blockMoment μ X (s \ A) := by
  simpa [blockMoment, Finset.prod_inter_mul_prod_sdiff] using
    indepFun_split_integral X A hmeas hindep s

-- The alternating binomial sum `∑ m, (-1)^m * p.choose m * P(m)` vanishes, where
-- `P(m) = ∏_{j < p-1} (q + (j + 1) - m)`.
--
-- This is the finite-difference step: regard `P` as the evaluation at `m` of the polynomial
-- `∏ j < p-1, (C (q + (j + 1)) - X)`, which has degree at most `p - 1` and therefore degree
-- `< p` because `hp : 0 < p`.  Expanding the `p`-th forward difference at zero gives exactly
-- this alternating binomial sum (up to the harmless global sign `(-1)^p`).
private lemma partialMatching_finiteDifference_sum_eq_zero (p q : ℕ) (hp : 0 < p) :
    (∑ m ∈ Finset.range (p + 1),
      (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) *
        ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ)))) = 0 := by
  let P : ℕ → ℤ := fun m =>
    ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ))
  have hFiniteDifference :
      (∑ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m)) = 0 := by
    let Q : Polynomial ℤ :=
      ∏ j ∈ Finset.range (p - 1),
        (Polynomial.C (((q + (j + 1) : ℕ) : ℤ)) - Polynomial.X)
    have hQ_eval : ∀ m : ℕ, Q.eval (m : ℤ) = P m := fun m => by
      simp [Q, P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hQ_degree : Q.natDegree < p := by
      have hdeg_le : Q.natDegree ≤ p - 1 := by
        calc
          Q.natDegree ≤
              ∑ j ∈ Finset.range (p - 1),
                (Polynomial.C (((q + (j + 1) : ℕ) : ℤ)) -
                  (Polynomial.X : Polynomial ℤ)).natDegree := by
            simpa [Q] using
              (Polynomial.natDegree_prod_le (Finset.range (p - 1)) fun j ↦
                Polynomial.C (((q + (j + 1) : ℕ) : ℤ)) - (Polynomial.X : Polynomial ℤ))
          _ ≤ ∑ _j ∈ Finset.range (p - 1), 1 :=
            Finset.sum_le_sum (fun j _ => by compute_degree)
          _ = p - 1 := by simp
      exact lt_of_le_of_lt hdeg_le (Nat.sub_lt hp Nat.zero_lt_one)
    have hsum_pminus :
        (∑ m ∈ Finset.range (p + 1),
          (((-1 : ℤ) ^ (p - m) * (((p.choose m : ℕ) : ℤ))) * P m)) = 0 := by
      simpa [hQ_eval, zsmul_eq_mul, mul_assoc,
        fwdDiff_iter_eq_sum_shift (1 : ℤ) Q.eval p (0 : ℤ)] using
        congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hQ_degree) (0 : ℤ)
    have hsign : ∀ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ m = (-1 : ℤ) ^ p * (-1 : ℤ) ^ (p - m) := by
      intro m hm
      have hmul : (-1 : ℤ) ^ (p - m) * (-1 : ℤ) ^ m = (-1 : ℤ) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      have hsquare : (-1 : ℤ) ^ (p - m) * (-1 : ℤ) ^ (p - m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [mul_comm, ← hmul, ← mul_assoc, hsquare, one_mul]
    calc
      (∑ m ∈ Finset.range (p + 1),
        (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m))
          = ∑ m ∈ Finset.range (p + 1),
              (-1 : ℤ) ^ p *
                (((-1 : ℤ) ^ (p - m) * (((p.choose m : ℕ) : ℤ))) * P m) :=
            Finset.sum_congr rfl (fun m hm => by rw [hsign m hm]; ring)
      _ = 0 := by
            rw [← Finset.mul_sum, hsum_pminus, mul_zero]
  -- Unfold the local `P` to recover the stated (inline) form of the conclusion.
  simpa [P] using hFiniteDifference

-- The factorial core of the per-term rewrite: using `q.choose m * m! * (q-m)! = q!`
-- (`Nat.choose_mul_factorial_mul_factorial`) and
-- `(q-m)! * (q-m+1).ascFactorial (p-1) = (p+q-m-1)!`
-- (`Nat.factorial_mul_ascFactorial`), the product of the binomial coefficients and factorials
-- collapses to `q! * p.choose m * (q-m+1).ascFactorial (p-1)`.
private lemma partialMatching_factorial_formula (p q m : ℕ) (hp : 0 < p) (hm_le_q : m ≤ q) :
    p.choose m * q.choose m * m.factorial * (p + q - m - 1).factorial =
      q.factorial * (p.choose m * (q - m + 1).ascFactorial (p - 1)) := by
  calc
    p.choose m * q.choose m * m.factorial * (p + q - m - 1).factorial
        = p.choose m * (q.choose m * m.factorial * (q - m).factorial) *
            (q - m + 1).ascFactorial (p - 1) := by
          rw [← show (q - m).factorial * (q - m + 1).ascFactorial (p - 1) =
              (p + q - m - 1).factorial by
            rw [Nat.factorial_mul_ascFactorial (q - m) (p - 1)]
            congr 1
            omega]
          ring
    _ = p.choose m * q.factorial * (q - m + 1).ascFactorial (p - 1) := by
          rw [Nat.choose_mul_factorial_mul_factorial hm_le_q]
    _ = q.factorial * (p.choose m * (q - m + 1).ascFactorial (p - 1)) := by ring

-- Each summand of the original sum rewrites as
-- `q! * (-1)^(p+q-1) * ((-1)^m * p.choose m * P(m))`, with
-- `P(m) = ∏_{j < p-1} (q + (j+1) - m)`.
--
-- The rewrite uses `partialMatching_factorial_formula` to collapse the factorial part and the sign
-- identity `(-1)^(p+q-m-1) = (-1)^(p+q-1) * (-1)^m` (the two exponents differ by `m` modulo 2).
private lemma partialMatching_summand_eq (p q m : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≤ q) (hm : m ∈ Finset.range (p + 1)) :
    (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
      ((-1 : ℤ) ^ (p + q - m - 1) *
        (((p + q - m - 1).factorial : ℕ) : ℤ)))) =
    ((q.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ (p + q - 1) *
      ((-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) *
        ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ)))) := by
  -- Here `m ≤ p ≤ q`, since `m ∈ range (p+1)`: the arithmetic side conditions for the factorial
  -- and sign rewrites below.
  have hm_le_q : m ≤ q := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hpq
  -- `P m` equals the rising factorial `(q - m + 1).ascFactorial (p - 1)`.
  have hP :
      (∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ))) =
        (((q - m + 1).ascFactorial (p - 1) : ℕ) : ℤ) := by
    simp only [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun j _ => by omega)
  -- Collapse the factorial part to `q! * p.choose m * (q-m+1).ascFactorial (p-1)` (in `ℤ`).
  have hfact_core_int :
      (((p.choose m * q.choose m * m.factorial : ℕ) : ℤ) *
        (((p + q - m - 1).factorial : ℕ) : ℤ)) =
        ((q.factorial : ℕ) : ℤ) *
          (((p.choose m : ℕ) : ℤ) *
            (((q - m + 1).ascFactorial (p - 1) : ℕ) : ℤ)) := by
    exact_mod_cast partialMatching_factorial_formula p q m hp hm_le_q
  -- Sign identity: the two exponents `p+q-m-1` and `p+q-1` differ by `m` modulo 2.
  have hsign :
      (-1 : ℤ) ^ (p + q - m - 1) =
        (-1 : ℤ) ^ (p + q - 1) * (-1 : ℤ) ^ m := by
    have hmul :
        (-1 : ℤ) ^ (p + q - m - 1) * (-1 : ℤ) ^ m =
          (-1 : ℤ) ^ (p + q - 1) := by
      rw [← pow_add, show p + q - m - 1 + m = p + q - 1 by omega]
    have hsquare : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [← hmul, mul_assoc, hsquare, mul_one]
  rw [hP]
  calc
    (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
      ((-1 : ℤ) ^ (p + q - m - 1) *
        (((p + q - m - 1).factorial : ℕ) : ℤ))))
        = (-1 : ℤ) ^ (p + q - m - 1) *
            (((p.choose m * q.choose m * m.factorial : ℕ) : ℤ) *
              (((p + q - m - 1).factorial : ℕ) : ℤ)) := by ring
    _ = ((q.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ (p + q - 1) *
          ((-1 : ℤ) ^ m *
            (((p.choose m : ℕ) : ℤ) *
              (((q - m + 1).ascFactorial (p - 1) : ℕ) : ℤ))) := by
          rw [hsign, hfact_core_int]
          ring

/-- Integer version of the partial-matching cancellation in the ordered case `p ≤ q`.

This helper isolates the real combinatorial work needed below.  The proof is intentionally written
as the standard finite-difference reduction: after defining
`P(m) = ∏_{j < p - 1} (q + (j + 1) - m)`, the factorial identities rewrite each summand as the
constant `q! * (-1)^(p + q - 1)` times
`(-1)^m * p.choose m * P(m)`.  The latter alternating binomial sum is the `p`-th forward
difference of a polynomial of degree `< p`, hence zero.  See Speed, "Cumulants and partition
lattices", Austral. J. Statist. 25 (1983), 378--388, and Mathlib's
`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` / `fwdDiff_iter_eq_sum_shift`. -/
private lemma partialMatching_mobius_coeff_sum_eq_zero_int_of_le
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) :
    (∑ m ∈ Finset.range (p + 1),
      (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (p + q - m - 1) *
          (((p + q - m - 1).factorial : ℕ) : ℤ))))) = 0 := by
  let P : ℕ → ℤ := fun m =>
    ∏ j ∈ Finset.range (p - 1), (((q + (j + 1) : ℕ) : ℤ) - (m : ℤ))
  calc
    (∑ m ∈ Finset.range (p + 1),
      (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (p + q - m - 1) *
          (((p + q - m - 1).factorial : ℕ) : ℤ)))))
        = ∑ m ∈ Finset.range (p + 1),
            ((q.factorial : ℕ) : ℤ) * (-1 : ℤ) ^ (p + q - 1) *
              ((-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m)) :=
          Finset.sum_congr rfl (fun m hm => by
            simpa [P] using partialMatching_summand_eq p q m hp hq hpq hm)
    _ = 0 := by
          rw [← Finset.mul_sum,
            show (∑ m ∈ Finset.range (p + 1),
                (-1 : ℤ) ^ m * (((p.choose m : ℕ) : ℤ) * P m)) = 0 by
              simpa [P] using partialMatching_finiteDifference_sum_eq_zero p q hp,
            mul_zero]

-- Integer-valued version of `partialMatching_mobius_coeff_sum_eq_zero` for arbitrary `p, q`.
--
-- The summand is symmetric in `p` and `q`, so `le_total` reduces the claim to the ordered helper
-- `partialMatching_mobius_coeff_sum_eq_zero_int_of_le`; in the `q ≤ p` branch the two traces are
-- swapped, since `simp` rewrites the summand by commutativity of `min`, addition, and
-- multiplication.
private lemma partialMatching_mobius_coeff_sum_eq_zero_int
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ m ∈ Finset.range (Nat.min p q + 1),
      (((((p.choose m) * (q.choose m) * m.factorial : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (p + q - m - 1) *
          (((p + q - m - 1).factorial : ℕ) : ℤ))))) = 0 := by
  rcases le_total p q with hpq | hqp
  · -- Now `Nat.min p q = p`, so the range is `0, ..., p`; use the ordered integer helper.
    simpa [Nat.min_eq_left hpq] using
      partialMatching_mobius_coeff_sum_eq_zero_int_of_le p q hp hq hpq
  · -- The case `q ≤ p` is identical after swapping the two traces: the summand is symmetric in
    -- `p` and `q` (commutativity of `Nat.min`, addition, and multiplication).
    simpa [Nat.min_eq_right hqp, Nat.add_comm, mul_comm, mul_assoc] using
      partialMatching_mobius_coeff_sum_eq_zero_int_of_le q p hq hp hqp

/-- The signed Möbius coefficient of a non-trivial two-sided partial-matching fiber is zero.

For fixed nonempty traces with `p` left blocks and `q` right blocks, a partition in the fiber is
obtained by choosing a partial matching of size `m`.  This gives
`p.choose m * q.choose m * m.factorial` gluings and `p + q - m` blocks, hence the coefficient below.

Informal proof.  By symmetry assume `p ≤ q`.  Put `N = p + q` and factor the `m`-th summand as
`q! * (-1)^(N-1) * (-1)^m * p.choose m * P(m)`, where
`P(X) = ∏ j = 1..p-1 (q - X + j)` has degree `< p`.  The remaining sum is
`∑ m = 0..p, (-1)^m * p.choose m * P(m)`, which is (up to the harmless global sign) the `p`-th
forward difference of `P` at `0`; it vanishes because a `p`-th finite difference annihilates
polynomials of degree `< p`.  This is the standard finite-difference proof of the partition-lattice
fiber cancellation used in Speed, "Cumulants and partition lattices", Austral. J. Statist. 25
(1983), 378--388; see also Mathlib's `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` in
`Mathlib/Algebra/Group/ForwardDiff.lean`. -/
private lemma partialMatching_mobius_coeff_sum_eq_zero {R : Type*} [CommRing R]
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ m ∈ Finset.range (Nat.min p q + 1),
      ((((p.choose m) * (q.choose m) * m.factorial : ℕ) : R) *
        ((-1 : R) ^ (p + q - m - 1) * ((p + q - m - 1).factorial : R)))) = 0 := by
  -- The identity is universal in the target commutative ring: prove it over `ℤ` and cast through
  -- the canonical homomorphism `ℤ → R`; the symmetry reduction to the ordered case is isolated in
  -- `partialMatching_mobius_coeff_sum_eq_zero_int`.
  simpa using congrArg ((↑) : ℤ → R) (partialMatching_mobius_coeff_sum_eq_zero_int p q hp hq)

/-- **Vanishing of split cumulants.** If the block weights factor across a nonempty proper cut
`A | univ \ A`, i.e. `f s = f (s ∩ A) * f (s \ A)` for every `s`, then the cumulant transform of
`f` on `univ` vanishes.

Proof: `Finpartition.cumulantTransform_eq_sum_matching` regroups the partitions of `univ` by their
two trace partitions `π` of `A` and `σ` of `univ \ A`; the coefficient of each trace pair is the
partial-matching Möbius sum, which vanishes by `partialMatching_mobius_coeff_sum_eq_zero` because
both trace partitions have at least one block (Speed, "Cumulants and partition lattices",
Austral. J. Statist. 25 (1983), 378--388). -/
lemma cumulantTransform_eq_zero_of_split [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R] (f : Finset ι → R) (A : Finset ι)
    (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (h_factor : ∀ s, f s = f (s ∩ A) * f (s \ A)) :
    Finpartition.cumulantTransform f Finset.univ = 0 := by
  have hsplit (B : Finset ι) : f B = f (B ∩ A) * f (B ∩ (Finset.univ \ A)) := by
    simpa [Finset.sdiff_eq_inter_compl] using h_factor B
  have hcover : A ∪ (Finset.univ \ A) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hne : A ∪ (Finset.univ \ A) ≠ ∅ := by
    rw [hcover]; exact Finset.ne_empty_of_mem (Finset.mem_univ hA.choose)
  have hkey := Finpartition.cumulantTransform_eq_sum_matching Finset.disjoint_sdiff hne f hsplit
  rw [hcover] at hkey
  rw [hkey]
  refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun σ _ => ?_
  rw [partialMatching_mobius_coeff_sum_eq_zero _ _
    (Finset.card_pos.mpr (π.parts_nonempty (Finset.ne_empty_of_mem hA.choose_spec)))
    (Finset.card_pos.mpr (σ.parts_nonempty (Finset.ne_empty_of_mem hAc.choose_spec))), mul_zero]

/-- A joint cumulant vanishes when its positions split into two nonempty independent blocks.

Informal proof: independence factors every mixed block moment into its two restrictions.  Insert
those factorizations into the Möbius formula; Möbius inversion on the product of the two partition
lattices makes the total coefficient zero.  No moment hypothesis is needed: the factorization of
block moments under independence holds for all a.e. strongly measurable variables (non-integrable
products have integral zero on both sides). -/
theorem jointCumulant_eq_zero_of_indepFun_split [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) (A : Finset ι)
    (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hindep : IndepFun (fun ω (i : A) ↦ X i.val ω)
      (fun ω (i : {i : ι // i ∉ A}) ↦ X i.val ω) μ) :
    jointCumulant μ X = 0 :=
  cumulantTransform_eq_zero_of_split (blockMoment μ X) A hA hAc
    (blockMoment_indepFun_split X A hmeas hindep)

/-- The scalar cumulant is the derivative of the cumulant-generating function at zero. -/
def cumulant (μ : Measure Ω) (X : Ω → ℝ) (n : ℕ) : ℝ :=
  iteratedDeriv n (cgf X μ) 0

/-- The block moment of a constant variable function evaluates to the expected value of $X$
raised to the power of the block size.

Informal proof: The product over $B$ of $X$ is $X^{|B|}$. So the block moment is exactly the
expectation of $X^{|B|}$. -/
lemma blockMoment_const_eq_integral_pow
    (X : Ω → ℝ) (n : ℕ) (s : Finset (Fin n)) :
    blockMoment μ (fun _ : Fin n ↦ X) s = ∫ ω, X ω ^ s.card ∂μ := by
  dsimp [blockMoment]
  congr 1
  ext ω
  rw [Finset.prod_const]

/-- The $k$-th derivative of the MGF at zero is the $k$-th moment.
Informal proof: Differentiate under the integral sign $k$ times and evaluate at $t=0$. -/
lemma iteratedDeriv_mgf_zero_eq_moment (X : Ω → ℝ) (k : ℕ)
    (hmgf : 0 ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv k (mgf X μ) 0 = ∫ ω, X ω ^ k ∂μ := by
  simpa using ProbabilityTheory.iteratedDeriv_mgf_zero hmgf k

/-- The `(k + 1)`-st derivative of `Real.log` at `1` equals `(-1)^k * k!`.

This is the classical `deriv^[k] (1/x)` computation: `deriv log = Inv.inv`, and
`iter_deriv_inv` gives `deriv^[k] Inv.inv x = (-1)^k * k! * x^(-1-k)`, evaluated at `x = 1`. -/
private lemma iteratedDeriv_log_one (k : ℕ) :
    iteratedDeriv (k + 1) Real.log 1 = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, Real.deriv_log',
    iter_deriv_inv k 1]
  simp

/-- The `k`-th derivative of `Real.log` at `1`, for `k ≥ 1`. -/
private lemma iteratedDeriv_log_one_of_pos {k : ℕ} (hk : 0 < k) :
    iteratedDeriv k Real.log 1 = (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) := by
  simpa [Nat.sub_add_cancel hk] using iteratedDeriv_log_one (k - 1)

namespace OrderedFinpartition

variable {n : ℕ}

/-- The finite partition of `Finset.univ : Finset (Fin n)` obtained from an ordered
finpartition by forgetting the ordering of its parts.  Each part of the ordered finpartition is
sent to the finset `{emb m r | r}`. -/
noncomputable def toFinpartition (n : ℕ) (c : OrderedFinpartition n) :
    Finpartition (Finset.univ : Finset (Fin n)) := by
  let parts : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin c.length)).image (fun m : Fin c.length =>
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m))
  refine Finpartition.ofExistsUnique parts (fun A hA => Finset.subset_univ A) ?_ ?_
  · intro a ha
    rcases c.cover a with ⟨m, r, hr⟩
    refine ⟨(Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m), ?_, ?_⟩
    · constructor
      · exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩
      · exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    · intro t ht
      rcases ht with ⟨ht_mem, hat⟩
      rcases Finset.mem_image.mp ht_mem with ⟨m', hm', rfl⟩
      rcases Finset.mem_image.mp hat with ⟨r', hr', hr'eq⟩
      have hm_eq : m = m' := by
        by_contra hne
        have hdisj : Disjoint (Set.range (c.emb m)) (Set.range (c.emb m')) :=
          c.disjoint (Set.mem_univ m) (Set.mem_univ m') hne
        exact (Set.disjoint_iff_forall_ne.mp hdisj) (show a ∈ Set.range (c.emb m) from ⟨r, hr⟩)
          (show a ∈ Set.range (c.emb m') from ⟨r', hr'eq⟩) rfl
      subst hm_eq
      rfl
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨m, hm, himg⟩
    have hne : ((Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m)).Nonempty := by
      exact ⟨c.emb m ⟨0, c.partSize_pos m⟩,
        Finset.mem_image.mpr ⟨⟨0, c.partSize_pos m⟩, Finset.mem_univ _, rfl⟩⟩
    rw [himg] at hne
    exact Finset.not_nonempty_empty hne

/-- The parts of a finite partition of `Fin n`, sorted by their greatest element: the `m`-th one is
the part of the `m`-th point which is the greatest point of its part. -/
noncomputable def sortedParts (P : Finpartition (Finset.univ : Finset (Fin n)))
    (m : Fin P.parts.card) : Finset (Fin n) :=
  P.part (Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le m)

/-- Each sorted part is a part of `P`. -/
lemma sortedParts_mem (P : Finpartition (Finset.univ : Finset (Fin n)))
    (m : Fin P.parts.card) : sortedParts P m ∈ P.parts :=
  P.part_mem.2 (Finset.mem_univ _)

/-- The greatest elements of the sorted parts are strictly increasing. -/
private lemma sortedParts_max_strictMono (P : Finpartition (Finset.univ : Finset (Fin n))) :
    StrictMono fun m => (sortedParts P m).max' (P.nonempty_of_mem_parts (sortedParts_mem P m)) := by
  have hmax (m : Fin P.parts.card) :
      (sortedParts P m).max' (P.nonempty_of_mem_parts (sortedParts_mem P m)) =
        Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le m := by
    have hmem := Finset.orderEmbOfFin_mem _ P.card_filter_forall_mem_part_le m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact (Finset.max'_eq_iff _ _ _).2 ⟨P.mem_part (Finset.mem_univ _), hmem⟩
  simpa only [hmax] using
    (Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le).strictMono

/-- Distinct indices give distinct sorted parts. -/
lemma sortedParts_injective (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Injective (sortedParts P) := fun m m' h =>
  (sortedParts_max_strictMono P).injective (by simp only [h])

/-- Every part of `P` appears among the sorted parts. -/
lemma sortedParts_surj (P : Finpartition (Finset.univ : Finset (Fin n)))
    {A : Finset (Fin n)} (hA : A ∈ P.parts) : ∃ m, sortedParts P m = A := by
  have hne := P.nonempty_of_mem_parts hA
  have hpart : P.part (A.max' hne) = A := P.part_eq_of_mem hA (A.max'_mem hne)
  have hmem : A.max' hne ∈ Set.range
      (Finset.orderEmbOfFin _ P.card_filter_forall_mem_part_le) := by
    rw [Finset.range_orderEmbOfFin]
    simpa [hpart] using fun y hy => A.le_max' y hy
  obtain ⟨m, hm⟩ := hmem
  exact ⟨m, by rw [sortedParts, hm, hpart]⟩

/-- The ordered finpartition of `Fin n` whose parts are the parts of `P` sorted by increasing
maximum element, each part enumerated in increasing order. -/
noncomputable def ofFinpartition (P : Finpartition (Finset.univ : Finset (Fin n))) :
    OrderedFinpartition n where
  length := P.parts.card
  partSize := fun m => (sortedParts P m).card
  partSize_pos := fun m => Finset.card_pos.mpr (P.nonempty_of_mem_parts (sortedParts_mem P m))
  emb := fun m => Finset.orderEmbOfFin (sortedParts P m) rfl
  emb_strictMono := fun m => (Finset.orderEmbOfFin (sortedParts P m) rfl).strictMono
  parts_strictMono := by
    intro m₁ m₂ hm₁₂
    have hpos₁ : 0 < (sortedParts P m₁).card :=
      Finset.card_pos.mpr (P.nonempty_of_mem_parts (sortedParts_mem P m₁))
    have hpos₂ : 0 < (sortedParts P m₂).card :=
      Finset.card_pos.mpr (P.nonempty_of_mem_parts (sortedParts_mem P m₂))
    -- the last element of each part is its maximum, and the maxima are strictly increasing.
    calc
      (Finset.orderEmbOfFin (sortedParts P m₁) rfl)
          ⟨(sortedParts P m₁).card - 1, Nat.sub_one_lt_of_lt hpos₁⟩
          = (sortedParts P m₁).max' (P.nonempty_of_mem_parts (sortedParts_mem P m₁)) := by
        simpa using (Finset.orderEmbOfFin_last
          (rfl : (sortedParts P m₁).card = (sortedParts P m₁).card) hpos₁)
      _ < (sortedParts P m₂).max' (P.nonempty_of_mem_parts (sortedParts_mem P m₂)) := by
        exact sortedParts_max_strictMono P hm₁₂
      _ = (Finset.orderEmbOfFin (sortedParts P m₂) rfl)
          ⟨(sortedParts P m₂).card - 1, Nat.sub_one_lt_of_lt hpos₂⟩ := by
        simpa using ((Finset.orderEmbOfFin_last
          (rfl : (sortedParts P m₂).card = (sortedParts P m₂).card) hpos₂).symm)
  disjoint := by
    intro m hm m' hm' hne
    change Disjoint (Set.range (Finset.orderEmbOfFin (sortedParts P m) rfl))
      (Set.range (Finset.orderEmbOfFin (sortedParts P m') rfl))
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
    exact P.disjoint (sortedParts_mem P m) (sortedParts_mem P m') ((sortedParts_injective P).ne hne)
  cover := by
    intro a
    obtain ⟨m, hm⟩ := sortedParts_surj P (P.part_mem.2 (Finset.mem_univ a))
    refine ⟨m, ?_⟩
    rw [Finset.range_orderEmbOfFin, hm]
    exact P.mem_part (Finset.mem_univ a)

/-- The parts of `toFinpartition c` are exactly the ranges of the embeddings of `c`. -/
lemma toFinpartition_parts (c : OrderedFinpartition n) :
    (toFinpartition n c).parts =
      (Finset.univ : Finset (Fin c.length)).image (fun m : Fin c.length =>
        (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m)) := rfl

/-- The ranges of the embeddings of `c` are pairwise distinct, so they index the parts of
`toFinpartition c` injectively. -/
lemma toFinpartition_parts_injective (c : OrderedFinpartition n) :
    Function.Injective (fun m : Fin c.length =>
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m)) := by
  intro m m' h
  change (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) =
    (Finset.univ : Finset (Fin (c.partSize m'))).image (c.emb m') at h
  have hmem : c.emb m ⟨0, c.partSize_pos m⟩ ∈
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) :=
    Finset.mem_image.mpr ⟨⟨0, c.partSize_pos m⟩, Finset.mem_univ _, rfl⟩
  rw [h] at hmem
  rcases Finset.mem_image.mp hmem with ⟨r', hr', hr'eq⟩
  exact congrArg Sigma.fst
    (c.emb_injective (a₁ := ⟨m, ⟨0, c.partSize_pos m⟩⟩) (a₂ := ⟨m', r'⟩)
      (by simp [hr'eq]))

/-- The number of parts of `toFinpartition c` is the length of `c`. -/
lemma toFinpartition_parts_card (c : OrderedFinpartition n) :
    (toFinpartition n c).parts.card = c.length := by
  rw [toFinpartition_parts, Finset.card_image_of_injective (Finset.univ : Finset (Fin c.length))
    (toFinpartition_parts_injective c)]
  simp

/-- `toFinpartition` undoes `ofFinpartition`: reconstructing a finite partition from its sorted
parts gives back `P` itself. -/
lemma toFinpartition_ofFinpartition (P : Finpartition (Finset.univ : Finset (Fin n))) :
    toFinpartition n (ofFinpartition P) = P := by
  apply Finpartition.ext
  rw [toFinpartition_parts]
  -- each part `{emb m r | r}` of `ofFinpartition P` is the sorted part `sortedParts P m`
  change (Finset.univ : Finset (Fin P.parts.card)).image
    (fun m : Fin P.parts.card =>
      (Finset.univ : Finset (Fin ((sortedParts P m).card))).image
        ((sortedParts P m).orderEmbOfFin rfl)) = P.parts
  simp only [Finset.image_orderEmbOfFin_univ]
  ext A
  constructor
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨m, hm, rfl⟩
    exact sortedParts_mem P m
  · intro hA
    rcases sortedParts_surj P hA with ⟨m, hm⟩
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩

/-- An ordered finite partition is determined by the ranges of its embeddings. -/
private lemma eq_of_range_emb_eq {c c' : OrderedFinpartition n} (h : c.length = c'.length)
    (hrange : ∀ m, Set.range (c.emb m) = Set.range (c'.emb (Fin.cast h m))) : c = c' := by
  obtain ⟨l, p, hp, e, he, hs, hd, hc⟩ := c
  obtain ⟨l', p', hp', e', he', hs', hd', hc'⟩ := c'
  obtain rfl : l = l' := h
  obtain rfl : p = p' := funext fun m => by
    simpa [Set.ncard_range_of_injective, (he m).injective, (he' m).injective] using
      congrArg Set.ncard (hrange m)
  obtain rfl : e = e' := funext fun m => ((he m).range_inj_of_wellFoundedLT (he' m)).1 (hrange m)
  rfl

/-- The sorted parts of the partition given by `c` are the ranges of the embeddings of `c`, in the
same order. -/
private lemma sortedParts_toFinpartition (c : OrderedFinpartition n) (m : Fin c.length) :
    sortedParts (toFinpartition n c) (Fin.cast (toFinpartition_parts_card c).symm m) =
      (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) := by
  let P := toFinpartition n c
  -- the greatest point of the `m`-th range
  let top (m : Fin c.length) : Fin n :=
    c.emb m ⟨c.partSize m - 1, Nat.sub_one_lt_of_lt (c.partSize_pos m)⟩
  have hpart (m : Fin c.length) :
      P.part (top m) = (Finset.univ : Finset (Fin (c.partSize m))).image (c.emb m) :=
    P.part_eq_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ m))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have htop : top = Finset.orderEmbOfFin _
      (P.card_filter_forall_mem_part_le.trans (toFinpartition_parts_card c)) := by
    refine Finset.orderEmbOfFin_unique _ (fun m => ?_) c.parts_strictMono
    simpa [hpart] using fun r : Fin (c.partSize m) =>
      (c.emb_strictMono m).monotone (Nat.le_pred_of_lt r.isLt)
  rw [← hpart m, htop, sortedParts]
  exact congrArg P.part (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl)

/-- `ofFinpartition` undoes `toFinpartition`: sorting the parts of `toFinpartition c` by their
greatest elements and enumerating them again recovers `c`. -/
lemma ofFinpartition_toFinpartition (c : OrderedFinpartition n) :
    ofFinpartition (toFinpartition n c) = c :=
  eq_of_range_emb_eq (toFinpartition_parts_card c) fun m => by
    refine (Finset.range_orderEmbOfFin (sortedParts (toFinpartition n c) m) rfl).trans ?_
    refine (congrArg (fun s : Finset (Fin n) => (s : Set (Fin n)))
      (sortedParts_toFinpartition c (Fin.cast (toFinpartition_parts_card c) m))).trans ?_
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl

/-- The Möbius coefficient of `toFinpartition c` is `(-1)^(c.length - 1) * (c.length - 1)!`,
which is exactly the value of the `c.length`-th derivative of `Real.log` at `1`. -/
private lemma toFinpartition_cumulantCoefficient (c : OrderedFinpartition n) :
    (toFinpartition n c).cumulantCoefficient =
      (-1 : ℝ) ^ (c.length - 1) * ((c.length - 1).factorial : ℝ) := by
  rw [Finpartition.cumulantCoefficient, toFinpartition_parts_card]

/-- The product over the parts of `toFinpartition c` of a block weight equals the product over
the blocks `j` of the same weight applied to the range of the `j`-th embedding. -/
private lemma toFinpartition_blockProduct (c : OrderedFinpartition n) (f : Finset (Fin n) → ℝ) :
    ∏ B ∈ (toFinpartition n c).parts, f B =
      ∏ j : Fin c.length, f ((Finset.univ : Finset (Fin (c.partSize j))).image (c.emb j)) := by
  simpa [toFinpartition_parts] using Finset.prod_image (toFinpartition_parts_injective c).injOn

/-- `OrderedFinpartition n` and `Finpartition (Finset.univ : Finset (Fin n))` are in bijection:
`toFinpartition` forgets the ordering of the parts, `ofFinpartition` sorts them by maximum. -/
noncomputable def orderedFinpartitionEquiv (n : ℕ) :
    OrderedFinpartition n ≃ Finpartition (Finset.univ : Finset (Fin n)) where
  toFun := toFinpartition n
  invFun := ofFinpartition
  left_inv := ofFinpartition_toFinpartition
  right_inv := toFinpartition_ofFinpartition

end OrderedFinpartition


/-- Analytic Faà di Bruno expansion of the scalar cumulant-generating function.

This is the reusable analytic/combinatorial core behind
`iteratedDeriv_cgf_zero_eq_sum_partitions`.  Informally, unfold `cgf` as
`Real.log ∘ mgf X μ`, use `ProbabilityTheory.mgf_zero` to get `mgf X μ 0 = 1`, and apply the
one-variable Faà di Bruno formula
`iteratedDeriv_comp_eq_sum_orderedFinpartition` to `Real.log ∘ mgf X μ`.  The assumptions give the
required smoothness (`analyticAt_mgf hmgf`, hence `ContDiffAt`); the derivatives of `Real.log` at
`1` are `(-1)^(k-1) * (k-1)!` for `k ≥ 1`; finally, reindex Mathlib's
`OrderedFinpartition n` by ordinary `Finpartition (Finset.univ : Finset (Fin n))`.

References: Mathlib's `Analysis/Calculus/IteratedDeriv/FaaDiBruno.lean` for the analytic formula,
and the classical cumulant/moment formula, e.g. Scholarpedia "Cumulants"
<http://www.scholarpedia.org/article/Cumulants>. -/
lemma iteratedDeriv_cgf_zero_eq_sum_partitions [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (n : ℕ) (hn : n ≠ 0)
    (hmgf : 0 ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv n (cgf X μ) 0 =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (P.cumulantCoefficient : ℝ) * ∏ B ∈ P.parts, iteratedDeriv B.card (mgf X μ) 0 := by
  -- `cgf X μ` is the logarithm of the moment-generating function
  change iteratedDeriv n (Real.log ∘ mgf X μ) 0 =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (P.cumulantCoefficient : ℝ) * ∏ B ∈ P.parts, iteratedDeriv B.card (mgf X μ) 0
  have hmgf1 : mgf X μ 0 = 1 := ProbabilityTheory.mgf_zero
  -- The derivatives of `Real.log` at `1` are the Möbius coefficients
  have hlog (c : OrderedFinpartition n) :
      iteratedDeriv c.length Real.log 1 =
        (-1 : ℝ) ^ (c.length - 1) * ((c.length - 1).factorial : ℝ) :=
    iteratedDeriv_log_one_of_pos (c.length_pos (Nat.pos_of_ne_zero hn))
  -- Each ordered Faà di Bruno summand coincides with the corresponding finpartition summand
  have hsum (c : OrderedFinpartition n) :
    iteratedDeriv c.length Real.log 1 *
        ∏ j : Fin c.length, iteratedDeriv (c.partSize j) (mgf X μ) 0 =
      (OrderedFinpartition.toFinpartition n c).cumulantCoefficient *
        ∏ B ∈ (OrderedFinpartition.toFinpartition n c).parts, iteratedDeriv B.card (mgf X μ) 0 := by
    rw [hlog c, OrderedFinpartition.toFinpartition_cumulantCoefficient c,
      OrderedFinpartition.toFinpartition_blockProduct c (fun B => iteratedDeriv B.card (mgf X μ) 0)]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by
      simp [Finset.card_image_of_injective (Finset.univ : Finset (Fin (c.partSize j)))
        (c.emb_strictMono j).injective])
  -- Faà di Bruno for the composition `Real.log ∘ mgf X μ`
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition (𝕜 := ℝ) (g := Real.log) (f := mgf X μ)
    (x := 0) (i := n) (n := (⊤ : WithTop ℕ∞))
    (by simp [Real.contDiffAt_log, hmgf1])
    (analyticAt_mgf hmgf).contDiffAt
    (le_top : (n : WithTop ℕ∞) ≤ ⊤),
    hmgf1]
  -- reindex the sum over ordered finpartitions to a sum over ordinary finpartitions
  rw [← Equiv.sum_comp (OrderedFinpartition.orderedFinpartitionEquiv n)
    (fun P : Finpartition (Finset.univ : Finset (Fin n)) =>
      (P.cumulantCoefficient : ℝ) * ∏ B ∈ P.parts, iteratedDeriv B.card (mgf X μ) 0)]
  -- compare the two sums term by term
  exact Finset.sum_congr rfl (fun c hc => hsum c)

/-- The cumulant of order 0 is 0. -/
lemma cumulant_zero [IsProbabilityMeasure μ] (X : Ω → ℝ) : cumulant μ X 0 = 0 := by
  dsimp [cumulant]
  simp

/-- Analytic and set-partition definitions of a repeated-variable cumulant agree.

Informal proof: `iteratedDeriv_mgf_zero` identifies the MGF coefficients with moments.  Expanding
the logarithm of a power series with constant coefficient one gives the partition-lattice Möbius
coefficients, so the `n`th CGF derivative is exactly the joint cumulant of `n` copies of `X`. -/
theorem cumulant_eq_jointCumulant [IsProbabilityMeasure μ] (X : Ω → ℝ) (n : ℕ)
    (hmgf : 0 ∈ interior (integrableExpSet X μ)) :
    cumulant μ X n = jointCumulant μ (fun _ : Fin n ↦ X) := by
  by_cases hn : n = 0
  · subst n
    simp [cumulant]
  · dsimp [cumulant, jointCumulant, blockCumulant]
    rw [iteratedDeriv_cgf_zero_eq_sum_partitions X n hn hmgf]
    have h_univ_ne : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      intro h_empty
      have hmem : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) ∈
          (Finset.univ : Finset (Fin n)) := by
        simp
      rw [h_empty] at hmem
      simp at hmem
    simp [Finpartition.cumulantTransform, Finpartition.blockProduct, h_univ_ne,
      blockMoment_const_eq_integral_pow, iteratedDeriv_mgf_zero_eq_moment, hmgf]

end Renormalization

end

end
