/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.JointMoment
import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransformSplit
import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransformLinear
import LeanMachineLearning.ForMathlib.Order.Partition.OrderedFinpartition
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.MGFAnalytic
public import TauCeti.LinearAlgebra.Multilinear.Polarization
public import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransform

/-!
# Joint cumulants and connected correlators

Joint cumulants are defined by the Möbius transform of block moments.  The finite-partition layer
therefore contains all combinatorial coefficients, while this file only supplies probability and
integrability hypotheses.

Deferred proof references:

* G.-C. Rota, Möbius inversion: <https://doi.org/10.1007/BF00531932>.
* Mathlib's analytic MGF theorem:
  `Mathlib.Probability.Moments.MGFAnalytic`.

Each deferred theorem includes an informal proof specialized to its statement.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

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
  rw [Finpartition.cumulantTransform_subtype B]
  congr 1
  ext s
  rw [blockMoment_subtype]

/-- The block moment of an empty set is 1.

Informal proof: The product over an empty set is 1, and the integral of 1 is 1 since `μ` is a
probability measure. -/
lemma blockMoment_empty [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) :
    blockMoment μ X ∅ = 1 := by
  simp [blockMoment]

/-- A joint moment is the sum over partitions of products of connected correlators.

Informal proof: apply `Finpartition.partitionTransform_cumulantTransform` to the block-moment
function.  Its empty value is one by the probability-measure assumption; rewrite each block
cumulant with `blockCumulant_eq_jointCumulant_subtype`.  No partition is enumerated. -/
theorem jointMoment_eq_sum_partition_jointCumulant [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] (X : ι → Ω → ℝ) :
    jointMoment μ X =
      ∑ P : Finpartition (Finset.univ : Finset ι),
        ∏ B ∈ P.parts, jointCumulant μ (fun i : B ↦ X i.val) := by
  rw [jointMoment_def]
  have h_empty : blockMoment μ X ∅ = 1 := blockMoment_empty X
  have h_inv := Finpartition.partitionTransform_cumulantTransform_univ (blockMoment μ X) h_empty
  dsimp [Finpartition.partitionTransform] at h_inv
  rw [← h_inv]
  dsimp [Finpartition.blockProduct]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.prod_congr rfl
  intro B _
  rw [← blockCumulant_eq_jointCumulant_subtype]
  rfl

/-- The first cumulant is the expectation; the index type is any one-element type.

Informal proof: the only partition of a singleton has one block, whose Möbius coefficient is one. -/
theorem jointCumulant_one [Fintype ι] [Unique ι] [DecidableEq ι] (X : ι → Ω → ℝ) :
    jointCumulant μ X = ∫ ω, X default ω ∂μ := by
  dsimp [jointCumulant, blockCumulant, Finpartition.cumulantTransform]
  rw [Finset.univ_unique]
  rw [Finpartition.sum_finpartition_singleton default]
  rw [Finpartition.cumulantCoefficient_top (Finset.singleton_nonempty default)]
  rw [Finpartition.blockProduct_top (Finset.singleton_nonempty default)]
  dsimp [blockMoment]
  simp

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
  rw [Finpartition.sum_finpartition_pair 0 1 (by decide)]
  have h_ne : ({0, 1} : Finset (Fin 2)).Nonempty := by simp
  rw [Finpartition.cumulantCoefficient_top h_ne, Finpartition.blockProduct_top h_ne]
  rw [Finpartition.cumulantCoefficient_bot_pair 0 1 (by decide)]
  rw [Finpartition.blockProduct_bot_pair 0 1 (by decide)]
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

lemma blockMoment_four_eq (X : Fin 4 → Ω → ℝ) :
    blockMoment μ X {0, 1, 2, 3} = ∫ ω, X 0 ω * X 1 ω * X 2 ω * X 3 ω ∂μ := by
  dsimp [blockMoment]
  congr 1
  ext ω
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide, Fin.prod_univ_four]

/-- The block moment of a two-element block is the integral of the product of its two factors. -/
lemma blockMoment_pair [DecidableEq ι] (X : ι → Ω → ℝ) {i j : ι} (hij : i ≠ j) :
    blockMoment μ X {i, j} = ∫ ω, X i ω * X j ω ∂μ := by
  simp only [blockMoment_def, Finset.prod_pair hij]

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
  rw [Finpartition.cumulantTransform_fin_four_of_singleton_vanish _ fun i ↦ by
    simpa [blockMoment] using hcenter i, blockMoment_four_eq]
  simp only [blockMoment_pair X (show (0 : Fin 4) ≠ 1 by decide),
    blockMoment_pair X (show (2 : Fin 4) ≠ 3 by decide),
    blockMoment_pair X (show (0 : Fin 4) ≠ 2 by decide),
    blockMoment_pair X (show (1 : Fin 4) ≠ 3 by decide),
    blockMoment_pair X (show (0 : Fin 4) ≠ 3 by decide),
    blockMoment_pair X (show (1 : Fin 4) ≠ 2 by decide)]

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
  have h := Finpartition.cumulantTransform_equiv e (blockMoment μ X)
  rw [← h]
  congr 1
  ext s
  rw [blockMoment_map_equiv]

lemma blockMoment_eq_integral_mul_prod_erase [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (s : Finset ι) (hi : i ∈ s) :
    ∫ ω, ∏ j ∈ s, X j ω ∂μ = ∫ ω, X i ω * ∏ j ∈ s.erase i, X j ω ∂μ := by
  congr 1
  ext ω
  exact (Finset.mul_prod_erase s (fun j => X j ω) hi).symm

lemma blockMoment_update_notMem [DecidableEq ι]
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
  · exact blockMoment_update_notMem X i _ s hi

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
  apply Finpartition.cumulantTransform_add _ _ _ i
  · intro s
    exact blockMoment_add_update X i Y hX hY s
  · intro s hs
    exact blockMoment_update_notMem X i Y s hs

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
    exact blockMoment_update_notMem X i (c • X i) s hi

/-- Joint cumulants are homogeneous in one argument.

Informal proof: every block containing `i` acquires one factor `c`; finite integral and product
linearity pull that factor through the Möbius sum. -/
theorem jointCumulant_smul [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → ℝ) (i : ι) (c : ℝ) :
    jointCumulant μ (Function.update X i (c • X i)) = c * jointCumulant μ X := by
  dsimp [jointCumulant, blockCumulant]
  have h := Finpartition.cumulantTransform_smul (blockMoment μ X) c i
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
`hasFiniteJointMoments_sum_mul_of_integrable_exp` in `WickFormula.lean`. -/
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
  Finpartition.cumulantTransform_eq_zero_of_split (blockMoment μ X) A hA hAc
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
  rw [show cgf X μ = Real.log ∘ mgf X μ from rfl]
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
      blockMoment_const_eq_integral_pow, iteratedDeriv_mgf_zero hmgf]

end ProbabilityTheory

end

end
