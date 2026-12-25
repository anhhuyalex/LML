/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.DefinitionalFormulas
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
public import LeanMachineLearning.Optimization.Renormalization.Action
public import LeanMachineLearning.Optimization.Renormalization.PairingCardinality
public import LeanMachineLearning.Optimization.Renormalization.Quartic
public import LeanMachineLearning.Optimization.Renormalization.EvenCoupling
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public meta import Mathlib.Data.Fintype.Powerset
public meta import Mathlib.Order.Partition.Finpartition

/-!
# Nearly-Gaussian laws and even interaction hierarchies

This file separates three notions that are easy to conflate informally:

* `NearlyGaussian` says all cumulants above order two vanish at least linearly in a small
  parameter;
* `HierarchicallyNearlyGaussian` records the stronger `2m`-point order `ε^(m-1)`;
* `EvenAction` is an action ansatz whose order-`2m` coupling is assigned that same scaling.

The linked-cluster theorem connects the third notion to the second.  It is not mathematically true
that arbitrary small non-Gaussian couplings automatically obey the hierarchy.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Renormalization

universe uΩ uI

/-- A parity-even polynomial action with interactions through a finite cutoff.  Couplings below
order two and above `cutoff` are ignored by `interactionPotential`. -/
structure EvenAction (ι : Type uI) where
  /-- Quadratic precision matrix. -/
  precision : Matrix ι ι ℝ
  /-- Largest interaction half-degree retained in the action. -/
  cutoff : ℕ
  /-- Symmetric coupling at every even half-degree. -/
  coupling : (m : ℕ) → EvenCoupling ι m

namespace EvenAction

variable {ι : Type uI} [Fintype ι]

/-- Embed the existing quartic action into the general even-action hierarchy. -/
def ofQuartic (P : Matrix ι ι ℝ) (A : EvenCoupling ι 2) : EvenAction ι where
  precision := P
  cutoff := 2
  coupling := fun m => if h : m = 2 then h ▸ A else 0

/-- The interaction part of the action, with the order-`2m` coupling weighted by `ε^(m-1)`. -/
def interactionPotential (A : EvenAction ι) (ε : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ∑ m ∈ Finset.Icc 2 A.cutoff, ε ^ (m - 1) * (A.coupling m).potential z

/-- The defining formula of `interactionPotential`, for rewriting. -/
theorem interactionPotential_def (A : EvenAction ι) (ε : ℝ) (z : EuclideanSpace ℝ ι) :
    interactionPotential A ε z =
      ∑ m ∈ Finset.Icc 2 A.cutoff, ε ^ (m - 1) * (A.coupling m).potential z := rfl

/-- The full hierarchical even action. -/
def potential (A : EvenAction ι) (ε : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  quadraticAction A.precision z + A.interactionPotential ε z

/-- The defining formula of `potential`, for rewriting. -/
theorem potential_def (A : EvenAction ι) (ε : ℝ) (z : EuclideanSpace ℝ ι) :
    potential A ε z =
      quadraticAction A.precision z + A.interactionPotential ε z := rfl

/-- The normalized law of the full action, relative to Euclidean volume. -/
def measure (A : EvenAction ι) (ε : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.tilted fun z => -(A.potential ε z)

-- An action with cutoff `2` has interaction potential equal to its single half-degree-two term:
-- the sum in `interactionPotential` runs over `m ∈ Icc 2 2 = {2}` with weight `ε^(2-1) = ε`.
private lemma interactionPotential_eq_of_cutoff_two {ι : Type uI} [Fintype ι]
    (A : EvenAction ι) (hcut : A.cutoff = 2) (ε : ℝ) (z : EuclideanSpace ℝ ι) :
    A.interactionPotential ε z = ε * (A.coupling 2).potential z := by
  simp [interactionPotential, hcut]

-- The half-degree-two slot of `ofQuartic` carries the original quartic coupling.
private lemma ofQuartic_coupling_two {ι : Type uI}
    (P : Matrix ι ι ℝ) (A : EvenCoupling ι 2) :
    (ofQuartic P A).coupling 2 = A := by
  simp [ofQuartic]

/-- The general interaction potential specializes to the existing quartic potential.

Informal proof: `Finset.Icc 2 2` contains only two, the assigned scaling is `ε^(2-1)=ε`, and
`(2*2)!` is `4!`.  All definitions then agree term by term.  Source: comparison of
`eq:quartic-action-intro` with `eq:schematic-action-decomposition` in
`docs/Renormalization.md`.
-/
theorem interactionPotential_ofQuartic (P : Matrix ι ι ℝ) (A : EvenCoupling ι 2)
    (ε : ℝ) (z : EuclideanSpace ℝ ι) :
    (ofQuartic P A).interactionPotential ε z = ε * A.potential z := by
  rw [interactionPotential_eq_of_cutoff_two (ofQuartic P A) rfl,
    ofQuartic_coupling_two]

/-- The full action is invariant under the global sign flip.

Informal proof: the quadratic term has degree two and each interaction monomial has degree `2m`;
replacing every coordinate by its negative contributes the factor `(-1)^(2m)=1`.  Finite sums
preserve the equality.  Source: the parity discussion preceding
`eq:schematic-action-decomposition` in `docs/Renormalization.md`.
-/
theorem potential_neg (A : EvenAction ι) (ε : ℝ) (z : EuclideanSpace ℝ ι) :
    A.potential ε (-z) = A.potential ε z := by
  dsimp [EvenAction.potential]
  have hquad : quadraticAction A.precision (-z) = quadraticAction A.precision z := by
    simp [quadraticAction, mulVec_neg]
  have hint : A.interactionPotential ε (-z) = A.interactionPotential ε z := by
    simp only [EvenAction.interactionPotential_def]
    apply Finset.sum_congr rfl
    intro m _hm
    rw [EvenCoupling.potential_neg (A.coupling m) z]
  rw [hquad, hint]

/-- The full hierarchical even action is continuous. -/
theorem continuous_potential (A : EvenAction ι) (ε : ℝ) : Continuous (A.potential ε) := by
  simp only [funext (EvenAction.potential_def A ε)]
  exact (continuous_quadraticAction A.precision).add (by
    simp only [funext (EvenAction.interactionPotential_def A ε)]
    exact continuous_finsetSum (Finset.Icc 2 A.cutoff) (fun m _hm => by
      exact (EvenCoupling.continuous_potential (A.coupling m)).const_mul (ε ^ (m - 1))))

/-- The interaction-deformed Gaussian law is sign-flip invariant.

Informal proof: Euclidean volume is invariant under negation and the full action is even by
`potential_neg`.  Changing variables `z ↦ -z` in the tilted density leaves the measure unchanged.
Source: parity discussion
in `docs/Renormalization.md`, lines 457--459 and the nearly-Gaussian action subsection.
-/
theorem measure_isNegInvariant (A : EvenAction ι) (ε : ℝ) :
    (A.measure ε).IsNegInvariant :=
  isNegInvariant_tilted volume fun z => congrArg Neg.neg (potential_neg A ε z)

end EvenAction

/-- A family of laws is nearly Gaussian when every cumulant above degree two is at least first
order in the small parameter. -/
def NearlyGaussian {Ω : Type uΩ} {ι : Type uI} [MeasurableSpace Ω]
    (law : ℝ → Measure Ω) (X : ι → Ω → ℝ) (l : Filter ℝ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ index : Fin n → ι,
    (fun ε => jointCumulant (law ε) (fun r : Fin n => X (index r))) =O[l] fun ε => ε

/-- The stronger hierarchy occurring in wide-network effective theories. -/
def HierarchicallyNearlyGaussian {Ω : Type uΩ} {ι : Type uI} [MeasurableSpace Ω]
    (law : ℝ → Measure Ω) (X : ι → Ω → ℝ) (l : Filter ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ index : Fin (2 * m) → ι,
    (fun ε => jointCumulant (law ε) (fun r : Fin (2 * m) => X (index r))) =O[l]
      fun ε => ε ^ (m - 1)

/-- On a right-neighborhood of zero, a higher power of `ε` is `O` of a lower one.

Informal proof: eventually `0 ≤ ε ≤ 1`, so `ε^b ≤ ε^a` whenever `a ≤ b`. -/
private lemma pow_isBigO_nhdsWithin_Ici (a b : ℕ) (hab : a ≤ b) :
    (fun ε : ℝ => ε ^ b) =O[nhdsWithin 0 (Set.Ici 0)] (fun ε : ℝ => ε ^ a) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin,
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with ε hε0 hε1
  have hε0' : 0 ≤ ε := Set.mem_Ici.mp hε0
  rw [one_mul, Real.norm_of_nonneg (pow_nonneg hε0' _), Real.norm_of_nonneg (pow_nonneg hε0' _)]
  exact pow_le_pow_of_le_one hε0' (le_of_lt hε1) hab

/-- A hierarchical family is nearly Gaussian on a neighborhood of zero.

Informal proof: for `m≥2`, `ε^(m-1)=O(ε)` near zero.  Odd cumulants vanish for the even-action
families of interest; after splitting an order `n≥3` by parity, the even case follows from the
hierarchy and the odd case is zero.  Source: definition of nearly-Gaussianity and equation
`eq:connected-correlator-hierarchy` in `docs/Renormalization.md`.
-/
theorem HierarchicallyNearlyGaussian.nearlyGaussian_of_odd_eq_zero
    {Ω : Type uΩ} {ι : Type uI} [MeasurableSpace Ω]
    {law : ℝ → Measure Ω} {X : ι → Ω → ℝ}
    (h : HierarchicallyNearlyGaussian law X (nhdsWithin 0 (Set.Ici 0)))
    (hodd : ∀ n : ℕ, Odd n → ∀ index : Fin n → ι,
      (fun ε => jointCumulant (law ε) (fun r : Fin n => X (index r))) = 0) :
    NearlyGaussian law X (nhdsWithin 0 (Set.Ici 0)) := by
  intro n hn index
  by_cases hnodd : Odd n
  · -- odd order: the cumulant is identically zero, and `0 = O(ε)`
    rw [hodd n hnodd index]
    exact Asymptotics.isBigO_zero _ _
  · -- even order: `n = 2 * m` with `2 ≤ m`; use the hierarchy and `ε ^ (m - 1) = O(ε)`
    obtain ⟨m, rfl⟩ := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hnodd)
    simpa only [pow_one] using
      (h m (by omega) index).trans (pow_isBigO_nhdsWithin_Ici 1 (m - 1) (by omega))

/-- The interaction potential is nonnegative on the nonnegative parameter ray.

This is the domination input in the linked-cluster proof: for `ε ≥ 0`, every retained
interaction vertex has a nonnegative coefficient `ε ^ (d - 1)` and a nonnegative polynomial
potential.
-/
private lemma EvenAction.interactionPotential_nonneg_of_nonneg
    {ι : Type uI} [Fintype ι]
    (A : EvenAction ι)
    (hnonneg : ∀ d ∈ Finset.Icc 2 A.cutoff, ∀ z, 0 ≤ (A.coupling d).potential z)
    {ε : ℝ} (hε : 0 ≤ ε) (z : EuclideanSpace ℝ ι) :
    0 ≤ A.interactionPotential ε z := by
  simp only [EvenAction.interactionPotential_def]
  exact Finset.sum_nonneg (fun d hd =>
    mul_nonneg (pow_nonneg hε _) (hnonneg d hd z))

/-- Nonnegative interactions preserve Gaussian domination on the right half-line.

Informal proof: if `ε ≥ 0`, then the preceding lemma gives
`A.interactionPotential ε z ≥ 0`, hence
`exp (-(quadraticAction P z + interaction z)) ≤ exp (-(quadraticAction P z))`.  The right-hand
side is integrable by positive definiteness of `P`.
-/
private lemma EvenAction.integrable_exp_neg_potential_of_nonneg
    {ι : Type uI} [Fintype ι]
    (A : EvenAction ι) (hP : A.precision.PosDef)
    (hnonneg : ∀ d ∈ Finset.Icc 2 A.cutoff, ∀ z, 0 ≤ (A.coupling d).potential z)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (-(A.potential ε z))) volume := by
  refine Integrable.mono (integrable_exp_neg_quadraticAction_of_posDef A.precision hP) ?_ ?_
  · exact (Real.continuous_exp.comp (EvenAction.continuous_potential A ε).neg).aestronglyMeasurable
  · filter_upwards with z
    have hint : 0 ≤ A.interactionPotential ε z :=
      EvenAction.interactionPotential_nonneg_of_nonneg A hnonneg hε z
    have hle : -(A.potential ε z) ≤ -(quadraticAction A.precision z) := by
      dsimp [EvenAction.potential]
      linarith
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using Real.exp_le_exp.mpr hle

/-- Analytic and combinatorial core of the linked-cluster hierarchy.

This lemma isolates the missing reusable API behind
`EvenAction.connectedCorrelatorHierarchy`.  Its intended proof is the standard linked-cluster
argument: compare `A.measure ε` with the Gaussian law at `ε = 0`; use `hP` for Gaussian tails and
`hnonneg` for domination of the normalized tilt on `ε ≥ 0`; Taylor-expand the normalized moments
up to order `m - 2`; then use the Möbius transform defining `jointCumulant` to cancel disconnected
Wick contractions.  A connected Wick graph with `2m` external legs and vertices of half-degrees
`d₁, …, dᵣ` has `ℓ ≥ r - 1` internal edges and satisfies `Σ dᵢ = m + ℓ`, hence its interaction
weight is `ε ^ Σ(dᵢ - 1)` with exponent `m + ℓ - r ≥ m - 1`.

References: Roberts--Yaida--Hanin, *The Principles of Deep Learning Theory*, equation (1.83)
(also `docs/Renormalization.md`, `eq:connected-correlator-hierarchy`), and the linked-cluster
summary at <https://en.wikipedia.org/wiki/Linked-cluster_theorem>.
-/
private theorem EvenAction.linkedCluster_power_counting_bound
    {ι : Type uI} [Fintype ι]
    (A : EvenAction ι) (hP : A.precision.PosDef)
    (hnonneg : ∀ m ∈ Finset.Icc 2 A.cutoff, ∀ z, 0 ≤ (A.coupling m).potential z)
    (m : ℕ) (hm : 2 ≤ m) (index : Fin (2 * m) → ι) :
    (fun ε => jointCumulant (A.measure ε)
        (fun r : Fin (2 * m) => fun z : EuclideanSpace ℝ ι => z (index r)))
      =O[nhdsWithin 0 (Set.Ici 0)] fun ε => ε ^ (m - 1) := by
  -- The two hypotheses first give the analytic domination needed for every nonnegative
  -- parameter.  This is the part of the proof already supported by the local action API.
  have hdom : ∀ᶠ ε in nhdsWithin 0 (Set.Ici (0 : ℝ)),
      Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (-(A.potential ε z))) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact EvenAction.integrable_exp_neg_potential_of_nonneg A hP hnonneg (Set.mem_Ici.mp hε)
  -- In the full linked-cluster proof, `hdom` justifies Taylor expansion under the integral on
  -- the right half-line.  The remaining, currently missing, reusable theorem is the standard
  -- connected-diagram cancellation and power-counting statement: the Möbius transform defining
  -- `jointCumulant` cancels all disconnected Wick contractions, while every connected graph with
  -- `2*m` external legs has interaction weight at least `ε^(m-1)`.  An informal proof is given in
  -- the theorem docstring above and in `docs/Renormalization.md`, equation
  -- `eq:connected-correlator-hierarchy`; see also
  -- <https://en.wikipedia.org/wiki/Linked-cluster_theorem>.
  sorry

/-- Linked-cluster hierarchy for the explicitly scaled even action.

Informal proof: use positive-definiteness of the stored precision to identify the quadratic law
with a Gaussian, then expand normalized expectations in the interaction vertices.  In a connected
diagram with `2m` external legs, a collection of vertices of half-degrees `d₁,...,dᵣ` can be
connected only if `Σ(dᵢ-1) ≥ m-1`.  Its coupling weight is exactly
`ε^Σ(dᵢ-1)`, so every connected contribution is `O(ε^(m-1))`.  Disconnected diagrams cancel in
the cumulant Möbius transform.  Nonnegativity supplies domination of every right-hand Taylor
remainder by Gaussian polynomial moments.  This is the linked-cluster theorem; see
<https://en.wikipedia.org/wiki/Linked-cluster_theorem> and equation
`eq:connected-correlator-hierarchy` in `docs/Renormalization.md`.
-/
theorem EvenAction.connectedCorrelatorHierarchy
    {ι : Type uI} [Fintype ι]
    (A : EvenAction ι) (hP : A.precision.PosDef)
    (hnonneg : ∀ m ∈ Finset.Icc 2 A.cutoff, ∀ z, 0 ≤ (A.coupling m).potential z) :
    HierarchicallyNearlyGaussian A.measure (fun i z => z i)
      (nhdsWithin 0 (Set.Ici 0)) :=
  fun m hm index => EvenAction.linkedCluster_power_counting_bound A hP hnonneg m hm index

/-- The hierarchically scaled even action is, in particular, nearly Gaussian.

Informal proof: apply `EvenAction.connectedCorrelatorHierarchy` to even orders.  Odd connected
correlators vanish because `EvenAction.measure_isNegInvariant` and coordinate products have odd
parity.  Finally use `HierarchicallyNearlyGaussian.nearlyGaussian_of_odd_eq_zero`.  Source:
definition of nearly-Gaussianity and equation `eq:connected-correlator-hierarchy` in
`docs/Renormalization.md`.
-/
theorem EvenAction.nearlyGaussian
    {ι : Type uI} [Fintype ι]
    (A : EvenAction ι) (hP : A.precision.PosDef)
    (hnonneg : ∀ m ∈ Finset.Icc 2 A.cutoff, ∀ z, 0 ≤ (A.coupling m).potential z) :
    NearlyGaussian A.measure (fun i z => z i) (nhdsWithin 0 (Set.Ici 0)) := by
  sorry

/-- Formal truncation consequence of hierarchical connected-correlator scaling. -/
def TruncationAccurateTo {Ω : Type uΩ} {ι : Type uI} [MeasurableSpace Ω]
    (law : ℝ → Measure Ω) (X : ι → Ω → ℝ) (k : ℕ) (l : Filter ℝ) : Prop :=
  ∀ m : ℕ, k < m → ∀ index : Fin (2 * m) → ι,
    (fun ε => jointCumulant (law ε) (fun r : Fin (2 * m) => X (index r))) =O[l] fun ε => ε ^ k

/-- Hierarchical scaling licenses neglecting connected correlators above a fixed cutoff.

The hierarchy controls every half-degree `m ≥ 2`; the two-point half-degree `m = 1` is not part
of `HierarchicallyNearlyGaussian`, so boundedness of the two-point cumulant is supplied as the
separate hypothesis `h2`.  For `m ≥ 2` with `k < m` we have `m - 1 ≥ k`, and on a neighborhood of
zero `ε^(m-1)=O(ε^k)`.  Composing this elementary power estimate with the hierarchy's `IsBigO`
bound gives the claim.  This is the precise cumulant-level content of the truncation discussion
following `eq:connected-correlator-hierarchy` in `docs/Renormalization.md`.
-/
theorem HierarchicallyNearlyGaussian.truncationAccurateTo
    {Ω : Type uΩ} {ι : Type uI} [MeasurableSpace Ω]
    {law : ℝ → Measure Ω} {X : ι → Ω → ℝ} {k : ℕ}
    (h : HierarchicallyNearlyGaussian law X (nhdsWithin 0 (Set.Ici 0)))
    (h2 : ∀ index : Fin (2 * 1) → ι,
      (fun ε => jointCumulant (law ε) (fun r : Fin (2 * 1) => X (index r)))
        =O[nhdsWithin 0 (Set.Ici 0)] fun _ => (1 : ℝ)) :
    TruncationAccurateTo law X k (nhdsWithin 0 (Set.Ici 0)) := by
  intro m hm index
  by_cases hm2 : 2 ≤ m
  · exact (h m hm2 index).trans (pow_isBigO_nhdsWithin_Ici k (m - 1) (by omega))
  · obtain rfl : m = 1 := by omega
    obtain rfl : k = 0 := by omega
    simpa only [pow_zero] using h2 index

/-! ## Parity consequences -/

/-- Every odd coordinate moment vanishes under a sign-flip-invariant law; no integrability is
needed.

Informal proof: a product of `n` coordinates changes by `(-1)^n=-1` under global negation when
`n` is odd.  Apply `jointMoment_eq_zero_of_odd`.  Source: `docs/Renormalization.md`,
lines 457--459.
-/
theorem jointMoment_coordinates_eq_zero_of_odd
    {ι : Type uI} [Finite ι] (ν : Measure (EuclideanSpace ℝ ι)) [ν.IsNegInvariant]
    (n : ℕ) (hn : Odd n) (index : Fin n → ι) :
    jointMoment ν (fun r : Fin n => fun z => z (index r)) = 0 :=
  let : Fintype ι := Fintype.ofFinite ι
  jointMoment_eq_zero_of_odd ν (fun r z => by simp) (by simpa using hn)

/-- A joint cumulant of an odd number of odd observables vanishes under a negation-invariant law.
No moment hypothesis is needed.

Informal proof: expand `jointCumulant` as its partition Möbius sum.  Since the total cardinality
is odd, every partition has an odd-cardinality block, whose block moment vanishes by
`blockMoment_eq_zero_of_odd`; so every block product vanishes. -/
theorem jointCumulant_eq_zero_of_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [MeasurableSpace E] [InvolutiveNeg E] [MeasurableNeg E]
    (ν : Measure E) [ν.IsNegInvariant] {X : ι → E → ℝ}
    (hX : ∀ i, Function.Odd (X i)) (hι : Odd (Fintype.card ι)) :
    jointCumulant ν X = 0 :=
  Finpartition.cumulantTransform_eq_zero_of_odd
    (fun _ hB => blockMoment_eq_zero_of_odd ν hX hB) (by simpa using hι)

/-- Every odd connected coordinate correlator vanishes under parity symmetry; no moment hypothesis
is needed.

Informal proof: apply `jointCumulant_eq_zero_of_odd` to the coordinate observables, which are odd.
Source: `docs/Renormalization.md`, lines 457--459 and the paragraph before
`eq:schematic-action-decomposition`.
-/
theorem jointCumulant_coordinates_eq_zero_of_odd
    {ι : Type uI} [Finite ι] (ν : Measure (EuclideanSpace ℝ ι)) [ν.IsNegInvariant]
    (n : ℕ) (hn : Odd n) (index : Fin n → ι) :
    jointCumulant ν (fun r : Fin n => fun z => z (index r)) = 0 :=
  let : Fintype ι := Fintype.ofFinite ι
  jointCumulant_eq_zero_of_odd ν (fun r z => by simp) (by simpa using hn)

/-! ## The six-point worked example -/

/-- The finite set of all `(4,2)` partitions of six labelled positions: those with two blocks, each
of size two or four. -/
noncomputable def fourTwoPartitions :
    Finset (Finpartition (Finset.univ : Finset (Fin 6))) :=
  Finset.univ.filter fun P => P.parts.card = 2 ∧ ∀ B ∈ P.parts, B.card = 2 ∨ B.card = 4

/-- Membership in `fourTwoPartitions`. -/
theorem mem_fourTwoPartitions {P : Finpartition (Finset.univ : Finset (Fin 6))} :
    P ∈ fourTwoPartitions ↔ P.parts.card = 2 ∧ ∀ B ∈ P.parts, B.card = 2 ∨ B.card = 4 := by
  simp [fourTwoPartitions]

/-- In a partition of six positions into blocks of even size, a block with `b` elements leaves
`6 - b` elements for the other blocks, which have at least two elements each. -/
private lemma sixPoint_block_card_bounds
    {P : Finpartition (Finset.univ : Finset (Fin 6))} (heven : ∀ B ∈ P.parts, Even B.card)
    {B : Finset (Fin 6)} (hB : B ∈ P.parts) :
    2 ≤ B.card ∧ B.card + 2 * (P.parts.card - 1) ≤ 6 := by
  have htwo (C) (hC : C ∈ P.parts) : 2 ≤ C.card := by
    have := heven C hC
    have := (P.nonempty_of_mem_parts hC).card_pos
    grind
  have hrest : _ ≤ ∑ C ∈ P.parts.erase B, C.card := (P.parts.erase B).card_nsmul_le_sum _ 2
    fun C hC => htwo C (Finset.mem_of_mem_erase hC)
  have hsum : B.card + ∑ C ∈ P.parts.erase B, C.card = _ :=
    (Finset.add_sum_erase _ _ hB).trans P.sum_card_parts
  rw [Finset.card_erase_of_mem hB, smul_eq_mul] at hrest
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  exact ⟨htwo B hB, by omega⟩

/-- A block weight that vanishes on blocks of odd size has a partition sum over six positions that
splits into the one-block, the `(4,2)` and the `(2,2,2)` partitions. -/
private lemma sum_blockProduct_fin_six (f : Finset (Fin 6) → ℝ)
    (hodd : ∀ B : Finset (Fin 6), Odd B.card → f B = 0) :
    ∑ P : Finpartition (Finset.univ : Finset (Fin 6)), P.blockProduct f =
      f Finset.univ + ∑ P ∈ fourTwoPartitions, P.blockProduct f +
        Finpartition.pairingSum f Finset.univ := by
  have huniv : (Finset.univ : Finset (Fin 6)).Nonempty := Finset.univ_nonempty
  have hterm (P : Finpartition (Finset.univ : Finset (Fin 6))) : P.blockProduct f =
      (if P = ⊤ then P.blockProduct f else 0) +
        (if P ∈ fourTwoPartitions then P.blockProduct f else 0) +
        if ∀ B ∈ P.parts, B.card = 2 then P.blockProduct f else 0 := by
    by_cases heven : ∀ B ∈ P.parts, Even B.card
    · -- the number of blocks decides which of the three sums contains `P`
      have hbound := fun B hB => sixPoint_block_card_bounds heven (B := B) hB
      obtain ⟨B₀, hB₀⟩ := P.parts_nonempty huniv.ne_empty
      have hpos : 0 < P.parts.card := Finset.card_pos.2 ⟨B₀, hB₀⟩
      have htop : P = ⊤ ↔ P.parts.card = 1 :=
        (P.card_parts_eq_one_iff huniv.ne_empty).symm
      have hfour : P ∈ fourTwoPartitions ↔ P.parts.card = 2 := by
        refine mem_fourTwoPartitions.trans (and_iff_left_of_imp fun h B hB => ?_)
        have := hbound B hB
        have := heven B hB
        grind
      have hpair : (∀ B ∈ P.parts, B.card = 2) ↔ P.parts.card = 3 := by
        refine ⟨fun h => ?_, fun h B hB => by have := hbound B hB; omega⟩
        have hsum := P.sum_card_parts
        rw [Finset.sum_congr rfl h] at hsum
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hle := hbound B₀ hB₀
      simp only [htop, hfour, hpair]
      obtain h | h | h : P.parts.card = 1 ∨ P.parts.card = 2 ∨ P.parts.card = 3 := by omega
      all_goals simp [h]
    · -- a block of odd size gives a zero factor
      push Not at heven
      obtain ⟨B, hB, hBodd⟩ := heven
      have h0 : P.blockProduct f = 0 :=
        Finset.prod_eq_zero hB (hodd B hBodd)
      simp [h0]
  rw [Finset.sum_congr rfl fun P _ => hterm P]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finpartition.blockProduct_top huniv, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Finset.sum_filter, Finpartition.pairingSum_eq_sum_filter]
  congr!

/-- The six-point moment decomposes into connected `6`, `(4,2)`, and `(2,2,2)` pieces.

Informal proof: write the joint moment as the sum over all partitions of the products of the block
cumulants.  A partition with a block of odd size contributes zero.  The remaining partitions have
block sizes `6`, `(4,2)`, or `(2,2,2)`.  Source: equation
`eq:six-point-moment-in-terms-of-connected` in `docs/Renormalization.md`.
-/
theorem jointMoment_six_eq_connected_decomposition
    {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 6 → Ω → ℝ)
    (hodd : ∀ B : Finset (Fin 6), Odd B.card → blockCumulant μ X B = 0) :
    jointMoment μ X = jointCumulant μ X +
      ∑ P ∈ fourTwoPartitions, P.blockProduct (blockCumulant μ X) +
        Finpartition.pairingSum (blockCumulant μ X) Finset.univ :=
  (partitionTransform_cumulantTransform_univ (blockMoment μ X) (blockMoment_empty X)).symm.trans
    (sum_blockProduct_fin_six (blockCumulant μ X) hodd)

/-- Every `(4,2)` partition of six positions consists of a block with two elements and of its
complement. -/
private lemma exists_parts_eq_pair_of_mem_fourTwoPartitions
    {P : Finpartition (Finset.univ : Finset (Fin 6))} (hP : P ∈ fourTwoPartitions) :
    ∃ B, B.card = 2 ∧ P.parts = {B, Finset.univ \ B} := by
  rw [mem_fourTwoPartitions] at hP
  obtain ⟨B, C, hBC, hparts⟩ := Finset.card_eq_two.1 hP.1
  have hB : B ∈ P.parts := by simp [hparts]
  have hC : C ∈ P.parts := by simp [hparts]
  have hdisj : Disjoint B C := P.disjoint hB hC hBC
  have hunion : B ∪ C = Finset.univ := by simp [← P.sup_parts, hparts]
  have hsum := P.sum_card_parts
  rw [hparts, Finset.sum_pair hBC, Finset.card_univ, Fintype.card_fin] at hsum
  rcases hP.2 B hB with h | h
  · exact ⟨B, h, by rw [hparts, ← hunion, Finset.union_sdiff_cancel_left hdisj]⟩
  · refine ⟨C, by omega, ?_⟩
    rw [hparts, ← hunion, Finset.union_sdiff_cancel_right hdisj, Finset.pair_comm]

/-- **The sum over the `(4,2)` partitions** is the sum over the two-element blocks, each multiplied
by the weight of its complement. -/
theorem sum_fourTwoPartitions_blockProduct {R : Type*} [CommSemiring R]
    (f : Finset (Fin 6) → R) :
    ∑ P ∈ fourTwoPartitions, P.blockProduct f =
      ∑ B ∈ Finset.univ.powersetCard 2, f B * f (Finset.univ \ B) := by
  have hcompl {B : Finset (Fin 6)} (hB : B.card = 2) : (Finset.univ \ B).card = 4 := by
    simp [Finset.card_sdiff, hB]
  have hne {B : Finset (Fin 6)} (hB : B.card = 2) : B ≠ Finset.univ \ B := fun h => by
    have := hcompl hB
    rw [← h] at this
    omega
  symm
  refine Finset.sum_bij (fun B hB => (Finpartition.indiscrete (a := Finset.univ \ B)
    fun h => by simpa [h] using hcompl (Finset.mem_powersetCard.1 hB).2).extend (b := B)
      (fun h => by simpa [h] using (Finset.mem_powersetCard.1 hB).2)
      Finset.sdiff_disjoint (Finset.sdiff_union_of_subset (Finset.subset_univ B))) ?_ ?_ ?_ ?_
  · intro B hB
    have h2 := (Finset.mem_powersetCard.1 hB).2
    simp [mem_fourTwoPartitions, Finset.card_pair (hne h2), h2, hcompl h2]
  · intro B hB C hC h
    have hBC : B ∈ ({C, Finset.univ \ C} : Finset (Finset (Fin 6))) := by
      have := congrArg Finpartition.parts h
      simp only [Finpartition.extend_parts, Finpartition.indiscrete_parts] at this
      simp [← this]
    rcases Finset.mem_insert.1 hBC with h | h
    · exact h
    · have := hcompl (Finset.mem_powersetCard.1 hC).2
      rw [← Finset.mem_singleton.1 h, (Finset.mem_powersetCard.1 hB).2] at this
      omega
  · intro P hP
    obtain ⟨B, hB, hparts⟩ := exists_parts_eq_pair_of_mem_fourTwoPartitions hP
    refine ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ B, hB⟩, Finpartition.ext ?_⟩
    simp [hparts]
  · intro B hB
    rw [Finpartition.blockProduct_extend, Finpartition.blockProduct_def]
    simp

/-- If the moments of odd order vanish, then the cumulants of odd order vanish. -/
private lemma blockCumulant_eq_zero_of_odd
    {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Fin 6 → Ω → ℝ)
    (hodd : ∀ C : Finset (Fin 6), Odd C.card → blockMoment μ X C = 0)
    (B : Finset (Fin 6)) (hB : Odd B.card) :
    blockCumulant μ X B = 0 :=
  Finpartition.cumulantTransform_eq_zero_of_odd hodd hB

/-- If the first moments vanish, then the second cumulants are the second moments. -/
private lemma blockCumulant_eq_blockMoment_of_card_two
    {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Fin 6 → Ω → ℝ) (B : Finset (Fin 6)) (hB : B.card = 2)
    (hodd : ∀ C : Finset (Fin 6), Odd C.card → blockMoment μ X C = 0) :
    blockCumulant μ X B = blockMoment μ X B := by
  obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 hB
  exact cumulantTransform_pair_of_singleton_vanish (fun i => hodd {i} (by simp)) a b

/-- The `(4,2)` part of the sixth moment in terms of the moments. The fourth cumulant is the fourth
moment minus a sum over three pairings, and in this way every pairing of the six positions is
subtracted three times, once for each of its blocks. -/
private lemma sum_fourTwoPartitions_blockCumulant_eq
    {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Fin 6 → Ω → ℝ)
    (hodd : ∀ B : Finset (Fin 6), Odd B.card → blockMoment μ X B = 0) :
    ∑ P ∈ fourTwoPartitions, P.blockProduct (blockCumulant μ X) =
      ∑ P ∈ fourTwoPartitions, P.blockProduct (blockMoment μ X) -
        3 * Finpartition.pairingSum (blockMoment μ X) Finset.univ := by
  have h3 := Finpartition.sum_powersetCard_two_mul_pairingSum (blockMoment μ X)
    (s := (Finset.univ : Finset (Fin 6))) (m := 3) (by simp)
  rw [Nat.cast_ofNat] at h3
  rw [sum_fourTwoPartitions_blockProduct, sum_fourTwoPartitions_blockProduct, ← h3,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B hB => ?_
  have h2 := (Finset.mem_powersetCard.1 hB).2
  have h4 : blockCumulant μ X (Finset.univ \ B) = _ :=
    Finpartition.cumulantTransform_of_card_eq_four (fun i => hodd {i} (by simp))
      (by simp [Finset.card_sdiff, h2])
  rw [blockCumulant_eq_blockMoment_of_card_two μ X B h2 hodd, h4, mul_sub]

/-- Explicit sixth-cumulant formula for a parity-symmetric law.

Informal proof: substitute the two- and four-point moment--cumulant relations into
`jointMoment_six_eq_connected_decomposition` and collect coefficients.  Each of the fifteen
pairings occurs once in the six-point moment, three times through the `(4,2)` subtraction, and
hence with final coefficient `+2`.  Source: equation `eq:C6` in `docs/Renormalization.md`.
-/
theorem jointCumulant_six_eq_moments
    {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin 6 → Ω → ℝ)
    (hodd : ∀ B : Finset (Fin 6), Odd B.card → blockMoment μ X B = 0) :
    jointCumulant μ X = jointMoment μ X -
      ∑ P ∈ fourTwoPartitions, P.blockProduct (blockMoment μ X) +
        2 * Finpartition.pairingSum (blockMoment μ X) Finset.univ := by
  have h_odd_cumulant : ∀ B : Finset (Fin 6), Odd B.card → blockCumulant μ X B = 0 :=
    blockCumulant_eq_zero_of_odd μ X hodd
  have h_cumulant := jointMoment_six_eq_connected_decomposition μ X h_odd_cumulant
  rw [sum_fourTwoPartitions_blockCumulant_eq μ X hodd] at h_cumulant
  have h_pairing : Finpartition.pairingSum (blockCumulant μ X) Finset.univ =
      Finpartition.pairingSum (blockMoment μ X) Finset.univ := by
    simp only [Finpartition.pairingSum_def]
    apply Finset.sum_congr rfl
    intro P _hP
    apply Finset.prod_congr rfl
    intro B hB
    have hB_card : B.card = 2 := P.property B hB
    exact blockCumulant_eq_blockMoment_of_card_two μ X B hB_card hodd
  rw [h_pairing] at h_cumulant
  linarith

/-- There are fifteen pairings of six labelled positions.

Informal proof: choose the partner of position zero in five ways.  Pair the least remaining
position in three ways, after which the last pair is forced, giving `5 * 3 * 1 = 15`.  Source:
the fifteen pairing terms displayed in equation `eq:C6` of `docs/Renormalization.md`.
-/
theorem card_pairing_fin_six :
    Fintype.card (Finpartition.Pairing (Finset.univ : Finset (Fin 6))) = 15 := by
  rw [Finpartition.Pairing.card_eq_factorial_div 3 _ (by simp)]
  norm_num

-- `card_fourTwoPartition_fin_six` (there are fifteen `(4,2)` partitions of six labelled
-- positions) is in `SixPointCounting.lean`; nothing here depends on it.

/-! ## Gaussian diagonalization and interaction versus independence -/

/-- A diagonal multivariate Gaussian is exactly a product of one-dimensional Gaussian laws.

This is Tau Ceti's `TauCeti.Probability.multivariateGaussian_diagonal_eq_map_pi` for mean zero, read
in the coordinate-function space `ι → ℝ`.
Source: equation `eq:gaussian-statistical-independence-day` in `docs/Renormalization.md`.
-/
theorem multivariateGaussian_diagonal_eq_map_pi_gaussianReal
    {ι : Type uI} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) :
    Measure.map (EuclideanSpace.equiv ι ℝ)
        (multivariateGaussian 0 (Matrix.diagonal fun i => (v i : ℝ))) =
      Measure.pi fun i : ι => gaussianReal 0 (v i) := by
  rw [TauCeti.Probability.multivariateGaussian_diagonal_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

/-- Coordinates of a centered Gaussian with diagonal covariance are mutually independent.

Informal proof: rewrite the law using
`multivariateGaussian_diagonal_eq_map_pi_gaussianReal`; coordinate evaluation after the inverse
Euclidean equivalence is ordinary product-space evaluation, and `iIndepFun_pi` supplies mutual
independence.  Source: equation `eq:gaussian-statistical-independence-day`.
-/
theorem iIndepFun_coordinate_multivariateGaussian_diagonal
    {ι : Type uI} [Fintype ι] [DecidableEq ι] (v : ι → ℝ≥0) :
    iIndepFun (fun i (z : EuclideanSpace ℝ ι) => z i)
      (multivariateGaussian 0 (Matrix.diagonal fun i => (v i : ℝ))) := by
  have hS : (Matrix.diagonal fun i => (v i : ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => (v i).coe_nonneg
  have hmeas : ∀ i : ι, AEMeasurable (fun z : EuclideanSpace ℝ ι => z i)
      (multivariateGaussian 0 (Matrix.diagonal fun i => (v i : ℝ))) := fun i => by fun_prop
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).2 ?_
  have hcoord : ∀ i : ι,
      (multivariateGaussian 0 (Matrix.diagonal fun i => (v i : ℝ))).map (fun z => z i) =
        gaussianReal 0 (v i) := by
    intro i
    have h := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)).map_eq
    simpa using h
  rw [show (fun (ω : EuclideanSpace ℝ ι) (i : ι) => ω i) = ⇑(EuclideanSpace.equiv ι ℝ) from rfl,
    multivariateGaussian_diagonal_eq_map_pi_gaussianReal]
  congr 1
  funext i
  exact (hcoord i).symm

/-- Orthogonal diagonalization transports a Gaussian to independent one-dimensional coordinates.

Informal proof: a linear image of a centered Gaussian has covariance `O K Oᵀ`.  Under the stated
diagonalization hypothesis this is `diagonal v`; apply the preceding product-law equality.  This
formalizes the basis-change argument in equation `eq:gaussian-statistical-independence-day`.
-/
theorem map_multivariateGaussian_eq_pi_of_orthogonal_diagonalization
    {ι : Type uI} [Fintype ι] [DecidableEq ι]
    (K O : Matrix ι ι ℝ) (v : ι → ℝ≥0)
    (hO : O.transpose * O = 1)
    (hdiag : O * K * O.transpose = Matrix.diagonal fun i => (v i : ℝ)) :
    Measure.map
        (fun z : EuclideanSpace ℝ ι => O *ᵥ (EuclideanSpace.equiv ι ℝ z))
        (multivariateGaussian 0 K) =
      Measure.pi fun i : ι => gaussianReal 0 (v i) := by
  -- `O` is orthogonal, so `K` is recovered as `Oᵀ * diag v * O`, which is `PosSemidef`.
  have hKeq : O.transpose * (Matrix.diagonal fun i => (v i : ℝ)) * O = K := by
    calc O.transpose * (Matrix.diagonal fun i => (v i : ℝ)) * O
        = O.transpose * (O * K * O.transpose) * O := by rw [hdiag]
      _ = O.transpose * O * K * (O.transpose * O) := by noncomm_ring
      _ = 1 * K * 1 := by rw [hO]
      _ = K := by simp
  have hK : K.PosSemidef := by
    rw [← hKeq]
    have h := (Matrix.PosSemidef.diagonal (fun i => (v i).coe_nonneg)).mul_mul_conjTranspose_same
      O.transpose
    simpa using h
  -- Reduce to the diagonal case: `O *ᵥ (equiv z) = equiv (toEuclideanCLM O z)`.
  have hfun : (fun z : EuclideanSpace ℝ ι => O *ᵥ (EuclideanSpace.equiv ι ℝ z)) =
      (EuclideanSpace.equiv ι ℝ) ∘ (toEuclideanCLM (𝕜 := ℝ) O) := by
    funext z
    exact (ofLp_toEuclideanCLM O z).symm
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hD : (Matrix.diagonal fun i => (v i : ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => (v i).coe_nonneg
  have hip : ∀ x y : EuclideanSpace ℝ ι, (⟪x, y⟫ : ℝ) = x ⬝ᵥ y := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hstep : Measure.map (toEuclideanCLM (𝕜 := ℝ) O) (multivariateGaussian 0 K) =
      multivariateGaussian 0 (Matrix.diagonal fun i => (v i : ℝ)) := by
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
    ext t
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    set w : EuclideanSpace ℝ ι := WithLp.toLp 2 (O.transpose *ᵥ t) with hw_def
    have hpt : ∀ z : EuclideanSpace ℝ ι,
        (⟪toEuclideanCLM (𝕜 := ℝ) O z, t⟫ : ℝ) = ⟪z, w⟫ := by
      intro z
      rw [hw_def, hip z (WithLp.toLp 2 (O.transpose *ᵥ t)), real_inner_comm, inner_toEuclideanCLM]
      exact dotProduct_transpose_mulVec O.transpose t z
    simp_rw [hpt]
    rw [← charFun_apply, charFun_multivariateGaussian hK]
    have hquad : w ⬝ᵥ K *ᵥ w = t ⬝ᵥ (Matrix.diagonal fun i => (v i : ℝ)) *ᵥ t := by
      rw [hw_def, ← hdiag]
      rw [show (O * K * O.transpose) *ᵥ t = O *ᵥ (K *ᵥ (O.transpose *ᵥ t)) by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]]
      rw [show t ⬝ᵥ O *ᵥ (K *ᵥ (O.transpose *ᵥ t)) =
          (K *ᵥ (O.transpose *ᵥ t)) ⬝ᵥ O.transpose *ᵥ t from
          dotProduct_transpose_mulVec O.transpose t (K *ᵥ (O.transpose *ᵥ t))]
      exact dotProduct_comm _ _
    rw [hquad, charFun_multivariateGaussian hD, inner_zero_right, inner_zero_right]
  rw [hstep, multivariateGaussian_diagonal_eq_map_pi_gaussianReal]

/-- A nonzero mixed cumulant rules out independence across that split. -/
theorem not_indepFun_of_jointCumulant_ne_zero
    {Ω : Type uΩ} {ι : Type uI} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (A : Finset ι)
    (hA : A.Nonempty) (hAc : (Finset.univ \ A).Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hne : jointCumulant μ X ≠ 0) :
    ¬ IndepFun (fun ω (i : A) ↦ X i.val ω) (fun ω (i : {i : ι // i ∉ A}) ↦ X i.val ω) μ := by
  intro hindep
  exact hne (jointCumulant_eq_zero_of_indepFun_split X A hA hAc hmeas hindep)

/-- A nonzero mixed quartic contraction eventually obstructs factorization across every nontrivial
split of its four external positions.

This is the correct qualified version of “a quartic interaction breaks independence.”  Merely
assuming that the coefficient tensor is nonzero would be false: a sum of separate one-coordinate
quartic potentials can still define a product law.

Informal proof: `fourthCumulant_isBigO` says the mixed fourth cumulant is
`-ε * fourPointContraction + O(ε²)`.  If the contraction is nonzero, division by `ε` shows that
the cumulant is nonzero for all sufficiently small positive `ε`.  Independence across `B` would
force it to vanish by `jointCumulant_eq_zero_of_indepFun_split`, a contradiction.  Source: the
interaction/independence discussion after equation `eq:gaussian-statistical-independence-day` in
`docs/Renormalization.md`.

No moment hypothesis on the deformed law is needed: the vanishing of split cumulants
(`jointCumulant_eq_zero_of_indepFun_split`) is purely algebraic once independence factors every
block moment, with non-integrable blocks handled by the junk value of the integral.
-/
theorem EvenCoupling.eventually_not_indepFun_of_fourPointContraction_ne_zero
    {ι : Type uI} [Fintype ι] [DecidableEq ι]
    (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hA : ∀ z, 0 ≤ A.potential z)
    (index : Fin 4 → ι)
    (B : Finset (Fin 4)) (hB : B.Nonempty) (hBc : (Finset.univ \ B).Nonempty)
    (hcontract : A.fourPointContraction K index ≠ 0) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ¬ IndepFun (fun z (r : B) ↦ z (index r.val))
        (fun z (r : {r : Fin 4 // r ∉ B}) ↦ z (index r.val))
        (deform (multivariateGaussian 0 K) A.potential ε) := by
  set l : Filter ℝ := nhdsWithin 0 (Set.Ioi (0 : ℝ)) with hl_def
  set c : ℝ := A.fourPointContraction K index with hc_def
  set f : ℝ → ℝ := fun ε => jointCumulant (deform (multivariateGaussian 0 K) A.potential ε)
    (fun r : Fin 4 => fun z => z (index r)) with hf_def
  have hcore := A.fourthCumulant_isBigO K hK hA index
  have hsq : Asymptotics.IsLittleO l (fun ε : ℝ => ε ^ 2) (fun ε : ℝ => ε) := by
    have h0 : Asymptotics.IsLittleO (𝓝 (0 : ℝ)) (fun ε : ℝ => ε ^ 2) (fun ε : ℝ => ε) := by
      simpa using (Asymptotics.isLittleO_pow_id (n := 2) (𝕜 := ℝ) (by norm_num : 1 < (2 : ℕ)))
    exact h0.mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))
  have hlittleO : Asymptotics.IsLittleO l (fun ε => f ε + ε * c) (fun ε : ℝ => ε) :=
    (hcore.mono (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).trans_isLittleO hsq
  have htend0 : Tendsto (fun ε => (f ε + ε * c) / ε) l (𝓝 0) :=
    hlittleO.tendsto_div_nhds_zero
  have hcongr : (fun ε => (f ε + ε * c) / ε) =ᶠ[l] fun ε => f ε / ε + c := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    field_simp
  have htend0' : Tendsto (fun ε => f ε / ε + c) l (𝓝 0) := htend0.congr' hcongr
  have htend : Tendsto (fun ε => f ε / ε) l (𝓝 (-c)) := by
    have h := htend0'.sub (tendsto_const_nhds (x := c))
    simpa using h
  have hne : ∀ᶠ ε in l, f ε / ε ≠ 0 :=
    htend.eventually_ne (by simpa using hcontract)
  have hfne : ∀ᶠ ε in l, f ε ≠ 0 := by
    filter_upwards [hne] with ε hε
    exact fun h => hε (by rw [h, zero_div])
  filter_upwards [hfne] with ε hεne
  exact not_indepFun_of_jointCumulant_ne_zero _ _ B hB hBc (fun r => by fun_prop) hεne

end Renormalization

end

end
