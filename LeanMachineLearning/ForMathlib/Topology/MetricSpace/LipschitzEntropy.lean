/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringExamples
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Topology.Connected.FiniteClosedCover
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Analysis.Normed.Module.CoveringNumber
public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The metric entropy of the Lipschitz functions

Let `F` be the class of the `L`-Lipschitz functions from a metric space `X` to `[0, M]`, with the
supremum distance. Suppose that `X` has a net of `n + 1` points, at scale `ε / (4 L)`, in which each
point but the first is close to an earlier one. Then `F` is covered by `(⌊2 M / ε⌋ + 1) 3 ^ n` balls
of radius `ε`: a function is determined up to `ε` by its value at the first point, rounded to a
multiple of `ε / 2`, and by the increments of the rounded values, which are `-1`, `0` or `1`.
Conversely, `F` contains `2 ^ m` functions with distances at least `ε`, if `X` has `m` points with
distances at least `ε / L`. For the unit interval both bounds are exponential in `1 / ε`.

If `X` is connected, the points of any net of radius `η` can be numbered so that each is within `2
η` of an earlier one. So the `L`-Lipschitz functions which vanish at a given point are covered by `3
^ N(η)` balls of radius `8 L η`. For a connected set in dimension `d` this is `exp (C / ε ^ d)`.

## Main results

* `Metric.coveringNumber_le_card_of_forall_mem`: a set is covered by as many balls as there are
  values of a code which determines its points up to `ε`.
* `BoundedContinuousFunction.coveringNumber_le_card_mul_three_pow`: the bound for a net linked in a
  tree and any class of Lipschitz functions;
  `BoundedContinuousFunction.coveringNumber_lipschitzWith_le`: the functions with values in
  `[0, M]`.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_eq_zero_le`: the functions on a connected
  space which vanish at a point.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_eq_zero_le_exp`: at most
  `exp (2 (18 L r / ε) ^ d)` balls for a connected subset of a ball of radius `r` in dimension `d`.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_Icc_le`: the bound for an interval.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_unitInterval_le_exp`: at most
  `exp (8 / ε)` balls for `[0, 1]`, `L = M = 1` and `ε < 1 / 2`;
  `BoundedContinuousFunction.externalCoveringNumber_lipschitzWith_eq_one`: one ball for `ε ≥ M / 2`.
* `BoundedContinuousFunction.two_pow_card_le_packingNumber_of_shatters`: a class which shatters `m`
  points has a packing of `2 ^ m` functions;
  `BoundedContinuousFunction.two_pow_card_le_packingNumber_lipschitzWith` and
  `BoundedContinuousFunction.two_pow_le_packingNumber_lipschitzWith_Icc`: the lower bounds for the
  Lipschitz functions;
  `BoundedContinuousFunction.two_pow_card_sub_one_le_packingNumber_of_lipschitzWith_subset`: for
  the functions which vanish at a point.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 5.16, Remark 5.17 and
  Problem 5.8(a).
-/

open Finset Metric
open scoped BoundedContinuousFunction ENNReal NNReal

public section

/-- If a code with values in a finite set `T` determines the points of `A` up to `ε`, then `A` is
covered by `|T|` balls of radius `ε` with centres in `A`. -/
theorem Metric.coveringNumber_le_card_of_forall_mem {X κ : Type*} [PseudoEMetricSpace X] {A : Set X}
    {ε : ℝ≥0} (c : X → κ) (T : Finset κ) (hT : ∀ x ∈ A, c x ∈ T)
    (hc : ∀ x ∈ A, ∀ y ∈ A, c x = c y → edist x y ≤ ε) : coveringNumber ε A ≤ T.card := by
  obtain ⟨C, hCA, hC⟩ := Set.exists_subset_bijOn A c
  have hcover : IsCover ε A C := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := hC.surjOn (Set.mem_image_of_mem c hx)
    exact ⟨y, hy, hc x hx y (hCA hy) hyx.symm⟩
  refine (hcover.coveringNumber_le_encard hCA).trans ?_
  rw [← hC.injOn.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard (Set.image_subset_iff.2 fun x hx ↦ hT x (hCA hx))

namespace BoundedContinuousFunction

section Upper

variable {X : Type*} [PseudoMetricSpace X] {L ε : ℝ≥0} {M : ℝ}

/-- **Lipschitz functions are determined by rounded values along a tree.** Let `p 0, …, p n` be
points of `X` such that `p (i + 1)` is at distance at most `ε / (4 L)` from an earlier point
`p (q i)`, and every point of `X` is at distance at most `ε / (4 L)` from some `p i`. Let `A` be a
class of `L`-Lipschitz functions whose values at `p 0`, rounded to multiples of `ε / 2`, take at
most `|Z|` values. Then `A` is covered by `|Z| 3 ^ n` balls of radius `ε`. -/
theorem coveringNumber_le_card_mul_three_pow (hε : 0 < ε) (p : ℕ → X) (q : ℕ → ℕ) {n : ℕ}
    (hq : ∀ i < n, q i ≤ i) (hp : ∀ i < n, 4 * L * dist (p (i + 1)) (p (q i)) ≤ ε)
    (hcover : ∀ x, ∃ i ≤ n, 4 * L * dist x (p i) ≤ ε) {A : Set (X →ᵇ ℝ)}
    (hA : ∀ f ∈ A, LipschitzWith L f) (Z : Finset ℤ) (hZ : ∀ f ∈ A, ⌊2 * f (p 0) / ε⌋ ∈ Z) :
    coveringNumber ε A ≤ (Z.card * 3 ^ n : ℕ) := by
  have hε' : (0 : ℝ) < ε := hε
  let r (f : X →ᵇ ℝ) (i : ℕ) : ℤ := ⌊2 * f (p i) / ε⌋
  have hlip {f : X →ᵇ ℝ} (hf : LipschitzWith L f) {x y : X} (h : 4 * L * dist x y ≤ ε) :
      |f x - f y| ≤ ε / 4 := by
    have := hf.dist_le_mul x y
    rw [Real.dist_eq] at this
    linarith
  have hscale (u v : ℝ) : |2 * u / ε - 2 * v / ε| = 2 * |u - v| / ε := by
    rw [← sub_div, ← mul_sub, abs_div, abs_mul]
    simp
  refine (coveringNumber_le_card_of_forall_mem
    (fun f ↦ (r f 0, fun i : Fin n ↦ r f (i + 1) - r f (q i)))
    (Z ×ˢ Fintype.piFinset fun _ ↦ Icc (-1) 1)
    (fun f hf ↦ ?_) fun f hf g hg hfg ↦ ?_).trans_eq ?_
  · simp only [mem_product, mem_Icc, Fintype.mem_piFinset]
    refine ⟨hZ f hf, fun i ↦ ?_⟩
    refine abs_le.1 (Int.abs_floor_sub_floor_le_one (le_trans ?_ one_half_lt_one.le))
    have h1 := hlip (hA f hf) (hp i i.isLt)
    rw [hscale, div_le_iff₀ hε']
    linarith
  · have hr (i : ℕ) (hi : i ≤ n) : r f i = r g i := by
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        rcases i with _ | i
        · exact congrArg Prod.fst hfg
        · have h1 := congrFun (congrArg Prod.snd hfg) ⟨i, hi⟩
          have h2 := ih (q i) (Nat.lt_succ_of_le (hq i hi)) ((hq i hi).trans (Nat.le_of_succ_le hi))
          simp only at h1
          lia
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_le hε'.le]
    intro x
    obtain ⟨i, hi, hx⟩ := hcover x
    have h1 := abs_le.1 (hlip (hA f hf) hx)
    have h2 := abs_le.1 (hlip (hA g hg) hx)
    have h3 : |2 * f (p i) / ε - 2 * g (p i) / ε| < 1 :=
      Int.abs_sub_lt_one_of_floor_eq_floor (hr i hi)
    rw [hscale, div_lt_one hε', ← lt_div_iff₀' two_pos, abs_lt] at h3
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · simp [card_product, Fintype.card_piFinset]

/-- A number of `[0, M]`, rounded to a multiple of `ε / 2`, has `⌊2 M / ε⌋ + 1` possible values. -/
private lemma floor_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 M) :
    ⌊2 * u / ε⌋ ∈ Icc 0 (⌊2 * M / ε⌋₊ : ℤ) := by
  have hM : 0 ≤ M := hu.1.trans hu.2
  have hu0 := hu.1
  rw [mem_Icc, Int.natCast_floor_eq_floor (by positivity)]
  refine ⟨Int.floor_nonneg.2 (by positivity), Int.floor_le_floor ?_⟩
  gcongr
  exact hu.2

/-- **The metric entropy of the Lipschitz functions.** Let `p 0, …, p n` be points of `X` such that
`p (i + 1)` is at distance at most `ε / (4 L)` from an earlier point `p (q i)`, and every point of
`X` is at distance at most `ε / (4 L)` from some `p i`. Then the `L`-Lipschitz functions
`X → [0, M]` are covered by `(⌊2 M / ε⌋ + 1) 3 ^ n` balls of radius `ε`. -/
theorem coveringNumber_lipschitzWith_le (hε : 0 < ε) (p : ℕ → X) (q : ℕ → ℕ) {n : ℕ}
    (hq : ∀ i < n, q i ≤ i) (hp : ∀ i < n, 4 * L * dist (p (i + 1)) (p (q i)) ≤ ε)
    (hcover : ∀ x, ∃ i ≤ n, 4 * L * dist x (p i) ≤ ε) :
    coveringNumber ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} ≤
      ((⌊2 * M / ε⌋₊ + 1) * 3 ^ n : ℕ) :=
  (coveringNumber_le_card_mul_three_pow hε p q hq hp hcover
    (A := {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M}) (fun _ hf ↦ hf.1)
    (Icc 0 (⌊2 * M / ε⌋₊ : ℤ)) fun _ hf ↦ floor_mem_Icc (hf.2 (p 0))).trans_eq (by simp)

/-- **Lipschitz functions on a connected space**: let `X` be connected and covered by `N` balls of
radius `η`, and `8 L η ≤ ε`. A class of `L`-Lipschitz functions whose values at a point `x₀`,
rounded to multiples of `ε / 2`, take at most `|Z|` values, is covered by `|Z| 3 ^ N` balls of
radius `ε`. The points of a net of a connected space can be numbered such that each is within `2 η`
of an earlier one. -/
theorem coveringNumber_le_card_mul_three_pow_of_preconnectedSpace [PreconnectedSpace X] {η : ℝ≥0}
    {N : ℕ} (hN : coveringNumber η (Set.univ : Set X) ≤ N) (hε : 0 < ε) (h : 8 * L * η ≤ ε)
    {A : Set (X →ᵇ ℝ)} (hA : ∀ f ∈ A, LipschitzWith L f) (x₀ : X) (Z : Finset ℤ)
    (hZ : ∀ f ∈ A, ⌊2 * f x₀ / ε⌋ ∈ Z) : coveringNumber ε A ≤ (Z.card * 3 ^ N : ℕ) := by
  classical
  have h' : 8 * L * η ≤ (ε : ℝ) := by exact_mod_cast h
  have htop := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hN
  set C : Finset X := insert x₀ finite_minimalCover.toFinset with hC
  have hcard : C.card ≤ N + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    have := (encard_minimalCover htop).trans_le hN
    rw [finite_minimalCover.encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  have hnet (x : X) : ∃ c ∈ C, dist x c ≤ η := by
    obtain ⟨c, hc, hxc⟩ := isCover_minimalCover htop (Set.mem_univ x)
    exact ⟨c, mem_insert_of_mem (finite_minimalCover.mem_toFinset.2 hc), by
      change edist x c ≤ η at hxc
      rwa [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist] at hxc⟩
  obtain ⟨p, q, hp0, hpC, hpq⟩ := exists_enumeration_of_iUnion_eq_univ
    (B := fun c : X ↦ closedBall c (η : ℝ)) (s := C) (fun _ _ ↦ isClosed_closedBall)
    (fun c _ ↦ ⟨c, mem_closedBall_self η.coe_nonneg⟩)
    (Set.eq_univ_of_forall fun x ↦ by simpa using hnet x) (mem_insert_self x₀ _)
  have hpos : 0 < C.card := card_pos.2 ⟨x₀, mem_insert_self x₀ _⟩
  refine (coveringNumber_le_card_mul_three_pow (n := C.card - 1) hε p q
    (fun i hi ↦ (hpq i (by lia)).1) (fun i hi ↦ ?_) (fun x ↦ ?_) hA Z
    fun f hf ↦ hp0 ▸ hZ f hf).trans ?_
  · obtain ⟨-, x, hx1, hx2⟩ := hpq i (by lia)
    have h1 : dist (p (i + 1)) (p (q i)) ≤ 2 * η := by
      have := dist_triangle_left (p (i + 1)) (p (q i)) x
      rw [mem_closedBall] at hx1 hx2
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (L : ℝ))
    linarith
  · obtain ⟨c, hc, hxc⟩ := hnet x
    obtain ⟨k, hk, rfl⟩ := hpC c hc
    refine ⟨k, by lia, (mul_le_mul_of_nonneg_left hxc (by positivity)).trans ?_⟩
    have : 0 ≤ (L : ℝ) * η := by positivity
    linarith
  · exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right three_pos (by lia))

/-- **The Lipschitz functions which vanish at a point**: if a connected space is covered by `N`
balls of radius `η`, then the `L`-Lipschitz functions which vanish at `x₀` are covered by `3 ^ N`
balls of radius `ε ≥ 8 L η`. -/
theorem coveringNumber_lipschitzWith_eq_zero_le [PreconnectedSpace X] {η : ℝ≥0} {N : ℕ}
    (hN : coveringNumber η (Set.univ : Set X) ≤ N) (hε : 0 < ε) (h : 8 * L * η ≤ ε) (x₀ : X) :
    coveringNumber ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0} ≤ (3 ^ N : ℕ) :=
  (coveringNumber_le_card_mul_three_pow_of_preconnectedSpace hN hε h
    (A := {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0}) (fun _ hf ↦ hf.1) x₀ {0}
    fun f hf ↦ by simp [hf.2]).trans_eq (by simp)

/-- The `L`-Lipschitz functions from a connected space to `[0, M]` are covered by
`(⌊2 M / ε⌋ + 1) 3 ^ N` balls of radius `ε`, if the space is covered by `N` balls of radius `η` and
`8 L η ≤ ε`. -/
theorem coveringNumber_lipschitzWith_le_of_preconnectedSpace [PreconnectedSpace X] [Nonempty X]
    {η : ℝ≥0} {N : ℕ} (hN : coveringNumber η (Set.univ : Set X) ≤ N) (hε : 0 < ε)
    (h : 8 * L * η ≤ ε) :
    coveringNumber ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} ≤
      ((⌊2 * M / ε⌋₊ + 1) * 3 ^ N : ℕ) :=
  (coveringNumber_le_card_mul_three_pow_of_preconnectedSpace hN hε h
    (A := {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M}) (fun _ hf ↦ hf.1)
    (Classical.arbitrary X) (Icc 0 (⌊2 * M / ε⌋₊ : ℤ))
    fun _ hf ↦ floor_mem_Icc (hf.2 _)).trans_eq (by simp)

/-- For `ε ≥ L diam X` one ball, around the function `0`, covers the `L`-Lipschitz functions which
vanish at `x₀`. -/
theorem coveringNumber_lipschitzWith_eq_zero_le_one {x₀ : X} (h : ∀ x, L * dist x x₀ ≤ ε) :
    coveringNumber ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0} ≤ 1 := by
  have hcov : IsCover ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0} {0} := fun f hf ↦ by
    refine ⟨0, rfl, ?_⟩
    change edist f 0 ≤ ε
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_le ε.coe_nonneg]
    intro x
    have h1 := hf.1.dist_le_mul x x₀
    rw [hf.2] at h1
    exact h1.trans (h x)
  have h0 : (0 : X →ᵇ ℝ) ∈ {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0} :=
    ⟨LipschitzWith.const' 0, rfl⟩
  exact (hcov.coveringNumber_le_encard (Set.singleton_subset_iff.2 h0)).trans_eq
    (Set.encard_singleton _)

/-- **The metric entropy of the Lipschitz functions in dimension `d`**: let `K` be a connected
subset of a ball of radius `r` in a normed space of dimension `d`. For every `ε > 0` the
`L`-Lipschitz functions on `K` which vanish at a point `x₀` are covered by
`exp (2 (18 L r / ε) ^ d)` balls of radius `ε`. -/
theorem coveringNumber_lipschitzWith_eq_zero_le_exp {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsPreconnected K) {c : E} {r : ℝ≥0}
    (hKr : K ⊆ closedBall c r) (hε : 0 < ε) (x₀ : K) :
    (coveringNumber ε {f : K →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0} : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (2 * (18 * L * r / ε) ^ Module.finrank ℝ E)) := by
  have hε' : (0 : ℝ) < ε := hε
  have := isPreconnected_iff_preconnectedSpace.1 hK
  rcases le_or_gt (2 * L * r) ε with hs | hs
  · have hs' : 2 * L * r ≤ (ε : ℝ) := by exact_mod_cast hs
    refine (ENat.toENNReal_le.2 (coveringNumber_lipschitzWith_eq_zero_le_one fun x ↦ ?_)).trans ?_
    · have h2 : dist x x₀ ≤ 2 * r := by
        have h3 := mem_closedBall.1 (hKr x.property)
        have h4 := mem_closedBall.1 (hKr x₀.property)
        rw [Subtype.dist_eq]
        linarith [dist_triangle_right (x : E) x₀ c]
      exact (mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans (by linarith)
    · rw [ENat.toENNReal_one, ENNReal.one_le_ofReal]
      exact Real.one_le_exp (by positivity)
  · have hs' : (ε : ℝ) < 2 * L * r := by exact_mod_cast hs
    have hL : 0 < L := pos_of_ne_zero fun h ↦ by simp [h] at hs
    have hL' : (0 : ℝ) < L := hL
    have hη0 : 0 < ε / (8 * L) := by positivity
    have hcov : (coveringNumber (ε / (8 * L)) (Set.univ : Set K) : ℝ≥0∞) ≤
        ENNReal.ofReal ((18 * L * r / ε) ^ Module.finrank ℝ E) := by
      rw [← isometry_subtypeVal.coveringNumber_image' Subtype.val_injective.injOn,
        Set.image_univ, Subtype.range_coe, ENNReal.ofReal_pow (by positivity)]
      refine (TauCeti.coveringNumber_le_of_subset_closedBall hKr).trans ?_
      gcongr
      rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ← ENNReal.coe_div hη0.ne']
      rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      rw [div_div_eq_mul_div, ← sub_nonneg]
      have : 18 * L * r / ε - (1 + 2 * r * (8 * L) / ε) = (2 * L * r - ε) / (ε : ℝ) := by
        field_simp
        ring
      rw [this]
      exact div_nonneg (sub_nonneg.2 hs'.le) hε'.le
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
      (ENat.toENNReal_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcov))
    rw [← hm, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcov
    refine (ENat.toENNReal_le.2 (coveringNumber_lipschitzWith_eq_zero_le hm.ge hε
      (mul_div_cancel₀ ε (by positivity)).le x₀)).trans ?_
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    push_cast
    refine (pow_le_pow_left₀ three_pos.le h3 m).trans ?_
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_comm]
    gcongr

/-- For `ε ≥ M / 2` one ball of radius `ε`, around the constant `M / 2`, covers all functions with
values in `[0, M]`. -/
theorem externalCoveringNumber_lipschitzWith_eq_one (hM : 0 ≤ M) (hε : M / 2 ≤ ε) :
    externalCoveringNumber ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} = 1 := by
  have hne : {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M}.Nonempty :=
    ⟨const X 0, LipschitzWith.const' 0, fun _ ↦ ⟨le_rfl, hM⟩⟩
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.2 (externalCoveringNumber_pos_iff.2 hne).ne')
  have hcover : IsCover ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M}
      {const X (M / 2)} := fun f hf ↦ by
    refine ⟨_, rfl, ?_⟩
    change edist f (const X (M / 2)) ≤ ε
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_le ε.coe_nonneg]
    intro x
    rw [Real.dist_eq, const_apply, abs_le]
    constructor <;> linarith [(hf.2 x).1, (hf.2 x).2]
  simpa using hcover.externalCoveringNumber_le_encard

end Upper

/-- **Shattering bounds packing numbers from below**: a class of bounded continuous functions
which `ε`-shatters a set of `m` points contains `2 ^ m` functions with distances more than `δ`,
for every `δ < ε`. -/
theorem two_pow_card_le_packingNumber_of_shatters {X : Type*} [TopologicalSpace X]
    {A : Set (X →ᵇ ℝ)} {δ : ℝ≥0} {ε : ℝ} (hδ : δ < ε) {I : Finset X}
    (hI : FunctionClass.Shatters ((⇑) '' A) ε I) : (2 ^ I.card : ℕ) ≤ packingNumber δ A := by
  obtain ⟨h, hh⟩ := FunctionClass.shatters_iff.1 hI
  simp only [Set.exists_mem_image] at hh
  choose! f hf hf1 hf2 using hh
  -- functions for different subsets differ by at least `ε` at some point
  have key {J K : Finset X} (hJ : J ⊆ I) (hK : K ⊆ I) (hJK : ¬ J ⊆ K) :
      (δ : ℝ) < dist (f J) (f K) := by
    obtain ⟨x, hxJ, hxK⟩ := not_subset.1 hJK
    have h1 := hf1 J hJ x hxJ
    have h2 := hf2 K hK x (hJ hxJ) hxK
    refine hδ.trans_le (le_trans ?_ (dist_coe_le_dist x))
    rw [Real.dist_eq]
    exact le_trans (by linarith) (neg_le_abs _)
  have hsep {J K : Finset X} (hJ : J ⊆ I) (hK : K ⊆ I) (hne : J ≠ K) :
      (δ : ℝ≥0∞) < edist (f J) (f K) := by
    refine lt_of_not_ge fun hle ↦ absurd (NNReal.coe_le_coe.2 (edist_le_coe.1 hle)) (not_le.2 ?_)
    rw [coe_nnDist]
    by_cases h : J ⊆ K
    · rw [dist_comm]
      exact key hK hJ fun h' ↦ hne (h.antisymm h')
    · exact key hJ hK h
  have hinj : Set.InjOn f (I.powerset : Set (Finset X)) := fun J hJ K hK hJK ↦ by
    by_contra hne
    simpa [hJK] using hsep (mem_powerset.1 hJ) (mem_powerset.1 hK) hne
  rw [← card_powerset, ← Set.encard_coe_eq_coe_finsetCard, ← hinj.encard_image]
  refine IsSeparated.encard_le_packingNumber ?_ ?_
  · rintro _ ⟨J, hJ, rfl⟩
    exact hf J (mem_powerset.1 hJ)
  · rintro _ ⟨J, hJ, rfl⟩ _ ⟨K, hK, rfl⟩ hne
    exact hsep (mem_powerset.1 hJ) (mem_powerset.1 hK) fun h ↦ hne (h ▸ rfl)

/-- Shattering by the Lipschitz functions `X → [0, M]` does not change if they are regarded as
bounded continuous functions. -/
theorem image_coe_lipschitzWith {X : Type*} [PseudoMetricSpace X] {L : ℝ≥0} {M : ℝ} :
    ((⇑) '' {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} : Set (X → ℝ)) =
      {f | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun f hf ↦ hf) fun f hf ↦ ?_
  exact ⟨ofNormedAddCommGroup f hf.1.continuous M fun x ↦ by
    rw [Real.norm_of_nonneg (hf.2 x).1]; exact (hf.2 x).2, hf, rfl⟩

/-- **The lower bound**: if `m` points of `X` have distances at least `ε / L`, `0 ≤ δ < ε ≤ M`, then
there are `2 ^ m` functions in the class of the `L`-Lipschitz functions `X → [0, M]` with distances
more than `δ`. -/
theorem two_pow_card_le_packingNumber_lipschitzWith {X : Type*} [PseudoMetricSpace X] {L δ : ℝ≥0}
    {M ε : ℝ} (hδ : δ < ε) (hM : ε ≤ M) {I : Finset X}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ε ≤ L * dist x y) :
    (2 ^ I.card : ℕ) ≤
      packingNumber δ {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} := by
  refine two_pow_card_le_packingNumber_of_shatters hδ ?_
  rw [image_coe_lipschitzWith]
  exact (FunctionClass.shatters_lipschitzWith_Icc_iff (δ.coe_nonneg.trans hδ.le) hM).2 hI

/-- **The lower bound for the functions which vanish at a point**: if `m` points of `X` have
distances at least `2 ε / L`, `0 ≤ δ < ε ≤ M`, and `A` contains the `L`-Lipschitz functions
`X → [0, M]` which vanish at `x₀`, then there are `2 ^ (m - 1)` functions in `A` with distances
more than `δ`. -/
theorem two_pow_card_sub_one_le_packingNumber_of_lipschitzWith_subset {X : Type*}
    [PseudoMetricSpace X] {L δ : ℝ≥0} {M ε : ℝ} (hδ : δ < ε) (hM : ε ≤ M) {x₀ : X}
    {A : Set (X →ᵇ ℝ)}
    (hA : {f : X →ᵇ ℝ | LipschitzWith L f ∧ f x₀ = 0 ∧ ∀ x, f x ∈ Set.Icc 0 M} ⊆ A) {I : Finset X}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → 2 * ε ≤ L * dist x y) :
    (2 ^ (I.card - 1) : ℕ) ≤ packingNumber δ A := by
  have hε : 0 < ε := δ.coe_nonneg.trans_lt hδ
  -- at most one point is close to `x₀`
  have hclose : (I.filter fun x ↦ ¬ ε ≤ L * dist x x₀).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy ↦ by_contra fun hxy ↦ ?_
    obtain ⟨hxI, hx⟩ := mem_filter.1 hx
    obtain ⟨hyI, hy⟩ := mem_filter.1 hy
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle_right x y x₀) L.coe_nonneg
    linarith [hI x hxI y hyI hxy]
  have hcard := card_filter_add_card_filter_not (s := I) fun x ↦ ε ≤ L * dist x x₀
  have hsh := FunctionClass.shatters_lipschitzWith_eq_zero_of_le_mul_dist
    (I := I.filter fun x ↦ ε ≤ L * dist x x₀) hε.le (x₀ := x₀)
    (fun x hx y hy hxy ↦ by linarith [hI x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hxy])
    fun x hx ↦ (mem_filter.1 hx).2
  refine le_trans ?_ (two_pow_card_le_packingNumber_of_shatters hδ (A := A) (hsh.mono ?_))
  · exact_mod_cast Nat.pow_le_pow_right two_pos (by lia)
  · rintro f ⟨hf, hf0, hfε⟩
    refine ⟨ofNormedAddCommGroup f hf.continuous ε fun x ↦ ?_, hA ⟨hf, hf0, fun x ↦ ?_⟩, rfl⟩
    · rw [Real.norm_of_nonneg (hfε x).1]
      exact (hfε x).2
    · exact Set.Icc_subset_Icc_right hM (hfε x)

/-- **The lower bound on an interval**: if `n ε ≤ L (b - a)` and `0 ≤ δ < ε ≤ M`, then `2 ^ (n + 1)`
of the `L`-Lipschitz functions `[a, b] → [0, M]` have distances more than `δ`. -/
theorem two_pow_le_packingNumber_lipschitzWith_Icc {a b M ε : ℝ} (hab : a ≤ b) {L δ : ℝ≥0}
    (hδ : δ < ε) (hM : ε ≤ M) {n : ℕ} (hn : n * ε ≤ L * (b - a)) :
    (2 ^ (n + 1) : ℕ) ≤ packingNumber δ
      {f : Set.Icc a b →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} := by
  obtain ⟨I, hI, hs⟩ := (FunctionClass.exists_shatters_lipschitzWith_Icc_iff hab
    (δ.coe_nonneg.trans_lt hδ) hM).2 hn
  rw [← image_coe_lipschitzWith] at hs
  exact hI ▸ two_pow_card_le_packingNumber_of_shatters hδ hs

/-- **The metric entropy of the Lipschitz functions on an interval**: the `L`-Lipschitz functions
`[a, b] → [0, M]` are covered by `(⌊2 M / ε⌋ + 1) 3 ^ n` balls of radius `ε`,
`n = ⌈4 L (b - a) / ε⌉`. -/
theorem coveringNumber_lipschitzWith_Icc_le {a b M : ℝ} (hab : a ≤ b) {L ε : ℝ≥0} (hε : 0 < ε) :
    coveringNumber ε {f : Set.Icc a b →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} ≤
      ((⌊2 * M / ε⌋₊ + 1) * 3 ^ ⌈4 * L * (b - a) / ε⌉₊ : ℕ) := by
  have hε' : (0 : ℝ) < ε := hε
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  set n := ⌈4 * L * (b - a) / ε⌉₊
  have hn : 4 * L * (b - a) ≤ n * ε := (div_le_iff₀ hε').1 (Nat.le_ceil _)
  -- the grid with `n` steps of length `s`
  set s := (b - a) / n
  have hs : 0 ≤ s := by positivity
  have hsε : 4 * L * s ≤ ε := by
    rw [← mul_div_assoc]
    exact div_le_of_le_mul₀ n.cast_nonneg hε'.le (by linarith)
  let p (i : ℕ) : Set.Icc a b := Set.projIcc a b hab (a + i * s)
  have hdist (x y : ℝ) : dist (Set.projIcc a b hab x) (Set.projIcc a b hab y) ≤ |x - y| := by
    simpa [Real.dist_eq] using (LipschitzWith.projIcc hab).dist_le_mul x y
  refine coveringNumber_lipschitzWith_le hε p id (fun i _ ↦ le_rfl) (fun i _ ↦ ?_) fun x ↦ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left (hdist _ _) (by positivity)) ?_
    rwa [show a + ((i + 1 : ℕ) : ℝ) * s - (a + (id i : ℕ) * s) = s by push_cast; simp; ring,
      abs_of_nonneg hs]
  · have hx0 : 0 ≤ (x : ℝ) - a := sub_nonneg.2 x.property.1
    have hxb : (x : ℝ) - a ≤ b - a := sub_le_sub_right x.property.2 a
    have hxp (i : ℕ) : dist x (p i) ≤ |(x : ℝ) - (a + i * s)| := by
      simpa only [Set.projIcc_val] using hdist x (a + i * s)
    rcases hs.eq_or_lt with h0 | h0
    · -- then `b = a` or `n = 0`
      refine ⟨0, n.zero_le, (mul_le_mul_of_nonneg_left (hxp 0) (by positivity)).trans ?_⟩
      have h1 : L * (b - a) ≤ 0 := by
        rcases div_eq_zero_iff.1 h0.symm with h | h
        · simp [h]
        · rw [h] at hn
          linarith
      rw [Nat.cast_zero, zero_mul, add_zero, abs_of_nonneg hx0]
      linarith [mul_le_mul_of_nonneg_left hxb L.coe_nonneg]
    · have hn0 : (n : ℝ) ≠ 0 := fun h ↦ by simp [s, h] at h0
      have h1 := Nat.floor_le (div_nonneg hx0 h0.le)
      have h2 := Nat.lt_floor_add_one (((x : ℝ) - a) / s)
      rw [le_div_iff₀ h0] at h1
      rw [div_lt_iff₀ h0] at h2
      refine ⟨⌊((x : ℝ) - a) / s⌋₊, Nat.floor_le_of_le ?_,
        (mul_le_mul_of_nonneg_left (hxp _) (by positivity)).trans
          (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsε)⟩
      · rwa [div_le_iff₀ h0, mul_div_cancel₀ _ hn0]
      · rw [abs_le]
        constructor <;> linarith

/-- **The metric entropy of the Lipschitz functions on the unit interval**: for `ε < 1 / 2`, the
`1`-Lipschitz functions `[0, 1] → [0, 1]` are covered by `exp (8 / ε)` balls of radius `ε`. -/
theorem coveringNumber_lipschitzWith_unitInterval_le_exp {ε : ℝ≥0} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ N : ℕ, coveringNumber ε {f : Set.Icc (0 : ℝ) 1 →ᵇ ℝ |
      LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1} ≤ N ∧ (N : ℝ) ≤ Real.exp (8 / ε) := by
  have hε' : (0 : ℝ) < ε := hε
  have hε2' : (ε : ℝ) < 1 / 2 := by exact_mod_cast hε2
  refine ⟨_, coveringNumber_lipschitzWith_Icc_le zero_le_one hε, ?_⟩
  have h2 : 1 ≤ 1 / (2 * (ε : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : (3 : ℝ) ≤ Real.exp (4 / 3) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (Real.exp_nonneg _) ?_
    rw [← Real.exp_natCast_mul, show ((3 : ℕ) : ℝ) * (4 / 3) = (4 : ℕ) * 1 by norm_num,
      Real.exp_natCast_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4)
  have hfloor : (⌊2 * 1 / (ε : ℝ)⌋₊ : ℝ) + 1 ≤ Real.exp (2 / ε) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    gcongr
    simpa using Nat.floor_le (show 0 ≤ 2 * 1 / (ε : ℝ) by positivity)
  have hceil : (⌈4 * 1 * (1 - 0) / (ε : ℝ)⌉₊ : ℝ) ≤ 4 / ε + 1 := by
    simpa using (Nat.ceil_lt_add_one (show 0 ≤ 4 / (ε : ℝ) by positivity)).le
  push_cast
  calc _ ≤ Real.exp (2 / ε) * Real.exp (4 / 3) ^ ⌈4 * 1 * (1 - 0) / (ε : ℝ)⌉₊ := by
        gcongr
    _ ≤ Real.exp (8 / ε) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        gcongr
        have h6 : 4 / (ε : ℝ) = 8 * (1 / (2 * ε)) := by field_simp; norm_num
        have h4 : 2 / (ε : ℝ) = 4 * (1 / (2 * ε)) := by field_simp; norm_num
        have h5 : 8 / (ε : ℝ) = 16 * (1 / (2 * ε)) := by field_simp; norm_num
        linarith

end BoundedContinuousFunction
