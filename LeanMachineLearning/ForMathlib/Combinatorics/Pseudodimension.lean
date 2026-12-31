/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringExamples
public import TauCeti.Combinatorics.SetFamily.VCDimSet
import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Probability.Moments.Variance

/-!
# The pseudodimension of a class of functions

The pseudodimension of a class `F` of functions is the VC dimension of the class of the subgraphs
`{(x, t) | t < f x}`, `f ∈ F`. A finite set of points of `X × ℝ` which the subgraphs shatter is the
graph of a function `h` on a finite set `I ⊆ X`, and the finitely many functions which realize the
subsets of `I` have a positive gap above `h`. So the subgraphs shatter a set of `n` points if and
only if `F` `ε`-shatters a set of `n` points for some `ε > 0`: the pseudodimension is the supremum
over `ε > 0` of the combinatorial dimension at scale `ε`, and the bounds for covering numbers in
terms of the combinatorial dimension apply to it.

## Main results

* `FunctionClass.exists_shatters_subgraph_iff`: the sets shattered by subgraphs, for functions with
  values in a linear order.
* `FunctionClass.vcDimSet_subgraph_eq_iSup`: the pseudodimension is the supremum of the
  combinatorial dimensions.
* `FunctionClass.exists_finset_cover_of_vcDimSet_subgraph_le`: covering numbers in `L^p(μ)`.
* `FunctionClass.vcDimSet_subgraph_submodule`, `FunctionClass.vcDimSet_subgraph_eVariationOn_le`:
  linear spaces of functions, and functions of bounded variation.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.12.
-/

public section

open Filter Finset MeasureTheory Module Real
open scoped ENNReal NNReal Topology

namespace FunctionClass

/-- **The sets shattered by subgraphs.** The subgraphs `{(x, t) | t < f x}`, `f ∈ F`, of functions
with values in a linear order shatter a set of `n` points if and only if there are a set `I` of `n`
points and a function `h` such that every subset of `I` is the set of the `x ∈ I` with `h x < f x`,
for some `f ∈ F`. -/
theorem exists_shatters_subgraph_iff {X R : Type*} [LinearOrder R] {F : Set (X → R)} {n : ℕ} :
    (∃ s : Finset (X × R), s.card = n ∧ ∀ u ⊆ s,
      ∃ A ∈ (fun f : X → R ↦ {p : X × R | p.2 < f p.1}) '' F, ∀ p ∈ s, p ∈ A ↔ p ∈ u) ↔
    ∃ I : Finset X, I.card = n ∧ ∃ h : X → R, ∀ u ⊆ I, ∃ f ∈ F, ∀ x ∈ I, h x < f x ↔ x ∈ u := by
  classical
  constructor
  · rintro ⟨s, hs, h⟩
    have hinj : Set.InjOn Prod.fst (s : Set (X × R)) := by
      have key {p q : X × R} (hp : p ∈ s) (hq : q ∈ s) (hpq : p.1 = q.1) : p.2 ≤ q.2 := by
        obtain ⟨_, ⟨f, -, rfl⟩, hf⟩ := h {p} (singleton_subset_iff.2 hp)
        by_contra! hlt
        have h1 : p.2 < f p.1 := (hf p hp).2 (mem_singleton_self p)
        have h2 : q = p := mem_singleton.1 ((hf q hq).1 (hlt.trans (hpq.symm ▸ h1 :)))
        exact hlt.ne (h2 ▸ rfl)
      exact fun p hp q hq hpq ↦ Prod.ext hpq ((key hp hq hpq).antisymm (key hq hp hpq.symm))
    obtain ⟨_, ⟨f₀, -, -⟩, -⟩ := h ∅ (empty_subset s)
    have hex (x : X) : ∃ t, x ∈ s.image Prod.fst → (x, t) ∈ s := by
      by_cases hx : x ∈ s.image Prod.fst
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨p.2, fun _ ↦ hp⟩
      · exact ⟨f₀ x, fun h ↦ absurd h hx⟩
    choose g hg using hex
    refine ⟨s.image Prod.fst, (card_image_of_injOn hinj).trans hs, g, fun u _ ↦ ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩, hfu⟩ := h (s.filter fun p ↦ p.1 ∈ u) (filter_subset _ _)
    exact ⟨f, hf, fun x hx ↦ (hfu _ (hg x hx)).trans (by simp [hg x hx])⟩
  · rintro ⟨I, hI, h, hh⟩
    refine ⟨I.map ⟨fun x ↦ (x, h x), fun x y hxy ↦ congrArg Prod.fst hxy⟩, by simpa using hI,
      fun u _ ↦ ?_⟩
    obtain ⟨f, hf, hfu⟩ := hh (I.filter fun x ↦ (x, h x) ∈ u) (filter_subset _ _)
    refine ⟨_, ⟨f, hf, rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    exact (hfu x hx).trans (mem_filter.trans (and_iff_right hx))

variable {X : Type*} {F : Set (X → ℝ)} {n : ℕ}

/-- **Pseudodimension and shattering at a scale** (van Handel, Problem 7.12(c)): the subgraphs of
the functions in `F` shatter a set of `n` points if and only if `F` `ε`-shatters a set of `n`
points for some `ε > 0`. -/
theorem exists_shatters_subgraph_iff_exists_shatters :
    (∃ s : Finset (X × ℝ), s.card = n ∧ ∀ u ⊆ s,
      ∃ A ∈ (fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) '' F, ∀ p ∈ s, p ∈ A ↔ p ∈ u) ↔
    ∃ ε > (0 : ℝ), ∃ I : Finset X, I.card = n ∧ Shatters F ε I := by
  classical
  rw [exists_shatters_subgraph_iff]
  constructor
  · rintro ⟨I, hI, h, hh⟩
    choose! f hf hfu using hh
    -- a gap between `h` and the finitely many functions `f u`
    have hgap : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ u ∈ I.powerset, ∀ x ∈ I, x ∈ u → ε < f u x - h x := by
      refine (eventually_all_finset _).2 fun u hu ↦ (eventually_all_finset _).2 fun x hx ↦
        eventually_imp_distrib_left.2 fun hxu ↦ nhdsWithin_le_nhds (eventually_lt_nhds ?_)
      exact sub_pos.2 ((hfu u (mem_powerset.1 hu) x hx).2 hxu)
    obtain ⟨ε, hgap, hε⟩ := (hgap.and self_mem_nhdsWithin).exists
    refine ⟨ε, hε, I, hI, shatters_iff.2 ⟨h, fun J hJ ↦ ⟨f (I \ J), hf _ sdiff_subset,
      fun x hx ↦ not_lt.1 fun hlt ↦ ?_, fun x hx hxJ ↦ ?_⟩⟩⟩
    · exact (mem_sdiff.1 ((hfu _ sdiff_subset x (hJ hx)).1 hlt)).2 hx
    · linarith [hgap _ (mem_powerset.2 sdiff_subset) x hx (mem_sdiff.2 ⟨hx, hxJ⟩)]
  · rintro ⟨ε, hε, I, hI, hsh⟩
    obtain ⟨h, hh⟩ := shatters_iff.1 hsh
    refine ⟨I, hI, h, fun u hu ↦ ?_⟩
    obtain ⟨f, hf, h1, h2⟩ := hh (I \ u) sdiff_subset
    refine ⟨f, hf, fun x hx ↦ ⟨fun hlt ↦ ?_, fun hxu ↦ ?_⟩⟩
    · by_contra hxu
      exact hlt.not_ge (h1 x (mem_sdiff.2 ⟨hx, hxu⟩))
    · exact (lt_add_of_pos_right _ hε).trans_le (h2 x hx fun h ↦ (mem_sdiff.1 h).2 hxu)

/-- A bound for the pseudodimension is a bound for the sizes of the sets which the class shatters
at any positive scale. -/
theorem vcDimSet_subgraph_le_iff :
    ((fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) '' F).vcDimSet ≤ n ↔
      ∀ ε > (0 : ℝ), ∀ I : Finset X, Shatters F ε I → I.card ≤ n := by
  constructor
  · intro h ε hε I hI
    obtain ⟨s, hs, hsh⟩ := exists_shatters_subgraph_iff_exists_shatters.2 ⟨ε, hε, I, rfl, hI⟩
    exact hs ▸ Nat.cast_le.1 ((Set.card_le_vcDimSet hsh).trans h)
  · refine fun h ↦ Set.vcDimSet_le_iff.2 fun s hs ↦ Nat.cast_le.2 ?_
    obtain ⟨ε, hε, I, hI, hsh⟩ := exists_shatters_subgraph_iff_exists_shatters.1 ⟨s, rfl, hs⟩
    exact hI ▸ h ε hε I hsh

/-- **The pseudodimension is the supremum of the combinatorial dimensions** (van Handel,
Problem 7.12(c)) over all the scales `ε > 0`. -/
theorem vcDimSet_subgraph_eq_iSup (F : Set (X → ℝ)) :
    ((fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) '' F).vcDimSet =
      ⨆ (ε : ℝ) (_ : 0 < ε) (I : Finset X) (_ : Shatters F ε I), (I.card : ℕ∞) := by
  refine le_antisymm (Set.vcDimSet_le_iff.2 fun s hs ↦ ?_) (iSup₂_le fun ε hε ↦ iSup₂_le
    fun I hI ↦ ?_)
  · obtain ⟨ε, hε, I, hI, hsh⟩ := exists_shatters_subgraph_iff_exists_shatters.1 ⟨s, rfl, hs⟩
    rw [← hI]
    exact le_iSup₂_of_le ε hε (le_iSup₂_of_le I hsh le_rfl)
  · obtain ⟨s, hs, hsh⟩ := exists_shatters_subgraph_iff_exists_shatters.2 ⟨ε, hε, I, rfl, hI⟩
    exact hs ▸ Set.card_le_vcDimSet hsh

/-- **Covering numbers of a class with finite pseudodimension** (van Handel, Problem 7.12(a), there
for `p = 2`): a class of measurable functions with values in `[-1, 1]` and pseudodimension at most
`d` has, for every probability measure `μ`, an `ε`-net in `L^p(μ)` of at most `(4 / ε) ^ (15 p² d)`
of its functions. -/
theorem exists_finset_cover_of_vcDimSet_subgraph_le {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] {p ε : ℝ} {d : ℕ} (hp : 2 ≤ p) (hε : 0 < ε) (hε2 : ε ≤ 2)
    (hm : ∀ f ∈ F, AEMeasurable f μ) (hbound : ∀ f ∈ F, ∀ x, |f x| ≤ 1)
    (hd : ((fun f : X → ℝ ↦ {q : X × ℝ | q.2 < f q.1}) '' F).vcDimSet ≤ d) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧ log #G ≤ 15 * p ^ 2 * d * log (4 / ε) ∧
      ∀ f ∈ F, ∃ g ∈ G, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ < ENNReal.ofReal (ε ^ p) :=
  exists_finset_cover_of_shatters_card_le hp hε hε2 hm hbound
    (vcDimSet_subgraph_le_iff.1 hd _ (by positivity))

/-- **The pseudodimension of a linear space of functions** (van Handel, Problem 7.12(b)) is its
dimension. -/
theorem vcDimSet_subgraph_submodule (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] :
    ((fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) '' V).vcDimSet = finrank ℝ V := by
  refine le_antisymm (vcDimSet_subgraph_le_iff.2 fun ε hε I hI ↦ hI.card_le_finrank hε) ?_
  obtain ⟨I, hIV, hI⟩ := exists_finset_shatters_submodule V
  obtain ⟨s, hs, hsh⟩ :=
    exists_shatters_subgraph_iff_exists_shatters.2 ⟨1, one_pos, I, hIV, hI 1⟩
  exact hs ▸ Set.card_le_vcDimSet hsh

/-- **The functions of bounded variation have infinite pseudodimension** (van Handel,
Problem 7.12(b)): on an infinite linear order, already the functions with total variation at most
`V > 0` do. Their combinatorial dimension at each scale `ε > 0` is finite. -/
theorem vcDimSet_subgraph_eVariationOn_le [LinearOrder X] [Infinite X] {V : ℝ≥0} (hV : V ≠ 0) :
    ((fun f : X → ℝ ↦ {p : X × ℝ | p.2 < f p.1}) ''
      {f : X → ℝ | eVariationOn f Set.univ ≤ V}).vcDimSet = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.2 fun n ↦ ?_
  obtain ⟨I, hI⟩ := Infinite.exists_subset_card_eq X n
  have hV0 : (0 : ℝ) < V := by positivity
  have hε : 0 < V / ((n : ℝ) + 1) := by positivity
  obtain ⟨s, hs, hsh⟩ := exists_shatters_subgraph_iff_exists_shatters.2 ⟨_, hε, I, hI,
    (shatters_eVariationOn_le_iff hε.le).2 (by
      rw [hI, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith)⟩
  exact hs ▸ Set.card_le_vcDimSet hsh

end FunctionClass
