/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.MedianSmallDeviation
public import Mathlib.Analysis.Complex.Exponential
import LeanMachineLearning.ForMathlib.Combinatorics.IntL1Ball
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Fat shattering and the Pajor bound for function classes

A class `F` of real functions shatters the `ε`-cube `s`, a finite set of pairs `(x, k)`, if for
every `J ⊆ s` some `f ∈ F` has `f x ≤ k ε` on `J` and `(k + 1) ε ≤ f x` on the rest of `s`. This
is `ε`-shattering with levels in `ε ℤ`.

A finite class which can always be split into a lower and an upper part, losing no weight,
shatters at least as many cubes as its weight: this is Pajor's theorem for function classes, by
induction on the class. A class which is `17 (m + 1) ε / 2`-separated in `L^p(μ)`,
`2 ≤ p ≤ s ^ m`, can be split with the weight `n ^ (1 / s)`, by the small deviation lemma, so it
shatters at least `n ^ (1 / s)` cubes; the main case is `s = p`, `m = 1`, and `s = p ^ (1 / m)`
gives more cubes. For a uniformly bounded class on a finite set this bounds `n ^ (1 / s)` by the
number of cubes of size at most the combinatorial dimension.

## Main definitions

* `FunctionClass.ShattersCube`: shattering of an `ε`-cube.
* `FunctionClass.Shatters`: `ε`-shattering of a set of points.

## Main results

* `FunctionClass.exists_finset_shattersCube_of_split`: the counting principle.
* `FunctionClass.exists_split_of_separated`: controlled splitting.
* `FunctionClass.exists_finset_shattersCube_of_separated`: a separated class shatters many cubes.
* `FunctionClass.exists_forall_card_rpow_le_card_shattersCube`: any power below one.
* `FunctionClass.card_rpow_le_sum_choose_of_separated`: the Sauer–Shelah analogue.
* `FunctionClass.shatters_image_indicator_iff`: classes of sets.
* `FunctionClass.Shatters.exists_finset_forall_sum_mul_add_le`: a shattered set makes linear
  functionals large.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Section 7.3:
  Definitions 7.25 and 7.31, Theorems 7.32 and 7.50, Proposition 7.36 and Corollary 7.33.
* S. Mendelson and R. Vershynin, *Entropy and the combinatorial dimension*, Invent. Math. 152
  (2003).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace FunctionClass

variable {X : Type*} {F F' : Set (X → ℝ)} {ε : ℝ} {s : Finset (X × ℤ)}

/-- The class `F` **shatters the `ε`-cube** `s` ([van Handel], Definitions 7.25 and 7.31): for
every `J ⊆ s` some `f ∈ F` lies at or below the level `k ε` at the points of `J`, and at or above
`(k + 1) ε` at the points of `s` outside `J`. -/
def ShattersCube (F : Set (X → ℝ)) (ε : ℝ) (s : Finset (X × ℤ)) : Prop :=
  ∀ J ⊆ s, ∃ f ∈ F, (∀ q ∈ J, f q.1 ≤ q.2 * ε) ∧ ∀ q ∈ s, q ∉ J → (q.2 + 1) * ε ≤ f q.1

theorem shattersCube_iff :
    ShattersCube F ε s ↔ ∀ J ⊆ s, ∃ f ∈ F,
      (∀ q ∈ J, f q.1 ≤ q.2 * ε) ∧ ∀ q ∈ s, q ∉ J → (q.2 + 1) * ε ≤ f q.1 :=
  Iff.rfl

theorem ShattersCube.mono (h : ShattersCube F ε s) (hF : F ⊆ F') : ShattersCube F' ε s :=
  fun J hJ => (h J hJ).imp fun _ hf => ⟨hF hf.1, hf.2⟩

theorem shattersCube_empty (hF : F.Nonempty) : ShattersCube F ε ∅ := fun J hJ => by
  obtain ⟨f, hf⟩ := hF
  exact ⟨f, hf, by simp [subset_empty.1 hJ], by simp⟩

/-- A shattered cube has at each of its points one function below and one above its level. -/
theorem ShattersCube.exists_le_and_le (h : ShattersCube F ε s) {q : X × ℤ} (hq : q ∈ s) :
    (∃ f ∈ F, f q.1 ≤ q.2 * ε) ∧ ∃ f ∈ F, (q.2 + 1) * ε ≤ f q.1 := by
  obtain ⟨f, hf, hlow, -⟩ := h s Subset.rfl
  obtain ⟨g, hg, -, hup⟩ := h ∅ (empty_subset s)
  exact ⟨⟨f, hf, hlow q hq⟩, g, hg, hup q hq (notMem_empty q)⟩

/-- A shattered cube has only one level at each point. -/
theorem ShattersCube.injOn_fst (h : ShattersCube F ε s) (hε : 0 < ε) :
    Set.InjOn Prod.fst (s : Set (X × ℤ)) := by
  have key (a b : X × ℤ) (ha : a ∈ s) (hb : b ∈ s) (hab : a.1 = b.1) : b.2 ≤ a.2 := by
    by_contra hlt
    obtain ⟨f, -, hlow, hup⟩ := h {a} (singleton_subset_iff.2 ha)
    have hne : b ∉ ({a} : Finset (X × ℤ)) := by
      rw [mem_singleton]
      rintro rfl
      exact hlt le_rfl
    have h1 := hlow a (mem_singleton_self a)
    have h2 := hup b hb hne
    rw [← hab] at h2
    have h3 : (a.2 : ℝ) + 1 ≤ b.2 := by exact_mod_cast (not_le.1 hlt)
    have h4 := mul_le_mul_of_nonneg_right h3 hε.le
    have h5 : (b.2 : ℝ) * ε < (b.2 + 1) * ε := by linarith only [hε]
    linarith only [h1, h2, h4, h5]
  intro a ha b hb hab
  exact Prod.ext hab (le_antisymm (key b a hb ha hab.symm) (key a b ha hb hab))

/-- The class `F` **`ε`-shatters** the finite set `I` ([van Handel], Definition 7.25): there are
levels `h` such that for every `J ⊆ I` some `f ∈ F` lies below `h` on `J` and at least `ε` above
`h` on the rest of `I`. -/
def Shatters (F : Set (X → ℝ)) (ε : ℝ) (I : Finset X) : Prop :=
  ∃ h : X → ℝ, ∀ J ⊆ I, ∃ f ∈ F, (∀ x ∈ J, f x ≤ h x) ∧ ∀ x ∈ I, x ∉ J → h x + ε ≤ f x

theorem shatters_iff {I : Finset X} :
    Shatters F ε I ↔ ∃ h : X → ℝ, ∀ J ⊆ I, ∃ f ∈ F,
      (∀ x ∈ J, f x ≤ h x) ∧ ∀ x ∈ I, x ∉ J → h x + ε ≤ f x :=
  Iff.rfl

theorem Shatters.mono {I : Finset X} (h : Shatters F ε I) (hF : F ⊆ F') : Shatters F' ε I :=
  h.imp fun _ h J hJ => (h J hJ).imp fun _ hf => ⟨hF hf.1, hf.2⟩

/-- A set shattered at some scale is shattered at every smaller scale. -/
theorem Shatters.anti {I : Finset X} {ε' : ℝ} (h : Shatters F ε I) (hε : ε' ≤ ε) :
    Shatters F ε' I :=
  h.imp fun _ h J hJ => (h J hJ).imp fun _ hf =>
    ⟨hf.1, hf.2.1, fun x hx hxJ => (add_le_add_right hε _).trans (hf.2.2 x hx hxJ)⟩

/-- Two functions of the class which differ by at least `ε` at `x` shatter `{x}`. -/
theorem shatters_singleton_of_add_le {f g : X → ℝ} {x : X} (hf : f ∈ F) (hg : g ∈ F)
    (h : f x + ε ≤ g x) : Shatters F ε {x} := by
  refine ⟨f, fun J hJ => ?_⟩
  rcases subset_singleton_iff.1 hJ with rfl | rfl
  · refine ⟨g, hg, by simp, fun z hz _ => ?_⟩
    rwa [mem_singleton.1 hz]
  exact ⟨f, hf, fun _ _ => le_rfl, fun z hz hzJ => absurd hz hzJ⟩

/-- If the indicators of a class of sets shatter `I` at some positive scale, then the class of
sets shatters `I`: every subset of `I` is the trace on `I` of a member. -/
theorem Shatters.exists_mem_iff_of_indicator {C : Set (Set X)} {I : Finset X}
    (hI : Shatters ((fun s => s.indicator (1 : X → ℝ)) '' C) ε I) (hε : 0 < ε) :
    ∀ u ⊆ I, ∃ A ∈ C, ∀ x ∈ I, x ∈ A ↔ x ∈ u := by
  classical
  obtain ⟨h, hh⟩ := hI
  have key (J : Finset X) (hJ : J ⊆ I) : ∃ A ∈ C, (∀ x ∈ J, A.indicator 1 x ≤ h x) ∧
      ∀ x ∈ I, x ∉ J → h x + ε ≤ A.indicator 1 x := by
    obtain ⟨_, ⟨A, hA, rfl⟩, h1, h2⟩ := hh J hJ
    exact ⟨A, hA, h1, h2⟩
  have hlevel (x) (hx : x ∈ I) : 0 ≤ h x ∧ h x + ε ≤ 1 := by
    obtain ⟨A, -, hlow, -⟩ := key I Subset.rfl
    obtain ⟨B, -, -, hup⟩ := key ∅ (empty_subset I)
    exact ⟨(Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hlow x hx),
      (hup x hx (notMem_empty x)).trans
        (Set.indicator_le_self' (fun _ _ => zero_le_one) x)⟩
  intro u hu
  obtain ⟨A, hA, hlow, hup⟩ := key (I \ u) sdiff_subset
  refine ⟨A, hA, fun x hx => ⟨fun hxA => ?_, fun hxu => ?_⟩⟩
  · by_contra hxu
    have h1 := hlow x (mem_sdiff.2 ⟨hx, hxu⟩)
    rw [Set.indicator_of_mem hxA, Pi.one_apply] at h1
    linarith only [h1, (hlevel x hx).2, hε]
  by_contra hxA
  have h1 := hup x hx fun h => (mem_sdiff.1 h).2 hxu
  rw [Set.indicator_of_notMem hxA] at h1
  linarith only [h1, (hlevel x hx).1, hε]

/-- A class of functions composed with a map `x` shatters no more than the class itself: a set
shattered by `f ∘ x`, `f ∈ F`, is mapped injectively onto a set shattered by `F`. -/
theorem Shatters.exists_of_comp {Y : Type*} {x : Y → X} {G : Set (Y → ℝ)} {I : Finset Y}
    (hI : Shatters G ε I) (hε : 0 < ε) (hG : ∀ g ∈ G, ∃ f ∈ F, f ∘ x = g) :
    ∃ I' : Finset X, I'.card = I.card ∧ Shatters F ε I' := by
  classical
  obtain ⟨h, hh⟩ := hI
  have hinj : Set.InjOn x I := fun a ha b hb hab => by
    by_contra hne
    obtain ⟨g, hg, hlow, hup⟩ := hh {a} (singleton_subset_iff.2 ha)
    obtain ⟨g', hg', hlow', hup'⟩ := hh {b} (singleton_subset_iff.2 hb)
    obtain ⟨f, -, rfl⟩ := hG g hg
    obtain ⟨f', -, rfl⟩ := hG g' hg'
    have h1 := hlow a (mem_singleton_self a)
    have h2 := hup b hb (by simpa using Ne.symm hne)
    have h3 := hlow' b (mem_singleton_self b)
    have h4 := hup' a ha (by simpa using hne)
    simp only [Function.comp_apply, hab] at h1 h2 h3 h4
    linarith only [h1, h2, h3, h4, hε]
  let level (z : X) : ℝ := if hz : ∃ i ∈ I, x i = z then h hz.choose else 0
  have hlevel (i) (hi : i ∈ I) : level (x i) = h i := by
    have hz : ∃ j ∈ I, x j = x i := ⟨i, hi, rfl⟩
    have heq : hz.choose = i := hinj hz.choose_spec.1 hi hz.choose_spec.2
    rw [show level (x i) = h hz.choose from dite_eq_left hz, heq]
  refine ⟨I.image x, card_image_of_injOn hinj, level, fun J hJ => ?_⟩
  obtain ⟨g, hg, hlow, hup⟩ := hh (I.filter fun i => x i ∈ J) (filter_subset _ _)
  obtain ⟨f, hf, rfl⟩ := hG g hg
  refine ⟨f, hf, fun z hz => ?_, fun z hz hzJ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 (hJ hz)
    rw [hlevel i hi]
    exact hlow i (mem_filter.2 ⟨hi, hz⟩)
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
  rw [hlevel i hi]
  exact hup i hi fun h => hzJ (mem_filter.1 h).2

/-- If a class shatters the image of `I` under an embedding `e`, the class of the functions
`f ∘ e` shatters `I`. -/
theorem Shatters.image_comp {Y : Type*} (e : Y ↪ X) {I : Finset Y} (h : Shatters F ε (I.map e)) :
    Shatters ((· ∘ e) '' F) ε I := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l ∘ e, fun J hJ => ?_⟩
  obtain ⟨f, hf, hlow, hup⟩ := hl (J.map e) (map_subset_map.2 hJ)
  exact ⟨f ∘ e, ⟨f, hf, rfl⟩, fun x hx => hlow _ (mem_map_of_mem e hx), fun x hx hxJ =>
    hup _ (mem_map_of_mem e hx) fun h => hxJ ((mem_map' e).1 h)⟩

/-- If the lower and upper parts of a split shatter the families `SL` and `SU` of cubes, then the
class shatters at least `#SL + #SU` cubes: a cube shattered by both parts extends by the point and
level of the split. -/
private lemma exists_finset_shattersCube_union {G L U : Finset (X → ℝ)}
    {SL SU : Finset (Finset (X × ℤ))} (hε : 0 < ε) (x : X) (k : ℤ) (hL : L ⊆ G) (hU : U ⊆ G)
    (hlow : ∀ f ∈ L, f x ≤ k * ε) (hup : ∀ f ∈ U, (k + 1) * ε ≤ f x)
    (hSL : ∀ s ∈ SL, ShattersCube (L : Set (X → ℝ)) ε s)
    (hSU : ∀ s ∈ SU, ShattersCube (U : Set (X → ℝ)) ε s) :
    ∃ S : Finset (Finset (X × ℤ)), (∀ s ∈ S, ShattersCube (G : Set (X → ℝ)) ε s) ∧
      #S = #SL + #SU := by
  classical
  have hnotL (t) (ht : t ∈ SL) : (x, k) ∉ t := fun h => by
    obtain ⟨g, hg, hg'⟩ := ((hSL t ht).exists_le_and_le h).2
    linarith only [hlow g hg, hg', hε]
  have hnotU (t) (ht : t ∈ SU) : (x, k) ∉ t := fun h => by
    obtain ⟨g, hg, hg'⟩ := ((hSU t ht).exists_le_and_le h).1
    linarith only [hup g hg, hg', hε]
  have hins (s) (hs : s ∈ SL ∩ SU) : ShattersCube (G : Set (X → ℝ)) ε (insert (x, k) s) := by
    rw [mem_inter] at hs
    intro J hJ
    have hJs : J.erase (x, k) ⊆ s := subset_insert_iff.1 hJ
    by_cases hq : (x, k) ∈ J
    · obtain ⟨f, hf, h1, h2⟩ := hSL s hs.1 _ hJs
      refine ⟨f, hL hf, fun q hqJ => ?_, fun q hqs hqJ => ?_⟩
      · rcases eq_or_ne q (x, k) with rfl | hne
        · exact hlow f hf
        exact h1 q (mem_erase.2 ⟨hne, hqJ⟩)
      have hne : q ≠ (x, k) := fun h => hqJ (h ▸ hq)
      exact h2 q (mem_of_mem_insert_of_ne hqs hne) fun h => hqJ (mem_of_mem_erase h)
    rw [Finset.erase_eq_of_notMem hq] at hJs
    obtain ⟨f, hf, h1, h2⟩ := hSU s hs.2 J hJs
    refine ⟨f, hU hf, h1, fun q hqs hqJ => ?_⟩
    rcases eq_or_ne q (x, k) with rfl | hne
    · exact hup f hf
    exact h2 q (mem_of_mem_insert_of_ne hqs hne) hqJ
  refine ⟨SL ∪ SU ∪ (SL ∩ SU).image (insert (x, k)), fun s hs => ?_, ?_⟩
  · rcases mem_union.1 hs with hs | hs
    · rcases mem_union.1 hs with hs | hs
      · exact (hSL s hs).mono (coe_subset.2 hL)
      exact (hSU s hs).mono (coe_subset.2 hU)
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hs
    exact hins t ht
  have hdisj : Disjoint (SL ∪ SU) ((SL ∩ SU).image (insert (x, k))) := by
    refine disjoint_left.2 fun s hs hs' => ?_
    obtain ⟨t, -, rfl⟩ := mem_image.1 hs'
    rcases mem_union.1 hs with h | h
    exacts [hnotL _ h (mem_insert_self _ _), hnotU _ h (mem_insert_self _ _)]
  have hinj : Set.InjOn (insert (x, k)) (SL ∩ SU : Set (Finset (X × ℤ))) := fun a ha b hb h => by
    rw [← erase_insert (hnotL a ha.1), ← erase_insert (hnotL b hb.1), h]
  rw [card_union_of_disjoint hdisj, card_image_of_injOn (by rwa [coe_inter]),
    card_union_add_card_inter]

/-- If no level splits the values `v i` with the weight `n ^ (1 / s)`, `s ^ j ≥ 2` and
`p ≤ s ^ (j m)`, then their central moment of order `p` is at most `(3 (m + 1) j ε) ^ p`. -/
private lemma exists_sum_le_of_forall_not_split {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (v : ι → ℝ) {p s : ℝ} {m j : ℕ} (hs0 : 0 ≤ s) (hs : 2 ≤ s ^ j) (hp : 2 ≤ p)
    (hps : p ≤ (s ^ j) ^ m) (hε : 0 < ε)
    (hcon : ∀ k : ℤ, (#(A.filter fun i => v i ≤ k * ε) : ℝ) ^ s⁻¹ +
      (#(A.filter fun i => (k + 1) * ε ≤ v i) : ℝ) ^ s⁻¹ ≤ (#A : ℝ) ^ s⁻¹) :
    ∃ M : ℝ, ∑ i ∈ A, ENNReal.ofReal (|v i - M| ^ p) ≤
      #A * ENNReal.ofReal ((3 * ((m + 1) * (j * ε))) ^ p) := by
  have hn : (#A : ℝ≥0∞) ≠ 0 := by simpa using hA.ne_empty
  have hnR : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  set ν : Measure ℝ := (#A : ℝ≥0∞)⁻¹ • ∑ i ∈ A, Measure.dirac (v i) with hν
  have hreal (T : Set ℝ) [DecidablePred (· ∈ T)] (hT : MeasurableSet T) :
      ν.real T = #(A.filter fun i => v i ∈ T) / #A := by
    have h : ν T = (#A : ℝ≥0∞)⁻¹ * #(A.filter fun i => v i ∈ T) := by
      rw [hν, smul_apply, sum_apply]
      rw [smul_eq_mul, ← sum_boole]
      exact congrArg _ (sum_congr rfl fun i _ => by
        rw [Measure.dirac_apply' _ hT, Set.indicator_apply, Pi.one_apply])
    rw [measureReal_def, h, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, smul_apply, sum_apply, smul_eq_mul]
    simp only [measure_univ, sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)⟩
  have hgap (b : ℝ) : ν.real (Set.Iic b) ^ s⁻¹ + ν.real (Set.Ici (b + 2 * ε)) ^ s⁻¹ ≤ 1 := by
    have hb : b ≤ ⌈b / ε⌉ * ε := (div_le_iff₀ hε).1 (Int.le_ceil _)
    have hb' : (⌈b / ε⌉ + 1) * ε ≤ b + 2 * ε := by
      have h := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (b / ε)) hε
      rw [add_mul, div_mul_cancel₀ b hε.ne', one_mul] at h
      linarith only [h]
    rw [hreal _ measurableSet_Iic, hreal _ measurableSet_Ici,
      Real.div_rpow (Nat.cast_nonneg _) hnR.le]
    rw [Real.div_rpow (Nat.cast_nonneg _) hnR.le, ← add_div,
      div_le_one (Real.rpow_pos_of_pos hnR _)]
    refine le_trans (add_le_add ?_ ?_) (hcon ⌈b / ε⌉)
    · refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.2 hs0)
      exact Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun i _ hi => hi.trans hb))
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.2 hs0)
    exact Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun i _ hi => hb'.trans hi))
  refine ⟨ν.quantile 2⁻¹, ?_⟩
  have h := (ν.isMedian_quantile_half).lintegral_abs_sub_rpow_le hs0 hs hp hps
    (mul_pos two_pos hε) hgap
  rw [show (m + 1 : ℝ) / 2 * (j * (2 * ε)) = (m + 1) * (j * ε) by ring, hν,
    lintegral_smul_measure] at h
  rw [lintegral_finsetSum_measure, smul_eq_mul] at h
  simp only [lintegral_dirac] at h
  rwa [ENNReal.inv_mul_le_iff hn (ENNReal.natCast_ne_top _), ← hν] at h

/-- If no level splits the class at the point `x`, then the values at `x` are close on average. -/
private lemma sum_sum_le_of_forall_not_split {G : Finset (X → ℝ)} {p s : ℝ} {m j : ℕ}
    (hs0 : 0 ≤ s) (hs : 2 ≤ s ^ j) (hp : 2 ≤ p) (hps : p ≤ (s ^ j) ^ m) (hε : 0 < ε)
    (hG : G.Nonempty) (x : X)
    (hcon : ∀ k : ℤ, (#(G.filter fun f => f x ≤ k * ε) : ℝ) ^ s⁻¹ +
      (#(G.filter fun f => (k + 1) * ε ≤ f x) : ℝ) ^ s⁻¹ ≤ (#G : ℝ) ^ s⁻¹) :
    ∑ f ∈ G, ∑ g ∈ G, ENNReal.ofReal (|f x - g x| ^ p) ≤
      (#G : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((6 * ((m + 1) * (j * ε))) ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨M, hM⟩ := exists_sum_le_of_forall_not_split hG (fun f => f x) hs0 hs hp hps hε hcon
  have hpow (y : ℝ) : ENNReal.ofReal (|y| ^ p) = ENNReal.ofReal |y| ^ p :=
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0).symm
  set a : (X → ℝ) → ℝ≥0∞ := fun f => ENNReal.ofReal (|f x - M| ^ p) with ha
  have hpair (f g : X → ℝ) :
      ENNReal.ofReal (|f x - g x| ^ p) ≤ 2 ^ (p - 1) * (a f + a g) := by
    simp only [ha, hpow]
    refine le_trans (ENNReal.rpow_le_rpow ?_ hp0)
      (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by linarith))
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), abs_sub_comm (g x)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  have h2 : (2 : ℝ≥0∞) ^ (p - 1) * 2 = 2 ^ p := by
    nth_rewrite 2 [← ENNReal.rpow_one 2]
    rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]
  have h12 : (2 : ℝ≥0∞) ^ p * ENNReal.ofReal ((3 * ((m + 1) * (j * ε))) ^ p) =
      ENNReal.ofReal ((6 * ((m + 1) * (j * ε))) ^ p) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_nonneg two_pos.le hp0,
      ← ENNReal.ofReal_mul (by positivity)]
    rw [← Real.mul_rpow two_pos.le (by positivity), ← mul_assoc]
    norm_num
  refine (sum_le_sum fun f _ => sum_le_sum fun g _ => hpair f g).trans ?_
  have hsum : ∑ f ∈ G, ∑ g ∈ G, 2 ^ (p - 1) * (a f + a g) =
      (2 ^ (p - 1) * 2) * (#G * ∑ f ∈ G, a f) := by
    simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [hsum, h2, ← h12]
  refine (mul_le_mul_right (mul_le_mul_right hM _) _).trans_eq ?_
  ring

/-- Separation by `17 ε / 2` contradicts mean distances at most `6 ε`. -/
private lemma false_of_separated_pairs [DecidableEq (X → ℝ)] {G : Finset (X → ℝ)} {p : ℝ}
    (hp : 2 ≤ p) (hε : 0 < ε)
    (hG : 2 ≤ #G) (h : ∑ f ∈ G, ∑ _g ∈ G.erase f, ENNReal.ofReal ((17 / 2 * ε) ^ p) ≤
      (#G : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((6 * ε) ^ p)) : False := by
  have hsum : ∑ f ∈ G, ∑ _g ∈ G.erase f, ENNReal.ofReal ((17 / 2 * ε) ^ p) =
      ENNReal.ofReal (#G * ((#G - 1) * (17 / 2 * ε) ^ p)) := by
    have hcard : ∑ f ∈ G, ∑ _g ∈ G.erase f, ENNReal.ofReal ((17 / 2 * ε) ^ p) =
        ∑ _f ∈ G, ((#G - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((17 / 2 * ε) ^ p) :=
      sum_congr rfl fun f hf => by rw [sum_const, card_erase_of_mem hf, nsmul_eq_mul]
    have h1 : ((#G - 1 : ℕ) : ℝ) = #G - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcard, sum_const, nsmul_eq_mul, ← h1]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)] at h
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hratio : (289 / 144 : ℝ) * (6 * ε) ^ p ≤ (17 / 2 * ε) ^ p := by
    have h17 : (17 / 2 * ε) ^ p = (17 / 12) ^ p * (6 * ε) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      ring_nf
    have h2 := Real.rpow_le_rpow_of_exponent_le (x := 17 / 12) (by norm_num) hp
    rw [Real.rpow_two] at h2
    norm_num at h2
    rw [h17]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hn : (2 : ℝ) ≤ #G := by exact_mod_cast hG
  have hpos : (0 : ℝ) < (6 * ε) ^ p := by positivity
  have h1 := mul_le_mul_of_nonneg_left hratio
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) #G) (by linarith : (0 : ℝ) ≤ #G - 1))
  have h2 : (#G : ℝ) * (#G - 1) * (289 / 144) ≤ #G ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hpos
    linarith only [h, h1]
  have h3 := mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) #G)
  linarith only [h2, h3, hn]

/-- **The counting principle** (Pajor's theorem for function classes): let `w` be a weight with
`w 0 ≤ 0` and `w 1 ≤ 1`. If every subclass of `G` with at least two elements splits at some point
and level into proper lower and upper parts of at least the same total weight, then `G` shatters
at least `w #G` cubes. -/
theorem exists_finset_shattersCube_of_split {G : Finset (X → ℝ)} {w : ℕ → ℝ} (hε : 0 < ε)
    (hw0 : w 0 ≤ 0) (hw1 : w 1 ≤ 1)
    (hsplit : ∀ H ⊆ G, 2 ≤ #H → ∃ (x : X) (k : ℤ),
      #(H.filter fun f => f x ≤ k * ε) < #H ∧ #(H.filter fun f => (k + 1) * ε ≤ f x) < #H ∧
        w #H ≤ w #(H.filter fun f => f x ≤ k * ε) +
          w #(H.filter fun f => (k + 1) * ε ≤ f x)) :
    ∃ S : Finset (Finset (X × ℤ)), (∀ s ∈ S, ShattersCube (G : Set (X → ℝ)) ε s) ∧
      w #G ≤ #S := by
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases lt_or_ge #G 2 with hG | hG
    · rcases G.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, by simp, by simpa using hw0⟩
      refine ⟨{∅}, fun s hs => ?_, ?_⟩
      · rw [mem_singleton.1 hs]
        exact shattersCube_empty hne.to_set
      have h1 : #G = 1 := by
        have := hne.card_pos
        omega
      simpa [h1] using hw1
    obtain ⟨x, k, hlo, hhi, hw⟩ := hsplit G Subset.rfl hG
    set L := G.filter fun f => f x ≤ k * ε with hL
    set U := G.filter fun f => (k + 1) * ε ≤ f x with hU
    have hsub (H : Finset (X → ℝ)) (hH : H ⊆ G) (hcard : #H < #G) :
        ∃ S : Finset (Finset (X × ℤ)), (∀ s ∈ S, ShattersCube (H : Set (X → ℝ)) ε s) ∧
          w #H ≤ #S :=
      ih H (Finset.ssubset_iff_subset_ne.2 ⟨hH, fun h => hcard.ne (by rw [h])⟩)
        fun K hK => hsplit K (hK.trans hH)
    obtain ⟨SL, hSL, hcL⟩ := hsub L (filter_subset _ _) hlo
    obtain ⟨SU, hSU, hcU⟩ := hsub U (filter_subset _ _) hhi
    obtain ⟨S, hS, hcard⟩ := exists_finset_shattersCube_union hε x k (filter_subset _ _)
      (filter_subset _ _) (fun f hf => (mem_filter.1 hf).2) (fun f hf => (mem_filter.1 hf).2)
      hSL hSU
    refine ⟨S, hS, hw.trans ?_⟩
    rw [hcard]
    push_cast
    exact add_le_add hcL hcU

/-- **Controlled splitting** ([van Handel], Proposition 7.36 and proof of Theorem 7.50): let
`s ^ j ≥ 2` and `2 ≤ p ≤ s ^ (j m)`. A finite class of at least two functions which are
`17 (m + 1) j ε / 2`-separated in `L^p(μ)` splits at some point and level with
`#G ^ (1 / s) < #lower ^ (1 / s) + #upper ^ (1 / s)`. The notes have `s = p` and `m = j = 1`; a
larger `m` allows `s = p ^ (1 / m)`, and a larger `j` allows every `s > 1` (Remark 7.39). -/
theorem exists_split_of_separated {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {G : Finset (X → ℝ)} {p s : ℝ} {m j : ℕ} (hs0 : 0 ≤ s) (hs : 2 ≤ s ^ j) (hp : 2 ≤ p)
    (hps : p ≤ (s ^ j) ^ m) (hε : 0 < ε) (hG : 2 ≤ #G)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 / 2 * ((m + 1) * (j * ε))) ^ p) ≤
        ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ) :
    ∃ (x : X) (k : ℤ), (#G : ℝ) ^ s⁻¹ < (#(G.filter fun f => f x ≤ k * ε) : ℝ) ^ s⁻¹ +
      (#(G.filter fun f => (k + 1) * ε ≤ f x) : ℝ) ^ s⁻¹ := by
  classical
  have hj : 0 < j := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hs
    linarith
  by_contra! hcon
  have hpairs (x : X) := sum_sum_le_of_forall_not_split hs0 hs hp hps hε
    (card_pos.1 (by omega : 0 < #G)) x (hcon x)
  have hint : ∑ f ∈ G, ∑ g ∈ G, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ ≤
      (#G : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((6 * ((m + 1) * (j * ε))) ^ p) := by
    have hsum (t : Finset (X → ℝ)) (φ : (X → ℝ) → X → ℝ≥0∞) :
        ∑ f ∈ t, ∫⁻ x, φ f x ∂μ ≤ ∫⁻ x, ∑ f ∈ t, φ f x ∂μ := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp only [sum_insert ha]
        exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
    refine (sum_le_sum fun f _ => hsum G _).trans ((hsum G _).trans ?_)
    refine (lintegral_mono hpairs).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  have hlow : ∑ f ∈ G, ∑ g ∈ G.erase f, ENNReal.ofReal ((17 / 2 * ((m + 1) * (j * ε))) ^ p) ≤
      ∑ f ∈ G, ∑ g ∈ G, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ := by
    refine sum_le_sum fun f hf => (sum_le_sum fun g hg => ?_).trans
      (sum_le_sum_of_subset (erase_subset f G))
    exact hsep f hf g (mem_of_mem_erase hg) (ne_of_mem_erase hg).symm
  exact false_of_separated_pairs hp (by positivity) hG (hlow.trans hint)

/-- **A separated class shatters many cubes** ([van Handel], Theorems 7.32 and 7.50): let
`s ^ j ≥ 2` and `2 ≤ p ≤ s ^ (j m)`. A finite class of functions which are
`17 (m + 1) j ε / 2`-separated in `L^p(μ)` shatters at least `#G ^ (1 / s)` cubes. No measurability
of the functions is needed. -/
theorem exists_finset_shattersCube_of_separated {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p s : ℝ} {m j : ℕ} (hs0 : 0 ≤ s)
    (hs : 2 ≤ s ^ j) (hp : 2 ≤ p) (hps : p ≤ (s ^ j) ^ m) (hε : 0 < ε)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 / 2 * ((m + 1) * (j * ε))) ^ p) ≤
        ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ) :
    ∃ S : Finset (Finset (X × ℤ)), (∀ s ∈ S, ShattersCube (G : Set (X → ℝ)) ε s) ∧
      (#G : ℝ) ^ s⁻¹ ≤ #S := by
  have hp0 : s⁻¹ ≠ 0 := inv_ne_zero fun h0 => by
    rw [h0] at hs
    linarith [zero_pow_le_one (M₀ := ℝ) j]
  refine exists_finset_shattersCube_of_split (w := fun n => (n : ℝ) ^ s⁻¹) hε
    (by simp [Real.zero_rpow hp0]) (by simp) fun H hH hcard => ?_
  obtain ⟨x, k, h⟩ := exists_split_of_separated hs0 hs hp hps hε hcard
    fun f hf g hg => hsep f (hH hf) g (hH hg)
  have hproper (P Q : (X → ℝ) → Prop) [DecidablePred P] [DecidablePred Q]
      (hPQ : ∀ f, P f → ¬ Q f) (hlt : (#H : ℝ) ^ s⁻¹ <
        (#(H.filter P) : ℝ) ^ s⁻¹ + (#(H.filter Q) : ℝ) ^ s⁻¹) : #(H.filter P) < #H := by
    refine (card_filter_le _ _).lt_of_ne fun heq => hlt.ne ?_
    have hall := card_filter_eq_iff.1 heq
    have hQ : H.filter Q = ∅ := filter_eq_empty_iff.2 fun f hf => hPQ f (hall f hf)
    rw [heq, hQ, card_empty]
    rw [Nat.cast_zero, Real.zero_rpow hp0, add_zero]
  have hdisj (f : X → ℝ) (h1 : f x ≤ k * ε) (h2 : (k + 1) * ε ≤ f x) : False := by
    linarith only [h1, h2, hε]
  refine ⟨x, k, hproper _ _ (fun f h1 h2 => hdisj f h1 h2) h,
    hproper _ _ (fun f h2 h1 => hdisj f h1 h2) ?_, h.le⟩
  rwa [add_comm]

/-- **Any power below one** ([van Handel], Remark 7.39): for every `t < 1` there is a constant `c`
such that a finite class of functions which are `c ε`-separated in `L²(μ)` shatters at least
`#G ^ t` cubes. The constant depends on `t` only. -/
theorem exists_forall_card_rpow_le_card_shattersCube {t : ℝ} (ht0 : 0 < t) (ht : t < 1) :
    ∃ c > 0, ∀ {X : Type*} {_ : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
      {G : Finset (X → ℝ)} {ε : ℝ}, 0 < ε →
      (∀ f ∈ G, ∀ g ∈ G, f ≠ g →
        ENNReal.ofReal ((c * ε) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ) →
      ∃ S : Finset (Finset (X × ℤ)), (∀ s ∈ S, ShattersCube (G : Set (X → ℝ)) ε s) ∧
        (#G : ℝ) ^ t ≤ #S := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt 2 (one_lt_inv₀ ht0 |>.2 ht)
  have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, pow_zero] at hj
    linarith
  refine ⟨17 * j, by positivity, fun {X _ μ _ G ε} hε hsep => ?_⟩
  have h := exists_finset_shattersCube_of_separated (μ := μ) (G := G) (p := 2) (m := 1)
    (inv_nonneg.2 ht0.le) hj.le le_rfl (by rw [pow_one]; exact hj.le) hε fun f hf g hg hfg => by
      convert hsep f hf g hg hfg using 3
      · rw [Real.rpow_two]
        push_cast
        ring
      · rw [Real.rpow_two, sq_abs]
  rwa [inv_inv] at h

/-- The level of a cube shattered by functions with values in `[-1, 1]` lies in
`[-⌊1 / ε⌋, ⌊1 / ε⌋)`. -/
private lemma mem_Ico_floor_of_le_of_le {a b : ℝ} {k : ℤ} (hε : 0 < ε) (h1 : -1 ≤ a)
    (h2 : a ≤ k * ε) (h3 : (k + 1) * ε ≤ b) (h4 : b ≤ 1) : k ∈ Finset.Ico (-⌊1 / ε⌋) ⌊1 / ε⌋ := by
  have hlo : ((-k : ℤ) : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    push_cast
    linarith only [h1, h2]
  have hhi : ((k + 1 : ℤ) : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    push_cast
    linarith only [h3, h4]
  have h5 := Int.le_floor.2 hlo
  have h6 := Int.le_floor.2 hhi
  exact Finset.mem_Ico.2 ⟨by omega, by omega⟩

/-- The points of a shattered cube form an `ε`-shattered set, with the levels of the cube. -/
private lemma shatters_image_fst [DecidableEq X] (h : ShattersCube F ε s) (hε : 0 < ε) :
    Shatters F ε (s.image Prod.fst) := by
  have hinj := h.injOn_fst hε
  let level (x : X) : ℝ := if hx : ∃ q ∈ s, q.1 = x then hx.choose.2 * ε else 0
  have hlevel (q) (hq : q ∈ s) : level q.1 = q.2 * ε := by
    have hx : ∃ q' ∈ s, q'.1 = q.1 := ⟨q, hq, rfl⟩
    have heq : hx.choose = q := hinj hx.choose_spec.1 hq hx.choose_spec.2
    rw [show level q.1 = hx.choose.2 * ε from dite_eq_left hx, heq]
  refine ⟨level, fun J hJ => ?_⟩
  obtain ⟨f, hf, hlow, hup⟩ := h (s.filter fun q => q.1 ∈ J) (filter_subset _ _)
  refine ⟨f, hf, fun x hx => ?_, fun x hx hxJ => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 (hJ hx)
    rw [hlevel q hq]
    exact hlow q (mem_filter.2 ⟨hq, hx⟩)
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
  have h := hup q hq fun h => hxJ (mem_filter.1 h).2
  rw [hlevel q hq]
  linarith only [h]

/-- A family of partial functions on a finite type with domains of at most `d` points, seen as
sets of pairs, is counted by the possible functions on each domain: if on the domain `I` of `s` the
function of `s` belongs to `T I`, then there are at most `∑ #I ≤ d, #(T I)` of them. -/
theorem card_le_sum_card_of_forall_mem [Fintype X] {κ : Type*} {S : Finset (Finset (X × κ))}
    (T : ∀ I : Finset X, Finset (∀ x ∈ I, κ)) {d : ℕ}
    (hinj : ∀ s ∈ S, Set.InjOn Prod.fst (s : Set (X × κ))) (hd : ∀ s ∈ S, #s ≤ d)
    (hT : ∀ s ∈ S, ∀ I : Finset X, (∀ x, x ∈ I ↔ ∃ q ∈ s, q.1 = x) →
      ∀ φ : ∀ x ∈ I, κ, (∀ x hx, (x, φ x hx) ∈ s) → φ ∈ T I) :
    #S ≤ ∑ j ∈ range (d + 1), ∑ I ∈ univ.powersetCard j, #(T I) := by
  classical
  let graph (I : Finset X) (φ : ∀ x ∈ I, κ) : Finset (X × κ) :=
    I.attach.image fun x => (x.val, φ x.val x.property)
  have hsub : S ⊆ (range (d + 1)).biUnion fun j =>
      (univ.powersetCard j).biUnion fun I => (T I).image (graph I) := by
    intro s hs
    have hex (x) (hx : x ∈ s.image Prod.fst) : ∃ q ∈ s, q.1 = x := mem_image.1 hx
    refine mem_biUnion.2 ⟨#s, mem_range.2 (Nat.lt_succ_of_le (hd s hs)), mem_biUnion.2
      ⟨s.image Prod.fst, mem_powersetCard.2 ⟨subset_univ _, card_image_of_injOn (hinj s hs)⟩,
        mem_image.2 ⟨fun x hx => (hex x hx).choose.2, ?_, ?_⟩⟩⟩
    · refine hT s hs _ (fun x => mem_image) _ fun x hx => ?_
      have h := (hex x hx).choose_spec
      rw [show (x, (hex x hx).choose.2) = (hex x hx).choose from Prod.ext h.2.symm rfl]
      exact h.1
    ext q
    constructor
    · intro hq
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := mem_image.1 hq
      have h := (hex x hx).choose_spec
      rw [show (x, (hex x hx).choose.2) = (hex x hx).choose from Prod.ext h.2.symm rfl]
      exact h.1
    intro hq
    have hx : q.1 ∈ s.image Prod.fst := mem_image_of_mem _ hq
    have heq : (hex q.1 hx).choose = q :=
      hinj s hs (hex q.1 hx).choose_spec.1 hq (hex q.1 hx).choose_spec.2
    exact mem_image.2 ⟨⟨q.1, hx⟩, mem_attach _ _, by simp [heq]⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun j _ => card_biUnion_le.trans (sum_le_sum fun I _ => card_image_le)))

/-- The number of partial functions from a finite type to `K` with domain of at most `d` points,
seen as sets of pairs. -/
private lemma card_le_sum_choose_mul_pow [Fintype X] {κ : Type*} {S : Finset (Finset (X × κ))}
    {K : Finset κ} {d : ℕ} (hinj : ∀ s ∈ S, Set.InjOn Prod.fst (s : Set (X × κ)))
    (hK : ∀ s ∈ S, ∀ q ∈ s, q.2 ∈ K) (hd : ∀ s ∈ S, #s ≤ d) :
    #S ≤ ∑ j ∈ range (d + 1), (Fintype.card X).choose j * #K ^ j := by
  classical
  refine (card_le_sum_card_of_forall_mem (fun I => I.pi fun _ => K) hinj hd
    fun s hs I _ φ hφ => mem_pi.2 fun x hx => hK s hs _ (hφ x hx)).trans
    (sum_le_sum fun j _ => le_of_eq ?_)
  have hI (I : Finset X) (hI : I ∈ univ.powersetCard j) : #(I.pi fun _ => K) = #K ^ j := by
    rw [card_pi, prod_const, (mem_powersetCard.1 hI).2]
  rw [sum_congr rfl hI, sum_const, card_powersetCard]
  rw [card_univ, smul_eq_mul]

/-- **The Sauer–Shelah analogue** ([van Handel], Corollary 7.33): let `X` be finite, let the
functions of `G` take values in `[-1, 1]` and be `17 (m + 1) ε / 2`-separated in `L^p(μ)`, where
`2 ≤ p ≤ s ^ m`, and let every `ε`-shattered set have at most `d` points. Then
`#G ^ (1 / s) ≤ ∑ j ≤ d, (#X choose j) (2 / ε) ^ j`. -/
theorem card_rpow_le_sum_choose_of_separated [Fintype X] {mX : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p s : ℝ} {m d : ℕ} (hs : 2 ≤ s)
    (hp : 2 ≤ p) (hps : p ≤ s ^ m) (hε : 0 < ε) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 / 2 * ((m + 1) * ε)) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) ε I → #I ≤ d) :
    (#G : ℝ) ^ s⁻¹ ≤ ∑ j ∈ range (d + 1), ((Fintype.card X).choose j : ℝ) * (2 / ε) ^ j := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_shattersCube_of_separated (s := s) (m := m) (j := 1)
    (by linarith) (by rwa [pow_one]) hp (by rwa [pow_one]) hε (by simpa using hsep)
  set K : Finset ℤ := Finset.Ico (-⌊1 / ε⌋) ⌊1 / ε⌋ with hK
  have hlevels (s) (hs : s ∈ S) (q) (hq : q ∈ s) : q.2 ∈ K := by
    obtain ⟨⟨f, hf, hlow⟩, g, hg, hup⟩ := (hS s hs).exists_le_and_le hq
    exact mem_Ico_floor_of_le_of_le hε (abs_le.1 (hbound f hf q.1)).1 hlow hup
      (abs_le.1 (hbound g hg q.1)).2
  have hsize (s) (hs : s ∈ S) : #s ≤ d := by
    have hinj := (hS s hs).injOn_fst hε
    rw [← card_image_of_injOn hinj]
    exact hd _ (shatters_image_fst (hS s hs) hε)
  have hcount := card_le_sum_choose_mul_pow (K := K) (fun s hs => (hS s hs).injOn_fst hε)
    hlevels hsize
  have hKcard : (#K : ℝ) ≤ 2 / ε := by
    have h0 : (0 : ℤ) ≤ ⌊1 / ε⌋ := Int.floor_nonneg.2 (by positivity)
    have h1 : (#K : ℤ) = 2 * ⌊1 / ε⌋ := by
      rw [hK, Int.card_Ico, Int.toNat_of_nonneg (by omega)]
      ring
    have h2 : (#K : ℝ) = 2 * (⌊1 / ε⌋ : ℝ) := by exact_mod_cast h1
    rw [h2, div_eq_mul_one_div (2 : ℝ) ε]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) two_pos.le
  refine hcard.trans ((Nat.cast_le.2 hcount).trans ?_)
  push_cast
  exact sum_le_sum fun j _ => by gcongr

/-- The second form of the Sauer–Shelah analogue ([van Handel], Corollary 7.33): for `ε ≤ 2` and
`d ≤ #X`, a separated class as above has `#G ^ (1 / s) ≤ (2 e #X / (ε d)) ^ d`. -/
theorem card_rpow_le_exp_pow_of_separated [Fintype X] {mX : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p s : ℝ} {m d : ℕ} (hs : 2 ≤ s)
    (hp : 2 ≤ p) (hps : p ≤ s ^ m) (hε : 0 < ε) (hε2 : ε ≤ 2) (hdX : d ≤ Fintype.card X)
    (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 / 2 * ((m + 1) * ε)) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) ε I → #I ≤ d) :
    (#G : ℝ) ^ s⁻¹ ≤ (2 * Real.exp 1 * Fintype.card X / (ε * d)) ^ d := by
  have h2 : (1 : ℝ) ≤ 2 / ε := (one_le_div hε).2 hε2
  refine (card_rpow_le_sum_choose_of_separated hs hp hps hε hbound hsep hd).trans ?_
  have hsum : ∑ j ∈ range (d + 1), ((Fintype.card X).choose j : ℝ) * (2 / ε) ^ j ≤
      (∑ j ∈ range (d + 1), ((Fintype.card X).choose j : ℝ)) * (2 / ε) ^ d := by
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h2 (Nat.le_of_lt_succ (mem_range.1 hj))) (Nat.cast_nonneg _)
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sum_choose_le_exp_pow hdX) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  ring

/-- `(A / j) ^ j` increases with `j` as long as `j ≤ A / e`. -/
private lemma div_pow_le_div_pow {A : ℝ} {j d : ℕ} (hjd : j ≤ d) (hA : Real.exp 1 * d ≤ A) :
    (A / j) ^ j ≤ (A / d) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.le_zero.1 hjd]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have he : Real.exp 1 ≤ A / d := (le_div_iff₀ hdR).2 hA
  have hAd : 1 ≤ A / d := (Real.one_le_exp zero_le_one).trans he
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using one_le_pow₀ (n := d) hAd
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hsplit : (A / j) ^ j = (A / d) ^ j * ((d : ℝ) / j) ^ j := by
    rw [← mul_pow, div_mul_div_cancel₀ hdR.ne']
  have hratio : ((d : ℝ) / j) ^ j ≤ (A / d) ^ (d - j) := by
    have h1 : (d : ℝ) / j ≤ Real.exp ((d : ℝ) / j - 1) := by
      simpa using Real.add_one_le_exp ((d : ℝ) / j - 1)
    refine (pow_le_pow_left₀ (by positivity) h1 j).trans ?_
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos 1).le he (d - j))
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Nat.cast_sub hjd]
    congr 1
    field_simp
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' hjd]

/-- The levels of a cube shattered by functions with `∑ |f| ≤ B` are integers with
`∑ |k| ≤ B / ε`. -/
private lemma sum_natAbs_le_of_shattersCube [Fintype X] {B : ℝ} (h : ShattersCube F ε s)
    (hε : 0 < ε) (hF : ∀ f ∈ F, ∑ x, |f x| ≤ B) : ∑ q ∈ s, q.2.natAbs ≤ ⌊B / ε⌋₊ := by
  classical
  obtain ⟨f, hf, hlow, hup⟩ := h (s.filter fun q => q.2 < 0) (filter_subset _ _)
  refine Nat.le_floor ((le_div_iff₀ hε).2 ?_)
  have hpt (q) (hq : q ∈ s) : (q.2.natAbs : ℝ) * ε ≤ |f q.1| := by
    have habs : ((q.2.natAbs : ℕ) : ℝ) = |(q.2 : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs]
    rcases lt_or_ge q.2 0 with hneg | hpos
    · have h1 := hlow q (mem_filter.2 ⟨hq, hneg⟩)
      rw [abs_of_neg (by exact_mod_cast hneg)]
      exact le_trans (by linarith only [h1]) (neg_le_abs _)
    have h1 := hup q hq fun h => hpos.not_gt (mem_filter.1 h).2
    rw [abs_of_nonneg (by exact_mod_cast hpos)]
    exact le_trans (by linarith only [h1, hε]) (le_abs_self _)
  push_cast
  rw [sum_mul]
  refine (sum_le_sum fun q hq => by simpa using hpt q hq).trans ?_
  have hinj := h.injOn_fst hε
  rw [← sum_image (f := fun x => |f x|) hinj]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => abs_nonneg _).trans
    (hF f hf)

/-- The number of integer functions on `I` with `∑ |φ| ≤ N`. -/
private lemma card_filter_pi_sum_natAbs_le [DecidableEq X] (I : Finset X) (N : ℕ) :
    #((I.pi fun _ => Finset.Icc (-(N : ℤ)) N).filter fun φ =>
      ∑ x ∈ I.attach, (φ x.val x.property).natAbs ≤ N) ≤ 2 ^ #I * (N + #I).choose #I := by
  set T := (I.pi fun _ => Finset.Icc (-(N : ℤ)) N).filter fun φ =>
    ∑ x ∈ I.attach, (φ x.val x.property).natAbs ≤ N with hT
  let flat (φ : ∀ x ∈ I, ℤ) (x : I) : ℤ := φ x.val x.property
  have hflat : Set.InjOn flat T := fun φ _ ψ _ h => by
    funext x hx
    exact congrFun h ⟨x, hx⟩
  rw [← card_image_of_injOn hflat, ← Fintype.card_coe I]
  refine card_le_two_pow_mul_choose_of_sum_natAbs_le fun h hh => ?_
  obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hh
  rw [univ_eq_attach]
  exact (mem_filter.1 hφ).2

/-- The signs and compositions on `j ≤ d` points number at most `(4 e a n / (ε d)) ^ d`. -/
private lemma two_pow_mul_choose_le {a ε : ℝ} {n d j : ℕ} (hε : 0 < ε) (hεa : ε ≤ a)
    (hdn : d ≤ n) (hj : j ≤ d) :
    ((2 ^ j * (⌊a * n / ε⌋₊ + j).choose j : ℕ) : ℝ) ≤ (4 * Real.exp 1 * a * n / ε / d) ^ d := by
  set N := ⌊a * n / ε⌋₊ with hN
  set A : ℝ := 4 * Real.exp 1 * a * n / ε with hA
  have ha : 0 < a := hε.trans_le hεa
  have hAd : Real.exp 1 * d ≤ A := by
    have h1 : (d : ℝ) ≤ n := by exact_mod_cast hdn
    have h2 : (1 : ℝ) ≤ a / ε := (one_le_div hε).2 hεa
    have h3 : (n : ℝ) ≤ 4 * (a / ε) * n :=
      le_mul_of_one_le_left (Nat.cast_nonneg n) (by linarith only [h2])
    refine (mul_le_mul_of_nonneg_left (h1.trans h3) (Real.exp_pos 1).le).trans_eq ?_
    rw [hA]
    ring
  refine le_trans ?_ (div_pow_le_div_pow hj hAd)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hchoose : (((N + j).choose j : ℕ) : ℝ) ≤ (Real.exp 1 * (N + j : ℕ) / j) ^ j := by
    refine le_trans ?_ ((Real.sum_choose_le_exp_pow (Nat.le_add_left j N)).trans_eq
      (congrArg (· ^ j) (by ring)))
    exact single_le_sum (f := fun i => (((N + j).choose i : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (self_mem_range_succ j)
  have hNj : ((N + j : ℕ) : ℝ) ≤ 2 * a * n / ε := by
    have h1 : (N : ℝ) ≤ a * n / ε := Nat.floor_le (by positivity)
    have h2 : (j : ℝ) ≤ a * n / ε := by
      refine le_trans (by exact_mod_cast hj.trans hdn : (j : ℝ) ≤ n) ?_
      rw [le_div_iff₀ hε, mul_comm]
      exact mul_le_mul_of_nonneg_right hεa (Nat.cast_nonneg n)
    push_cast
    exact (add_le_add h1 h2).trans_eq (by ring)
  push_cast at hchoose hNj ⊢
  refine (mul_le_mul_of_nonneg_left hchoose (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hjR.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNj (Real.exp_pos 1).le)
    zero_le_two).trans_eq ?_
  rw [hA]
  ring

/-- `(A / d) ^ d (e n / d) ^ d ≤ (e A / d) ^ (2 d)` for `A = 4 e a n / ε`. -/
private lemma div_pow_mul_div_pow_le {a ε : ℝ} {n d : ℕ} (hε : 0 < ε) (hεa : ε ≤ a) :
    (4 * Real.exp 1 * a * n / ε / d) ^ d * (Real.exp 1 * n / d) ^ d ≤
      (4 * Real.exp 1 ^ 2 * a * n / (ε * d)) ^ (2 * d) := by
  have ha : 0 < a := hε.trans_le hεa
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · simp [hd0]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set A : ℝ := 4 * Real.exp 1 * a * n / ε with hA
  set B : ℝ := 4 * Real.exp 1 ^ 2 * a * n / (ε * d) with hB
  have hBA : B = Real.exp 1 * A / d := by
    rw [hB, hA]
    field_simp
  have h1 : A / d ≤ B := by
    rw [hBA]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) he1) hdR.le
  have h2 : Real.exp 1 * n / d ≤ B := by
    rw [hBA]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le) hdR.le
    have h3 : (1 : ℝ) ≤ a / ε := (one_le_div hε).2 hεa
    have h4 : (1 : ℝ) ≤ 4 * Real.exp 1 * (a / ε) := by
      have h5 : (1 : ℝ) ≤ 4 * Real.exp 1 := by linarith only [he1]
      exact le_trans h5 (le_mul_of_one_le_right (by positivity) h3)
    refine (le_mul_of_one_le_left (Nat.cast_nonneg n) h4).trans_eq ?_
    rw [hA]
    ring
  rw [two_mul, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 d) (pow_le_pow_left₀ (by positivity) h2 d)
    (by positivity) (by positivity)

/-- The number of cubes with at most `d` points whose integer levels satisfy `∑ |k| ≤ N`, where
`N ≤ a #X / ε` and `ε ≤ a`. -/
private lemma card_le_of_sum_natAbs_le [Fintype X] {S : Finset (Finset (X × ℤ))} {a ε : ℝ}
    {d : ℕ} (hε : 0 < ε) (hεa : ε ≤ a) (hdX : d ≤ Fintype.card X)
    (hinj : ∀ s ∈ S, Set.InjOn Prod.fst (s : Set (X × ℤ))) (hd : ∀ s ∈ S, #s ≤ d)
    (hsum : ∀ s ∈ S, ∑ q ∈ s, q.2.natAbs ≤ ⌊a * Fintype.card X / ε⌋₊) :
    (#S : ℝ) ≤ (4 * Real.exp 1 ^ 2 * a * Fintype.card X / (ε * d)) ^ (2 * d) := by
  classical
  set n := Fintype.card X with hn
  set N := ⌊a * n / ε⌋₊ with hN
  have ha : 0 < a := hε.trans_le hεa
  set T : ∀ I : Finset X, Finset (∀ x ∈ I, ℤ) := fun I =>
    (I.pi fun _ => Finset.Icc (-(N : ℤ)) N).filter fun φ =>
      ∑ x ∈ I.attach, (φ x.val x.property).natAbs ≤ N
  have hcount : #S ≤ ∑ j ∈ range (d + 1), ∑ I ∈ univ.powersetCard j, #(T I) := by
    refine card_le_sum_card_of_forall_mem T hinj hd fun s hs I hI φ hφ => ?_
    have hle : ∑ x ∈ I.attach, (φ x.val x.property).natAbs ≤ N := by
      refine le_trans ?_ (hsum s hs)
      have hmap : ∀ x ∈ I.attach, (x.val, φ x.val x.property) ∈ s := fun x _ => hφ x.val x.property
      refine le_of_eq_of_le (sum_image (s := I.attach) (g := fun x => (x.val, φ x.val x.property))
        (f := fun q : X × ℤ => q.2.natAbs) fun x _ y _ h =>
          Subtype.ext (congrArg Prod.fst h)).symm (sum_le_sum_of_subset (image_subset_iff.2 hmap))
    refine mem_filter.2 ⟨mem_pi.2 fun x hx => ?_, hle⟩
    have h1 := (single_le_sum (f := fun y : I => (φ y.val y.property).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_attach I ⟨x, hx⟩)).trans hle
    have h2 : (φ x hx).natAbs ≤ N := h1
    exact Finset.mem_Icc.2 (by omega)
  have h1 : (#S : ℝ) ≤
      ∑ j ∈ range (d + 1), (n.choose j : ℝ) * (4 * Real.exp 1 * a * n / ε / d) ^ d := by
    refine (Nat.cast_le.2 hcount).trans ?_
    push_cast
    refine sum_le_sum fun j hj => ?_
    have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.1 hj)
    refine (sum_le_card_nsmul _ _ ((4 * Real.exp 1 * a * n / ε / d) ^ d) fun I hI => ?_).trans_eq ?_
    · have hcard := card_filter_pi_sum_natAbs_le I N
      rw [(mem_powersetCard.1 hI).2] at hcard
      exact (Nat.cast_le.2 hcard).trans (two_pow_mul_choose_le hε hεa hdX hjd)
    rw [card_powersetCard, card_univ, ← hn, nsmul_eq_mul]
  refine h1.trans (le_trans ?_ (div_pow_mul_div_pow_le hε hεa))
  rw [← sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.sum_choose_le_exp_pow hdX).trans_eq
    (congrArg (· ^ d) (by ring))) (by positivity)

/-- **The count for a class bounded in `L¹`** ([van Handel], Corollary 7.52): let `X` be finite,
let the functions of `G` have `∑ |f| ≤ a #X` and be `17 (m + 1) ε / 2`-separated in `L^p(μ)`,
`2 ≤ p ≤ s ^ m`, with `ε ≤ a`, and let every `ε`-shattered set have at most `d ≤ #X` points. Then
`#G ^ (1 / s) ≤ (4 e² a #X / (ε d)) ^ (2 d)`. -/
theorem card_rpow_le_of_separated_of_sum_abs_le [Fintype X] {mX : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p s a : ℝ} {m d : ℕ}
    (hs : 2 ≤ s) (hp : 2 ≤ p) (hps : p ≤ s ^ m) (hε : 0 < ε) (hεa : ε ≤ a)
    (hdX : d ≤ Fintype.card X) (hbound : ∀ f ∈ G, ∑ x, |f x| ≤ a * Fintype.card X)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 / 2 * ((m + 1) * ε)) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) ε I → #I ≤ d) :
    (#G : ℝ) ^ s⁻¹ ≤ (4 * Real.exp 1 ^ 2 * a * Fintype.card X / (ε * d)) ^ (2 * d) := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_shattersCube_of_separated (s := s) (m := m) (j := 1)
    (by linarith) (by rwa [pow_one]) hp (by rwa [pow_one]) hε (by simpa using hsep)
  refine hcard.trans (card_le_of_sum_natAbs_le hε hεa hdX (fun s hs => (hS s hs).injOn_fst hε)
    (fun s hs => ?_) fun s hs => sum_natAbs_le_of_shattersCube (hS s hs) hε hbound)
  rw [← card_image_of_injOn ((hS s hs).injOn_fst hε)]
  exact hd _ (shatters_image_fst (hS s hs) hε)

/-- **Shattering under a change of the values**: let the maps `φ x` only create differences at least
`δ` from differences at least `ε`. Then the class shatters at scale `ε` whatever its image
`x ↦ φ x (f x)` shatters at scale `δ`. This covers translations, dilations and truncations. -/
theorem Shatters.of_image_comp {φ : X → ℝ → ℝ} {δ : ℝ} {I : Finset X}
    (hφ : ∀ x u v, δ ≤ φ x v - φ x u → ε ≤ v - u)
    (hI : Shatters ((fun f x => φ x (f x)) '' F) δ I) : Shatters F ε I := by
  obtain ⟨h, hh⟩ := hI
  have key {f g : X → ℝ} {x : X} (hf : φ x (f x) ≤ h x) (hg : h x + δ ≤ φ x (g x)) :
      f x ≤ g x - ε := by
    linarith only [hφ x (f x) (g x) (by linarith only [hf, hg])]
  obtain ⟨_, ⟨g₀, -, rfl⟩, -, hg₀⟩ := hh ∅ (empty_subset I)
  obtain ⟨_, ⟨f₀, hf₀, rfl⟩, hlow₀, -⟩ := hh I Subset.rfl
  refine ⟨fun x => sSup {v | ∃ f ∈ F, f x = v ∧ φ x (f x) ≤ h x}, fun J hJ => ?_⟩
  obtain ⟨_, ⟨f, hf, rfl⟩, hlow, hup⟩ := hh J hJ
  refine ⟨f, hf, fun x hx => le_csSup ⟨g₀ x - ε, ?_⟩ ⟨f, hf, rfl, hlow x hx⟩, fun x hx hxJ => ?_⟩
  · rintro _ ⟨g, -, rfl, hg⟩
    exact key hg (hg₀ x (hJ hx) (notMem_empty x))
  rw [← le_sub_iff_add_le]
  refine csSup_le ⟨f₀ x, f₀, hf₀, rfl, hlow₀ x hx⟩ ?_
  rintro _ ⟨g, -, rfl, hg⟩
  exact key hg (hup x hx hxJ)

/-- Shattering does not see a translation of the class. -/
theorem Shatters.of_image_sub {I : Finset X} {g : X → ℝ}
    (hI : Shatters ((fun f => f - g) '' F) ε I) : Shatters F ε I :=
  Shatters.of_image_comp (φ := fun x v => v - g x) (fun x u v h => by linarith only [h]) hI

/-- Shattering scales with the class. -/
theorem Shatters.of_image_smul {I : Finset X} {c : ℝ} (hc : 0 < c)
    (hI : Shatters ((c • ·) '' F) (c * ε) I) : Shatters F ε I :=
  Shatters.of_image_comp (φ := fun _ v => c * v)
    (fun _ u v h => le_of_mul_le_mul_left (h.trans_eq (mul_sub c v u).symm) hc) hI

/-- **The indicators of a class of sets shatter at every scale `0 < ε ≤ 1` exactly the sets which
the class shatters**, i.e. those of which every subset is the trace of a member. -/
theorem shatters_image_indicator_iff {C : Set (Set X)} {I : Finset X} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Shatters ((fun s => s.indicator (1 : X → ℝ)) '' C) ε I ↔
      ∀ u ⊆ I, ∃ A ∈ C, ∀ x ∈ I, x ∈ A ↔ x ∈ u := by
  classical
  refine ⟨fun hI => hI.exists_mem_iff_of_indicator hε, fun h => ⟨0, fun J hJ => ?_⟩⟩
  obtain ⟨A, hA, hAJ⟩ := h (I \ J) sdiff_subset
  refine ⟨_, ⟨A, hA, rfl⟩, fun x hx => ?_, fun x hx hxJ => ?_⟩
  · have : x ∉ A := fun hxA => (mem_sdiff.1 ((hAJ x (hJ hx)).1 hxA)).2 hx
    simp [this]
  · simp [(hAJ x hx).2 (mem_sdiff.2 ⟨hx, hxJ⟩), hε1]

/-- **A shattered set makes linear functionals large**: if `F` shatters `I` at scale `ε`, there are
levels `h x` such that for all weights `w x`, `x ∈ I`, some `f ∈ F` satisfies
`∑ x, w x * f x ≥ ∑ x, w x * h x + ε / 2 * ∑ x, |w x|`. Finitely many functions of the class
suffice for all weights. -/
theorem Shatters.exists_finset_forall_sum_mul_add_le {I : Finset X} (hI : Shatters F ε I) :
    ∃ (h : X → ℝ) (G : Finset (X → ℝ)), (G : Set (X → ℝ)) ⊆ F ∧ ∀ w : I → ℝ, ∃ f ∈ G,
      ∑ x, w x * h x + ε / 2 * ∑ x, |w x| ≤ ∑ x, w x * f x := by
  classical
  obtain ⟨h, hh⟩ := hI
  choose! φ hφF hφ₁ hφ₂ using hh
  refine ⟨fun x => h x + ε / 2, I.powerset.image φ, fun f hf => ?_, fun w => ?_⟩
  · obtain ⟨J, hJ, rfl⟩ := mem_image.1 (mem_coe.1 hf)
    exact hφF J (mem_powerset.1 hJ)
  -- the function of the class which is small exactly where the weight is negative
  set J : Finset X := (univ.filter fun x : I => w x < 0).map (Function.Embedding.subtype _)
  have hJ : J ⊆ I := fun x hx => by
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact y.property
  refine ⟨φ J, mem_image_of_mem φ (mem_powerset.2 hJ), ?_⟩
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rcases lt_or_ge (w x) 0 with hneg | hpos
  · have h1 := hφ₁ J hJ x (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ x, hneg⟩))
    rw [abs_of_neg hneg]
    linarith only [mul_le_mul_of_nonpos_left h1 hneg.le]
  · have h1 := hφ₂ J hJ x x.property fun hx => by
      obtain ⟨y, hy, hyx⟩ := mem_map.1 hx
      exact hpos.not_gt (Subtype.ext hyx ▸ (mem_filter.1 hy).2)
    rw [abs_of_nonneg hpos]
    linarith only [mul_le_mul_of_nonneg_left h1 hpos]

end FunctionClass
