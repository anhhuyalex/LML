/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.MedianSmallDeviation
public import Mathlib.Analysis.Complex.Exponential

/-!
# Fat shattering and the Pajor bound for function classes

A class `F` of real functions shatters the `ε`-cube `s`, a finite set of pairs `(x, k)`, if for
every `J ⊆ s` some `f ∈ F` has `f x ≤ k ε` on `J` and `(k + 1) ε ≤ f x` on the rest of `s`. This
is `ε`-shattering with levels in `ε ℤ`.

A finite class which can always be split into a lower and an upper part, losing no weight,
shatters at least as many cubes as its weight: this is Pajor's theorem for function classes, by
induction on the class. A class which is `17 ε`-separated in `L^p(μ)`, `p ≥ 2`, can be split with
the weight `n ^ (1 / p)`, by the small deviation lemma, so it shatters at least `n ^ (1 / p)`
cubes. For a uniformly bounded class on a finite set this bounds `n ^ (1 / p)` by the number of
cubes of size at most the combinatorial dimension.

## Main definitions

* `FunctionClass.ShattersCube`: shattering of an `ε`-cube.
* `FunctionClass.Shatters`: `ε`-shattering of a set of points.

## Main results

* `FunctionClass.exists_finset_shattersCube_of_split`: the counting principle.
* `FunctionClass.exists_split_of_separated`: controlled splitting.
* `FunctionClass.exists_finset_shattersCube_of_separated`: a separated class shatters many cubes.
* `FunctionClass.card_rpow_le_sum_choose_of_separated`: the Sauer–Shelah analogue.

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

/-- If no level splits the values `v i` with the weight `n ^ (1 / p)`, then their central moment
of order `p` is at most `(6 ε) ^ p`. -/
private lemma exists_sum_le_of_forall_not_split {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (v : ι → ℝ) {p : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hcon : ∀ k : ℤ, (#(A.filter fun i => v i ≤ k * ε) : ℝ) ^ p⁻¹ +
      (#(A.filter fun i => (k + 1) * ε ≤ v i) : ℝ) ^ p⁻¹ ≤ (#A : ℝ) ^ p⁻¹) :
    ∃ M : ℝ, ∑ i ∈ A, ENNReal.ofReal (|v i - M| ^ p) ≤
      #A * ENNReal.ofReal ((6 * ε) ^ p) := by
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
  have hgap (b : ℝ) : ν.real (Set.Iic b) ^ p⁻¹ + ν.real (Set.Ici (b + 2 * ε)) ^ p⁻¹ ≤ 1 := by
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
    · refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.2 (by linarith))
      exact Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun i _ hi => hi.trans hb))
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (inv_nonneg.2 (by linarith))
    exact Nat.cast_le.2 (card_le_card (monotone_filter_right _ fun i _ hi => hb'.trans hi))
  refine ⟨ν.quantile 2⁻¹, ?_⟩
  have h := (ν.isMedian_quantile_half).lintegral_abs_sub_rpow_le hp (mul_pos two_pos hε) hgap
  rw [show 3 * (2 * ε) = 6 * ε by ring, hν, lintegral_smul_measure] at h
  rw [lintegral_finsetSum_measure, smul_eq_mul] at h
  simp only [lintegral_dirac] at h
  rwa [ENNReal.inv_mul_le_iff hn (ENNReal.natCast_ne_top _), ← hν] at h

/-- If no level splits the class at the point `x`, then the values at `x` are close on average. -/
private lemma sum_sum_le_of_forall_not_split {G : Finset (X → ℝ)} {p : ℝ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hG : G.Nonempty) (x : X)
    (hcon : ∀ k : ℤ, (#(G.filter fun f => f x ≤ k * ε) : ℝ) ^ p⁻¹ +
      (#(G.filter fun f => (k + 1) * ε ≤ f x) : ℝ) ^ p⁻¹ ≤ (#G : ℝ) ^ p⁻¹) :
    ∑ f ∈ G, ∑ g ∈ G, ENNReal.ofReal (|f x - g x| ^ p) ≤
      (#G : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((12 * ε) ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨M, hM⟩ := exists_sum_le_of_forall_not_split hG (fun f => f x) hp hε hcon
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
  have h12 : (2 : ℝ≥0∞) ^ p * ENNReal.ofReal ((6 * ε) ^ p) = ENNReal.ofReal ((12 * ε) ^ p) := by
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

/-- Separation by `17 ε` contradicts mean distances at most `12 ε`. -/
private lemma false_of_separated_pairs [DecidableEq (X → ℝ)] {G : Finset (X → ℝ)} {p : ℝ}
    (hp : 2 ≤ p) (hε : 0 < ε)
    (hG : 2 ≤ #G) (h : ∑ f ∈ G, ∑ _g ∈ G.erase f, ENNReal.ofReal ((17 * ε) ^ p) ≤
      (#G : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((12 * ε) ^ p)) : False := by
  have hsum : ∑ f ∈ G, ∑ _g ∈ G.erase f, ENNReal.ofReal ((17 * ε) ^ p) =
      ENNReal.ofReal (#G * ((#G - 1) * (17 * ε) ^ p)) := by
    have hcard : ∑ f ∈ G, ∑ _g ∈ G.erase f, ENNReal.ofReal ((17 * ε) ^ p) =
        ∑ _f ∈ G, ((#G - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((17 * ε) ^ p) :=
      sum_congr rfl fun f hf => by rw [sum_const, card_erase_of_mem hf, nsmul_eq_mul]
    have h1 : ((#G - 1 : ℕ) : ℝ) = #G - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcard, sum_const, nsmul_eq_mul, ← h1]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)] at h
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hratio : (289 / 144 : ℝ) * (12 * ε) ^ p ≤ (17 * ε) ^ p := by
    have h17 : (17 * ε) ^ p = (17 / 12) ^ p * (12 * ε) ^ p := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      ring_nf
    have h2 := Real.rpow_le_rpow_of_exponent_le (x := 17 / 12) (by norm_num) hp
    rw [Real.rpow_two] at h2
    norm_num at h2
    rw [h17]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hn : (2 : ℝ) ≤ #G := by exact_mod_cast hG
  have hpos : (0 : ℝ) < (12 * ε) ^ p := by positivity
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

/-- **Controlled splitting** ([van Handel], Proposition 7.36 and proof of Theorem 7.50): a finite
class of at least two functions which are `17 ε`-separated in `L^p(μ)`, `p ≥ 2`, splits at some
point and level with `#G ^ (1 / p) < #lower ^ (1 / p) + #upper ^ (1 / p)`. -/
theorem exists_split_of_separated {mX : MeasurableSpace X} {μ : Measure X} [IsProbabilityMeasure μ]
    {G : Finset (X → ℝ)} {p : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hG : 2 ≤ #G)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 * ε) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ) :
    ∃ (x : X) (k : ℤ), (#G : ℝ) ^ p⁻¹ < (#(G.filter fun f => f x ≤ k * ε) : ℝ) ^ p⁻¹ +
      (#(G.filter fun f => (k + 1) * ε ≤ f x) : ℝ) ^ p⁻¹ := by
  classical
  by_contra! hcon
  have hpairs (x : X) := sum_sum_le_of_forall_not_split hp hε
    (card_pos.1 (by omega : 0 < #G)) x (hcon x)
  have hint : ∑ f ∈ G, ∑ g ∈ G, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ ≤
      (#G : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((12 * ε) ^ p) := by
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
  have hlow : ∑ f ∈ G, ∑ g ∈ G.erase f, ENNReal.ofReal ((17 * ε) ^ p) ≤
      ∑ f ∈ G, ∑ g ∈ G, ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ := by
    refine sum_le_sum fun f hf => (sum_le_sum fun g hg => ?_).trans
      (sum_le_sum_of_subset (erase_subset f G))
    exact hsep f hf g (mem_of_mem_erase hg) (ne_of_mem_erase hg).symm
  exact false_of_separated_pairs hp hε hG (hlow.trans hint)

/-- **A separated class shatters many cubes** ([van Handel], Theorems 7.32 and 7.50): a finite
class of functions which are `17 ε`-separated in `L^p(μ)`, `p ≥ 2`, shatters at least
`#G ^ (1 / p)` cubes. No measurability of the functions is needed. -/
theorem exists_finset_shattersCube_of_separated {mX : MeasurableSpace X} {μ : Measure X}
    [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 * ε) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ) :
    ∃ S : Finset (Finset (X × ℤ)), (∀ s ∈ S, ShattersCube (G : Set (X → ℝ)) ε s) ∧
      (#G : ℝ) ^ p⁻¹ ≤ #S := by
  have hp0 : p⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  refine exists_finset_shattersCube_of_split (w := fun n => (n : ℝ) ^ p⁻¹) hε
    (by simp [Real.zero_rpow hp0]) (by simp) fun H hH hcard => ?_
  obtain ⟨x, k, h⟩ := exists_split_of_separated hp hε hcard
    fun f hf g hg => hsep f (hH hf) g (hH hg)
  have hproper (P Q : (X → ℝ) → Prop) [DecidablePred P] [DecidablePred Q]
      (hPQ : ∀ f, P f → ¬ Q f) (hlt : (#H : ℝ) ^ p⁻¹ <
        (#(H.filter P) : ℝ) ^ p⁻¹ + (#(H.filter Q) : ℝ) ^ p⁻¹) : #(H.filter P) < #H := by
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

/-- The number of partial functions from a finite type to `K'` with domain of at most `d` points,
seen as sets of pairs. -/
private lemma card_le_sum_choose_mul_pow [Fintype X] {κ : Type*} {S : Finset (Finset (X × κ))}
    {K : Finset κ} {d : ℕ} (hinj : ∀ s ∈ S, Set.InjOn Prod.fst (s : Set (X × κ)))
    (hK : ∀ s ∈ S, ∀ q ∈ s, q.2 ∈ K) (hd : ∀ s ∈ S, #s ≤ d) :
    #S ≤ ∑ j ∈ range (d + 1), (Fintype.card X).choose j * #K ^ j := by
  classical
  let graph (I : Finset X) (φ : ∀ x ∈ I, κ) : Finset (X × κ) :=
    I.attach.image fun x => (x.val, φ x.val x.property)
  have hsub : S ⊆ (range (d + 1)).biUnion fun j =>
      (univ.powersetCard j).biUnion fun I => (I.pi fun _ => K).image (graph I) := by
    intro s hs
    have hex (x) (hx : x ∈ s.image Prod.fst) : ∃ q ∈ s, q.1 = x := mem_image.1 hx
    refine mem_biUnion.2 ⟨#s, mem_range.2 (Nat.lt_succ_of_le (hd s hs)), mem_biUnion.2
      ⟨s.image Prod.fst, mem_powersetCard.2 ⟨subset_univ _, card_image_of_injOn (hinj s hs)⟩,
        mem_image.2 ⟨fun x hx => (hex x hx).choose.2, mem_pi.2 fun x hx => ?_, ?_⟩⟩⟩
    · exact hK s hs _ (hex x hx).choose_spec.1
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
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  refine card_biUnion_le.trans ?_
  have hI (I) (hI : I ∈ univ.powersetCard j) : #((I.pi fun _ => K).image (graph I)) ≤ #K ^ j := by
    refine card_image_le.trans_eq ?_
    rw [card_pi, prod_const, (mem_powersetCard.1 hI).2]
  refine (sum_le_sum hI).trans_eq ?_
  rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- **The Sauer–Shelah analogue** ([van Handel], Corollary 7.33): let `X` be finite, let the
functions of `G` take values in `[-1, 1]` and be `17 ε`-separated in `L^p(μ)`, `p ≥ 2`, and let
every `ε`-shattered set have at most `d` points. Then
`#G ^ (1 / p) ≤ ∑ j ≤ d, (#X choose j) (2 / ε) ^ j`. -/
theorem card_rpow_le_sum_choose_of_separated [Fintype X] {mX : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p : ℝ} {d : ℕ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 * ε) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) ε I → #I ≤ d) :
    (#G : ℝ) ^ p⁻¹ ≤ ∑ j ∈ range (d + 1), ((Fintype.card X).choose j : ℝ) * (2 / ε) ^ j := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_shattersCube_of_separated hp hε hsep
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
`d ≤ #X`, a separated class as above has `#G ^ (1 / p) ≤ (2 e #X / (ε d)) ^ d`. -/
theorem card_rpow_le_exp_pow_of_separated [Fintype X] {mX : MeasurableSpace X}
    {μ : Measure X} [IsProbabilityMeasure μ] {G : Finset (X → ℝ)} {p : ℝ} {d : ℕ} (hp : 2 ≤ p)
    (hε : 0 < ε) (hε2 : ε ≤ 2) (hdX : d ≤ Fintype.card X) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ 1)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g →
      ENNReal.ofReal ((17 * ε) ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x - g x| ^ p) ∂μ)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) ε I → #I ≤ d) :
    (#G : ℝ) ^ p⁻¹ ≤ (2 * Real.exp 1 * Fintype.card X / (ε * d)) ^ d := by
  have h2 : (1 : ℝ) ≤ 2 / ε := (one_le_div hε).2 hε2
  refine (card_rpow_le_sum_choose_of_separated hp hε hbound hsep hd).trans ?_
  have hsum : ∑ j ∈ range (d + 1), ((Fintype.card X).choose j : ℝ) * (2 / ε) ^ j ≤
      (∑ j ∈ range (d + 1), ((Fintype.card X).choose j : ℝ)) * (2 / ε) ^ d := by
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h2 (Nat.le_of_lt_succ (mem_range.1 hj))) (Nat.cast_nonneg _)
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_right (Real.sum_choose_le_exp_pow hdX) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  ring

end FunctionClass
