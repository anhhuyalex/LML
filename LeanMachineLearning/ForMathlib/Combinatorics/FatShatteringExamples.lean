/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The combinatorial dimension of some classes of functions

The combinatorial dimension of a class of functions at scale `ε` is the largest size of a set which
the class `ε`-shatters. For a linear space of functions of finite dimension `d` it is `d` at every
scale. For the functions of total variation at most `V` on an infinite linear order it is
`1 + ⌊V / ε⌋`: a finite set of `n` points is `ε`-shattered if and only if `(n - 1) ε ≤ V`.
The functions with Lipschitz constant `L` on a metric space shatter the sets whose points have
distances at least `ε / L`, so their combinatorial dimension is a packing number of the space.

A convex class shatters a set `I` if and only if its restrictions to `I` contain a cube of side `ε`.

## Main results

* `Submodule.exists_finset_card_eq_finrank_forall_exists_eq`: interpolation. A space of functions of
  dimension `d` takes arbitrary values on some set of `d` points.
* `Convex.exists_forall_eq_of_forall_subset`, `FunctionClass.shatters_iff_of_convex`,
  `FunctionClass.shatters_iff_of_convex_of_neg`: shattering by convex classes.
* `FunctionClass.Shatters.card_le_finrank`, `FunctionClass.exists_finset_shatters_submodule`: the
  combinatorial dimension of a linear space of functions.
* `FunctionClass.shatters_eVariationOn_le_iff`: the sets shattered by the functions of total
  variation at most `V`.
* `FunctionClass.shatters_lipschitzWith_iff`, `FunctionClass.shatters_lipschitzWith_Icc_iff`: the
  sets shattered by Lipschitz functions; `FunctionClass.exists_shatters_lipschitzWith_Icc_iff`:
  their sizes on an interval; `FunctionClass.shatters_lipschitzWith_eq_zero_of_le_mul_dist`: the
  Lipschitz functions which vanish at a point.
* `FunctionClass.shatters_indicator_singleton_iff`: the indicators of points shatter only sets with
  at most one point; `FunctionClass.card_le_card_of_forall_exists_sum_sq_indicator_singleton_le`:
  but their covering numbers are not bounded.
* `FunctionClass.shatters_convexHull_indicator_singleton_iff`: the convex hull of the indicators of
  points shatters the sets of at most `1 / ε` points.

## References

* R. van Handel, *Probability in High Dimension*, Examples 7.28, 7.29, 7.41 and 7.42,
  and Problem 7.13(a), (b), (c).
-/

public section

open Finset Module
open scoped ENNReal NNReal

/-- **Interpolation in a finite-dimensional space of functions**: a space `V` of functions on `X` of
dimension `d` takes arbitrary values on some set of `d` points of `X`. -/
theorem Submodule.exists_finset_card_eq_finrank_forall_exists_eq {K X : Type*} [Field K]
    (V : Submodule K (X → K)) [FiniteDimensional K V] :
    ∃ I : Finset X, I.card = finrank K V ∧ ∀ y : X → K, ∃ f ∈ V, ∀ x ∈ I, f x = y x := by
  let b := finBasis K V
  let v : X → Fin (finrank K V) → K := flip fun i ↦ (b i : X → K)
  have hv : span K (Set.range v) = ⊤ := span_flip_eq_top_iff_linearIndependent.2
    (b.linearIndependent.map' V.subtype V.ker_subtype)
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K v
  rw [hv] at hspan
  let B := Basis.mk hli hspan.ge
  have := FiniteDimensional.fintypeBasisIndex B
  refine ⟨univ.map ⟨a, ha⟩, ?_, fun y ↦ ?_⟩
  · rw [card_map, card_univ, ← finrank_eq_card_basis B, finrank_fin_fun]
  let L := B.constr K (y ∘ a)
  refine ⟨∑ i, L (fun j ↦ if i = j then 1 else 0) • (b i : X → K),
    V.sum_mem fun i _ ↦ V.smul_mem _ (b i).property, ?_⟩
  intro x hx
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [Function.Embedding.coeFn_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h : L (v (a k)) = y (a k) := by
    have := B.constr_basis K (y ∘ a) k
    rwa [Basis.mk_apply] at this
  rw [← h, L.pi_apply_eq_sum_univ]
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **A convex set which meets all the corners of a cube contains the cube.** Let a convex class of
functions contain, for every subset `J` of a finite set `I`, a function which is at most `l` on `J`
and at least `u` on `I \ J`. Then it takes on `I` all the values between `l` and `u`. The
coordinates are adjusted one at a time, by a convex combination of two functions. -/
theorem Convex.exists_forall_eq_of_forall_subset {𝕜 X : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {F : Set (X → 𝕜)} (hF : Convex 𝕜 F) {I : Finset X} {l u : X → 𝕜}
    (h : ∀ J ⊆ I, ∃ f ∈ F, (∀ x ∈ J, f x ≤ l x) ∧ ∀ x ∈ I, x ∉ J → u x ≤ f x) {p : X → 𝕜}
    (hp : ∀ x ∈ I, p x ∈ Set.Icc (l x) (u x)) : ∃ f ∈ F, ∀ x ∈ I, f x = p x := by
  classical
  suffices H : ∀ K ⊆ I, ∀ J ⊆ I, ∃ f ∈ F, (∀ x ∈ K, f x = p x) ∧
      ∀ x ∈ I, x ∉ K → (x ∈ J → f x ≤ l x) ∧ (x ∉ J → u x ≤ f x) by
    obtain ⟨f, hf, hfp, -⟩ := H I Subset.rfl ∅ (empty_subset I)
    exact ⟨f, hf, hfp⟩
  intro K
  induction K using Finset.induction_on with
  | empty =>
    intro _ J hJ
    obtain ⟨f, hf, h1, h2⟩ := h J hJ
    exact ⟨f, hf, by simp, fun x hx _ ↦ ⟨h1 x, h2 x hx⟩⟩
  | insert a K ha ih =>
    intro hK J hJ
    have haI := hK (mem_insert_self a K)
    have hKI := (subset_insert a K).trans hK
    obtain ⟨f, hf, hfp, hf'⟩ := ih hKI (insert a J) (insert_subset haI hJ)
    obtain ⟨g, hg, hgp, hg'⟩ := ih hKI (J.erase a) ((erase_subset a J).trans hJ)
    have hfa := ((hf' a haI ha).1 (mem_insert_self a J)).trans (hp a haI).1
    have hga := (hp a haI).2.trans ((hg' a haI ha).2 (notMem_erase a J))
    obtain ⟨s, t, hs, ht, hst, he⟩ := (segment_eq_Icc (hfa.trans hga)).ge ⟨hfa, hga⟩
    refine ⟨s • f + t • g, hF hf hg hs ht hst, fun x hx ↦ ?_, fun x hx hxK ↦ ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact he
      · simp [hfp x hx, hgp x hx, ← add_mul, hst]
    · rw [mem_insert, not_or] at hxK
      have hc (c : 𝕜) : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨fun hxJ ↦ ?_, fun hxJ ↦ ?_⟩
      · rw [hc (l x)]
        gcongr
        · exact (hf' x hx hxK.2).1 (mem_insert_of_mem hxJ)
        · exact (hg' x hx hxK.2).1 (mem_erase.2 ⟨hxK.1, hxJ⟩)
      · rw [hc (u x)]
        gcongr
        · exact (hf' x hx hxK.2).2 (by simp [hxK.1, hxJ])
        · exact (hg' x hx hxK.2).2 fun h ↦ hxJ (mem_of_mem_erase h)

namespace FunctionClass

variable {X : Type*} {ε : ℝ} {I : Finset X}

/-- **Shattering by a convex class** (van Handel, Problem 7.13(a)): a convex class shatters `I` at
the level `h` if and only if its restrictions to `I` contain the cube with the corners `h` and
`h + ε`. -/
theorem shatters_iff_of_convex {F : Set (X → ℝ)} (hF : Convex ℝ F) (hε : 0 ≤ ε) :
    Shatters F ε I ↔ ∃ h : X → ℝ, ∀ p : X → ℝ, (∀ x ∈ I, p x ∈ Set.Icc (h x) (h x + ε)) →
      ∃ f ∈ F, ∀ x ∈ I, f x = p x := by
  classical
  refine shatters_iff.trans (exists_congr fun h ↦ ⟨fun hh p hp ↦
    hF.exists_forall_eq_of_forall_subset hh hp, fun hh J hJ ↦ ?_⟩)
  obtain ⟨f, hf, hfp⟩ := hh (fun x ↦ if x ∈ J then h x else h x + ε) fun x _ ↦ by
    split_ifs <;> simp [hε]
  exact ⟨f, hf, fun x hx ↦ by simp [hfp x (hJ hx), hx], fun x hx hxJ ↦ by simp [hfp x hx, hxJ]⟩

/-- **Shattering by a symmetric convex class** (van Handel, Problem 7.13(b)): it shatters `I` if and
only if its restrictions to `I` contain the centred cube of side `ε`. -/
theorem shatters_iff_of_convex_of_neg {F : Set (X → ℝ)} (hF : Convex ℝ F)
    (hneg : ∀ f ∈ F, -f ∈ F) (hε : 0 ≤ ε) :
    Shatters F ε I ↔ ∀ p : X → ℝ, (∀ x ∈ I, |p x| ≤ ε / 2) → ∃ f ∈ F, ∀ x ∈ I, f x = p x := by
  rw [shatters_iff_of_convex hF hε]
  refine ⟨fun ⟨h, hh⟩ p hp ↦ ?_, fun hh ↦ ⟨fun _ ↦ -(ε / 2), fun p hp ↦ hh p fun x hx ↦ ?_⟩⟩
  · obtain ⟨f, hf, hfp⟩ := hh (fun x ↦ h x + ε / 2 + p x) fun x hx ↦ by
      constructor <;> linarith [abs_le.1 (hp x hx)]
    obtain ⟨g, hg, hgp⟩ := hh (fun x ↦ h x + ε / 2 - p x) fun x hx ↦ by
      constructor <;> linarith [abs_le.1 (hp x hx)]
    refine ⟨_, hF hf (hneg g hg) one_half_pos.le one_half_pos.le (add_halves 1), fun x hx ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hfp x hx, hgp x hx]
    ring
  · have := hp x hx
    exact abs_le.2 ⟨this.1, by linarith [this.2]⟩

/-- A set which is `ε`-shattered by a linear space of functions, `ε > 0`, has at most as many points
as the dimension of the space. -/
theorem Shatters.card_le_finrank {V : Submodule ℝ (X → ℝ)} [FiniteDimensional ℝ V]
    (hI : Shatters (V : Set (X → ℝ)) ε I) (hε : 0 < ε) : I.card ≤ finrank ℝ V := by
  classical
  obtain ⟨h, hh⟩ := (shatters_iff_of_convex V.convex hε.le).1 hI
  let ρ : V →ₗ[ℝ] I → ℝ := (LinearMap.funLeft ℝ ℝ (Subtype.val : I → X)).comp V.subtype
  have hρ : LinearMap.range ρ = ⊤ := by
    rw [← top_le_iff, ← (Pi.basisFun ℝ I).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨f, hf, hfp⟩ := hh h fun x _ ↦ by simp [hε.le]
    obtain ⟨g, hg, hgp⟩ := hh (fun x ↦ h x + if x = i then ε else 0) fun x _ ↦ by
      split_ifs <;> simp [hε.le]
    refine ⟨ε⁻¹ • ⟨g - f, V.sub_mem hg hf⟩, funext fun j ↦ ?_⟩
    simp [ρ, LinearMap.funLeft_apply, hfp j j.property, hgp j j.property, Pi.single_apply,
      hε.ne']
  have h1 := LinearMap.finrank_range_le ρ
  rwa [hρ, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe] at h1

/-- A linear space of functions of dimension `d` shatters some set of `d` points, at every scale. -/
theorem exists_finset_shatters_submodule (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] :
    ∃ I : Finset X, I.card = finrank ℝ V ∧ ∀ ε, Shatters (V : Set (X → ℝ)) ε I := by
  classical
  obtain ⟨I, hI, hV⟩ := V.exists_finset_card_eq_finrank_forall_exists_eq
  refine ⟨I, hI, fun ε ↦ shatters_iff.2 ⟨0, fun J hJ ↦ ?_⟩⟩
  obtain ⟨f, hf, hfI⟩ := hV fun x ↦ if x ∈ J then 0 else ε
  exact ⟨f, hf, fun x hx ↦ by simp [hfI x (hJ hx), hx], fun x hx hxJ ↦ by simp [hfI x hx, hxJ]⟩

variable [LinearOrder X] {V : ℝ≥0}

/-- If the functions of total variation at most `V` shatter `n` points, then `(n - 1) ε ≤ V`: two
functions which are alternately low and high at consecutive points vary by at least `2 (n - 1) ε`
together. -/
private theorem card_sub_one_mul_le_of_shatters
    (hI : Shatters {f : X → ℝ | eVariationOn f Set.univ ≤ V} ε I) (hne : I.Nonempty) :
    (I.card - 1 : ℝ) * ε ≤ V := by
  obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, (Nat.succ_pred_eq_of_pos hne.card_pos).symm⟩
  let e := I.orderEmbOfFin hn
  let u (i : ℕ) : X := e ⟨min i n, by lia⟩
  have hu : Monotone u := fun i j hij ↦ e.monotone (Fin.mk_le_mk.2 (min_le_min_right n hij))
  have huI (i : ℕ) : u i ∈ I := I.orderEmbOfFin_mem hn _
  have hinj {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : u i = u j) : i = j := by
    have := Fin.mk.inj_iff.1 (e.injective h)
    lia
  obtain ⟨h, hh⟩ := shatters_iff.1 hI
  let J := ((range (n + 1)).filter Even).image u
  have hJ : J ⊆ I := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact huI i
  have hmem {i : ℕ} (hi : i ≤ n) : u i ∈ J ↔ Even i := by
    refine ⟨fun hx ↦ ?_, fun he ↦ mem_image_of_mem u (mem_filter.2 ⟨mem_range.2 (by lia), he⟩)⟩
    obtain ⟨j, hj, hji⟩ := mem_image.1 hx
    rw [mem_filter, mem_range] at hj
    exact hinj (by lia) hi hji ▸ hj.2
  obtain ⟨f, hf, hf1, hf2⟩ := hh J hJ
  obtain ⟨g, hg, hg1, hg2⟩ := hh (I \ J) sdiff_subset
  have hvar {f : X → ℝ} (hf : eVariationOn f Set.univ ≤ V) :
      ∑ i ∈ range n, |f (u (i + 1)) - f (u i)| ≤ V := by
    have h1 := (eVariationOn.sum_le (n := n) hu fun i ↦ Set.mem_univ (u i)).trans hf
    simp_rw [edist_dist, Real.dist_eq] at h1
    rwa [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
      ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at h1
  have hstep (i : ℕ) (hi : i ∈ range n) :
      2 * ε ≤ |f (u (i + 1)) - f (u i)| + |g (u (i + 1)) - g (u i)| := by
    rw [mem_range] at hi
    have hlow {j : ℕ} (hj : j ≤ n) (he : Even j) :
        f (u j) ≤ h (u j) ∧ h (u j) + ε ≤ g (u j) :=
      ⟨hf1 _ ((hmem hj).2 he), hg2 _ (huI j) fun h ↦ (mem_sdiff.1 h).2 ((hmem hj).2 he)⟩
    have hhigh {j : ℕ} (hj : j ≤ n) (he : ¬ Even j) :
        h (u j) + ε ≤ f (u j) ∧ g (u j) ≤ h (u j) :=
      ⟨hf2 _ (huI j) fun h ↦ he ((hmem hj).1 h),
        hg1 _ (mem_sdiff.2 ⟨huI j, fun h ↦ he ((hmem hj).1 h)⟩)⟩
    by_cases he : Even i
    · have h1 := hlow hi.le he
      have h2 := hhigh hi (by simpa [Nat.even_add_one] using he)
      linarith [le_abs_self (f (u (i + 1)) - f (u i)), neg_abs_le (g (u (i + 1)) - g (u i))]
    · have h1 := hhigh hi.le he
      have h2 := hlow hi (by simpa [Nat.even_add_one] using he)
      linarith [neg_abs_le (f (u (i + 1)) - f (u i)), le_abs_self (g (u (i + 1)) - g (u i))]
  have hsum := card_nsmul_le_sum _ _ _ hstep
  rw [card_range, nsmul_eq_mul, sum_add_distrib] at hsum
  rw [hn]
  push_cast
  linarith [hvar hf, hvar hg]

/-- If `(n - 1) ε ≤ V`, the functions of total variation at most `V` shatter every set of `n`
points, by step functions which are constant between consecutive points. -/
private theorem shatters_eVariationOn_le (hε : 0 ≤ ε) (hne : I.Nonempty)
    (hV : (I.card - 1 : ℝ) * ε ≤ V) :
    Shatters {f : X → ℝ | eVariationOn f Set.univ ≤ V} ε I := by
  obtain ⟨n, hn⟩ : ∃ n, I.card = n + 1 := ⟨I.card - 1, (Nat.succ_pred_eq_of_pos hne.card_pos).symm⟩
  let e := I.orderEmbOfFin hn
  -- the index of the last point of `I` which is at most `x`
  let φ (x : X) : ℕ := (univ.filter fun i ↦ e i ≤ x).sup fun i ↦ (i : ℕ)
  have hφ : Monotone φ := fun x y hxy ↦
    sup_mono fun i hi ↦ mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2.trans hxy⟩
  have hφn (x : X) : φ x ≤ n := Finset.sup_le fun i _ ↦ by lia
  have hφe (i : Fin (n + 1)) : φ (e i) = i := le_antisymm
    (Finset.sup_le fun j hj ↦ e.le_iff_le.1 (mem_filter.1 hj).2)
    (le_sup (f := fun i : Fin (n + 1) ↦ (i : ℕ)) (mem_filter.2 ⟨mem_univ i, le_rfl⟩))
  refine shatters_iff.2 ⟨0, fun J hJ ↦ ?_⟩
  let ψ (k : ℕ) : ℝ := if ∃ i : Fin (n + 1), (i : ℕ) = k ∧ e i ∈ J then 0 else ε
  have hψ (i : Fin (n + 1)) : ψ (φ (e i)) = if e i ∈ J then 0 else ε := by
    simp only [ψ, hφe, Fin.val_inj, exists_eq_left]
  have hd (k : ℕ) : edist (ψ k) (ψ (k + 1)) ≤ ENNReal.ofReal ε := by
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ψ]
    split_ifs <;> simp [hε, abs_of_nonneg hε]
  have hI (x) (hx : x ∈ I) : ∃ i, e i = x := by
    rwa [← mem_coe, ← I.range_orderEmbOfFin hn] at hx
  refine ⟨ψ ∘ φ, ?_, fun x hx ↦ ?_, fun x hx hxJ ↦ ?_⟩
  · calc eVariationOn (ψ ∘ φ) Set.univ
      _ ≤ eVariationOn ψ (id '' Set.Iic n) := eVariationOn.comp_le_of_monotoneOn ψ φ
        (hφ.monotoneOn _) fun x _ ↦ by simpa using hφn x
      _ ≤ ∑ _i ∈ range n, ENNReal.ofReal ε := by
        rw [eVariationOn.image_range_of_monotone ψ monotone_id]
        exact sum_le_sum fun k _ ↦ hd k
      _ ≤ V := by
        rw [sum_const, card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [hn] at hV
        simpa using hV
  · obtain ⟨i, rfl⟩ := hI x (hJ hx)
    simp [hψ, hx]
  · obtain ⟨i, rfl⟩ := hI x hx
    simp [hψ, hxJ]

/-- **The combinatorial dimension of the functions of bounded variation** (van Handel, Example
7.29): on a linear order, the functions of total variation at most `V` `ε`-shatter a set of `n`
points if and only if `(n - 1) ε ≤ V`. So the largest size of a shattered set is `1 + ⌊V / ε⌋`, if
there are that many points. -/
theorem shatters_eVariationOn_le_iff (hε : 0 ≤ ε) :
    Shatters {f : X → ℝ | eVariationOn f Set.univ ≤ V} ε I ↔ (I.card - 1 : ℝ) * ε ≤ V := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · refine iff_of_true (shatters_iff.2 ⟨0, fun J hJ ↦ ⟨0, ?_, ?_⟩⟩) ?_
    · rw [Set.mem_ofPred_eq, eVariationOn.constant_on (Set.subsingleton_of_subset_singleton (a := 0)
        (by simp))]
      exact zero_le
    · simp
    · simpa using (neg_nonpos.2 hε).trans V.coe_nonneg
  · exact ⟨fun h ↦ card_sub_one_mul_le_of_shatters h hne, shatters_eVariationOn_le hε hne⟩

section Lipschitz

variable {X : Type*} [PseudoMetricSpace X] {I : Finset X} {L : ℝ≥0}

/-- The points of a set which is `ε`-shattered by `L`-Lipschitz functions have distances at least
`ε / L`. -/
theorem Shatters.le_mul_dist_of_lipschitzWith (hI : Shatters {f : X → ℝ | LipschitzWith L f} ε I)
    {x y : X} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) : ε ≤ L * dist x y := by
  obtain ⟨h, hh⟩ := shatters_iff.1 hI
  obtain ⟨f, hf, hf1, hf2⟩ := hh {x} (singleton_subset_iff.2 hx)
  obtain ⟨g, hg, hg1, hg2⟩ := hh {y} (singleton_subset_iff.2 hy)
  have h1 := hf1 x (mem_singleton_self x)
  have h2 := hf2 y hy (by simpa using hxy.symm)
  have h3 := hg1 y (mem_singleton_self y)
  have h4 := hg2 x hx (by simpa using hxy)
  have h5 := (abs_le.1 ((Real.dist_eq _ _).symm.trans_le (hf.dist_le_mul x y))).1
  have h6 := (abs_le.1 ((Real.dist_eq _ _).symm.trans_le (hg.dist_le_mul x y))).2
  linarith

/-- Points with distances at least `ε / L` are `ε`-shattered by the `L`-Lipschitz functions with
values in `[0, ε]`: take the truncated distance from a set. -/
theorem shatters_lipschitzWith_of_le_mul_dist (hε : 0 ≤ ε)
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ε ≤ L * dist x y) :
    Shatters {f : X → ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 ε} ε I := by
  refine shatters_iff.2 ⟨0, fun J hJ ↦ ?_⟩
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ε, ⟨LipschitzWith.const' ε, fun _ ↦ by simp [hε]⟩, by simp, by simp⟩
  refine ⟨fun x ↦ min (L * Metric.infDist x J) ε, ⟨?_, fun x ↦ ⟨?_, min_le_right _ _⟩⟩,
    fun x hx ↦ ?_, fun x hx hxJ ↦ ?_⟩
  · refine LipschitzWith.min_const (LipschitzWith.of_dist_le_mul fun x y ↦ ?_) ε
    simp only [Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
    gcongr
    simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt (J : Set X)).dist_le_mul x y
  · exact le_min (mul_nonneg L.coe_nonneg Metric.infDist_nonneg) hε
  · simp [Metric.infDist_zero_of_mem (mem_coe.2 hx), hε]
  · obtain ⟨y, hy, hxy⟩ := J.finite_toSet.isCompact.exists_infDist_eq_dist hne.to_set x
    have := hI x hx y (hJ hy) fun h ↦ hxJ (h ▸ hy)
    simp [hxy, this]

/-- The Lipschitz functions which vanish at a given point `x₀` shatter a set whose points have
distances at least `ε / L` from each other and from `x₀`. -/
theorem shatters_lipschitzWith_eq_zero_of_le_mul_dist (hε : 0 ≤ ε) {x₀ : X}
    (hI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ε ≤ L * dist x y) (hx₀ : ∀ x ∈ I, ε ≤ L * dist x x₀) :
    Shatters {f : X → ℝ | LipschitzWith L f ∧ f x₀ = 0 ∧ ∀ x, f x ∈ Set.Icc 0 ε} ε I := by
  classical
  obtain ⟨h, hh⟩ := shatters_iff.1 (shatters_lipschitzWith_of_le_mul_dist (I := insert x₀ I) hε
    fun x hx y hy hxy ↦ by
      rcases mem_insert.1 hx with rfl | hxI <;> rcases mem_insert.1 hy with rfl | hyI
      · exact absurd rfl hxy
      · exact dist_comm y x ▸ hx₀ y hyI
      · exact hx₀ x hxI
      · exact hI x hxI y hyI hxy)
  -- the level at `x₀` is at most zero
  have h0 : h x₀ ≤ 0 := by
    obtain ⟨f, hf, -, hf2⟩ := hh ∅ (empty_subset _)
    linarith [hf2 x₀ (mem_insert_self _ _) (notMem_empty _), (hf.2 x₀).2]
  refine shatters_iff.2 ⟨h, fun J hJ ↦ ?_⟩
  obtain ⟨f, hf, hf1, hf2⟩ := hh (insert x₀ J) (insert_subset_insert _ hJ)
  have hf0 : f x₀ = 0 := le_antisymm ((hf1 x₀ (mem_insert_self _ _)).trans h0) (hf.2 x₀).1
  refine ⟨f, ⟨hf.1, hf0, hf.2⟩, fun x hx ↦ hf1 x (mem_insert_of_mem hx), fun x hx hxJ ↦ ?_⟩
  by_cases hxx : x = x₀
  · subst hxx
    have := hx₀ x hx
    rw [dist_self, mul_zero] at this
    linarith
  · exact hf2 x (mem_insert_of_mem hx) (by simp [hxx, hxJ])

/-- **The sets shattered by Lipschitz functions**: the `L`-Lipschitz functions on a metric space
`ε`-shatter a finite set if and only if its points have distances at least `ε / L`. -/
theorem shatters_lipschitzWith_iff (hε : 0 ≤ ε) :
    Shatters {f : X → ℝ | LipschitzWith L f} ε I ↔ ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ε ≤ L * dist x y :=
  ⟨fun h _ hx _ hy ↦ h.le_mul_dist_of_lipschitzWith hx hy, fun h ↦
    (shatters_lipschitzWith_of_le_mul_dist hε h).mono fun _ hf ↦ hf.1⟩

/-- The `L`-Lipschitz functions with values in `[0, M]`, `ε ≤ M`, shatter the same sets as all the
`L`-Lipschitz functions. -/
theorem shatters_lipschitzWith_Icc_iff {M : ℝ} (hε : 0 ≤ ε) (hM : ε ≤ M) :
    Shatters {f : X → ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} ε I ↔
      ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ε ≤ L * dist x y :=
  ⟨fun h ↦ (shatters_lipschitzWith_iff hε).1 (h.mono fun _ hf ↦ hf.1), fun h ↦
    (shatters_lipschitzWith_of_le_mul_dist hε h).mono fun _ hf ↦
      ⟨hf.1, fun x ↦ Set.Icc_subset_Icc_right hM (hf.2 x)⟩⟩

/-- **The combinatorial dimension of the Lipschitz functions on an interval** (van Handel, Example
7.42): the `L`-Lipschitz functions from `[a, b]` to `[0, M]` `ε`-shatter some set of `n + 1` points,
`0 < ε ≤ M`, if and only if `n ε ≤ L (b - a)`. So the largest size is `1 + ⌊L (b - a) / ε⌋`. -/
theorem exists_shatters_lipschitzWith_Icc_iff {a b M : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hM : ε ≤ M)
    {n : ℕ} :
    (∃ I : Finset (Set.Icc a b), I.card = n + 1 ∧
      Shatters {f : Set.Icc a b → ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} ε I) ↔
      n * ε ≤ L * (b - a) := by
  refine ⟨fun ⟨I, hn, hI⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hV : Shatters {f : Set.Icc a b → ℝ | eVariationOn f Set.univ ≤
        (L * (b - a).toNNReal : ℝ≥0)} ε I := by
      refine hI.mono fun f hf ↦ ((hf.1.lipschitzOnWith (s := Set.univ)).comp_eVariationOn_le
        (Set.mapsTo_univ id _)).trans ?_
      have hvar : eVariationOn (id : Set.Icc a b → Set.Icc a b) Set.univ ≤
          ENNReal.ofReal (b - a) := by
        have h := ((Subtype.val_monotone _).monotoneOn Set.univ).eVariationOn_eq
          (Set.mem_univ (⟨a, Set.left_mem_Icc.2 hab⟩ : Set.Icc a b))
          (Set.mem_univ ⟨b, Set.right_mem_Icc.2 hab⟩)
        refine le_trans (eVariationOn.mono _ ?_) h.le
        exact fun x _ ↦ ⟨Set.mem_univ x, x.property⟩
      exact (mul_le_mul_right hvar _).trans_eq (ENNReal.coe_mul _ _).symm
    simpa [hn, hab] using (shatters_eVariationOn_le_iff hε.le).1 hV
  · let u (i : Fin (n + 1)) : ℝ := a + i * ((b - a) / n)
    have hdist (i j : Fin (n + 1)) (hij : i ≠ j) : ε ≤ L * |u i - u j| := by
      have hn : (0 : ℝ) < n := by
        have : 0 < n := by
          have := Fin.val_ne_of_ne hij
          lia
        exact_mod_cast this
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
        have := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_ne_of_ne hij) :
          ((i : ℕ) : ℤ) ≠ (j : ℕ)))
        exact_mod_cast this
      calc ε ≤ L * (1 * ((b - a) / n)) := by
            rw [one_mul, ← mul_div_assoc, le_div_iff₀ hn]
            linarith
        _ ≤ L * |u i - u j| := by
            rw [show u i - u j = (((i : ℕ) : ℝ) - (j : ℕ)) * ((b - a) / n) by ring, abs_mul,
              abs_of_nonneg (div_nonneg (sub_nonneg.2 hab) hn.le)]
            gcongr
    have hu (i : Fin (n + 1)) : u i ∈ Set.Icc a b := by
      have h0 : 0 ≤ b - a := sub_nonneg.2 hab
      have h1 : (i : ℝ) * ((b - a) / n) ≤ b - a := by
        rw [← mul_div_assoc]
        refine div_le_of_le_mul₀ n.cast_nonneg h0 ?_
        rw [mul_comm]
        gcongr
        exact_mod_cast Nat.lt_succ_iff.1 i.isLt
      exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
    let e : Fin (n + 1) ↪ Set.Icc a b := ⟨fun i ↦ ⟨u i, hu i⟩, fun i j hij ↦ by
      by_contra hne
      have := hdist i j hne
      rw [Subtype.mk.inj hij, sub_self, abs_zero, mul_zero] at this
      exact this.not_gt hε⟩
    refine ⟨univ.map e, by simp, (shatters_lipschitzWith_Icc_iff hε.le hM).2 ?_⟩
    simp only [mem_map, mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hdist i j fun h ↦ hij (h ▸ rfl)

end Lipschitz

/-- **The indicators of points** (van Handel, Example 7.41): at every scale `0 < ε ≤ 1` they shatter
exactly the sets with at most one point, if there are at least two points. -/
theorem shatters_indicator_singleton_iff {X : Type*} [Nontrivial X] {I : Finset X} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    Shatters (Set.range fun i : X ↦ ({i} : Set X).indicator (1 : X → ℝ)) ε I ↔ I.card ≤ 1 := by
  refine ⟨fun h ↦ card_le_one.2 fun x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · have h' : Shatters ((fun s ↦ s.indicator (1 : X → ℝ)) '' Set.range fun i : X ↦ ({i} : Set X))
        ε I := by rwa [← Set.range_comp]
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h'.exists_mem_iff_of_indicator hε I Subset.rfl
    exact ((hi x hx).2 hx).trans ((hi y hy).2 hy).symm
  · obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.1 h
    obtain ⟨y, hy⟩ := exists_ne x
    refine shatters_iff.2 ⟨0, fun J hJ ↦ ?_⟩
    by_cases hxJ : x ∈ J
    · refine ⟨_, ⟨y, rfl⟩, fun z hz ↦ ?_, fun z hz hzJ ↦ ?_⟩
      · simp [mem_singleton.1 (hx (hJ hz)), hy.symm]
      · exact absurd (mem_singleton.1 (hx hz) ▸ hxJ) hzJ
    · refine ⟨_, ⟨x, rfl⟩, fun z hz ↦ ?_, fun z hz _ ↦ ?_⟩
      · exact absurd (mem_singleton.1 (hx (hJ hz)) ▸ hz) hxJ
      · simp [mem_singleton.1 (hx hz), hε1]

/-- **The convex hull of the indicators of points** (van Handel, Problem 7.13(c)) shatters at scale
`ε` exactly the sets of at most `1 / ε` points, while the indicators themselves shatter at most one
point. So the convex hull of a class of finite dimension can have infinite dimension as `ε → 0`. The
set must not be the whole space. -/
theorem shatters_convexHull_indicator_singleton_iff {X : Type*} {I : Finset X} {y : X} (hy : y ∉ I)
    (hε : 0 ≤ ε) :
    Shatters (convexHull ℝ (Set.range fun i : X ↦ ({i} : Set X).indicator (1 : X → ℝ))) ε I ↔
      I.card * ε ≤ 1 := by
  classical
  set F := Set.range fun i : X ↦ ({i} : Set X).indicator (1 : X → ℝ) with hF
  refine ⟨fun hI ↦ ?_, fun h ↦ shatters_iff.2 ⟨0, fun J _ ↦ ?_⟩⟩
  · have hsub : convexHull ℝ F ⊆ {f | (∀ x, 0 ≤ f x) ∧ ∑ x ∈ I, f x ≤ 1} := by
      refine convexHull_min ?_ fun f hf g hg a b ha hb hab ↦ ⟨fun x ↦ ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        refine ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_⟩
        simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, sum_ite_eq']
        split_ifs <;> simp
      · exact add_nonneg (mul_nonneg ha (hf.1 x)) (mul_nonneg hb (hg.1 x))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hf.2 ha, mul_le_mul_of_nonneg_left hg.2 hb, hab]
    obtain ⟨h, hh⟩ := shatters_iff.1 hI
    obtain ⟨f, hf, hfh, -⟩ := hh I Subset.rfl
    obtain ⟨g, hg, -, hgh⟩ := hh ∅ (empty_subset I)
    refine le_trans ?_ (hsub hg).2
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum I g ε fun x hx ↦ by
      linarith only [(hsub hf).1 x, hfh x hx, hgh x hx (notMem_empty x)]
  · -- weight `ε` at the points outside `J`, and the remaining weight at `y`
    set K := I \ J with hK
    have hyK : y ∉ K := fun h' ↦ hy (mem_sdiff.1 h').1
    have hKI : (#K : ℝ) * ε ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_le_card sdiff_subset) hε) h
    have hval (x : X) (hx : x ∈ I) : (∑ i ∈ insert y K, (if i = y then 1 - #K * ε else ε) •
        ({i} : Set X).indicator (1 : X → ℝ)) x = if x ∈ K then ε else 0 := by
      have hxy : x ≠ y := fun h' ↦ hy (h' ▸ hx)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_insert,
        hxy, false_or, ite_false]
    refine ⟨_, (convex_convexHull ℝ F).sum_mem (t := insert y K)
      (w := fun i ↦ if i = y then 1 - #K * ε else ε)
      (z := fun i ↦ ({i} : Set X).indicator (1 : X → ℝ)) (fun i _ ↦ ?_) ?_ fun i _ ↦
        subset_convexHull ℝ F ⟨i, rfl⟩, fun x hx ↦ ?_, fun x hx hxJ ↦ ?_⟩
    · split_ifs
      exacts [sub_nonneg.2 hKI, hε]
    · rw [sum_insert hyK, ite_eq_left rfl,
        sum_congr rfl fun i hi ↦ ite_eq_right fun h' : i = y ↦ hyK (h' ▸ hi)]
      rw [sum_const, nsmul_eq_mul, sub_add_cancel]
    · by_cases hxI : x ∈ I
      · rw [hval x hxI, ite_eq_right fun h' ↦ (mem_sdiff.1 h').2 hx]
        rfl
      · exact absurd (‹J ⊆ I› hx) hxI
    · rw [hval x hx, ite_eq_left (mem_sdiff.2 ⟨hx, hxJ⟩)]
      simp

/-- **The covering numbers of the indicators of points** (van Handel, Example 7.41): in the space
`L²` of the uniform probability on `s`, at least `|s|` functions are needed to approximate the
indicators of the points of `s` up to `ε`, if `2 ε² |s| < 1`. So the covering number at scale `ε` is
at least of order `ε⁻²`, though the combinatorial dimension is one. -/
theorem card_le_card_of_forall_exists_sum_sq_indicator_singleton_le {X : Type*} {s : Finset X}
    {T : Finset (X → ℝ)} (hε : 2 * ε ^ 2 * s.card < 1)
    (hT : ∀ i ∈ s, ∃ g ∈ T,
      (s.card : ℝ)⁻¹ * ∑ x ∈ s, (({i} : Set X).indicator 1 x - g x) ^ 2 ≤ ε ^ 2) :
    s.card ≤ T.card := by
  refine card_le_card_of_forall_subsingleton (fun i g ↦
    (s.card : ℝ)⁻¹ * ∑ x ∈ s, (({i} : Set X).indicator 1 x - g x) ^ 2 ≤ ε ^ 2) hT
    fun g _ i hi j hj ↦ ?_
  by_contra hij
  have hs : (0 : ℝ) < s.card := by exact_mod_cast card_pos.2 ⟨i, hi.1⟩
  have key {i j : X} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
      (h : (s.card : ℝ)⁻¹ * ∑ x ∈ s, (({i} : Set X).indicator 1 x - g x) ^ 2 ≤ ε ^ 2) :
      (1 - g i) ^ 2 + g j ^ 2 ≤ s.card * ε ^ 2 := by
    rw [inv_mul_le_iff₀ hs] at h
    refine le_trans ?_ h
    simpa [hij, hij.symm] using add_le_sum (f := fun x ↦ (({i} : Set X).indicator 1 x - g x) ^ 2)
      (fun x _ ↦ sq_nonneg _) hi hj hij
  have h1 := key hi.1 hj.1 hij hi.2
  have h2 := key hj.1 hi.1 (Ne.symm hij) hj.2
  nlinarith [sq_nonneg (1 - 2 * g i), sq_nonneg (1 - 2 * g j)]

end FunctionClass
