/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringExamples
public import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Algebra.Order.Floor.Abs

/-!
# The metric entropy of the Lipschitz functions

Let `F` be the class of the `L`-Lipschitz functions from a metric space `X` to `[0, M]`, with the
supremum distance. Suppose that `X` has a net of `n + 1` points, at scale `ε / (4 L)`, in which each
point but the first is close to an earlier one. Then `F` is covered by `(⌊2 M / ε⌋ + 1) 3 ^ n` balls
of radius `ε`: a function is determined up to `ε` by its value at the first point, rounded to a
multiple of `ε / 2`, and by the increments of the rounded values, which are `-1`, `0` or `1`.
Conversely, `F` contains `2 ^ m` functions with distances at least `ε`, if `X` has `m` points with
distances at least `ε / L`. For the unit interval both bounds are exponential in `1 / ε`.

## Main results

* `Metric.coveringNumber_le_card_of_forall_mem`: a set is covered by as many balls as there are
  values of a code which determines its points up to `ε`.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_le`: the bound for a net linked in a tree.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_Icc_le`: the bound for an interval.
* `BoundedContinuousFunction.coveringNumber_lipschitzWith_unitInterval_le_exp`: at most
  `exp (8 / ε)` balls for `[0, 1]`, `L = M = 1` and `ε < 1 / 2`;
  `BoundedContinuousFunction.externalCoveringNumber_lipschitzWith_eq_one`: one ball for `ε ≥ M / 2`.
* `BoundedContinuousFunction.two_pow_card_le_packingNumber_of_shatters`: a class which shatters `m`
  points has a packing of `2 ^ m` functions;
  `BoundedContinuousFunction.two_pow_card_le_packingNumber_lipschitzWith` and
  `BoundedContinuousFunction.two_pow_le_packingNumber_lipschitzWith_Icc`: the lower bounds for the
  Lipschitz functions.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 5.16 and Remark 5.17.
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

/-- **The metric entropy of the Lipschitz functions.** Let `p 0, …, p n` be points of `X` such that
`p (i + 1)` is at distance at most `ε / (4 L)` from an earlier point `p (q i)`, and every point of
`X` is at distance at most `ε / (4 L)` from some `p i`. Then the `L`-Lipschitz functions
`X → [0, M]` are covered by `(⌊2 M / ε⌋ + 1) 3 ^ n` balls of radius `ε`. -/
theorem coveringNumber_lipschitzWith_le (hε : 0 < ε) (p : ℕ → X) (q : ℕ → ℕ) {n : ℕ}
    (hq : ∀ i < n, q i ≤ i) (hp : ∀ i < n, 4 * L * dist (p (i + 1)) (p (q i)) ≤ ε)
    (hcover : ∀ x, ∃ i ≤ n, 4 * L * dist x (p i) ≤ ε) :
    coveringNumber ε {f : X →ᵇ ℝ | LipschitzWith L f ∧ ∀ x, f x ∈ Set.Icc 0 M} ≤
      ((⌊2 * M / ε⌋₊ + 1) * 3 ^ n : ℕ) := by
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
    (Icc 0 (⌊2 * M / ε⌋₊ : ℤ) ×ˢ Fintype.piFinset fun _ ↦ Icc (-1) 1)
    (fun f hf ↦ ?_) fun f hf g hg hfg ↦ ?_).trans_eq ?_
  · simp only [mem_product, mem_Icc, Fintype.mem_piFinset]
    refine ⟨⟨Int.floor_nonneg.2 (by have := (hf.2 (p 0)).1; positivity), ?_⟩, fun i ↦ ?_⟩
    · have h0 : 0 ≤ 2 * M / ε := by
        have := (hf.2 (p 0)).1.trans (hf.2 (p 0)).2
        positivity
      rw [Int.natCast_floor_eq_floor h0]
      refine Int.floor_le_floor ?_
      gcongr
      exact (hf.2 (p 0)).2
    · refine abs_le.1 (Int.abs_floor_sub_floor_le_one (le_trans ?_ one_half_lt_one.le))
      have h1 := hlip hf.1 (hp i i.isLt)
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
    have h1 := abs_le.1 (hlip hf.1 hx)
    have h2 := abs_le.1 (hlip hg.1 hx)
    have h3 : |2 * f (p i) / ε - 2 * g (p i) / ε| < 1 :=
      Int.abs_sub_lt_one_of_floor_eq_floor (hr i hi)
    rw [hscale, div_lt_one hε', ← lt_div_iff₀' two_pos, abs_lt] at h3
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · simp [card_product, Fintype.card_piFinset]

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
