/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LeanMachineLearning.ForMathlib.Analysis.MeanInequalities
public import LeanMachineLearning.Optimization.Renormalization.Network

/-!
# Number of affine pieces (Section 5.2, Lemmas 5.1 and 5.2)

This file contains the counting of affine pieces that the notes use to prove the depth separation
(Theorem 5.1).

## Main definitions

* `IsAffinePieceOn` : a function is affine on a set.
* `numAffinePieces f`, with notation `N_A(f)` : the minimum number of intervals in a partition of
  the line on each of which `f` is affine. It has values in `ℕ∞` and is `⊤` if there is no finite
  partition (Definition 5.1).

## Main results

* `numAffinePieces_le_iff` : `N_A(f) ≤ n` if and only if there is a monotone labelling of the line
  with the labels `0, …, n - 1` such that `f` is affine on the set of each label. All bounds below
  are proved with such labellings.
* Lemma 5.2, the combination rules: `numAffinePieces_add_le`, `numAffinePieces_linearComb_le`,
  `numAffinePieces_comp_le` and `numAffinePieces_composed_linear_le`.
* Lemma 5.1, the bounds for ReLU networks: `numAffinePieces_node_le` and
  `numAffinePieces_network_le`.
* `numAffinePieces_relu` and `numAffinePieces_deltaTentIter` : the numbers `2` and `2 ^ L + 2` of
  pieces of the ReLU and of `Δ^L`.
-/

@[expose] public section

open Finset NeuralNetwork
open scoped ENNReal

namespace Depth

/-! ### Affine pieces -/

/-- A function f : ℝ → ℝ is affine on a set S if there exist a, b : ℝ with
  f(x) = a · x + b for all x ∈ S. -/
def IsAffinePieceOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ a b : ℝ, ∀ x ∈ S, f x = a * x + b

lemma IsAffinePieceOn.mono {f : ℝ → ℝ} {S T : Set ℝ} (h : IsAffinePieceOn f T) (hST : S ⊆ T) :
    IsAffinePieceOn f S :=
  let ⟨a, b, h⟩ := h
  ⟨a, b, fun x hx => h x (hST hx)⟩

/-- On an affine piece, the value at a midpoint is the mean of the values at the end points. -/
lemma IsAffinePieceOn.apply_midpoint {f : ℝ → ℝ} {S : Set ℝ} (h : IsAffinePieceOn f S) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : (x + y) / 2 ∈ S) : f ((x + y) / 2) = (f x + f y) / 2 := by
  obtain ⟨a, b, h⟩ := h
  rw [h _ hx, h _ hy, h _ hxy]
  ring

/-- **Definition 5.1.** The number of affine pieces of `f`: the minimum number of intervals in a
finite partition of the line such that `f` is affine on each interval, and `⊤` if there is no such
partition. Every kind of interval is allowed, also rays and the whole line. -/
noncomputable def numAffinePieces (f : ℝ → ℝ) : ℕ∞ :=
  ⨅ (P : Finpartition (Set.univ : Set ℝ))
    (_ : ∀ S ∈ P.parts, S.OrdConnected ∧ IsAffinePieceOn f S), (#P.parts : ℕ∞)

/-- Notation `N_A(f)` for the number of affine pieces of `f`. -/
notation "N_A(" f ")" => numAffinePieces f

/-- The defining formula of `numAffinePieces`, for rewriting. -/
theorem numAffinePieces_def (f : ℝ → ℝ) :
    N_A(f) = ⨅ (P : Finpartition (Set.univ : Set ℝ))
      (_ : ∀ S ∈ P.parts, S.OrdConnected ∧ IsAffinePieceOn f S), (#P.parts : ℕ∞) := rfl

/-- The parts of a partition of the line into intervals can be labelled in increasing order. -/
private lemma exists_monotone_label (P : Finpartition (Set.univ : Set ℝ))
    (hP : ∀ S ∈ P.parts, S.OrdConnected) :
    ∃ c : ℝ → ℕ, Monotone c ∧ (∀ x, c x < #P.parts) ∧
      ∀ x, ∃ S ∈ P.parts, c ⁻¹' {c x} ⊆ S := by
  classical
  have hcov (x : ℝ) : ∃ S ∈ P.parts, x ∈ S := by
    have : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact Set.mem_univ x
    simpa [Finset.sup_eq_iSup] using this
  let B (x : ℝ) : Finset (Set ℝ) := {S ∈ P.parts | ∀ y ∈ S, y < x}
  have hB {x y : ℝ} (h : x ≤ y) : B x ⊆ B y :=
    Finset.monotone_filter_right _ fun S _ hS z hz => (hS z hz).trans_le h
  have key {x y : ℝ} (hxy : x ≤ y) (h : #(B x) = #(B y)) {S : Set ℝ} (hS : S ∈ P.parts)
      (hx : x ∈ S) : y ∈ S := by
    by_contra hy
    have hSy : S ∈ B y := Finset.mem_filter.2 ⟨hS, fun z hz => not_le.1 fun hyz =>
      hy ((hP S hS).out hx hz ⟨hxy, hyz⟩)⟩
    rw [← Finset.eq_of_subset_of_card_le (hB hxy) h.ge] at hSy
    exact lt_irrefl _ ((Finset.mem_filter.1 hSy).2 x hx)
  refine ⟨fun x => #(B x), fun x y h => card_le_card (hB h), fun x => ?_, fun x => ?_⟩
  · obtain ⟨S, hS, hx⟩ := hcov x
    exact card_lt_card ⟨filter_subset _ _, fun h =>
      lt_irrefl _ ((Finset.mem_filter.1 (h hS)).2 x hx)⟩
  · obtain ⟨S, hS, hx⟩ := hcov x
    refine ⟨S, hS, fun y hy => ?_⟩
    rcases le_total x y with h | h
    · exact key h (Eq.symm hy) hS hx
    · obtain ⟨T, hT, hyT⟩ := hcov y
      have hST : S = T := P.disjoint.elim_set hS hT x hx (key h hy hT hyT)
      exact hST ▸ hyT

/-- A function has at most `n` affine pieces if and only if the line has a monotone labelling with
the labels `0, …, n - 1` such that the function is affine on the set of each label. -/
theorem numAffinePieces_le_iff {f : ℝ → ℝ} {n : ℕ} :
    N_A(f) ≤ n ↔ ∃ c : ℝ → ℕ, Monotone c ∧ (∀ x, c x < n) ∧
      ∀ x, IsAffinePieceOn f (c ⁻¹' {c x}) := by
  constructor
  · intro h
    have h' : N_A(f) < (n + 1 : ℕ) := h.trans_lt (by exact_mod_cast n.lt_succ_self)
    simp only [numAffinePieces_def, iInf_lt_iff, Nat.cast_lt, Nat.lt_succ_iff] at h'
    obtain ⟨P, hP, hn⟩ := h'
    obtain ⟨c, hc, hlt, hS⟩ := exists_monotone_label P fun S hS => (hP S hS).1
    refine ⟨c, hc, fun x => (hlt x).trans_le hn, fun x => ?_⟩
    obtain ⟨S, hS, hsub⟩ := hS x
    exact (hP S hS).2.mono hsub
  · rintro ⟨c, hc, hlt, haff⟩
    let F : Finset (Set ℝ) := (range n).image fun k => c ⁻¹' {k}
    have hd : (F : Set (Set ℝ)).PairwiseDisjoint id := by
      intro S hS T hT hne
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hT)
      exact Set.disjoint_left.2 fun x hx hx' => hne (by rw [← hx, ← hx'])
    have hsup : F.sup id = Set.univ := Set.eq_univ_of_forall fun x => by
      simpa [F, Finset.sup_eq_iSup] using hlt x
    let P : Finpartition (Set.univ : Set ℝ) :=
      .ofErase F (Finset.supIndep_iff_pairwiseDisjoint.2 hd) hsup
    refine (iInf₂_le P fun S hS => ?_).trans ?_
    · obtain ⟨hne, hS⟩ := Finset.mem_erase.1 hS
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨x, rfl⟩ := Set.ne_empty_iff_nonempty.1 hne
      exact ⟨Set.ordConnected_singleton.preimage_mono hc, haff x⟩
    · exact_mod_cast (card_erase_le.trans card_image_le).trans_eq (card_range n)

/-- Every function has at least one affine piece. -/
theorem one_le_numAffinePieces (f : ℝ → ℝ) : 1 ≤ N_A(f) := by
  by_contra! h
  obtain ⟨c, -, hc, -⟩ := numAffinePieces_le_iff (n := 0).1 (by simpa using Order.lt_one_iff.1 h)
  exact absurd (hc 0) (Nat.not_lt_zero _)

/-- If `f` is not affine on `[t i, t (i + 1)]` for the indices `i` of a finite set `s`, where `t` is
monotone, then `f` has more than `#s` affine pieces. The reason is that a labelling takes different
values at the end points of such an interval. -/
theorem card_add_one_le_numAffinePieces {f : ℝ → ℝ} {t : ℕ → ℝ} (ht : Monotone t) {s : Finset ℕ}
    (h : ∀ i ∈ s, ¬ IsAffinePieceOn f (Set.Icc (t i) (t (i + 1)))) : (#s + 1 : ℕ) ≤ N_A(f) := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
  rw [← hm, Nat.cast_lt] at hlt
  obtain ⟨c, hc, hcm, haff⟩ := numAffinePieces_le_iff.1 hm.ge
  have hlab : ∀ i ∈ s, 1 ≤ c (t (i + 1)) - c (t i) := fun i hi => by
    refine Nat.le_sub_of_add_le' (Nat.succ_le_of_lt
      ((hc (ht i.le_succ)).lt_of_ne fun he => h i hi ((haff (t i)).mono fun x hx => ?_)))
    exact le_antisymm ((hc hx.2).trans_eq he.symm) (hc hx.1)
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  have h1 : #s ≤ c (t M) - c (t 0) := by
    calc #s = ∑ _i ∈ s, 1 := by simp
      _ ≤ ∑ i ∈ range M, (c (t (i + 1)) - c (t i)) :=
        (Finset.sum_le_sum hlab).trans (Finset.sum_le_sum_of_subset hM)
      _ = c (t M) - c (t 0) := Finset.sum_range_tsub (hc.comp ht) M
  have := hcm (t M)
  omega

/-! ### Combination rules (Lemma 5.2) -/

/-- **Lemma 5.2(1).** `N_A(f + g) ≤ N_A(f) + N_A(g)`. -/
theorem numAffinePieces_add_le (f g : ℝ → ℝ) :
    N_A(fun x => f x + g x) ≤ N_A(f) + N_A(g) := by
  rcases eq_or_ne N_A(f) ⊤ with hf | hf
  · simp [hf]
  rcases eq_or_ne N_A(g) ⊤ with hg | hg
  · simp [hg]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hf
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hg
  obtain ⟨c, hc, hcn, hcf⟩ := numAffinePieces_le_iff.1 hn.ge
  obtain ⟨d, hd, hdm, hdg⟩ := numAffinePieces_le_iff.1 hm.ge
  rw [← hn, ← hm, ← Nat.cast_add]
  refine numAffinePieces_le_iff.2 ⟨fun x => c x + d x, hc.add hd,
    fun x => add_lt_add (hcn x) (hdm x), fun x => ?_⟩
  obtain ⟨a, b, h1⟩ := hcf x
  obtain ⟨a', b', h2⟩ := hdg x
  refine ⟨a + a', b + b', fun y (hy : c y + d y = c x + d x) => ?_⟩
  have h : c y = c x ∧ d y = d x := by
    rcases le_total x y with h | h
    · have := hc h; have := hd h; omega
    · have := hc h; have := hd h; omega
  dsimp only
  rw [h1 y h.1, h2 y h.2]
  ring

/-- **Lemma 5.2(2).** `N_A(∑ aᵢ gᵢ + b) ≤ ∑ N_A(gᵢ)`. There must be at least one function `gᵢ`,
because the constant function `b` has one affine piece. -/
theorem numAffinePieces_linearComb_le {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (g : ι → ℝ → ℝ) (b : ℝ) :
    N_A(fun x => ∑ i, a i * g i x + b) ≤ ∑ i, N_A(g i) := by
  by_cases hg : ∃ i, N_A(g i) = ⊤
  · obtain ⟨i, hi⟩ := hg
    exact le_top.trans (hi.symm.le.trans
      (Finset.single_le_sum (f := fun i => N_A(g i)) (fun _ _ => zero_le) (Finset.mem_univ i)))
  push Not at hg
  choose n hn using fun i => ENat.ne_top_iff_exists.1 (hg i)
  choose c hc hcn haff using fun i => numAffinePieces_le_iff.1 (hn i).ge
  simp only [← hn]
  rw [← Nat.cast_sum]
  refine numAffinePieces_le_iff.2 ⟨fun x => ∑ i, c i x,
    fun x y h => Finset.sum_le_sum fun i _ => hc i h,
    fun x => Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcn i x, fun x => ?_⟩
  choose p q h using fun i => haff i x
  refine ⟨∑ i, a i * p i, ∑ i, a i * q i + b, fun y (hy : ∑ i, c i y = ∑ i, c i x) => ?_⟩
  have hcy (i : ι) : c i y = c i x := by
    rcases le_total x y with hxy | hxy
    · exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hc i hxy).1 hy.symm i (mem_univ i)).symm
    · exact (Finset.sum_eq_sum_iff_of_le fun i _ => hc i hxy).1 hy i (mem_univ i)
  rw [Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib]
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i y (hcy i)]
  ring

/-- **Lemma 5.2(3).** `N_A(f ∘ g) ≤ N_A(f) · N_A(g)`: under composition the bounds for the numbers
of pieces multiply. -/
theorem numAffinePieces_comp_le (f g : ℝ → ℝ) :
    N_A(f ∘ g) ≤ N_A(f) * N_A(g) := by
  have h0 (h : ℝ → ℝ) : N_A(h) ≠ 0 := (one_pos.trans_le (one_le_numAffinePieces h)).ne'
  rcases eq_or_ne N_A(f) ⊤ with hf | hf
  · simp [hf, ENat.top_mul (h0 g)]
  rcases eq_or_ne N_A(g) ⊤ with hg | hg
  · simp [hg, ENat.mul_top (h0 f)]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hf
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hg
  obtain ⟨c, hc, hcn, hcf⟩ := numAffinePieces_le_iff.1 hn.ge
  obtain ⟨d, hd, hdm, hdg⟩ := numAffinePieces_le_iff.1 hm.ge
  rw [← hn, ← hm, ← Nat.cast_mul]
  have hdg' (k : ℕ) : IsAffinePieceOn g (d ⁻¹' {k}) := by
    by_cases hk : ∃ x, d x = k
    · obtain ⟨x, rfl⟩ := hk
      exact hdg x
    · exact ⟨0, 0, fun x hx => (hk ⟨x, hx⟩).elim⟩
  choose p q hpq using hdg'
  -- On a piece of `g` with negative slope the labels of `f` are met in decreasing order.
  obtain ⟨e, he⟩ : ∃ e : ℝ → ℕ, ∀ x, e x = if 0 ≤ p (d x) then c (g x) else n - 1 - c (g x) :=
    ⟨_, fun _ => rfl⟩
  have hen (x : ℝ) : e x < n := by
    have := hcn (g x)
    rw [he]
    split_ifs <;> omega
  refine numAffinePieces_le_iff.2 ⟨fun x => n * d x + e x, fun x y hxy => ?_, fun x => ?_,
    fun x => ?_⟩
  · rcases (hd hxy).lt_or_eq with h | h
    · exact (Nat.add_le_add_left (hen x).le _).trans
        ((Nat.mul_le_mul_left n h).trans (Nat.le_add_right _ _))
    · dsimp only
      simp only [he, h, hpq _ x h, hpq _ y rfl]
      split_ifs with hp
      · exact Nat.add_le_add_left (hc (by gcongr)) _
      · exact Nat.add_le_add_left (Nat.sub_le_sub_left (hc (by
          have := mul_le_mul_of_nonpos_left hxy (not_le.1 hp).le
          linarith)) _) _
  · calc n * d x + e x < n * (d x + 1) := by have := hen x; rw [mul_add_one]; omega
      _ ≤ n * m := Nat.mul_le_mul_left n (hdm x)
  · obtain ⟨a, b, hab⟩ := hcf (g x)
    refine ⟨a * p (d x), a * q (d x) + b, fun y (hy : n * d y + e y = n * d x + e x) => ?_⟩
    have hdy : d y = d x := by
      simpa [Nat.mul_add_div (Nat.zero_lt_of_lt (hen x)), Nat.div_eq_of_lt (hen _)] using
        congrArg (· / n) hy
    have hey : e y = e x := by rw [hdy] at hy; omega
    have hcy : c (g y) = c (g x) := by
      have := hcn (g x)
      have := hcn (g y)
      rw [he, he, hdy] at hey
      split_ifs at hey <;> omega
    rw [Function.comp_apply, hab _ hcy, hpq _ y hdy]
    ring

/-- **Lemma 5.2(4).** `N_A(x ↦ f(∑ aᵢ gᵢ(x) + b)) ≤ N_A(f) · ∑ N_A(gᵢ)`, for at least one
function `gᵢ`. -/
theorem numAffinePieces_composed_linear_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ℝ → ℝ)
    (a : ι → ℝ) (g : ι → ℝ → ℝ) (b : ℝ) :
    N_A(fun x => f (∑ i, a i * g i x + b)) ≤ N_A(f) * ∑ i, N_A(g i) :=
  (numAffinePieces_comp_le f _).trans (mul_le_mul_right (numAffinePieces_linearComb_le a g b) _)

/-! ### Examples -/

/-- An affine function has one affine piece. -/
theorem numAffinePieces_affine (a b : ℝ) : N_A(fun x => a * x + b) = 1 :=
  le_antisymm (numAffinePieces_le_iff (n := 1).2
    ⟨fun _ => 0, monotone_const, fun _ => one_pos, fun _ => ⟨a, b, fun _ _ => rfl⟩⟩)
    (one_le_numAffinePieces _)

/-- The ReLU activation has exactly 2 affine pieces. -/
theorem numAffinePieces_relu : N_A(relu) = 2 := by
  refine le_antisymm (numAffinePieces_le_iff (n := 2).2
    ⟨fun x => if 0 ≤ x then 1 else 0, fun x y h => ?_, fun x => ?_, fun x => ?_⟩)
    (card_add_one_le_numAffinePieces (s := {0}) (t := fun i => 2 * i - 1) (fun i j h => ?_)
      fun i hi h => ?_)
  · dsimp only
    split_ifs <;> first | omega | linarith
  · dsimp only
    split_ifs <;> omega
  · by_cases hx : 0 ≤ x
    · refine ⟨1, 0, fun y hy => ?_⟩
      have : 0 ≤ y := by by_contra hy'; simp [hx, hy'] at hy
      simp [relu, this]
    · refine ⟨0, 0, fun y hy => ?_⟩
      have : y < 0 := by by_contra! hy'; simp [hx, hy'] at hy
      simp [relu, this.le]
  · have : (i : ℝ) ≤ j := by exact_mod_cast h
    dsimp only
    linarith
  · obtain rfl := Finset.mem_singleton.1 hi
    have := h.apply_midpoint (x := -1) (y := 1) (by norm_num) (by norm_num) (by norm_num)
    norm_num [relu] at this

private lemma deltaTentIter_natCast_div {L i : ℕ} (hL : L ≠ 0) (hi : i ≤ 2 ^ L) :
    deltaTentIter L (i / 2 ^ L) = if Even i then 0 else 1 := by
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  rcases hi.lt_or_eq with hi | rfl
  · rw [deltaTentIter_of_mem_Icc hi ⟨le_rfl, by gcongr; linarith⟩, mul_div_cancel₀ _ hp.ne']
    split_ifs <;> ring
  · have h := deltaTentIter_eq L (by omega) 1 (by simp)
    rw [mul_one, show ((2 : ℝ) ^ (L - 1)) = ((2 ^ (L - 1) : ℕ) : ℝ) by push_cast; rfl,
      Int.fract_natCast] at h
    have h1 : ((2 ^ L : ℕ) : ℝ) / 2 ^ L = 1 := by
      push_cast
      exact div_self hp.ne'
    rw [h1, h, ite_eq_left (Nat.even_pow.2 ⟨even_two, hL⟩)]
    simp [deltaTent, relu]

private lemma isAffinePieceOn_deltaTentIter_Icc {L j : ℕ} (hj : j < 2 ^ L) :
    IsAffinePieceOn (deltaTentIter L) (Set.Icc ((j : ℝ) / 2 ^ L) ((j + 1 : ℝ) / 2 ^ L)) := by
  by_cases he : Even j
  · refine ⟨2 ^ L, -j, fun y hy => ?_⟩
    rw [deltaTentIter_of_mem_Icc hj hy, ite_eq_left he]
    ring
  · refine ⟨-2 ^ L, j + 1, fun y hy => ?_⟩
    rw [deltaTentIter_of_mem_Icc hj hy, ite_eq_right he]
    ring

private lemma isAffinePieceOn_deltaTentIter_Ici {L : ℕ} (hL : L ≠ 0) :
    IsAffinePieceOn (deltaTentIter L) (Set.Ici 1) := by
  refine ⟨0, 0, fun y hy => ?_⟩
  rcases (Set.mem_Ici.1 hy).eq_or_lt with rfl | hy
  · have h := deltaTentIter_natCast_div hL le_rfl
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity),
      ite_eq_left (Nat.even_pow.2 ⟨even_two, hL⟩)] at h
    rw [h]
    ring
  · rw [deltaTentIter_of_notMem_Icc hL fun h => hy.not_ge h.2]
    ring

private lemma numAffinePieces_deltaTentIter_le {L : ℕ} (hL : L ≠ 0) :
    N_A(deltaTentIter L) ≤ (2 ^ L + 2 : ℕ) := by
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ L := ⟨_, rfl⟩
  -- The label is `0` on the left ray, `j + 1` on the `j`-th dyadic interval, `2 ^ L + 1` on the
  -- right ray.
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℕ, ∀ x, c x = if 0 ≤ x then min ⌊2 ^ L * x⌋₊ N + 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc0 {x : ℝ} (hx : 0 ≤ x) : c x = min ⌊2 ^ L * x⌋₊ N + 1 := by rw [hc, ite_eq_left hx]
  have hc1 {x : ℝ} (hx : x < 0) : c x = 0 := by rw [hc, ite_eq_right hx.not_ge]
  rw [← hN]
  refine numAffinePieces_le_iff.2 ⟨c, fun x y h => ?_, fun x => ?_, fun x => ?_⟩
  · rcases lt_or_ge x 0 with hx | hx
    · exact (hc1 hx).trans_le (Nat.zero_le _)
    · rw [hc0 hx, hc0 (hx.trans h)]
      gcongr
  · rw [hc]
    split_ifs <;> omega
  rcases lt_or_ge x 0 with hx | hx
  · refine ⟨0, 0, fun y (hy : c y = c x) => ?_⟩
    have hy0 : y < 0 := by
      by_contra! hy'
      rw [hc1 hx, hc0 hy'] at hy
      omega
    rw [deltaTentIter_of_notMem_Icc hL fun h => hy0.not_ge h.1]
    ring
  have hlab {y : ℝ} (hy : c y = c x) : 0 ≤ y ∧ min ⌊2 ^ L * y⌋₊ N = min ⌊2 ^ L * x⌋₊ N := by
    rw [hc0 hx] at hy
    rcases lt_or_ge y 0 with h | h
    · rw [hc1 h] at hy
      omega
    · rw [hc0 h] at hy
      exact ⟨h, by omega⟩
  rcases lt_or_ge ⌊2 ^ L * x⌋₊ N with hj | hj
  · refine (isAffinePieceOn_deltaTentIter_Icc (hj.trans_eq hN)).mono fun y hy => ?_
    obtain ⟨hy0, hy⟩ := hlab hy
    obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff (by positivity)).1
      (show ⌊2 ^ L * y⌋₊ = ⌊2 ^ L * x⌋₊ by omega)
    exact ⟨(div_le_iff₀' hp).2 h1, (le_div_iff₀' hp).2 h2.le⟩
  · refine (isAffinePieceOn_deltaTentIter_Ici hL).mono fun y hy => ?_
    obtain ⟨hy0, hy⟩ := hlab hy
    have h1 := (Nat.le_floor_iff (by positivity)).1 (show N ≤ ⌊2 ^ L * y⌋₊ by omega)
    rw [hN, Nat.cast_pow, Nat.cast_ofNat] at h1
    exact (le_mul_iff_one_le_right hp).1 h1

private lemma le_numAffinePieces_deltaTentIter {L : ℕ} (hL : L ≠ 0) :
    (2 ^ L + 2 : ℕ) ≤ N_A(deltaTentIter L) := by
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  -- The value is `1 / 2` at the points `(2 i - 1) / 2 ^ (L + 1)` inside `[0, 1]`.
  have hhalf (i : ℕ) (hi : i < 2 ^ L) :
      deltaTentIter L ((2 * (i + 1 : ℕ) - 1) / (2 * 2 ^ L)) = 1 / 2 := by
    have e : 2 ^ L * ((2 * (i + 1 : ℕ) - 1) / (2 * 2 ^ L)) = (i : ℝ) + 1 / 2 := by
      push_cast
      field_simp
      ring
    rw [deltaTentIter_of_mem_Icc hi ⟨(div_le_iff₀' hp).2 (by rw [e]; linarith),
      (le_div_iff₀' hp).2 (by rw [e]; linarith)⟩, e]
    split_ifs <;> ring
  have hleft : deltaTentIter L ((2 * (0 : ℕ) - 1) / (2 * 2 ^ L)) = 0 :=
    deltaTentIter_of_notMem_Icc hL fun h => h.1.not_gt (div_neg_of_neg_of_pos (by simp)
      (by positivity))
  have hright : deltaTentIter L ((2 * (2 ^ L + 1 : ℕ) - 1) / (2 * 2 ^ L)) = 0 :=
    deltaTentIter_of_notMem_Icc hL fun h => h.2.not_gt ((one_lt_div (by positivity)).2
      (by push_cast; linarith))
  have ht : Monotone fun i : ℕ => ((2 * i - 1) / (2 * 2 ^ L) : ℝ) := fun i j h => by
    dsimp only
    gcongr
  refine (card_add_one_le_numAffinePieces (s := range (2 ^ L + 1)) ht fun i hi h => ?_).trans' (by
    simp [add_assoc, one_add_one_eq_two])
  rw [Finset.mem_range] at hi
  have e : ((2 * i - 1) / (2 * 2 ^ L) + (2 * (i + 1 : ℕ) - 1) / (2 * 2 ^ L)) / 2 =
      (i : ℝ) / 2 ^ L := by
    push_cast
    field_simp
    ring
  have hmid := h.apply_midpoint (Set.left_mem_Icc.2 (ht i.le_succ))
    (Set.right_mem_Icc.2 (ht i.le_succ)) ⟨by linarith [ht i.le_succ], by linarith [ht i.le_succ]⟩
  rw [e, deltaTentIter_natCast_div hL (by omega)] at hmid
  rcases i with _ | i
  · rw [hleft, hhalf 0 (by positivity)] at hmid
    norm_num at hmid
  rw [hhalf i (by omega)] at hmid
  rcases (show i + 1 ≤ 2 ^ L by omega).lt_or_eq with hi' | hi'
  · rw [hhalf (i + 1) hi'] at hmid
    split_ifs at hmid <;> norm_num at hmid
  · rw [hi', hright, ite_eq_left (Nat.even_pow.2 ⟨even_two, hL⟩)] at hmid
    norm_num at hmid

/-- For `L ≥ 1` the function `Δ^L` has exactly `2 ^ L + 2` affine pieces on the line: `2 ^ L`
pieces on `[0, 1]`, and the two rays outside, on which it vanishes. -/
theorem numAffinePieces_deltaTentIter {L : ℕ} (hL : L ≠ 0) :
    N_A(deltaTentIter L) = (2 ^ L + 2 : ℕ) :=
  le_antisymm (numAffinePieces_deltaTentIter_le hL) (le_numAffinePieces_deltaTentIter hL)

/-! ### Affine piece bounds for ReLU networks (Lemma 5.1) -/

/-- The bound behind Lemma 5.1, for a network whose inputs are themselves functions `gᵢ` of one real
variable. No hidden layer may be empty: otherwise the output is constant, with one piece, and the
product of the widths is zero. -/
theorem numAffinePieces_mlp_le {m n : ℕ} (hm : 0 < m) (N : MLP relu m n) (hN : 0 ∉ N.hiddenWidths)
    (g : Fin m → ℝ → ℝ) (j : Fin n) :
    N_A(fun x => N.eval (fun i => g i x) j) ≤
      (2 ^ N.hiddenWidths.length * N.hiddenWidths.prod : ℕ) * ∑ i, N_A(g i) := by
  induction N with
  | output A =>
    have := Fin.pos_iff_nonempty.1 hm
    simpa [add_comm] using numAffinePieces_linearComb_le (A.weight j) g (A.bias j)
  | @hidden m n k A N ih =>
    simp only [MLP.hiddenWidths_hidden, List.mem_cons, not_or] at hN
    have := Fin.pos_iff_nonempty.1 hm
    refine (ih (Nat.pos_of_ne_zero (Ne.symm hN.1)) hN.2
      (fun l x => A.activate relu (fun i => g i x) l) j).trans ?_
    have h (l : Fin k) : N_A(fun x => A.activate relu (fun i => g i x) l) ≤ 2 * ∑ i, N_A(g i) := by
      simpa [add_comm, numAffinePieces_relu] using
        numAffinePieces_composed_linear_le relu (A.weight l) g (A.bias l)
    refine (mul_le_mul_right (Finset.sum_le_sum fun l _ => h l) _).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, MLP.hiddenWidths_hidden,
      List.length_cons, List.prod_cons]
    push_cast
    ring

/-- **Lemma 5.1(1).** A node in layer `i` of a ReLU network with one input has at most
`2 ^ i ∏_{j < i} m_j` affine pieces. Such a node is `σ(N(x)_j)`, where `N` is the affine network
that consists of the first `i - 1` layers and the affine map of layer `i`; so `N.depth = i`. -/
theorem numAffinePieces_node_le {n : ℕ} (N : MLP relu 1 n) (hN : 0 ∉ N.hiddenWidths)
    (j : Fin n) :
    N_A(fun x => relu (N.eval (fun _ => x) j)) ≤ (2 ^ N.depth * N.hiddenWidths.prod : ℕ) := by
  refine (numAffinePieces_comp_le relu _).trans
    ((mul_le_mul_right (numAffinePieces_mlp_le one_pos N hN (fun _ x => x) j) _).trans_eq ?_)
  have h : N_A(fun x => x) = 1 := by simpa using numAffinePieces_affine 1 0
  simp only [numAffinePieces_relu, h, MLP.depth_eq_length_hiddenWidths_add_one, univ_unique,
    sum_const, card_singleton, one_smul, mul_one]
  push_cast
  ring

/-- The product form of Lemma 5.1(2): a ReLU network with one input and hidden layers of the
positive widths `m₁, …, m_L` has at most `2 ^ L ∏ m_j` affine pieces. -/
theorem numAffinePieces_network_le_prod {n : ℕ} (N : MLP relu 1 n) (hN : 0 ∉ N.hiddenWidths)
    (j : Fin n) :
    N_A(fun x => N.eval (fun _ => x) j) ≤
      (2 ^ N.hiddenWidths.length * N.hiddenWidths.prod : ℕ) := by
  refine (numAffinePieces_mlp_le one_pos N hN (fun _ x => x) j).trans_eq ?_
  have h : N_A(fun x => x) = 1 := by simpa using numAffinePieces_affine 1 0
  simp [h]

/-- A network with an empty hidden layer computes a constant, which has one affine piece. -/
theorem numAffinePieces_eq_one_of_zero_mem {m n : ℕ} (N : MLP relu m n) (hN : 0 ∈ N.hiddenWidths)
    (g : ℝ → Fin m → ℝ) (j : Fin n) : N_A(fun x => N.eval (g x) j) = 1 := by
  have h : ∀ x y, N.eval x = N.eval y := by
    induction N with
    | output A => simp at hN
    | @hidden m n k A N ih =>
      intro x y
      rcases List.mem_cons.1 hN with rfl | hN
      · simp only [MLP.eval_hidden]
        exact congrArg _ (Subsingleton.elim _ _)
      · exact ih hN (fun _ => 0) j _ _
  simpa [h _ (g 0)] using numAffinePieces_affine 0 (N.eval (g 0) j)

/-- The inequality between the two forms of Lemma 5.1(2). -/
theorem two_pow_mul_prod_hiddenWidths_le {m n : ℕ} (N : MLP relu m n) :
    ((2 ^ N.hiddenWidths.length * N.hiddenWidths.prod : ℕ) : ℝ) ≤
      (2 * N.hiddenWidths.sum / N.hiddenWidths.length) ^ N.hiddenWidths.length := by
  have h := List.prod_le_sum_div_length_pow (l := N.hiddenWidths.map ((↑) : ℕ → ℝ)) (by simp)
  rw [List.length_map, ← Nat.cast_list_prod, ← Nat.cast_list_sum] at h
  calc ((2 ^ N.hiddenWidths.length * N.hiddenWidths.prod : ℕ) : ℝ)
      = 2 ^ N.hiddenWidths.length * (N.hiddenWidths.prod : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ N.hiddenWidths.length *
          (N.hiddenWidths.sum / N.hiddenWidths.length) ^ N.hiddenWidths.length := by gcongr
    _ = _ := by rw [mul_div_assoc, mul_pow]

/-- **Lemma 5.1(2).** A ReLU network with one input, `L` hidden layers of positive widths and `m`
nodes has at most `(2 m / L) ^ L` affine pieces. -/
theorem numAffinePieces_network_le {n : ℕ} (N : MLP relu 1 n) (hN : 0 ∉ N.hiddenWidths)
    (j : Fin n) :
    (N_A(fun x => N.eval (fun _ => x) j) : ℝ≥0∞) ≤
      ENNReal.ofReal
        ((2 * N.hiddenWidths.sum / N.hiddenWidths.length) ^ N.hiddenWidths.length) := by
  refine (ENat.toENNReal_le.2 (numAffinePieces_network_le_prod N hN j)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (two_pow_mul_prod_hiddenWidths_le N)

/-! ### Lower bounds for integrals -/

/-- The counting argument in the proofs of Theorems 5.1 and 5.2(4). Divide `[0, 1]` into `m` equal
intervals. If `f` has at most `n` affine pieces, then `f` is affine on all but `n - 1` of them. If a
nonnegative function `h` has at least the integral `δ` on each interval on which `f` is affine, then
its integral over `[0, 1]` is at least `(m - n + 1) δ`. -/
theorem le_integral_of_isAffinePieceOn {f h : ℝ → ℝ} {m n : ℕ} (hn : N_A(f) ≤ n) (hm : m ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hint : ∀ a b : ℝ, IntervalIntegrable h MeasureTheory.volume a b)
    (h0 : ∀ x, 0 ≤ h x) (hδh : ∀ i < m, IsAffinePieceOn f (Set.Icc (i / m) ((i + 1 : ℕ) / m)) →
      δ ≤ ∫ x in (i / m : ℝ)..((i + 1 : ℕ) / m), h x) :
    (m - n + 1) * δ ≤ ∫ x in (0 : ℝ)..1, h x := by
  classical
  have ht : Monotone fun i : ℕ => (i / m : ℝ) := fun i j hij => by dsimp only; gcongr
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (range m).filter fun i : ℕ =>
    IsAffinePieceOn f (Set.Icc (i / m) ((i + 1 : ℕ) / m)) := ⟨_, rfl⟩
  have hGm : G ⊆ range m := hG ▸ Finset.filter_subset _ _
  have hbad := card_add_one_le_numAffinePieces (f := f) ht (s := range m \ G) fun i hi hf => by
    rw [Finset.mem_sdiff, hG, Finset.mem_filter] at hi
    exact hi.2 ⟨hi.1, hf⟩
  have hgood : (m - n + 1 : ℝ) ≤ #G := by
    have h1 := Nat.cast_le.1 (hbad.trans hn)
    rw [Finset.card_sdiff_of_subset hGm, card_range] at h1
    have h2 : m + 1 ≤ #G + n := by omega
    have h3 : ((m + 1 : ℕ) : ℝ) ≤ (#G + n : ℕ) := Nat.cast_le.2 h2
    push_cast at h3
    linarith
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := h) (n := m)
    (a := fun i : ℕ => (i / m : ℝ)) fun i _ => hint _ _
  rw [Nat.cast_zero, zero_div, div_self (Nat.cast_ne_zero.2 hm)] at hsum
  rw [← hsum]
  calc (m - n + 1) * δ ≤ ∑ _i ∈ G, δ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
    _ ≤ ∑ i ∈ G, ∫ x in (i / m : ℝ)..((i + 1 : ℕ) / m), h x := Finset.sum_le_sum fun i hi => by
        rw [hG, Finset.mem_filter, Finset.mem_range] at hi
        exact hδh i hi.1 hi.2
    _ ≤ ∑ i ∈ range m, ∫ x in (i / m : ℝ)..((i + 1 : ℕ) / m), h x :=
        Finset.sum_le_sum_of_subset_of_nonneg hGm fun i _ _ =>
          intervalIntegral.integral_nonneg (ht i.le_succ) fun x _ => h0 x

end Depth

end
