/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Talagrand's partitioning scheme

Let `F` be a monotone functional of the subsets of a pseudometric space `T` with values in `[0, ∞]`.
Suppose that whenever `N ⊆ A` is a finite set of points at mutual distance more than `ε`,

`F A ≥ c ε √(log |N|) + min_{s ∈ N} F (A ∩ B(s, α ε))`.

Then the chaining functional `γ_α(T)` is at most a constant times `F(T)`. This is the lower bound
in the majorizing measure theorem, in which `F` is the expected supremum of a Gaussian process over
a set.

The chaining functional is defined by sequences of finer and finer partitions of `T` in which the
parts of each part are numbered by `0, 1, 2, …`. Such a sequence is given by the numbers `ℓ n t` of
the part of `t` at the level `n + 1` alone: two points are in the same part at the level `n` if
their first `n` numbers agree. The parts at the level `n` have to have diameter at most
`2 r α ^ n`, and the cost is the supremum of `∑ n, r α ^ n (1 + √(log (ℓ n t + 1)))` over `t`.

The parts are chosen greedily. The next part is the ball of radius `ε` about a point `p` for which
`F` of the remaining points in the smaller ball `B(p, α ε)` is almost as large as possible. The
centres are separated, so the assumption applies to the first `i + 1` of them, and the choice of
the centres bounds all remainder terms from below by the value of `F` on any small piece of the part
`i`.

## Main definitions

* `Metric.chainingFunctional α T`: the functional `γ_α(T)`.
* `Metric.HasSeparatedGrowthAt F c α ε`: the assumption on `F` at the scale `ε`.

## Main results

* `Metric.HasSeparatedGrowthOn.exists_equiv_fin`: the growth condition with sorted remainders.
* `Metric.HasSeparatedGrowthOn.exists_label`: one step of the construction.
* `Metric.exists_labels_of_forall_exists`: finer and finer partitions from one step.
* `Metric.exists_labels_of_hasSeparatedGrowthOn`: the sequence of numbered partitions.
* `Metric.chainingFunctional_le_of_hasSeparatedGrowthOn`: the bound of the chaining functional, from
  the growth condition at the scale `ε` for the sets of diameter at most `2 ε / α`.
* `Metric.chainingFunctional_le_of_hasSeparatedGrowthAt`: the same from the condition for all sets.
* `Metric.chainingFunctional_le_of_hasSeparatedGrowthAt_zpow`: the condition only at the scales
  `α ^ n`, as in van Handel's definition of a growth functional.

## References

* R. van Handel, *Probability in High Dimension*, Definitions 6.20 and 6.37, Corollary 6.17,
  Theorem 6.38 and the proof of the lower bound in Theorem 6.21.
-/

open Filter Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Metric

variable {T : Type*} [PseudoMetricSpace T] {F : Set T → ℝ≥0∞} {c α ε : ℝ}

/-- **The chaining functional** `γ_α(T)`. The numbers `ℓ n t` define a sequence of partitions of
`T`: two points are in the same part at the level `n` if `ℓ m s = ℓ m t` for all `m < n`, and then
their distance has to be at most `2 r α ^ n`. The functional is the infimum over all such `r` and
`ℓ` of the largest sum `∑ n, r α ^ n (1 + √(log (ℓ n t + 1)))` along a point `t`. -/
noncomputable def chainingFunctional (α : ℝ≥0) (T : Type*) [PseudoMetricSpace T] : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (ℓ : ℕ → T → ℕ)
    (_ : ∀ n s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n)),
    ⨆ t, ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ)))

theorem chainingFunctional_def (α : ℝ≥0) : chainingFunctional α T =
    ⨅ (r : ℝ≥0) (ℓ : ℕ → T → ℕ)
      (_ : ∀ n s t, (∀ m < n, ℓ m s = ℓ m t) → nnDist s t ≤ 2 * (r * α ^ n)),
      ⨆ t, ∑' n, ((r * α ^ n : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (1 + √(Real.log ((ℓ n t + 1 : ℕ) : ℝ))) := rfl

/-- The growth condition for the set `A` at the scale `ε`: if `N ⊆ A` is a finite set of points at
mutual distance more than `ε`, then `F A` is at least `c ε √(log |N|)` plus the smallest value of
`F` on the sets `A ∩ B(s, α ε)`, `s ∈ N`. The smallest value is expressed through its lower bounds
`b`. -/
def HasSeparatedGrowthOn (F : Set T → ℝ≥0∞) (c α ε : ℝ) (A : Set T) : Prop :=
  ∀ N : Finset T, N.Nonempty → (N : Set T) ⊆ A →
    (N : Set T).Pairwise (fun s t => ε < dist s t) →
      ∀ b : ℝ≥0∞, (∀ s ∈ N, b ≤ F (A ∩ closedBall s (α * ε))) →
        ENNReal.ofReal (c * ε * √(Real.log N.card)) + b ≤ F A

/-- The growth condition at the scale `ε`, for all sets. -/
def HasSeparatedGrowthAt (F : Set T → ℝ≥0∞) (c α ε : ℝ) : Prop :=
  ∀ A : Set T, HasSeparatedGrowthOn F c α ε A

theorem hasSeparatedGrowthAt_def : HasSeparatedGrowthAt F c α ε ↔
    ∀ (A : Set T) (N : Finset T), N.Nonempty → (N : Set T) ⊆ A →
      (N : Set T).Pairwise (fun s t => ε < dist s t) →
        ∀ b : ℝ≥0∞, (∀ s ∈ N, b ≤ F (A ∩ closedBall s (α * ε))) →
          ENNReal.ofReal (c * ε * √(Real.log N.card)) + b ≤ F A := Iff.rfl

omit [PseudoMetricSpace T] in
/-- A bounded function on a nonempty set is maximal at some point up to a given error. -/
private lemma exists_forall_le_add {S : Set T} (hS : S.Nonempty) {g : T → ℝ≥0∞} {M : ℝ≥0∞}
    (hM : M ≠ ∞) (hg : ∀ t ∈ S, g t ≤ M) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ p ∈ S, ∀ t ∈ S, g t ≤ g p + δ := by
  set m := ⨆ t ∈ S, g t with hm
  have hle : ∀ t ∈ S, g t ≤ m := fun t ht => le_iSup₂_of_le t ht le_rfl
  rcases eq_or_ne m 0 with h0 | h0
  · obtain ⟨p, hp⟩ := hS
    exact ⟨p, hp, fun t ht => (hle t ht).trans (by simp [h0])⟩
  have hlt : m - δ < m := ENNReal.sub_lt_self (ne_top_of_le_ne_top hM (iSup₂_le hg)) h0 hδ
  obtain ⟨p, hp, hp'⟩ := lt_biSup_iff.1 (hlt.trans_eq hm)
  exact ⟨p, hp, fun t ht => (hle t ht).trans (tsub_le_iff_right.1 hp'.le)⟩

/-- `x √(log (n + 1))` is unbounded in `n` for `x > 0`. -/
private lemma exists_lt_ofReal_mul_sqrt_log {x : ℝ} (hx : 0 < x) {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ∃ n : ℕ, M < ENNReal.ofReal (x * √(Real.log ((n + 1 : ℕ) : ℝ))) := by
  have h : Tendsto (fun n : ℕ => x * √(Real.log ((n + 1 : ℕ) : ℝ))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul_atTop hx
  exact ((ENNReal.tendsto_ofReal_atTop.comp h).eventually_const_lt hM.lt_top).exists

/-- The growth condition for a finite sequence of points. -/
private lemma HasSeparatedGrowthOn.le_of_seq {A : Set T} (h : HasSeparatedGrowthOn F c α ε A)
    (hε : 0 < ε) {x : ℕ → T} {n : ℕ} (hxA : ∀ i ≤ n, x i ∈ A)
    (hx : ∀ i j, i < j → j ≤ n → ε < dist (x j) (x i)) {b : ℝ≥0∞}
    (hb : ∀ i ≤ n, b ≤ F (A ∩ closedBall (x i) (α * ε))) :
    ENNReal.ofReal (c * ε * √(Real.log ((n + 1 : ℕ) : ℝ))) + b ≤ F A := by
  classical
  have hpair {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) : ε < dist (x i) (x j) := by
    rcases hij.lt_or_gt with h1 | h1
    · rw [dist_comm]; exact hx i j h1 hj
    · exact hx j i h1 hi
  have hinj : InjOn x (Finset.range (n + 1) : Set ℕ) := fun i hi j hj hij => by
    by_contra hne
    have h1 := hpair (Finset.mem_range_succ_iff.1 hi) (Finset.mem_range_succ_iff.1 hj) hne
    rw [hij, dist_self] at h1
    exact h1.not_gt hε
  have h1 := h ((Finset.range (n + 1)).image x) (by simp) (fun y hy => ?_)
    (fun y hy z hz hyz => ?_) b fun y hy => ?_
  · rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hxA i (Finset.mem_range_succ_iff.1 hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact hpair (Finset.mem_range_succ_iff.1 hi) (Finset.mem_range_succ_iff.1 hj)
      fun h2 => hyz (by rw [h2])
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
    exact hb i (Finset.mem_range_succ_iff.1 hi)

/-- The sum of `a n`, if `a n` is bounded by the decrease of `G` in three steps. -/
private lemma sum_le_of_add_le_add {a G δ : ℕ → ℝ≥0∞} {M : ℝ≥0∞} (hG : ∀ n, G n ≤ M)
    (h : ∀ n, a n + G (n + 3) ≤ G n + δ n) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n ≤ 3 * M + ∑ n ∈ Finset.range N, δ n := by
  have key : ∑ n ∈ Finset.range N, a n + (G N + G (N + 1) + G (N + 2)) ≤
      3 * M + ∑ n ∈ Finset.range N, δ n := by
    induction N with
    | zero =>
      calc _ ≤ 0 + (M + M + M) := by gcongr <;> simp [hG]
        _ = _ := by simp; ring
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc _ = ∑ n ∈ Finset.range N, a n + (G (N + 1) + G (N + 2)) + (a N + G (N + 3)) := by ring
        _ ≤ ∑ n ∈ Finset.range N, a n + (G (N + 1) + G (N + 2)) + (G N + δ N) := by
          grw [h N]
        _ = ∑ n ∈ Finset.range N, a n + (G N + G (N + 1) + G (N + 2)) + δ N := by ring
        _ ≤ _ := by grw [ih]; rw [add_assoc]
  exact le_self_add.trans key

/-- **The growth condition with sorted remainders.** The points of the separated set `N` can be
numbered by `0, 1, …, |N| - 1` so that `F A` is at least `c ε √(log (k + 1))` plus the value of `F`
near the `k`-th point, for *every* `k`: number them by decreasing values of `F (A ∩ B(s, α ε))`. -/
theorem HasSeparatedGrowthOn.exists_equiv_fin {A : Set T} (h : HasSeparatedGrowthOn F c α ε A)
    {N : Finset T} (hNA : (N : Set T) ⊆ A) (hN : (N : Set T).Pairwise fun s t => ε < dist s t) :
    ∃ e : N ≃ Fin N.card, ∀ s : N, ENNReal.ofReal (c * ε * √(Real.log ((e s + 1 : ℕ) : ℝ))) +
      F (A ∩ closedBall s (α * ε)) ≤ F A := by
  classical
  let g (k : Fin N.card) : ℝ≥0∞ᵒᵈ :=
    OrderDual.toDual (F (A ∩ closedBall (N.equivFin.symm k) (α * ε)))
  have hg : Monotone (g ∘ Tuple.sort g) := Tuple.monotone_sort g
  let e : N ≃ Fin N.card := N.equivFin.trans (Tuple.sort g).symm
  refine ⟨e, fun s => ?_⟩
  let v (k : Fin N.card) : T := e.symm k
  have hv : Function.Injective v := Subtype.val_injective.comp e.symm.injective
  have hvN (k : Fin N.card) : v k ∈ N := (e.symm k).property
  have hcard : ((Finset.Iic (e s)).image v).card = e s + 1 := by
    rw [Finset.card_image_of_injective _ hv, Fin.card_Iic]
  have hsub : ((Finset.Iic (e s)).image v : Set T) ⊆ N := by
    rw [Finset.coe_image]
    exact image_subset_iff.2 fun k _ => hvN k
  rw [← hcard]
  refine h _ (Finset.nonempty_Iic.image v) (hsub.trans hNA) (hN.mono hsub) _ fun t ht => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
  have h1 := hg (Finset.mem_Iic.1 hk)
  simpa [g, e, v] using h1

/-- **One step of the partitioning scheme.** The set `A` is numbered so that points with the same
number are at distance at most `2 ε`, and `F A` is, up to `δ`, at least `c ε √(log (ℓ t + 1))` plus
the value of `F` on any set of points which have the number of `t` and distance at most `α ε`
from `t`. -/
theorem HasSeparatedGrowthOn.exists_label {A : Set T} (h : HasSeparatedGrowthOn F c α ε A)
    (hF : Monotone F) (hc : 0 < c) (hε : 0 < ε) (hA : F A ≠ ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ ℓ : T → ℕ, (∀ s ∈ A, ∀ t ∈ A, ℓ s = ℓ t → dist s t ≤ 2 * ε) ∧
      ∀ t ∈ A, ∀ H ⊆ A, (∀ s ∈ H, ℓ s = ℓ t) → H ⊆ closedBall t (α * ε) →
        ENNReal.ofReal (c * ε * √(Real.log ((ℓ t + 1 : ℕ) : ℝ))) + F H ≤ F A + δ := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, -⟩
  · exact ⟨fun _ => 0, by simp, by simp⟩
  have : Nonempty T := ⟨a⟩
  have hp (S : Set T) (hS : S.Nonempty ∧ S ⊆ A) : ∃ p ∈ S, ∀ t ∈ S,
      F (S ∩ closedBall t (α * ε)) ≤ F (S ∩ closedBall p (α * ε)) + δ :=
    exists_forall_le_add hS.1 hA (fun t _ => hF (inter_subset_left.trans hS.2)) hδ
  choose! p hpS hpmax using hp
  -- `R i` is what remains after `i` balls have been removed.
  let R (i : ℕ) : Set T := (fun S => S \ closedBall (p S) ε)^[i] A
  have hRs (i : ℕ) : R (i + 1) = R i \ closedBall (p (R i)) ε := Function.iterate_succ_apply' ..
  have hRanti : Antitone R := antitone_nat_of_succ_le fun i => (hRs i).trans_subset sdiff_subset
  have hRA (i : ℕ) : R i ⊆ A := hRanti (Nat.zero_le i)
  have hgrow {n : ℕ} (hn : (R n).Nonempty) (b : ℝ≥0∞)
      (hb : ∀ i ≤ n, b ≤ F (A ∩ closedBall (p (R i)) (α * ε))) :
      ENNReal.ofReal (c * ε * √(Real.log ((n + 1 : ℕ) : ℝ))) + b ≤ F A := by
    have hpR {i : ℕ} (hi : i ≤ n) : p (R i) ∈ R i := hpS _ ⟨hn.mono (hRanti hi), hRA i⟩
    refine h.le_of_seq hε (fun i hi => hRA i (hpR hi)) (fun i j hij hj => ?_) hb
    have h1 := hRanti (Nat.succ_le_of_lt hij) (hpR hj)
    rw [Nat.succ_eq_add_one, hRs] at h1
    exact not_le.1 h1.2
  have hex (t : T) : ∃ i, t ∉ R (i + 1) := by
    by_contra! hcon
    obtain ⟨n, hn⟩ := exists_lt_ofReal_mul_sqrt_log (mul_pos hc hε) hA
    have h1 := hgrow ⟨t, hRanti n.le_succ (hcon n)⟩ 0 fun _ _ => zero_le
    rw [add_zero] at h1
    exact h1.not_gt hn
  let ℓ (t : T) : ℕ := sInf {i | t ∉ R (i + 1)}
  have hℓ (t : T) : t ∉ R (ℓ t + 1) := Nat.sInf_mem (s := {i | t ∉ R (i + 1)}) (hex t)
  have hℓR {t : T} (ht : t ∈ A) : t ∈ R (ℓ t) := by
    rcases hk : ℓ t with _ | k
    · exact ht
    · exact not_not.1 (Nat.notMem_of_lt_sInf (s := {i | t ∉ R (i + 1)}) (m := k)
        (by change k < ℓ t; omega))
  have hball {t : T} (ht : t ∈ A) : dist t (p (R (ℓ t))) ≤ ε := by
    by_contra hcon
    exact hℓ t (by rw [hRs]; exact ⟨hℓR ht, hcon⟩)
  refine ⟨ℓ, fun s hs t ht hst => ?_, fun t ht H hHA hH hHt => ?_⟩
  · have h1 := hball hs
    rw [hst] at h1
    linarith [dist_triangle_right s t (p (R (ℓ t))), hball ht]
  · have h1 := hgrow ⟨t, hℓR ht⟩ (F H - δ) fun i hi => tsub_le_iff_right.2 ?_
    · calc _ ≤ ENNReal.ofReal (c * ε * √(Real.log ((ℓ t + 1 : ℕ) : ℝ))) + (F H - δ + δ) := by
            gcongr; exact le_tsub_add
        _ ≤ F A + δ := by rw [← add_assoc]; gcongr
    · have hti : t ∈ R i := hRanti hi (hℓR ht)
      have hHi : H ⊆ R i := fun s hs => hRanti hi (hH s hs ▸ hℓR (hHA hs))
      refine (hF (subset_inter hHi hHt)).trans ((hpmax _ ⟨⟨t, hti⟩, hRA i⟩ t hti).trans ?_)
      gcongr
      exact hF (inter_subset_inter_left _ (hRA i))

omit [PseudoMetricSpace T] in
/-- **Finer and finer partitions from one step.** Suppose that at every level `n` every set `A` has
a labelling `f` with the property `Q n A f`. Then there are labels `ℓ n t` such that, for every `n`
and `t`, the points whose labels agree with those of `t` up to the level `n` form a set on which
`ℓ n` is such a labelling of this set. -/
theorem exists_labels_of_forall_exists {κ : Type*} {Q : ℕ → Set T → (T → κ) → Prop}
    (h : ∀ n A, ∃ f, Q n A f) :
    ∃ ℓ : ℕ → T → κ, ∀ n t, ∃ f, Q n {s | ∀ m < n, ℓ m s = ℓ m t} f ∧
      ∀ s, (∀ m < n, ℓ m s = ℓ m t) → ℓ n s = f s := by
  choose L hL using h
  -- `C n t` is the part of `t` at the level `n`.
  let C : ℕ → T → Set T :=
    Nat.rec (fun _ => univ) fun n D t => {s ∈ D t | L n (D t) s = L n (D t) t}
  have hCs (n : ℕ) (t : T) : C (n + 1) t = {s ∈ C n t | L n (C n t) s = L n (C n t) t} := rfl
  have heq (n : ℕ) {s t : T} (hs : s ∈ C n t) : C n s = C n t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hs
      rw [hCs, hCs, ih h1, h2]
  have hcyl (n : ℕ) (t : T) : C n t = {s | ∀ m < n, L m (C m s) s = L m (C m t) t} := by
    ext s
    induction n with
    | zero => exact ⟨fun _ m hm => absurd hm m.not_lt_zero, fun _ => mem_univ s⟩
    | succ n ih =>
      refine ⟨fun ⟨h1, h2⟩ m hm => ?_, fun hs => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact ih.1 h1 m hm
        · rw [heq m h1, h2]
      · have h1 := ih.2 fun m hm => hs m (hm.trans n.lt_succ_self)
        have h2 := hs n n.lt_succ_self
        rw [heq n h1] at h2
        exact ⟨h1, h2⟩
  refine ⟨fun n t => L n (C n t) t, fun n t => ⟨L n (C n t), ?_, fun s hs => ?_⟩⟩
  · rw [← hcyl]
    exact hL n _
  · change L n (C n s) s = _
    rw [heq n ((hcyl n t).symm.subset hs)]

/-- **The partitions of Talagrand's partitioning scheme.** Let the monotone functional `F` with
`F(T) < ∞` satisfy the growth condition for `T` at the scale `r α`, and for the sets of diameter at
most `2 r α ^ (n + 1)` at the scale `r α ^ (n + 2)`, for every `n`. Then the points of `T` have
numbers `ℓ n t` such that points whose numbers agree up to `n` are at distance at most
`2 r α ^ (n + 1)`, and `∑ n, c r α ^ (n + 1) √(log (ℓ n t + 1)) ≤ 3 F(T)` for every `t`, up to an
arbitrary error. -/
theorem exists_labels_of_hasSeparatedGrowthOn (hF : Monotone F) (hc : 0 < c) {r : ℝ} (hr : 0 < r)
    (hα : 0 < α) (hα2 : α ≤ 1 / 2) (h0 : HasSeparatedGrowthOn F c α (r * α) univ)
    (h : ∀ (n : ℕ) (A : Set T), (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ 2 * (r * α ^ (n + 1))) →
      HasSeparatedGrowthOn F c α (r * α ^ (n + 2)) A)
    (hfin : F univ ≠ ∞) {δ : ℕ → ℝ≥0∞} (hδ : ∀ n, δ n ≠ 0) :
    ∃ ℓ : ℕ → T → ℕ,
      (∀ n s t, (∀ m ≤ n, ℓ m s = ℓ m t) → dist s t ≤ 2 * (r * α ^ (n + 1))) ∧
      ∀ t N, ∑ n ∈ Finset.range N,
        ENNReal.ofReal (c * (r * α ^ (n + 1)) * √(Real.log ((ℓ n t + 1 : ℕ) : ℝ))) ≤
          3 * F univ + ∑ n ∈ Finset.range N, δ n := by
  have hε (n : ℕ) : 0 < r * α ^ (n + 1) := by positivity
  -- The growth condition is used only for sets with the property `G n`.
  let G (n : ℕ) (A : Set T) : Prop := HasSeparatedGrowthOn F c α (r * α ^ (n + 1)) A
  have himp {p : Prop} {q : (T → ℕ) → Prop} (hq : p → ∃ f, q f) : ∃ f, p → q f := by
    by_cases hp : p
    · exact (hq hp).imp fun _ hf _ => hf
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  obtain ⟨ℓ, hℓ'⟩ := exists_labels_of_forall_exists fun (n : ℕ) (A : Set T) =>
    himp fun hA : G n A => hA.exists_label hF hc (hε n)
      (ne_top_of_le_ne_top hfin (hF (subset_univ A))) (hδ n)
  have hG (n : ℕ) (t : T) : G n {s | ∀ m < n, ℓ m s = ℓ m t} := by
    induction n generalizing t with
    | zero => simpa [G] using h0
    | succ n ih =>
      refine h n _ fun s hs s' hs' => ?_
      obtain ⟨f, hf, hℓf⟩ := hℓ' n t
      have hlt {u : T} (hu : ∀ m < n + 1, ℓ m u = ℓ m t) (m : ℕ) (hm : m < n) : ℓ m u = ℓ m t :=
        hu m (hm.trans n.lt_succ_self)
      refine (hf (ih t)).1 s (hlt hs) s' (hlt hs') ?_
      rw [← hℓf s (hlt hs), ← hℓf s' (hlt hs'), hs n n.lt_succ_self, hs' n n.lt_succ_self]
  have hℓ (n : ℕ) (t : T) := (hℓ' n t).imp fun f hf => And.imp_left (fun hf => hf (hG n t)) hf
  have hdist (n : ℕ) (s t : T) (hst : ∀ m ≤ n, ℓ m s = ℓ m t) :
      dist s t ≤ 2 * (r * α ^ (n + 1)) := by
    obtain ⟨f, ⟨hf, -⟩, hℓf⟩ := hℓ n t
    have hs (m : ℕ) (hm : m < n) : ℓ m s = ℓ m t := hst m hm.le
    exact hf s hs t (fun _ _ => rfl) (by rw [← hℓf s hs, ← hℓf t fun _ _ => rfl, hst n le_rfl])
  refine ⟨ℓ, hdist, fun t N => ?_⟩
  refine sum_le_of_add_le_add (G := fun n => F {s | ∀ m < n, ℓ m s = ℓ m t})
    (fun n => hF (subset_univ _)) (fun n => ?_) N
  obtain ⟨f, ⟨-, hf⟩, hℓf⟩ := hℓ n t
  have ht : ℓ n t = f t := hℓf t fun _ _ => rfl
  have hsub : {s | ∀ m < n + 3, ℓ m s = ℓ m t} ⊆ {s | ∀ m < n, ℓ m s = ℓ m t} :=
    fun s hs m hm => hs m (by omega)
  rw [ht]
  refine hf t (fun _ _ => rfl) _ hsub (fun s hs => ?_) fun s hs => mem_closedBall.2
    ((hdist (n + 2) s t fun m hm => hs m (by omega)).trans ?_)
  · rw [← hℓf s (hsub hs), ← ht, hs n (by omega)]
  have h1 : 0 < r * α ^ (n + 2) := by positivity
  calc 2 * (r * α ^ (n + 2 + 1)) = 2 * α * (r * α ^ (n + 2)) := by ring
    _ ≤ 1 * (r * α ^ (n + 2)) := by gcongr; linarith
    _ = α * (r * α ^ (n + 1)) := by ring

/-- The growth condition for two points bounds the scale by the value of the functional. -/
private lemma mul_le_toReal_of_hasSeparatedGrowthOn_pair (hF : Monotone F) (hfin : F univ ≠ ∞)
    (hε : 0 < ε) {s t : T} (h : HasSeparatedGrowthOn F c α ε {s, t}) (hst : ε < dist s t)
    (hc : 0 < c) : c * ε * (4 / 5) ≤ (F univ).toReal := by
  have h1 := h.le_of_seq hε (x := fun i => if i = 0 then s else t) (n := 1) (b := 0)
    (fun i _ => by split_ifs <;> simp) (fun i j hij hj => ?_) fun _ _ => zero_le
  · replace h1 := h1.trans (hF (subset_univ _))
    rw [add_zero, ENNReal.ofReal_le_iff_le_toReal hfin] at h1
    have h2 : (4 / 5 : ℝ) ≤ √(Real.log ((1 + 1 : ℕ) : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h2 := Real.log_two_gt_d9
      norm_num at h2 ⊢
      linarith
    exact le_trans (by gcongr) h1
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    simpa only [one_ne_zero, ite_true, ite_false, dist_comm t s] using hst

/-- A monotone functional with the growth condition controls the diameter. -/
private lemma dist_le_of_hasSeparatedGrowthOn (hF : Monotone F) (hc : 0 < c)
    (h : ∀ ε, 0 < ε → ∀ A : Set T, (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ 4 / 3 * ε) →
      HasSeparatedGrowthOn F c α ε A) (hfin : F univ ≠ ∞) (s t : T) :
    dist s t ≤ 2 * ((F univ).toReal / c) := by
  by_contra! hcon
  have hd : 0 < dist s t := lt_of_le_of_lt (by positivity) hcon
  have hε : 0 < 3 / 4 * dist s t := by positivity
  have h4 := mul_le_toReal_of_hasSeparatedGrowthOn_pair hF hfin hε (h _ hε {s, t} ?_)
    (by linarith) hc
  · rw [mul_div_assoc', div_lt_iff₀ hc] at hcon
    nlinarith only [hcon, h4, mul_pos hc hd]
  · intro x hx y hy
    have h43 : 4 / 3 * (3 / 4 * dist s t) = dist s t := by ring
    rw [h43]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [dist_comm]

/-- The bookkeeping of the constants in `Metric.chainingFunctional_le_of_forall_dist_le`. -/
private lemma sum_mul_one_add_le {M r : ℝ} {α : ℝ≥0} {u : ℕ → ℝ} {N : ℕ} (hc : 0 < c) (hα : 0 < α)
    (hα2 : (α : ℝ) ≤ 1 / 2) (hM : 0 < M) (hr : 0 < r) (hu : ∀ n, 0 ≤ u n)
    (h : ∑ n ∈ Finset.range N, ENNReal.ofReal (c * (r * α ^ (n + 1)) * u n) ≤
      3 * ENNReal.ofReal M + ∑ n ∈ Finset.range N, ENNReal.ofReal (M * (1 / 2) ^ (n + 1))) :
    ∑ n ∈ Finset.range N, ((r.toNNReal * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + u n) ≤
      ENNReal.ofReal (2 * r + 4 / (c * α) * M) := by
  have hα' : (0 : ℝ) < α := hα
  have hgeom {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : ∑ n ∈ Finset.range N, x ^ n ≤ 2 :=
    (Finset.sum_le_sum fun n _ => pow_le_pow_left₀ hx0 hx n).trans (sum_geometric_two_le N)
  have hδ : ∑ n ∈ Finset.range N, ENNReal.ofReal (M * (1 / 2) ^ (n + 1)) ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [pow_succ, ← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
    nlinarith only [hgeom (x := 1 / 2) (by norm_num) le_rfl, hM]
  have hterm (n : ℕ) : ((r.toNNReal * α ^ n : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + u n) =
      ENNReal.ofReal (r * α ^ n) + ENNReal.ofReal (1 / (c * α)) *
        ENNReal.ofReal (c * (r * α ^ (n + 1)) * u n) := by
    have hun := hu n
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    push_cast
    rw [Real.coe_toNNReal _ hr.le]
    congr 1
    field_simp
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc _ ≤ ENNReal.ofReal (2 * r) + ENNReal.ofReal (1 / (c * α)) *
        (3 * ENNReal.ofReal M + ENNReal.ofReal M) := by
        refine add_le_add ?_ (mul_le_mul_right (h.trans (by gcongr)) _)
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, ← Finset.mul_sum, mul_comm 2]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hgeom hα'.le hα2) hr.le)
    _ = _ := by
        rw [show 4 / (c * (α : ℝ)) * M = 1 / (c * α) * (4 * M) by ring,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [ENNReal.ofReal_mul (p := 1 / (c * (α : ℝ))) (by positivity),
          ENNReal.ofReal_mul (p := 4) (by positivity), ENNReal.ofReal_ofNat]
        ring

/-- The partitioning scheme with the largest scale `r`, where `2 r` bounds the diameter. -/
private lemma chainingFunctional_le_of_forall_dist_le {α : ℝ≥0} (hF : Monotone F) (hc : 0 < c)
    (hα : 0 < α) (hα2 : α ≤ 1 / 2) (hF0 : F univ ≠ 0) (hfin : F univ ≠ ∞) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ s t : T, dist s t ≤ 2 * r)
    (h : ∀ (n : ℕ) (A : Set T), (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ 2 * (r * α ^ n)) →
      HasSeparatedGrowthOn F c α (r * α ^ (n + 1)) A) :
    chainingFunctional α T ≤ ENNReal.ofReal (2 * r + 4 / (c * α) * (F univ).toReal) := by
  have hα2' : (α : ℝ) ≤ 1 / 2 := by exact_mod_cast hα2
  set M := (F univ).toReal with hM
  have hM0 : 0 < M := ENNReal.toReal_pos hF0 hfin
  have hFM : F univ = ENNReal.ofReal M := (ENNReal.ofReal_toReal hfin).symm
  obtain ⟨ℓ, hℓ, hsum⟩ := exists_labels_of_hasSeparatedGrowthOn hF hc hr hα hα2'
    (by simpa using h 0 univ fun s _ t _ => by simpa using hdist s t) (fun n => h (n + 1)) hfin
    (δ := fun n => ENNReal.ofReal (M * (1 / 2) ^ (n + 1)))
    fun n => (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine iInf₂_le_of_le r.toNNReal ℓ
    (iInf_le_of_le (fun n s t hst => ?_) (iSup_le fun t => ?_))
  · rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hr.le]
    rcases n with _ | n
    · simpa using hdist s t
    · exact hℓ n s t fun m hm => hst m (Nat.lt_succ_iff.2 hm)
  exact ENNReal.tsum_le_of_sum_range_le fun N =>
    sum_mul_one_add_le hc hα hα2' hM0 hr (fun _ => Real.sqrt_nonneg _) (hFM ▸ hsum t N)

/-- The chaining functional of a space in which all distances are zero. -/
private lemma chainingFunctional_le_of_forall_dist_le_zero {α : ℝ≥0}
    (h : ∀ s t : T, dist s t ≤ 0) (x : ℝ≥0∞) : chainingFunctional α T ≤ x := by
  refine (iInf₂_le_of_le 0 (fun _ _ => 0) (iInf_le _ fun n s t _ => ?_)).trans (by simp)
  rw [← NNReal.coe_le_coe, coe_nnDist]
  exact (h s t).trans (NNReal.coe_nonneg _)

/-- **Talagrand's partitioning scheme for sets of comparable diameter.** If a monotone functional
`F` satisfies the growth condition at every scale `ε` for the sets of diameter at most `2 ε / α`,
then `γ_α(T) ≤ (2 + 4 / α) / c * F(T)`. -/
theorem chainingFunctional_le_of_hasSeparatedGrowthOn {α : ℝ≥0} (hF : Monotone F) (hc : 0 < c)
    (hα : 0 < α) (hα2 : α ≤ 1 / 2)
    (h : ∀ ε, 0 < ε → ∀ A : Set T, (∀ s ∈ A, ∀ t ∈ A, dist s t ≤ 2 * ε / α) →
      HasSeparatedGrowthOn F c α ε A) :
    chainingFunctional α T ≤ ENNReal.ofReal ((2 + 4 / α) / c) * F univ := by
  have hα' : (0 : ℝ) < α := hα
  have hα2' : (α : ℝ) ≤ 1 / 2 := by exact_mod_cast hα2
  rcases eq_or_ne (F univ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hdist := dist_le_of_hasSeparatedGrowthOn hF hc (fun ε hε A hA => h ε hε A fun s hs t ht =>
    (hA s hs t ht).trans (by rw [le_div_iff₀ hα']; nlinarith only [hε, hα2'])) hfin
  rcases eq_or_ne (F univ) 0 with h0 | h0
  · exact chainingFunctional_le_of_forall_dist_le_zero (fun s t => by simpa [h0] using hdist s t) _
  have hr : 0 < (F univ).toReal / c := div_pos (ENNReal.toReal_pos h0 hfin) hc
  refine (chainingFunctional_le_of_forall_dist_le hF hc hα hα2 h0 hfin hr hdist fun n A hA =>
    h _ (by positivity) A fun s hs t ht =>
      (hA s hs t ht).trans_eq (by rw [pow_succ]; field_simp)).trans_eq ?_
  nth_rw 3 [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **Talagrand's partitioning scheme** (van Handel, Theorem 6.38). If a monotone functional `F`
satisfies the growth condition at all scales, then `γ_α(T) ≤ (2 + 4 / α) / c * F(T)`. -/
theorem chainingFunctional_le_of_hasSeparatedGrowthAt {α : ℝ≥0} (hF : Monotone F) (hc : 0 < c)
    (hα : 0 < α) (hα2 : α ≤ 1 / 2) (h : ∀ ε, 0 < ε → HasSeparatedGrowthAt F c α ε) :
    chainingFunctional α T ≤ ENNReal.ofReal ((2 + 4 / α) / c) * F univ :=
  chainingFunctional_le_of_hasSeparatedGrowthOn hF hc hα hα2 fun ε hε A _ => h ε hε A

/-- **Talagrand's partitioning scheme at the scales `α ^ n`.** The growth condition at the scales
`α ^ n`, `n ∈ ℤ`, is enough, with the larger constant `4 / (c α²)`. -/
theorem chainingFunctional_le_of_hasSeparatedGrowthAt_zpow {α : ℝ≥0} (hF : Monotone F) (hc : 0 < c)
    (hα : 0 < α) (hα2 : α ≤ 1 / 2) (h : ∀ n : ℤ, HasSeparatedGrowthAt F c α ((α : ℝ) ^ n)) :
    chainingFunctional α T ≤ ENNReal.ofReal (4 / (c * α ^ 2)) * F univ := by
  have hα' : (0 : ℝ) < α := hα
  have hα2' : (α : ℝ) ≤ 1 / 2 := by exact_mod_cast hα2
  rcases eq_or_ne (F univ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hscale {x : ℝ} (hx : 0 < x) : ∃ n : ℤ, (α : ℝ) ^ n < x ∧ x * α ≤ (α : ℝ) ^ n := by
    obtain ⟨n, hn, hn'⟩ := exists_mem_Ioc_zpow hx ((one_lt_inv₀ hα').2 (by linarith))
    rw [zpow_add_one₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hα'] at hn'
    exact ⟨-n, by rwa [zpow_neg, ← inv_zpow], by rwa [zpow_neg, ← inv_zpow]⟩
  have hdist (s t : T) : dist s t ≤ 2 * ((F univ).toReal / (c * α)) := by
    rcases (dist_nonneg (x := s) (y := t)).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    obtain ⟨n, hn, hn'⟩ := hscale h0
    have h1 := mul_le_toReal_of_hasSeparatedGrowthOn_pair hF hfin (by positivity) (h n {s, t}) hn hc
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith only [h1, mul_le_mul_of_nonneg_left hn' hc.le, mul_pos hc (mul_pos h0 hα')]
  rcases eq_or_ne (F univ) 0 with h0 | h0
  · exact chainingFunctional_le_of_forall_dist_le_zero (fun s t => by simpa [h0] using hdist s t) _
  have hM0 := ENNReal.toReal_pos h0 hfin
  obtain ⟨n, hn, hn'⟩ := hscale (x := (F univ).toReal / (c * α ^ 2)) (by positivity)
  have hr : (F univ).toReal / (c * α) ≤ (α : ℝ) ^ n := by
    refine le_of_eq_of_le ?_ hn'
    field_simp
  refine (chainingFunctional_le_of_forall_dist_le hF hc hα hα2 h0 hfin (r := (α : ℝ) ^ n)
    (by positivity) (fun s t => (hdist s t).trans (by gcongr)) fun m A _ => ?_).trans ?_
  · have := h (n + (m + 1 : ℕ)) A
    rwa [zpow_add₀ hα'.ne', zpow_natCast] at this
  nth_rw 2 [← ENNReal.ofReal_toReal hfin]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 4 / (c * α) * (F univ).toReal ≤ 2 * ((F univ).toReal / (c * α ^ 2)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hα2' (by positivity :
      0 ≤ 4 * (F univ).toReal * (c * α))]
  refine (add_le_add (mul_le_mul_of_nonneg_left hn.le zero_le_two) h1).trans_eq ?_
  ring

end Metric

end
