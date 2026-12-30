/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Vertex isoperimetry in the weighted hypercube

Give the subset `t` of a finite set `s` the weight `(∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i`, for
nonnegative numbers `p i` and `q i`. For `p i + q i = 1` this is the law of a random set with
independent elements, and for `p = q = 1` it is the counting measure. Let `M k` be the total weight
of the sets with `k` elements.

This file proves that balls around the empty set have the smallest neighbourhoods. If a family has
at least the weight `M 0 + ⋯ + M (k - 1) + φ M k` with `φ ∈ [0, 1]`, then the sets at distance at
most `1` from the family have at least the weight `M 0 + ⋯ + M k + φ M (k + 1)`. The family is a
lower set, or it is arbitrary and `p = q`. The proof is an induction on `s`. It uses only that the
sequence `M` is log-concave, which is also proved here.

## Main results

* `Finset.sum_powersetCard_mul_le_sum_powersetCard_mul`: the sequence `M` is log-concave.
* `Finset.sum_range_add_mul_le_sum_filter_symmDiff_le_one`: the isoperimetric inequality.
* `Finset.sum_range_add_mul_le_sum_filter_symmDiff_le`: its iteration, for distance at most `r`.
* `Finset.sum_powersetCard_le_sum_filter_symmDiff_eq_one`: the form for the vertex boundary.
* `Finset.sum_range_choose_le_card_filter_symmDiff_le`: the case of the counting measure, which is
  the form of Harper's theorem for the size of a ball.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combinatorial Theory
  **1** (1966), 385–393.
* B. Bollobás and I. Leader, *Isoperimetric inequalities and fractional set systems*, J. Combin.
  Theory Ser. A **56** (1991), 63–74.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 7.6, Corollary 7.7 and Theorem 7.8.
-/

public section

open scoped symmDiff

namespace Finset

variable {ι K : Type*} [DecidableEq ι]

section Weights

variable [CommSemiring K] (p q : ι → K)

/-- The weight of a family of subsets of `insert a s` splits by membership of `a`. -/
theorem sum_prod_mul_prod_sdiff_insert {a : ι} {s : Finset ι} (ha : a ∉ s)
    (𝒜 : Finset (Finset ι)) :
    ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ insert a s \ t, q i =
      q a * ∑ t ∈ 𝒜.nonMemberSubfamily a, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        p a * ∑ t ∈ 𝒜.memberSubfamily a, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
  rw [← sum_filter_add_sum_filter_not 𝒜 (fun t ↦ a ∉ t), mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hat : a ∉ t := (mem_filter.1 ht).2
    rw [insert_sdiff_of_notMem _ hat, prod_insert fun h ↦ ha (mem_sdiff.1 h).1]
    ring
  · refine sum_nbij' (fun t ↦ t.erase a) (fun t ↦ insert a t) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, not_not] at ht
      simp [mem_memberSubfamily, insert_erase ht.2, ht.1]
    · intro t ht
      simpa using (mem_memberSubfamily.1 ht).1
    · intro t ht
      simp only [mem_filter, not_not] at ht
      exact insert_erase ht.2
    · intro t ht
      exact erase_insert (mem_memberSubfamily.1 ht).2
    · intro t ht
      simp only [mem_filter, not_not] at ht
      rw [← mul_prod_erase t p ht.2, show insert a s \ t = s \ t.erase a by
        ext i
        by_cases hi : i = a <;> simp [hi, ha, ht.2]]
      ring

/-- The total weight of the sets with `k + 1` elements, after adding an element. -/
theorem sum_powersetCard_insert_succ {a : ι} {s : Finset ι} (ha : a ∉ s) (k : ℕ) :
    ∑ t ∈ (insert a s).powersetCard (k + 1), (∏ i ∈ t, p i) * ∏ i ∈ insert a s \ t, q i =
      q a * ∑ t ∈ s.powersetCard (k + 1), (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        p a * ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
  rw [sum_prod_mul_prod_sdiff_insert p q ha]
  congr 3
  · ext t
    simp only [mem_nonMemberSubfamily, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(subset_insert_iff_of_notMem h3).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (subset_insert _ _), h2⟩, fun h ↦ ha (h1 h)⟩
  · ext t
    simp only [mem_memberSubfamily, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [card_insert_of_notMem h3] at h2
      exact ⟨(insert_subset_insert_iff h3).1 h1, by omega⟩
    · rintro ⟨h1, h2⟩
      have h3 : a ∉ t := fun h ↦ ha (h1 h)
      exact ⟨⟨insert_subset_insert _ h1, by rw [card_insert_of_notMem h3, h2]⟩, h3⟩

/-- The total weight of the empty set, after adding an element. -/
theorem sum_powersetCard_insert_zero {a : ι} {s : Finset ι} (ha : a ∉ s) :
    ∑ t ∈ (insert a s).powersetCard 0, (∏ i ∈ t, p i) * ∏ i ∈ insert a s \ t, q i =
      q a * ∑ t ∈ s.powersetCard 0, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
  simp [prod_insert ha]

end Weights

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {p q : ι → K} {s : Finset ι}

/-- The weights are nonnegative. -/
private theorem prod_mul_prod_sdiff_nonneg (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    {t : Finset ι} (ht : t ⊆ s) : 0 ≤ (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i :=
  mul_nonneg (prod_nonneg fun i hi ↦ hp i (ht hi))
    (prod_nonneg fun i hi ↦ hq i (mem_sdiff.1 hi).1)

/-- Log-concavity is preserved by the recursion for the weights of the levels, which is the
convolution with a sequence of two nonnegative numbers. -/
private theorem mul_le_mul_of_recursion {M M' : ℕ → K} {c d : K} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h0 : ∀ k, 0 ≤ M k) (hM : ∀ ⦃i j⦄, i ≤ j → M i * M (j + 2) ≤ M (i + 1) * M (j + 1))
    (hzero : M' 0 = d * M 0) (hsucc : ∀ k, M' (k + 1) = d * M (k + 1) + c * M k) {i j : ℕ}
    (hij : i ≤ j) : M' i * M' (j + 2) ≤ M' (i + 1) * M' (j + 1) := by
  have h1 := mul_le_mul_of_nonneg_left (hM hij) (mul_nonneg hd hd)
  rw [hsucc, hsucc, hsucc]
  rcases i with _ | i
  · rw [hzero]
    have h2 := mul_nonneg (mul_nonneg hd hc) (mul_nonneg (h0 1) (h0 j))
    have h3 := mul_nonneg (mul_nonneg hc hc) (mul_nonneg (h0 0) (h0 j))
    linear_combination h1 + h2 + h3
  · obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have hij' : i ≤ j := by omega
    have h2 := mul_le_mul_of_nonneg_left (hM hij') (mul_nonneg hc hc)
    have h3 : M i * M (j + 1 + 2) ≤ M (i + 2) * M (j + 1) := by
      refine (hM (by omega : i ≤ j + 1)).trans ?_
      rcases hij'.eq_or_lt with rfl | hlt
      · exact (mul_comm _ _).le
      · exact hM (by omega : i + 1 ≤ j)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd hc)
    rw [hsucc]
    linear_combination h1 + h2 + h4

/-- **The weights of the levels of the cube are log-concave**, with no internal zeros: for
`i ≤ j`, `M i * M (j + 2) ≤ M (i + 1) * M (j + 1)`. For `p i + q i = 1` this says that the number of
successes in independent trials has a log-concave law. -/
theorem sum_powersetCard_mul_le_sum_powersetCard_mul (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) {i j : ℕ} (hij : i ≤ j) :
    (∑ t ∈ s.powersetCard i, (∏ x ∈ t, p x) * ∏ x ∈ s \ t, q x) *
        ∑ t ∈ s.powersetCard (j + 2), (∏ x ∈ t, p x) * ∏ x ∈ s \ t, q x ≤
      (∑ t ∈ s.powersetCard (i + 1), (∏ x ∈ t, p x) * ∏ x ∈ s \ t, q x) *
        ∑ t ∈ s.powersetCard (j + 1), (∏ x ∈ t, p x) * ∏ x ∈ s \ t, q x := by
  induction s using Finset.induction_on generalizing i j with
  | empty =>
    have h (k : ℕ) : powersetCard (k + 1) (∅ : Finset ι) = ∅ := powersetCard_eq_empty.2 (by simp)
    simp [h]
  | insert a s ha ih =>
    have hp' : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ hp i (mem_insert_of_mem hi)
    have hq' : ∀ i ∈ s, 0 ≤ q i := fun i hi ↦ hq i (mem_insert_of_mem hi)
    exact mul_le_mul_of_recursion
      (M := fun k ↦ ∑ t ∈ s.powersetCard k, (∏ x ∈ t, p x) * ∏ x ∈ s \ t, q x)
      (M' := fun k ↦ ∑ t ∈ (insert a s).powersetCard k,
        (∏ x ∈ t, p x) * ∏ x ∈ insert a s \ t, q x)
      (hp a (mem_insert_self a s)) (hq a (mem_insert_self a s))
      (fun k ↦ sum_nonneg fun t ht ↦
        prod_mul_prod_sdiff_nonneg hp' hq' (mem_powersetCard.1 ht).1)
      (fun i j h ↦ ih hp' hq' h) (sum_powersetCard_insert_zero p q ha)
      (sum_powersetCard_insert_succ p q ha) hij

/-- The main case of the numerical part of the induction step: both halves of the family are close
to the extremal case, so that `a` and `b` lie in one of two neighbouring pieces. -/
private theorem add_mul_le_of_log_concave_of_lt {F x₀ x₁ x₂ φ c d a b α β : K} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hlc : x₀ * x₂ ≤ x₁ * x₁) (hx₂ : 0 ≤ x₂)
    (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (hba : b ≤ a) (ha : a < F + φ * x₁)
    (hbs : F - x₀ + φ * x₀ ≤ b)
    (hcb : d * (F + φ * x₁ - a) ≤ c * (b - (F - x₀ + φ * x₀)))
    (hα : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → F + ψ * x₁ ≤ a → F + x₁ + ψ * x₂ ≤ α)
    (hα' : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → a < F → F - x₀ + ψ * x₀ ≤ a → F + ψ * x₁ ≤ α)
    (hβ : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → F + ψ * x₁ ≤ b → F + x₁ + ψ * x₂ ≤ β)
    (hβ' : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → b < F → F - x₀ + ψ * x₀ ≤ b → F + ψ * x₁ ≤ β) :
    d * (F + x₁ + φ * x₂) + c * (F + φ * x₁) ≤ d * α + c * β := by
  have hφx₀ : 0 ≤ φ * x₀ := mul_nonneg hφ₀ hx₀
  -- coordinates in the two pieces
  have hright {z : K} (hz : F ≤ z) (hza : z ≤ a) : ∃ ψ, 0 ≤ ψ ∧ ψ ≤ 1 ∧ z = F + ψ * x₁ := by
    have hx : 0 < x₁ := hx₁.lt_of_ne fun h0 ↦ by simp [← h0] at ha; linarith
    refine ⟨(z - F) / x₁, div_nonneg (sub_nonneg.2 hz) hx₁, (div_le_one hx).2 ?_, ?_⟩
    · nlinarith only [hza, ha, hφ₁, hx]
    · field_simp
      ring
  have hleft {z : K} (hz : z < F) (hbz : b ≤ z) :
      0 < x₀ ∧ ∃ ψ, 0 ≤ ψ ∧ ψ ≤ 1 ∧ z = F - x₀ + ψ * x₀ := by
    have hx : 0 < x₀ := by linarith
    refine ⟨hx, (z - F + x₀) / x₀, div_nonneg (by linarith) hx₀, (div_le_one hx).2 (by linarith),
      ?_⟩
    field_simp
    ring
  rcases le_or_gt F b with hFb | hFb
  · have hx : 0 < x₁ := hx₁.lt_of_ne fun h0 ↦ by simp [← h0] at ha; linarith
    obtain ⟨ψ, hψ₀, hψ₁, rfl⟩ := hright (hFb.trans hba) le_rfl
    obtain ⟨χ, hχ₀, hχ₁, rfl⟩ := hright hFb hba
    have h1 := mul_le_mul_of_nonneg_left (hα ψ hψ₀ hψ₁ le_rfl) hd
    have h2 := mul_le_mul_of_nonneg_left (hβ χ hχ₀ hχ₁ le_rfl) hc
    have h3 : d * (φ - ψ) * x₂ ≤ c * ((1 - φ) * x₁ + χ * x₂) := by
      refine le_of_mul_le_mul_right ?_ hx
      have h4 := mul_le_mul_of_nonneg_left hcb hx₂
      have h5 := mul_le_mul_of_nonneg_left hlc (mul_nonneg hc (sub_nonneg.2 hφ₁))
      linear_combination h4 + h5
    linear_combination h1 + h2 + h3
  obtain ⟨hx, χ, hχ₀, hχ₁, hχ⟩ := hleft hFb le_rfl
  have h2 := mul_le_mul_of_nonneg_left (hβ' χ hχ₀ hχ₁ hFb hχ.ge) hc
  rcases le_or_gt F a with hFa | hFa
  · have hx' : 0 < x₁ := hx₁.lt_of_ne fun h0 ↦ by simp [← h0] at ha; linarith
    obtain ⟨ψ, hψ₀, hψ₁, hψ⟩ := hright hFa le_rfl
    have h1 := mul_le_mul_of_nonneg_left (hα ψ hψ₀ hψ₁ hψ.ge) hd
    have hφχ : 0 ≤ χ - φ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ (χ - φ) * x₀) hx
    have h3 : d * (φ - ψ) * x₂ ≤ c * (χ - φ) * x₁ := by
      refine le_of_mul_le_mul_right ?_ hx'
      rw [hψ, hχ] at hcb
      have h4 := mul_le_mul_of_nonneg_left hcb hx₂
      have h5 := mul_le_mul_of_nonneg_left hlc (mul_nonneg hc hφχ)
      linear_combination h4 + h5
    linear_combination h1 + h2 + h3
  · obtain ⟨-, ψ, hψ₀, hψ₁, hψ⟩ := hleft hFa hba
    have h1 := mul_le_mul_of_nonneg_left (hα' ψ hψ₀ hψ₁ hFa hψ.ge) hd
    have h3 : d * ((1 - ψ) * x₁ + φ * x₂) ≤ c * (χ - φ) * x₁ := by
      refine le_of_mul_le_mul_right ?_ hx
      rw [hψ, hχ] at hcb
      have h4 := mul_le_mul_of_nonneg_left hcb hx₁
      have h5 := mul_le_mul_of_nonneg_left hlc (mul_nonneg hd hφ₀)
      linear_combination h4 + h5
    linear_combination h1 + h2 + h3

/-- The numerical part of the induction step. The numbers `a` and `b` are the weights of the two
halves of a family, `α` and `β` are lower bounds for the weights of their neighbourhoods, and `x₀`,
`x₁`, `x₂` are the weights of three consecutive levels. -/
private theorem add_mul_le_of_log_concave {F x₀ x₁ x₂ φ c d a b α β y : K} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hF : x₀ ≤ F) (hlc : x₀ * x₂ ≤ x₁ * x₁)
    (hx₂ : 0 ≤ x₂) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (hba : b ≤ a) (hpos : 0 < d * a + c * b)
    (h : d * (F + φ * x₁) + c * (F - x₀ + φ * x₀) ≤ d * a + c * b)
    (hα : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → F + ψ * x₁ ≤ a → F + x₁ + ψ * x₂ ≤ α)
    (hα' : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → a < F → F - x₀ + ψ * x₀ ≤ a → F + ψ * x₁ ≤ α)
    (hβ : 0 < b → ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → F + ψ * x₁ ≤ b → F + x₁ + ψ * x₂ ≤ β)
    (hβ' : 0 < b → ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → b < F → F - x₀ + ψ * x₀ ≤ b → F + ψ * x₁ ≤ β)
    (hb₀ : 0 ≤ b) (hβy : β ≤ y) (hay : a ≤ y) :
    d * (F + x₁ + φ * x₂) + c * (F + φ * x₁) ≤ d * α + c * y := by
  rcases le_or_gt (F + φ * x₁) a with ha | ha
  · exact add_le_add (mul_le_mul_of_nonneg_left (hα φ hφ₀ hφ₁ ha) hd)
      (mul_le_mul_of_nonneg_left (ha.trans hay) hc)
  have hφx₀ : 0 ≤ φ * x₀ := mul_nonneg hφ₀ hx₀
  -- the weight `b` of the smaller half is larger than in the extremal case
  have hcb : d * (F + φ * x₁ - a) ≤ c * (b - (F - x₀ + φ * x₀)) := by linear_combination h
  have hda : 0 ≤ d * (F + φ * x₁ - a) := mul_nonneg hd (sub_pos.2 ha).le
  have hc₀ : 0 < c := hc.lt_of_ne fun h0 ↦ by
    rw [← h0, zero_mul] at hcb
    have hd₀ : d = 0 := (mul_eq_zero.1 (le_antisymm hcb hda)).resolve_right (sub_pos.2 ha).ne'
    simp [← h0, hd₀] at hpos
  have hbs : F - x₀ + φ * x₀ ≤ b := sub_nonneg.1 (nonneg_of_mul_nonneg_right (hda.trans hcb) hc₀)
  have hb : 0 < b := hb₀.lt_of_ne fun h0 ↦ by
    have hz : c * (b - (F - x₀ + φ * x₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
    have hd₀ : d = 0 :=
      (mul_eq_zero.1 (le_antisymm (hcb.trans hz) hda)).resolve_right (sub_pos.2 ha).ne'
    simp [← h0, hd₀] at hpos
  exact (add_mul_le_of_log_concave_of_lt hc hd hx₀ hx₁ hlc hx₂ hφ₀ hφ₁ hba ha hbs hcb hα hα'
    (hβ hb) (hβ' hb)).trans (by gcongr)

/-- The induction step for sequences: `M` are the weights of the levels for a set, and `M'` those
after adding an element with the weights `c` and `d`. -/
private theorem sum_range_add_mul_le_of_recursion {M M' : ℕ → K} {c d a b α β y φ : K}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h0 : ∀ k, 0 ≤ M k)
    (hM : ∀ k, M k * M (k + 2) ≤ M (k + 1) * M (k + 1)) (hzero : M' 0 = d * M 0)
    (hsucc : ∀ k, M' (k + 1) = d * M (k + 1) + c * M k) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (hpos : 0 < d * a + c * b)
    (hα : ∀ k ψ, 0 ≤ ψ → ψ ≤ 1 → ∑ j ∈ range k, M j + ψ * M k ≤ a →
      ∑ j ∈ range (k + 1), M j + ψ * M (k + 1) ≤ α)
    (hβ : 0 < b → ∀ k ψ, 0 ≤ ψ → ψ ≤ 1 → ∑ j ∈ range k, M j + ψ * M k ≤ b →
      ∑ j ∈ range (k + 1), M j + ψ * M (k + 1) ≤ β)
    (hβy : β ≤ y) (hay : a ≤ y) {k : ℕ}
    (h : ∑ j ∈ range k, M' j + φ * M' k ≤ d * a + c * b) :
    ∑ j ∈ range (k + 1), M' j + φ * M' (k + 1) ≤ d * α + c * y := by
  have hsum (k : ℕ) : ∑ j ∈ range (k + 1), M' j =
      d * ∑ j ∈ range (k + 1), M j + c * ∑ j ∈ range k, M j := by
    rw [sum_range_succ', sum_range_succ' _ k, hzero]
    simp only [hsucc, sum_add_distrib, ← mul_sum]
    ring
  have hF (k : ℕ) : 0 ≤ ∑ j ∈ range k, M j := sum_nonneg fun j _ ↦ h0 j
  have hα₁ : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → ∑ j ∈ range k, M j + ψ * M k ≤ a →
      ∑ j ∈ range k, M j + M k + ψ * M (k + 1) ≤ α := by
    simpa only [sum_range_succ] using hα k
  have hβ₁ (hb : 0 < b) : ∀ ψ, 0 ≤ ψ → ψ ≤ 1 → ∑ j ∈ range k, M j + ψ * M k ≤ b →
      ∑ j ∈ range k, M j + M k + ψ * M (k + 1) ≤ β := by
    simpa only [sum_range_succ] using hβ hb k
  rcases k with _ | k
  · have key := add_mul_le_of_log_concave (F := 0) (x₀ := 0) (x₁ := M 0) (x₂ := M 1) hc hd le_rfl
      (h0 0) le_rfl (by simpa using mul_nonneg (h0 0) (h0 0)) (h0 1) hφ₀ hφ₁ hba hpos
      (by simpa [hzero, mul_left_comm] using h) (by simpa using hα₁)
      (fun _ _ _ ha ↦ absurd (hb.trans hba) ha.not_ge) (by simpa using hβ₁)
      (fun _ _ _ _ hb' ↦ absurd hb hb'.not_ge) hb hβy hay
    rw [hsum, hsucc]
    simp only [zero_add, sum_range_one, sum_range_zero, mul_zero, add_zero] at key ⊢
    linear_combination key
  · have hprev : ∑ j ∈ range (k + 1), M j - M k = ∑ j ∈ range k, M j := by
      rw [sum_range_succ, add_sub_cancel_right]
    rw [hsum, hsucc] at h
    have key := add_mul_le_of_log_concave (F := ∑ j ∈ range (k + 1), M j) (x₀ := M k)
      (x₁ := M (k + 1)) (x₂ := M (k + 2)) hc hd (h0 k) (h0 _)
      (by linarith [hF k]) (hM k) (h0 _) hφ₀ hφ₁ hba hpos
      (by rw [hprev]; linear_combination h) hα₁
      (fun ψ h₀ h₁ _ hψ ↦ hα k ψ h₀ h₁ (by rwa [hprev] at hψ)) hβ₁
      (fun hb ψ h₀ h₁ _ hψ ↦ hβ hb k ψ h₀ h₁ (by rwa [hprev] at hψ)) hb hβy hay
    rw [hsum, hsucc, sum_range_succ _ (k + 1)]
    linear_combination key

/-- The neighbourhood of a family contains, on both sides of the coordinate `a`, the neighbourhood
of that half of the family and the other half. -/
private theorem subset_subfamily_filter_symmDiff {a : ι} (ha : a ∉ s) {𝒜 : Finset (Finset ι)}
    (h𝒜 : 𝒜 ⊆ (insert a s).powerset) :
    ({t ∈ s.powerset | ∃ u ∈ 𝒜.nonMemberSubfamily a, #(t ∆ u) ≤ 1} ∪ 𝒜.memberSubfamily a ⊆
      nonMemberSubfamily a {t ∈ (insert a s).powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1}) ∧
    ({t ∈ s.powerset | ∃ u ∈ 𝒜.memberSubfamily a, #(t ∆ u) ≤ 1} ∪ 𝒜.nonMemberSubfamily a ⊆
      memberSubfamily a {t ∈ (insert a s).powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1}) := by
  have h1 {t : Finset ι} (ht : a ∉ t) : t ∆ insert a t = {a} := by
    ext i
    by_cases hi : i = a <;> simp [mem_symmDiff, hi, ht]
  constructor <;> refine union_subset (fun t ht ↦ ?_) fun t ht ↦ ?_
  · obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 ht
    have hts := mem_powerset.1 hts
    exact mem_nonMemberSubfamily.2 ⟨mem_filter.2 ⟨mem_powerset.2 (hts.trans (subset_insert a s)),
      u, (mem_nonMemberSubfamily.1 hu).1, htu⟩, fun h ↦ ha (hts h)⟩
  · obtain ⟨ht, hat⟩ := mem_memberSubfamily.1 ht
    exact mem_nonMemberSubfamily.2 ⟨mem_filter.2 ⟨mem_powerset.2
      ((subset_insert a t).trans (mem_powerset.1 (h𝒜 ht))), _, ht, by simp [h1 hat]⟩, hat⟩
  · obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 ht
    have hts := mem_powerset.1 hts
    obtain ⟨hu, hau⟩ := mem_memberSubfamily.1 hu
    have hat : a ∉ t := fun h ↦ ha (hts h)
    have h2 : insert a t ∆ insert a u = t ∆ u := by
      ext i
      by_cases hi : i = a <;> simp [mem_symmDiff, hi, hat, hau]
    exact mem_memberSubfamily.2 ⟨mem_filter.2 ⟨mem_powerset.2 (insert_subset_insert a hts), _, hu,
      by rwa [h2]⟩, hat⟩
  · obtain ⟨ht, hat⟩ := mem_nonMemberSubfamily.1 ht
    exact mem_memberSubfamily.2 ⟨mem_filter.2 ⟨mem_powerset.2
      (insert_subset (mem_insert_self a s) (mem_powerset.1 (h𝒜 ht))), t, ht, by
        simp [symmDiff_comm _ t, h1 hat]⟩, hat⟩

/-- Both halves of a family of subsets of `insert a s` are families of subsets of `s`. -/
private theorem subfamily_subset_powerset {a : ι} {𝒜 : Finset (Finset ι)}
    (h𝒜 : 𝒜 ⊆ (insert a s).powerset) :
    𝒜.nonMemberSubfamily a ⊆ s.powerset ∧ 𝒜.memberSubfamily a ⊆ s.powerset := by
  constructor <;> intro t ht
  · obtain ⟨ht, hat⟩ := mem_nonMemberSubfamily.1 ht
    exact mem_powerset.2 ((subset_insert_iff_of_notMem hat).1 (mem_powerset.1 (h𝒜 ht)))
  · obtain ⟨ht, hat⟩ := mem_memberSubfamily.1 ht
    exact mem_powerset.2 ((insert_subset_insert_iff hat).1 (mem_powerset.1 (h𝒜 ht)))

/-- The induction step for families: `ℬ` is the heavier and `𝒞` the lighter half of the family, and
`Y` is the weight of the part of the neighbourhood on the side of `𝒞`. -/
private theorem sum_range_add_mul_le_of_halves (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    {M' : ℕ → K} {c d φ Y : K} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hzero : M' 0 = d * ∑ t ∈ s.powersetCard 0, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i)
    (hsucc : ∀ k, M' (k + 1) =
      d * ∑ t ∈ s.powersetCard (k + 1), (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        c * ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i)
    {ℬ 𝒞 : Finset (Finset ι)} (h𝒞 : 𝒞 ⊆ s.powerset)
    (ih : ∀ 𝒟 ∈ ({ℬ, 𝒞} : Finset (Finset (Finset ι))),
      0 < ∑ t ∈ 𝒟, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i → ∀ (k : ℕ) (ψ : K), 0 ≤ ψ → ψ ≤ 1 →
      ∑ j ∈ range k, ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
          ψ * ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
        ∑ t ∈ 𝒟, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i →
      ∑ j ∈ range (k + 1), ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
          ψ * ∑ t ∈ s.powersetCard (k + 1), (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
        ∑ t ∈ s.powerset with ∃ u ∈ 𝒟, #(t ∆ u) ≤ 1, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i)
    (hle : ∑ t ∈ 𝒞, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
      ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i)
    (hpos : 0 < d * ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
      c * ∑ t ∈ 𝒞, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i)
    (hY𝒞 : ∑ t ∈ s.powerset with ∃ u ∈ 𝒞, #(t ∆ u) ≤ 1, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤ Y)
    (hYℬ : ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤ Y) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) {k : ℕ}
    (h : ∑ j ∈ range k, M' j + φ * M' k ≤ d * ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
      c * ∑ t ∈ 𝒞, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) :
    ∑ j ∈ range (k + 1), M' j + φ * M' (k + 1) ≤
      d * ∑ t ∈ s.powerset with ∃ u ∈ ℬ, #(t ∆ u) ≤ 1, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        c * Y := by
  have h𝒞₀ : 0 ≤ ∑ t ∈ 𝒞, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i :=
    sum_nonneg fun t ht ↦ prod_mul_prod_sdiff_nonneg hp hq (mem_powerset.1 (h𝒞 ht))
  have hℬ : 0 < ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
    refine (h𝒞₀.trans hle).lt_of_ne fun h0 ↦ hpos.ne' ?_
    rw [← h0, le_antisymm (hle.trans_eq h0.symm) h𝒞₀, mul_zero, mul_zero, add_zero]
  exact sum_range_add_mul_le_of_recursion
    (M := fun k ↦ ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) hc hd
    (fun k ↦ sum_nonneg fun t ht ↦ prod_mul_prod_sdiff_nonneg hp hq (mem_powersetCard.1 ht).1)
    (fun k ↦ sum_powersetCard_mul_le_sum_powersetCard_mul hp hq (le_refl k)) hzero hsucc hφ₀ hφ₁
    h𝒞₀ hle hpos (ih ℬ (by simp) hℬ) (ih 𝒞 (by simp)) hY𝒞 hYℬ h

/-- **Vertex isoperimetry in the weighted cube.** Give `t ⊆ s` the weight
`(∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i` and let `M k` be the total weight of the sets with `k` elements.
Let `𝒜` be a family of subsets of `s` with positive weight, which is a lower set, or arbitrary if
`p = q`. If the weight of `𝒜` is at least `M 0 + ⋯ + M (k - 1) + φ M k` with `φ ∈ [0, 1]`, then the
weight of the sets at distance at most `1` from `𝒜` is at least `M 0 + ⋯ + M k + φ M (k + 1)`.
For `φ = 0` there is equality for the ball `𝒜 = {t | #t < k}`. -/
theorem sum_range_add_mul_le_sum_filter_symmDiff_le_one (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) {𝒜 : Finset (Finset ι)} (h𝒜 : 𝒜 ⊆ s.powerset)
    (hlow : IsLowerSet (𝒜 : Set (Finset ι)) ∨ ∀ i ∈ s, p i = q i)
    (hpos : 0 < ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) {k : ℕ} {φ : K} (hφ₀ : 0 ≤ φ)
    (hφ₁ : φ ≤ 1)
    (h : ∑ j ∈ range k, ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        φ * ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
      ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) :
    ∑ j ∈ range (k + 1), ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        φ * ∑ t ∈ s.powersetCard (k + 1), (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
      ∑ t ∈ s.powerset with ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
  induction s using Finset.induction_on generalizing 𝒜 k φ with
  | empty =>
    have hM (k : ℕ) : powersetCard (k + 1) (∅ : Finset ι) = ∅ := powersetCard_eq_empty.2 (by simp)
    have hne : 𝒜 = {∅} := (subset_singleton_iff.1 h𝒜).resolve_left fun h0 ↦ by simp [h0] at hpos
    simp [hM, hne, sum_range_succ', filter_singleton]
  | insert a s ha ih =>
    have hp' : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ hp i (mem_insert_of_mem hi)
    have hq' : ∀ i ∈ s, 0 ≤ q i := fun i hi ↦ hq i (mem_insert_of_mem hi)
    have hpa : 0 ≤ p a := hp a (mem_insert_self a s)
    have hqa : 0 ≤ q a := hq a (mem_insert_self a s)
    obtain ⟨hs₀, hs₁⟩ := subfamily_subset_powerset h𝒜
    obtain ⟨hN₀, hN₁⟩ := subset_subfamily_filter_symmDiff ha h𝒜
    have hmono {ℬ 𝒞 : Finset (Finset ι)} (h : ℬ ⊆ 𝒞) (h𝒞 : 𝒞 ⊆ s.powerset) :
        ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
          ∑ t ∈ 𝒞, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i :=
      sum_le_sum_of_subset_of_nonneg h fun t ht _ ↦
        prod_mul_prod_sdiff_nonneg hp' hq' (mem_powerset.1 (h𝒞 ht))
    obtain ⟨hP₀, hP₁⟩ := subfamily_subset_powerset (s := s)
      (filter_subset (fun t ↦ ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1) (insert a s).powerset)
    have ih' : ∀ 𝒟 ∈ ({𝒜.nonMemberSubfamily a, 𝒜.memberSubfamily a} : Finset (Finset (Finset ι))),
        𝒟 ⊆ s.powerset ∧ (IsLowerSet (𝒟 : Set (Finset ι)) ∨ ∀ i ∈ s, p i = q i) := by
      simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hs₀, hlow.imp (·.nonMemberSubfamily) fun h i hi ↦ h i (mem_insert_of_mem hi)⟩,
        hs₁, hlow.imp (·.memberSubfamily) fun h i hi ↦ h i (mem_insert_of_mem hi)⟩
    have horder : ∑ t ∈ 𝒜.memberSubfamily a, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
          ∑ t ∈ 𝒜.nonMemberSubfamily a, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ∨
        p a = q a ∧ ∑ t ∈ 𝒜.nonMemberSubfamily a, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
          ∑ t ∈ 𝒜.memberSubfamily a, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
      rcases hlow with hlow | hpq
      · exact .inl (hmono hlow.memberSubfamily_subset_nonMemberSubfamily hs₀)
      · exact (le_total _ _).imp_right fun h ↦ ⟨hpq a (mem_insert_self a s), h⟩
    rw [sum_prod_mul_prod_sdiff_insert p q ha 𝒜] at hpos h
    refine le_of_le_of_eq ?_ (sum_prod_mul_prod_sdiff_insert p q ha _).symm
    rcases horder with hle | ⟨hpq, hle⟩
    · exact (sum_range_add_mul_le_of_halves hp' hq' hpa hqa
        (sum_powersetCard_insert_zero p q ha) (sum_powersetCard_insert_succ p q ha) hs₁
        (fun 𝒟 h𝒟 h k ψ ↦ ih hp' hq' (ih' 𝒟 h𝒟).1 (ih' 𝒟 h𝒟).2 h) hle hpos
        (hmono (subset_union_left.trans hN₁) hP₁) (hmono (subset_union_right.trans hN₁) hP₁)
        hφ₀ hφ₁ h).trans (add_le_add (mul_le_mul_of_nonneg_left
          (hmono (subset_union_left.trans hN₀) hP₀) hqa) le_rfl)
    · rw [add_comm (q a * _)] at hpos h ⊢
      exact (sum_range_add_mul_le_of_halves hp' hq' hqa hpa
        (by rw [sum_powersetCard_insert_zero p q ha, hpq])
        (fun k ↦ by rw [sum_powersetCard_insert_succ p q ha, hpq]) hs₀
        (fun 𝒟 h𝒟 h k ψ ↦ ih hp' hq' (ih' 𝒟 (by rwa [pair_comm])).1
          (ih' 𝒟 (by rwa [pair_comm])).2 h) hle hpos
        (hmono (subset_union_left.trans hN₀) hP₀) (hmono (subset_union_right.trans hN₀) hP₀)
        hφ₀ hφ₁ h).trans (add_le_add (mul_le_mul_of_nonneg_left
          (hmono (subset_union_left.trans hN₁) hP₁) hpa) le_rfl)

/-- The neighbourhoods of a lower set are lower sets. -/
private theorem isLowerSet_filter_symmDiff {𝒜 : Finset (Finset ι)}
    (h𝒜 : IsLowerSet (𝒜 : Set (Finset ι))) (r : ℕ) :
    IsLowerSet ((({t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r}) : Finset (Finset ι)) :
      Set (Finset ι)) := by
  intro t t' htt' ht
  obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 (mem_coe.1 ht)
  refine mem_coe.2 (mem_filter.2 ⟨mem_powerset.2 (htt'.trans (mem_powerset.1 hts)), u ∩ t',
    h𝒜 inter_subset_left hu, (card_le_card fun i hi ↦ ?_).trans htu⟩)
  have := @htt' i
  simp only [mem_symmDiff, mem_inter] at hi ⊢
  tauto

/-- **Vertex isoperimetry in the weighted cube, for larger distances.** Under the assumptions of
`Finset.sum_range_add_mul_le_sum_filter_symmDiff_le_one`, the weight of the sets at distance at most
`r` from `𝒜` is at least `M 0 + ⋯ + M (k + r - 1) + φ M (k + r)`. -/
theorem sum_range_add_mul_le_sum_filter_symmDiff_le (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) {𝒜 : Finset (Finset ι)} (h𝒜 : 𝒜 ⊆ s.powerset)
    (hlow : IsLowerSet (𝒜 : Set (Finset ι)) ∨ ∀ i ∈ s, p i = q i)
    (hpos : 0 < ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) {k : ℕ} {φ : K} (hφ₀ : 0 ≤ φ)
    (hφ₁ : φ ≤ 1)
    (h : ∑ j ∈ range k, ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        φ * ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
      ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) (r : ℕ) :
    ∑ j ∈ range (k + r), ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i +
        φ * ∑ t ∈ s.powersetCard (k + r), (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
      ∑ t ∈ s.powerset with ∃ u ∈ 𝒜, #(t ∆ u) ≤ r, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
  have hmono {ℬ 𝒞 : Finset (Finset ι)} (h : ℬ ⊆ 𝒞) (h𝒞 : 𝒞 ⊆ s.powerset) :
      ∑ t ∈ ℬ, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
        ∑ t ∈ 𝒞, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i :=
    sum_le_sum_of_subset_of_nonneg h fun t ht _ ↦
      prod_mul_prod_sdiff_nonneg hp hq (mem_powerset.1 (h𝒞 ht))
  have hsub (r : ℕ) : 𝒜 ⊆ {t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r} := fun t ht ↦
    mem_filter.2 ⟨h𝒜 ht, t, ht, by simp⟩
  induction r with
  | zero => exact h.trans (hmono (hsub 0) (filter_subset _ _))
  | succ r ih =>
    refine (sum_range_add_mul_le_sum_filter_symmDiff_le_one hp hq (filter_subset _ _)
      (hlow.imp_left fun h ↦ isLowerSet_filter_symmDiff h r)
      (hpos.trans_le (hmono (hsub r) (filter_subset _ _))) hφ₀ hφ₁ ih).trans
      (hmono (fun t ht ↦ ?_) (filter_subset _ _))
    obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 ht
    obtain ⟨-, v, hv, huv⟩ := mem_filter.1 hu
    refine mem_filter.2 ⟨hts, v, hv, ?_⟩
    have := (card_le_card (symmDiff_triangle t u v)).trans (card_union_le _ _)
    omega

/-- **The vertex boundary of a family as heavy as a ball.** Under the assumptions of
`Finset.sum_range_add_mul_le_sum_filter_symmDiff_le_one`, if the weight of `𝒜` is
`M 0 + ⋯ + M (k - 1)`, then the weight of the vertex boundary of `𝒜` is at least `M k`. -/
theorem sum_powersetCard_le_sum_filter_symmDiff_eq_one (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, 0 ≤ q i) {𝒜 : Finset (Finset ι)} (h𝒜 : 𝒜 ⊆ s.powerset)
    (hlow : IsLowerSet (𝒜 : Set (Finset ι)) ∨ ∀ i ∈ s, p i = q i)
    (hpos : 0 < ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) {k : ℕ}
    (h : ∑ t ∈ 𝒜, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i =
      ∑ j ∈ range k, ∑ t ∈ s.powersetCard j, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i) :
    ∑ t ∈ s.powersetCard k, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i ≤
      ∑ t ∈ s.powerset \ 𝒜 with ∃ u ∈ 𝒜, #(t ∆ u) = 1, (∏ i ∈ t, p i) * ∏ i ∈ s \ t, q i := by
  have h1 := sum_range_add_mul_le_sum_filter_symmDiff_le_one hp hq h𝒜 hlow hpos (k := k) le_rfl
    zero_le_one (by rw [zero_mul, add_zero, h])
  rw [zero_mul, add_zero, sum_range_succ, ← h] at h1
  have h2 : ({t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ 1} : Finset (Finset ι)) ⊆
      𝒜 ∪ {t ∈ s.powerset \ 𝒜 | ∃ u ∈ 𝒜, #(t ∆ u) = 1} := by
    intro t ht
    obtain ⟨hts, u, hu, htu⟩ := mem_filter.1 ht
    by_cases h𝒜t : t ∈ 𝒜
    · exact mem_union_left _ h𝒜t
    · refine mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hts, h𝒜t⟩, u, hu, htu.antisymm ?_⟩)
      exact card_pos.2 (ne_empty_iff_nonempty.1 fun h0 ↦
        h𝒜t (by rwa [symmDiff_eq_bot.1 (show t ∆ u = ⊥ from h0)]))
  have h3 := h1.trans (sum_le_sum_of_subset_of_nonneg h2 fun t ht _ ↦
    prod_mul_prod_sdiff_nonneg hp hq (mem_powerset.1 (union_subset h𝒜
      ((filter_subset _ _).trans sdiff_subset) ht)))
  rw [sum_union (disjoint_left.2 fun t ht ht' ↦
    (mem_sdiff.1 (mem_filter.1 ht').1).2 ht)] at h3
  exact le_of_add_le_add_left h3

/-- **Harper's theorem for the size of a ball.** If a nonempty family `𝒜` of subsets of a set with
`n` elements has at least as many members as there are sets with less than `k` elements, then at
least as many sets are at distance at most `r` from `𝒜` as there are sets with less than `k + r`
elements. There is equality for `𝒜 = {t | #t < k}` with `k ≥ 1`. -/
theorem sum_range_choose_le_card_filter_symmDiff_le {𝒜 : Finset (Finset ι)}
    (h𝒜 : 𝒜 ⊆ s.powerset) (hne : 𝒜.Nonempty) {k : ℕ} (h : ∑ j ∈ range k, (#s).choose j ≤ #𝒜)
    (r : ℕ) :
    ∑ j ∈ range (k + r), (#s).choose j ≤ #{t ∈ s.powerset | ∃ u ∈ 𝒜, #(t ∆ u) ≤ r} := by
  have key := sum_range_add_mul_le_sum_filter_symmDiff_le (K := ℚ) (p := fun _ ↦ 1) (q := fun _ ↦ 1)
    (k := k) (φ := 0) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) h𝒜 (.inr fun _ _ ↦ rfl)
    (by simpa using hne) le_rfl zero_le_one (by simpa using mod_cast h) r
  simp only [prod_const_one, mul_one, sum_const, card_powersetCard, nsmul_eq_mul, zero_mul,
    add_zero] at key
  exact_mod_cast key

/-- **The vertex boundary of a set as large as a ball.** If a nonempty family of subsets of a set
with `n` elements has as many members as there are sets with less than `k` elements, then its vertex
boundary has at least `n.choose k` elements, the number for the ball. -/
theorem choose_le_card_filter_symmDiff_eq_one {𝒜 : Finset (Finset ι)} (h𝒜 : 𝒜 ⊆ s.powerset)
    (hne : 𝒜.Nonempty) {k : ℕ} (h : #𝒜 = ∑ j ∈ range k, (#s).choose j) :
    (#s).choose k ≤ #{t ∈ s.powerset \ 𝒜 | ∃ u ∈ 𝒜, #(t ∆ u) = 1} := by
  have key := sum_powersetCard_le_sum_filter_symmDiff_eq_one (K := ℚ) (p := fun _ ↦ 1)
    (q := fun _ ↦ 1) (k := k) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) h𝒜
    (.inr fun _ _ ↦ rfl) (by simpa using hne) (by simpa using mod_cast h)
  simp only [prod_const_one, mul_one, sum_const, card_powersetCard, nsmul_eq_mul] at key
  exact_mod_cast key

end Finset
