/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Clauses versus tuples

In the Franz-Leone interpolation (Talagrand, Lemma 6.5.4) the derivative is a sum over the clauses
`I` (the `p`-subsets of the sites, enumerated increasingly) of a quantity `H (orderEmbOfFin I)`,
while Lemma 6.5.5 is stated for the average over all `p`-tuples of sites. If `H` is invariant under
permutations of the `p` slots (exchangeability of `θ`) and bounded by `K`, the two differ by
`O(γ K p / N)`: the injective tuples are `p!` copies of the subsets, and the non-injective tuples
are a fraction `≤ p (p - 1) / N` of all tuples.

## Main declarations

* `Finset.exists_perm_orderEmbOfFin_comp`
* `Finset.sum_injective_eq_factorial_smul_sum_orderEmbOfFin`
* `Finset.card_filter_injective_fin`, `Finset.pow_sub_descFactorial_le`
* `Finset.norm_inv_pow_smul_sum_sub_le_of_sum_injective`: averages over all tuples and over the
  injective tuples, for functions with values in a normed space
* `Finset.abs_inv_mul_sum_clauses_sub_tuple_average_le`
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*} [LinearOrder ι] {p : ℕ}

/-- An injective tuple with values in `I` (of cardinality `p`) is the increasing enumeration of `I`
composed with a permutation. -/
theorem exists_perm_orderEmbOfFin_comp {I : Finset ι} (hc : I.card = p) {u : Fin p → ι}
    (hu : Function.Injective u) (hI : ∀ i, u i ∈ I) :
    ∃ π : Equiv.Perm (Fin p), u = (I.orderEmbOfFin hc) ∘ π := by
  have hmem : ∀ i, u i ∈ Set.range (I.orderEmbOfFin hc) := fun i => by
    rw [Finset.range_orderEmbOfFin]; exact hI i
  choose π hπ using hmem
  have hinj : Function.Injective π := fun a b h => hu (by rw [← hπ a, ← hπ b, h])
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), ?_⟩
  funext i
  exact (hπ i).symm

/-- **Injective tuples versus subsets.** For a function of `p`-tuples invariant under permutations
of the slots, the sum over injective tuples is `p!` times the sum over the `p`-subsets, each
enumerated increasingly by `orderEmbOfFin`. -/
theorem sum_injective_eq_factorial_smul_sum_orderEmbOfFin {R : Type*} [AddCommMonoid R]
    [Fintype ι] (H : (Fin p → ι) → R)
    (hH : ∀ (π : Equiv.Perm (Fin p)) (u : Fin p → ι), H (u ∘ π) = H u) :
    ∑ u ∈ univ.filter (fun u : Fin p → ι => Function.Injective u), H u =
      p.factorial • ∑ I : {I : Finset ι // I.card = p}, H (I.val.orderEmbOfFin I.property) := by
  have hmaps : ∀ u ∈ univ.filter (fun u : Fin p → ι => Function.Injective u),
      univ.image u ∈ (univ : Finset (Finset ι)).filter (fun I => I.card = p) := fun u hu => by
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    rw [card_image_of_injective _ hu, card_univ, Fintype.card_fin]
  rw [← sum_fiberwise_of_maps_to hmaps]
  rw [Finset.sum_subtype (p := fun I : Finset ι => I.card = p) _ (by simp), Finset.smul_sum]
  refine sum_congr rfl fun I _ => ?_
  obtain ⟨I, hc⟩ := I
  simp only
  -- the fiber over `I` is the set of reorderings of the increasing enumeration of `I`
  set e := I.orderEmbOfFin hc with he
  have hmem : ∀ π : Equiv.Perm (Fin p), (e : Fin p → ι) ∘ π ∈
      (univ.filter (fun u : Fin p → ι => Function.Injective u)).filter
        (fun u => univ.image u = I) := fun π => by
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨e.injective.comp π.injective, ?_⟩
    ext x
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem I hc (π i)
    · intro hx
      have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := this
      exact ⟨π.symm j, by simp⟩
  calc ∑ u ∈ (univ.filter (fun u : Fin p → ι => Function.Injective u)).filter
        (fun u => univ.image u = I), H u
      = ∑ π : Equiv.Perm (Fin p), H ((e : Fin p → ι) ∘ π) := by
        refine (sum_bij (fun (π : Equiv.Perm (Fin p)) _ => (e : Fin p → ι) ∘ π)
          (fun π _ => hmem π) (fun a _ b _ h => ?_) (fun u hu => ?_) (fun π _ => rfl)).symm
        · exact Equiv.ext fun i => e.injective (congrFun h i)
        · simp only [mem_filter, mem_univ, true_and] at hu
          obtain ⟨π, hπ⟩ := exists_perm_orderEmbOfFin_comp hc hu.1 (fun i => by
            rw [← hu.2]; exact mem_image_of_mem _ (mem_univ i))
          exact ⟨π, mem_univ _, hπ.symm⟩
    _ = p.factorial • H e := by
        simp only [hH]
        simp [sum_const, card_univ, Fintype.card_perm]

section Counting

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- The number of injective `p`-tuples is the falling factorial. -/
theorem card_filter_injective_fin (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) :
    (univ.filter (fun u : Fin p → ι => Function.Injective u)).card =
      (Fintype.card ι).descFactorial p := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin p) ι),
    Fintype.card_embedding_eq, Fintype.card_fin]

/-- A real lower bound for the falling factorial: `N^p - D ≤ p (p - 1) N^(p-1)`. -/
theorem pow_sub_descFactorial_le (N p : ℕ) (hp : p ≤ N) :
    (N : ℝ) ^ p - (N.descFactorial p : ℝ) ≤ p * (p - 1) * (N : ℝ) ^ (p - 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : p = 0 := by omega
    subst this; simp
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := Nat.pow_sub_le_descFactorial N p
  have h2 : (((N + 1 - p : ℕ) : ℝ)) ^ p ≤ (N.descFactorial p : ℝ) := by exact_mod_cast h1
  have hsub : ((N + 1 - p : ℕ) : ℝ) = N * (1 + (-(((p : ℝ) - 1) / N))) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  have hb := one_add_mul_le_pow (a := -(((p : ℝ) - 1) / N)) (by
    have : ((p : ℝ) - 1) / N ≤ 1 := by
      rw [div_le_one hNr]; have : (p : ℝ) ≤ N := by exact_mod_cast hp
      linarith
    linarith) p
  have h3 : (N : ℝ) ^ p * (1 + p * (-(((p : ℝ) - 1) / N))) ≤ ((N + 1 - p : ℕ) : ℝ) ^ p := by
    rw [hsub, mul_pow]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h4 : (N : ℝ) ^ p * (1 + p * (-(((p : ℝ) - 1) / N))) =
      (N : ℝ) ^ p - p * (p - 1) * (N : ℝ) ^ (p - 1) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · simp
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
      simp only [Nat.succ_sub_one, pow_succ]
      field_simp
      ring
  linarith

/-- **Averages over all tuples and over the injective tuples.** Let `f` be a function of the tuples
`S → ι`, bounded by `M`, and let `c` be its average over the injective tuples (`‖c‖ ≤ M`). The
average of `f` over all tuples is within `2 M |S| (|S| - 1) / |ι|` of `c`, since at most a fraction
`|S| (|S| - 1) / |ι|` of the tuples is not injective. -/
theorem norm_inv_pow_smul_sum_sub_le_of_sum_injective {S ι E : Type*} [Fintype S] [DecidableEq S]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (S → ι) → E) {M : ℝ}
    {c : E} (hf : ∀ u, ‖f u‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hfc : ∑ u : S → ι with Function.Injective u, f u =
      #{u : S → ι | Function.Injective u} • c)
    (hn : Fintype.card S ≤ Fintype.card ι) :
    ‖((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S • ∑ u, f u - c‖ ≤
      2 * M * (Fintype.card S * (Fintype.card S - 1) / Fintype.card ι) := by
  set n := Fintype.card S with hn_def
  set N := Fintype.card ι with hN_def
  have hM : 0 ≤ M := (norm_nonneg _).trans hc
  have hNn : (N : ℝ) ^ n ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (Nat.cast_ne_zero.2 (h0.trans_le hn).ne')
  have hall : #(univ : Finset (S → ι)) = N ^ n := by simp [hN_def, hn_def]
  set B : Finset (S → ι) := {u | ¬ Function.Injective u}
  have hB : (#B : ℝ) ≤ n * (n - 1) * (N : ℝ) ^ (n - 1) := by
    have hA : #{u : S → ι | Function.Injective u} = N.descFactorial n := by
      rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding S ι),
        Fintype.card_embedding_eq]
    have h : N.descFactorial n + #B = N ^ n := by
      rw [← hA, ← hall]
      exact card_filter_add_card_filter_not _
    have h' : (N.descFactorial n : ℝ) + #B = (N : ℝ) ^ n := by exact_mod_cast h
    linarith [pow_sub_descFactorial_le N n hn]
  -- only the tuples which are not injective contribute to the difference
  have hsum : ∑ u, f u - (N : ℝ) ^ n • c = ∑ u ∈ B, (f u - c) := by
    have h0 : ∑ u : S → ι with Function.Injective u, (f u - c) = 0 := by
      rw [sum_sub_distrib, hfc, sum_const, sub_self]
    have hu : (N : ℝ) ^ n • c = ∑ _u : S → ι, c := by
      rw [sum_const, hall, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
    rw [hu, ← sum_sub_distrib]
    rw [← sum_filter_add_sum_filter_not univ (fun u : S → ι => Function.Injective u), h0, zero_add]
  have hnorm : ‖∑ u ∈ B, (f u - c)‖ ≤ #B * (2 * M) :=
    (norm_sum_le_of_le B fun u _ => (norm_sub_le _ _).trans
      ((add_le_add (hf u) hc).trans_eq (two_mul M).symm)).trans_eq (by simp)
  have hdiff : ((N : ℝ)⁻¹) ^ n • ∑ u, f u - c = ((N : ℝ)⁻¹) ^ n • ∑ u ∈ B, (f u - c) := by
    rw [← hsum, smul_sub, smul_smul]
    rw [inv_pow, inv_mul_cancel₀ hNn, one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((N : ℝ)⁻¹) ^ n * ‖∑ u ∈ B, (f u - c)‖
      ≤ ((N : ℝ)⁻¹) ^ n * (n * (n - 1) * (N : ℝ) ^ (n - 1) * (2 * M)) := by
        gcongr
        exact hnorm.trans (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = 2 * M * (n * (n - 1) / N) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · simp [h0]
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (h0.trans_le hn).ne'
      rw [← pow_sub_one_mul h0.ne' (N : ℝ)⁻¹, inv_pow]
      field_simp

/-- The counting identity `N * C(N-1, p-1) * p! = p * N (N - 1) ⋯ (N - p + 1)`. -/
private theorem mul_choose_mul_factorial_eq {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    N * (N - 1).choose (p - 1) * p.factorial = p * N.descFactorial p := by
  have h1 := Nat.add_one_mul_choose_eq (N - 1) (p - 1)
  rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hp] at h1
  rw [h1, Nat.descFactorial_eq_factorial_mul_choose N p]
  ring

variable [LinearOrder ι]

/-- **Clauses versus tuples** (Talagrand, proof of Lemma 6.5.4). Let `H` be a function of
`p`-tuples of sites, invariant under permutations of the `p` slots and bounded by `K`. With
`l * C(N-1, p-1) = γ` (the rate per clause, `γ` the rate per site), the clause sum
`N^{-1} l ∑_I H(I)` over `p`-subsets (enumerated increasingly) differs from
`(γ / p) N^{-p} ∑_u H u` over all tuples by at most `2 γ K (p - 1) / N`. -/
theorem abs_inv_mul_sum_clauses_sub_tuple_average_le (hp : 0 < p) (H : (Fin p → ι) → ℝ)
    {K : ℝ} (hK : ∀ u, |H u| ≤ K)
    (hH : ∀ (π : Equiv.Perm (Fin p)) (u : Fin p → ι), H (u ∘ π) = H u) {γ l : ℝ} (hγ : 0 ≤ γ)
    (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    |(Fintype.card ι : ℝ)⁻¹ * (l * ∑ I : {I : Finset ι // I.card = p},
          H (I.val.orderEmbOfFin I.property)) -
        γ / p * ((Fintype.card ι : ℝ) ^ p)⁻¹ * ∑ u, H u| ≤
      2 * γ * K * (p - 1) / Fintype.card ι := by
  set N := Fintype.card ι with hN
  set T := ∑ I : {I : Finset ι // I.card = p}, H (I.val.orderEmbOfFin I.property) with hT
  have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  by_cases hpN : p ≤ N
  · have hNpos : 0 < N := hp.trans_le hpN
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hNpos.ne'
    have hD : (0 : ℝ) < N.descFactorial p := Nat.cast_pos.2 (Nat.descFactorial_pos.2 hpN)
    have hC : ((N - 1).choose (p - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
    have hkey : (N : ℝ) * (N - 1).choose (p - 1) * p.factorial = p * N.descFactorial p := by
      exact_mod_cast mul_choose_mul_factorial_eq hNpos hp
    -- `c` is the average of `H` over the injective tuples
    set c : ℝ := (p.factorial * T) / N.descFactorial p with hc
    have hinj : ∑ u : Fin p → ι with Function.Injective u, H u = N.descFactorial p * c := by
      rw [sum_injective_eq_factorial_smul_sum_orderEmbOfFin H hH, nsmul_eq_mul, hc,
        mul_div_cancel₀ _ hD.ne']
    have hcK : |c| ≤ K := by
      refine le_of_mul_le_mul_left ?_ hD
      rw [← abs_of_pos hD, ← abs_mul, abs_of_pos hD, ← hinj]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun u _ => hK u).trans_eq ?_)
      rw [sum_const, card_filter_injective_fin, nsmul_eq_mul]
    have hmain := norm_inv_pow_smul_sum_sub_le_of_sum_injective H (M := K) (c := c)
      (fun u => (Real.norm_eq_abs _).trans_le (hK u)) hcK
      (by rw [hinj, card_filter_injective_fin, nsmul_eq_mul]) (by simpa using hpN)
    rw [Fintype.card_fin, ← hN, smul_eq_mul] at hmain
    rw [Real.norm_eq_abs, abs_sub_comm] at hmain
    have hE : (N : ℝ)⁻¹ * (l * T) - γ / p * ((N : ℝ) ^ p)⁻¹ * ∑ u, H u =
        γ / p * (c - (N : ℝ)⁻¹ ^ p * ∑ u, H u) := by
      have : (N : ℝ)⁻¹ * (l * T) = γ / p * c := by
        rw [hc, ← hl]
        field_simp
        linear_combination (-(l * T)) * hkey
      rw [this, inv_pow]
      ring
    rw [hE, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hmain (by positivity)).trans_eq ?_
    field_simp
  · have hempty : IsEmpty {I : Finset ι // I.card = p} :=
      ⟨fun I => hpN (I.property ▸ card_le_univ I.val)⟩
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hN0
      have : IsEmpty (Fin p → ι) := ⟨fun u => IsEmpty.false (u ⟨0, hp⟩)⟩
      simp [hN0]
    · have hγ0 : γ = 0 := by
        rw [← hl, Nat.choose_eq_zero_of_lt (by omega)]; simp
      simp [hT, hγ0]

end Counting

end Finset
