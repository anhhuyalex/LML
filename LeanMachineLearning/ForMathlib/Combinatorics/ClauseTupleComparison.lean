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

variable [LinearOrder ι]

/-- **Clauses versus tuples** (Talagrand, proof of Lemma 6.5.4). Let `H` be a function of
`p`-tuples of sites, invariant under permutations of the `p` slots and bounded by `K`. With
`l * C(N-1, p-1) = γ` (the rate per clause, `γ` the rate per site), the clause sum
`N^{-1} l ∑_I H(I)` over `p`-subsets (enumerated increasingly) differs from
`(γ / p) N^{-p} ∑_u H u` over all tuples by at most `2 γ K (p - 1) / N`. -/
theorem abs_inv_mul_sum_clauses_sub_tuple_average_le (hp : 0 < p) (H : (Fin p → ι) → ℝ)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u, |H u| ≤ K)
    (hH : ∀ (π : Equiv.Perm (Fin p)) (u : Fin p → ι), H (u ∘ π) = H u) {γ l : ℝ} (hγ : 0 ≤ γ)
    (hl : l * ((Fintype.card ι - 1).choose (p - 1) : ℝ) = γ) :
    |(Fintype.card ι : ℝ)⁻¹ * (l * ∑ I : {I : Finset ι // I.card = p},
          H (I.val.orderEmbOfFin I.property)) -
        γ / p * ((Fintype.card ι : ℝ) ^ p)⁻¹ * ∑ u, H u| ≤
      2 * γ * K * (p - 1) / Fintype.card ι := by
  set N := Fintype.card ι with hN
  by_cases hpN : p ≤ N
  · have hNpos : 0 < N := by omega
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
    have hpr : (0 : ℝ) < p := Nat.cast_pos.2 hp
    set D : ℝ := (N.descFactorial p : ℝ) with hD
    set Np : ℝ := (N : ℝ) ^ p with hNp
    set Cn : ℝ := ((N - 1).choose (p - 1) : ℝ) with hCn
    set f : ℝ := (p.factorial : ℝ) with hf
    have hDpos : 0 < D := by
      rw [hD]; exact_mod_cast Nat.descFactorial_pos.2 hpN
    have hNppos : 0 < Np := by positivity
    have hCpos : 0 < Cn := by
      rw [hCn]; exact_mod_cast Nat.choose_pos (by omega)
    have hfpos : 0 < f := by rw [hf]; exact_mod_cast Nat.factorial_pos p
    -- counting identity N * C(N-1, p-1) * p! = p * N^{\underline p}
    have hkey : (N : ℝ) * Cn * f = p * D := by
      have h1 := Nat.add_one_mul_choose_eq (N - 1) (p - 1)
      rw [Nat.sub_add_cancel hNpos, Nat.sub_add_cancel hp] at h1
      have h2 := Nat.descFactorial_eq_factorial_mul_choose N p
      have : N * (N - 1).choose (p - 1) * p.factorial = p * N.descFactorial p := by
        rw [h1, h2]; ring
      rw [hCn, hf, hD]; exact_mod_cast this
    have hl' : l = γ / Cn := by rw [eq_div_iff hCpos.ne']; exact hl
    -- the injective and non-injective tuples
    set Sinj := ∑ u ∈ univ.filter (fun u : Fin p → ι => Function.Injective u), H u with hSinj
    set Snon := ∑ u ∈ univ.filter (fun u : Fin p → ι => ¬ Function.Injective u), H u with hSnon
    have hsplit : ∑ u, H u = Sinj + Snon :=
      (sum_filter_add_sum_filter_not univ _ H).symm
    have hclause : Sinj =
        f * ∑ I : {I : Finset ι // I.card = p}, H (I.val.orderEmbOfFin I.property) := by
      rw [hSinj, sum_injective_eq_factorial_smul_sum_orderEmbOfFin H hH, nsmul_eq_mul]
    have hcardI : ((univ.filter (fun u : Fin p → ι => Function.Injective u)).card : ℝ) = D := by
      rw [card_filter_injective_fin ι p]
    have hcardN : ((univ.filter (fun u : Fin p → ι => ¬ Function.Injective u)).card : ℝ) =
        Np - D := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin p → ι)))
        (fun u : Fin p → ι => Function.Injective u)
      have h2 : ((univ : Finset (Fin p → ι)).card : ℝ) = Np := by
        simp [hNp, hN]
      rw [eq_sub_iff_add_eq, ← hcardI]
      rw [← Nat.cast_add, ← h2]
      exact_mod_cast (add_comm _ _).trans this
    have hSI : |Sinj| ≤ K * D := by
      calc |Sinj| ≤ ∑ u ∈ univ.filter (fun u : Fin p → ι => Function.Injective u), |H u| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ univ.filter (fun u : Fin p → ι => Function.Injective u), K :=
            sum_le_sum fun u _ => hK u
        _ = K * D := by rw [sum_const, nsmul_eq_mul, hcardI]; ring
    have hSN : |Snon| ≤ K * (Np - D) := by
      calc |Snon| ≤ ∑ u ∈ univ.filter (fun u : Fin p → ι => ¬ Function.Injective u), |H u| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ univ.filter (fun u : Fin p → ι => ¬ Function.Injective u), K :=
            sum_le_sum fun u _ => hK u
        _ = K * (Np - D) := by rw [sum_const, nsmul_eq_mul, hcardN]; ring
    have hDle : D ≤ Np := by
      have h1 : ((univ.filter (fun u : Fin p → ι => Function.Injective u)).card : ℝ) ≤
          ((univ : Finset (Fin p → ι)).card : ℝ) := by exact_mod_cast card_filter_le _ _
      have h2 : ((univ : Finset (Fin p → ι)).card : ℝ) = Np := by simp [hNp, hN]
      linarith
    have hεb : Np - D ≤ p * (p - 1) * (N : ℝ) ^ (p - 1) := pow_sub_descFactorial_le N p hpN
    -- the algebraic identity
    have hE : (N : ℝ)⁻¹ *
        (l * ∑ I : {I : Finset ι // I.card = p}, H (I.val.orderEmbOfFin I.property)) -
        γ / p * Np⁻¹ * ∑ u, H u =
        γ / p * (Sinj * (Np - D) / (D * Np) - Snon / Np) := by
      have hs : ∑ I : {I : Finset ι // I.card = p}, H (I.val.orderEmbOfFin I.property) =
          Sinj / f := by
        rw [hclause]; field_simp
      rw [hs, hsplit, hl']
      have : (N : ℝ)⁻¹ * (γ / Cn * (Sinj / f)) = γ / p * (Sinj / D) := by
        have hNCf : (N : ℝ) * Cn * f = p * D := hkey
        field_simp
        linear_combination (-(γ * Sinj)) * hNCf
      rw [this]
      field_simp
      ring
    rw [hE, abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / p)]
    have hε : (Np - D) / Np ≤ p * (p - 1) / N := by
      rw [div_le_div_iff₀ hNppos hNr]
      have hNp1 : (N : ℝ) ^ (p - 1) * N = Np := by
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simp [hNp, pow_succ]
      calc (Np - D) * N ≤ p * (p - 1) * (N : ℝ) ^ (p - 1) * N :=
            mul_le_mul_of_nonneg_right hεb hNr.le
        _ = p * (p - 1) * Np := by rw [mul_assoc, hNp1]
    have hbound : |Sinj * (Np - D) / (D * Np) - Snon / Np| ≤ 2 * K * (p * (p - 1) / N) := by
      have h1 : |Sinj * (Np - D) / (D * Np)| ≤ K * ((Np - D) / Np) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.2 hDle),
          abs_of_pos (mul_pos hDpos hNppos), div_le_iff₀ (mul_pos hDpos hNppos)]
        calc |Sinj| * (Np - D) ≤ K * D * (Np - D) :=
              mul_le_mul_of_nonneg_right hSI (sub_nonneg.2 hDle)
          _ = K * ((Np - D) / Np) * (D * Np) := by field_simp
      have h2 : |Snon / Np| ≤ K * ((Np - D) / Np) := by
        rw [abs_div, abs_of_pos hNppos, mul_div_assoc']
        exact div_le_div_of_nonneg_right hSN hNppos.le
      calc |Sinj * (Np - D) / (D * Np) - Snon / Np| ≤
            |Sinj * (Np - D) / (D * Np)| + |Snon / Np| := abs_sub _ _
        _ ≤ K * ((Np - D) / Np) + K * ((Np - D) / Np) := add_le_add h1 h2
        _ ≤ K * (p * (p - 1) / N) + K * (p * (p - 1) / N) :=
            add_le_add (mul_le_mul_of_nonneg_left hε hK0) (mul_le_mul_of_nonneg_left hε hK0)
        _ = 2 * K * (p * (p - 1) / N) := by ring
    calc γ / p * |Sinj * (Np - D) / (D * Np) - Snon / Np| ≤
          γ / p * (2 * K * (p * (p - 1) / N)) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 2 * γ * K * (p - 1) / N := by field_simp
  · have hempty : IsEmpty {I : Finset ι // I.card = p} :=
      ⟨fun I => hpN (I.property ▸ card_le_univ I.val)⟩
    have h0 : ∑ I : {I : Finset ι // I.card = p}, H (I.val.orderEmbOfFin I.property) = 0 := by
      simp
    rw [h0]
    rcases Nat.eq_zero_or_pos N with hN0 | hN0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hN0
      have : IsEmpty (Fin p → ι) := ⟨fun u => IsEmpty.false (u ⟨0, hp⟩)⟩
      simp [hN0]
    · have hγ0 : γ = 0 := by
        rw [← hl, Nat.choose_eq_zero_of_lt (by omega)]; simp
      subst hγ0
      simp

end Counting

end Finset
