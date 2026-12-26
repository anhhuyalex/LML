/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination
public import TauCeti.Combinatorics.Enumerative.Inversion

/-!
# Cluster decomposition of the logarithmic derivative of a set partition function

Let `w` be a weight on the finite sets of sites and `E W = ∑_{S ⊆ W} w S X^|S|`. Let `H W` be the
logarithmic derivative, `X (E W)' = E W * H W`. Then the Möbius transform of the coefficient of
`X^m` in `H W` vanishes on sets with more than `m` sites, and, if `w` factorizes over pieces
without bonds, on sets which split into two such pieces. So that coefficient is a sum over the
connected sets of at most `m` sites of quantities depending only on the weight on their subsets.

## Main results

* `Finset.moebius_mul_eq_zero`: degrees of set functions add under multiplication.
* `Finset.moebius_coeff_eq_zero_of_lt_card`: at most `m` sites contribute to the `m`-th
  coefficient.
* `Finset.coeff_logDeriv_union` and `Finset.moebius_eq_zero_of_union`: only connected sets
  contribute.
-/

@[expose] public section

open PowerSeries

namespace Finset

variable {V R : Type*} [DecidableEq V] [CommRing R]

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- A set function is the sum of its Möbius transform over subsets. -/
theorem eq_sum_moebius (f : Finset V → R) (W : Finset V) :
    f W = ∑ U ∈ W.powerset, μ̂[f, U] :=
  (sum_subset_eq_iff (fun U ↦ μ̂[f, U]) f).2 (fun _ ↦ rfl) W

/-- The Möbius transform of a sum over subsets recovers the summand. -/
private lemma moebius_sum (c : Finset V → R) (U : Finset V) :
    μ̂[fun W ↦ ∑ S ∈ W.powerset, c S, U] = c U :=
  ((sum_subset_eq_iff c fun W ↦ ∑ S ∈ W.powerset, c S).1 (fun _ ↦ rfl) U).symm

/-- **Degrees add.** If the Möbius transform of `f` vanishes above `i` elements and that of `g`
above `j` elements, then that of `f * g` vanishes above `i + j` elements. -/
theorem moebius_mul_eq_zero {f g : Finset V → R} {i j : ℕ}
    (hf : ∀ U : Finset V, i < #U → μ̂[f, U] = 0) (hg : ∀ U : Finset V, j < #U → μ̂[g, U] = 0)
    {U : Finset V} (hU : i + j < #U) : μ̂[fun W ↦ f W * g W, U] = 0 := by
  set c : Finset V → R := fun U ↦ ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
    if S ∪ T = U then μ̂[f, S] * μ̂[g, T] else 0 with hc
  have h : (fun W ↦ f W * g W) = fun W ↦ ∑ U ∈ W.powerset, c U := by
    funext W
    have hcW (U : Finset V) (hU : U ∈ W.powerset) : c U =
        ∑ S ∈ W.powerset, ∑ T ∈ W.powerset,
          if S ∪ T = U then μ̂[f, S] * μ̂[g, T] else 0 := by
      have hsub := powerset_mono.2 (mem_powerset.1 hU)
      refine (sum_congr rfl fun S _ ↦ sum_subset hsub fun T _ hT ↦ ite_eq_right fun h ↦
        hT (mem_powerset.2 (by rw [← h]; exact subset_union_right))).trans
        (sum_subset hsub fun S _ hS ↦ sum_eq_zero fun T _ ↦ ite_eq_right fun h ↦
          hS (mem_powerset.2 (by rw [← h]; exact subset_union_left)))
    rw [sum_congr rfl hcW, sum_comm]
    conv_lhs => rw [eq_sum_moebius f W, eq_sum_moebius g W, sum_mul_sum]
    refine sum_congr rfl fun S hS ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun T hT ↦ ?_
    rw [sum_ite_eq, ite_eq_left]
    exact mem_powerset.2 (union_subset (mem_powerset.1 hS) (mem_powerset.1 hT))
  rw [h, moebius_sum, hc]
  refine sum_eq_zero fun S _ ↦ sum_eq_zero fun T _ ↦ ite_eq_right_iff.2 fun hST ↦ ?_
  rcases lt_or_ge i #S with h1 | h1
  · rw [hf S h1, zero_mul]
  rcases lt_or_ge j #T with h2 | h2
  · rw [hg T h2, mul_zero]
  have := card_union_le S T
  rw [hST] at this
  lia

/-- The partition function of the sites `W`, graded by the number of occupied sites. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

omit [DecidableEq V] in
private lemma coeff_partition (w : Finset V → R) (W : Finset V) (n : ℕ) :
    coeff n E[w, W] = ∑ S ∈ W.powerset, if #S = n then w S else 0 := by
  rw [map_sum]
  exact sum_congr rfl fun S _ ↦ by simp [coeff_monomial, eq_comm]

/-- **At most `m` sites contribute to the `m`-th coefficient** of the logarithmic derivative. -/
theorem moebius_coeff_eq_zero_of_lt_card {w : Finset V → R} (hw : w ∅ = 1)
    {H : Finset V → R⟦X⟧}
    (hH : ∀ W, X * d⁄dX E[w, W] = E[w, W] * H W) {m : ℕ} {U : Finset V} (hU : m < #U) :
    μ̂[fun W ↦ coeff m (H W), U] = 0 := by
  induction m using Nat.strong_induction_on generalizing U with
  | _ m ih =>
    have he (i : ℕ) (U : Finset V) (hU : i < #U) : μ̂[fun W ↦ coeff i E[w, W], U] = 0 := by
      simp only [coeff_partition]
      rw [moebius_sum fun S ↦ if #S = i then w S else 0, ite_eq_right hU.ne']
    have hcoeff0 (W : Finset V) : coeff 0 E[w, W] = 1 := by
      rw [coeff_partition, sum_eq_single ∅]
      · simp [hw]
      · exact fun S _ hS ↦ ite_eq_right (by simpa using hS)
      · simp
    -- Newton's identity, solved for the `m`-th coefficient.
    have hrec (W : Finset V) : coeff m (H W) = m • coeff m E[w, W] -
        ∑ p ∈ (antidiagonal m).erase (0, m), coeff p.1 E[w, W] * coeff p.2 (H W) := by
      have h := congrArg (coeff m) (hH W)
      rw [coeff_mul m E[w, W] (H W), ← add_sum_erase _ _ (by simp : (0, m) ∈ antidiagonal m),
        hcoeff0,
        one_mul] at h
      rw [eq_sub_iff_add_eq, ← h]
      cases m with
      | zero => simp
      | succ n => rw [coeff_succ_X_mul, coeff_derivative, nsmul_eq_mul, Nat.cast_succ, mul_comm]
    have hterm (p) (hp : p ∈ (antidiagonal m).erase (0, m)) :
        μ̂[fun W ↦ coeff p.1 E[w, W] * coeff p.2 (H W), U] = 0 := by
      obtain ⟨hne, hmem⟩ := mem_erase.1 hp
      rw [mem_antidiagonal] at hmem
      have hlt : p.2 < m := by
        refine lt_of_le_of_ne (by lia) fun h ↦ hne (Prod.ext ?_ h)
        simp only
        lia
      exact moebius_mul_eq_zero (he p.1) (fun U hU ↦ ih p.2 hlt hU) (by lia)
    simp only [hrec, smul_sub, sum_sub_distrib]
    rw [sum_congr rfl fun T _ ↦ smul_comm _ m _, ← smul_sum, he m U hU, smul_zero, zero_sub,
      neg_eq_zero]
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_eq_zero hterm

private lemma injOn_image_powerset {α : Type*} {φ : α → V} {U : Finset α} (hφ : Set.InjOn φ U) :
    Set.InjOn (Finset.image φ) (U.powerset : Set (Finset α)) := fun S hS T hT hST ↦ by
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hT
  refine coe_injective ((hφ.image_eq_image_iff (coe_subset.2 hS) (coe_subset.2 hT)).1 ?_)
  simpa only [← coe_image, coe_inj] using hST

/-- **Transport along an injection.** If `f` carries the values on subsets of `U` to those on
subsets of `U.image φ`, then the Möbius transforms agree. -/
theorem moebius_image {α : Type*} [DecidableEq α] {φ : α → V} {U : Finset α}
    (hφ : Set.InjOn φ U) {f : Finset α → R} {f' : Finset V → R}
    (h : ∀ S ⊆ U, f' (S.image φ) = f S) : μ̂[f', U.image φ] = μ̂[f, U] := by
  rw [powerset_image, sum_image (injOn_image_powerset hφ)]
  refine sum_congr rfl fun S hS ↦ ?_
  have hS' := mem_powerset.1 hS
  rw [h S hS', ← image_sdiff_of_injOn hφ hS',
    card_image_of_injOn (hφ.mono (coe_subset.2 sdiff_subset))]

/-- The partition function is transported along injections preserving the weight. -/
theorem partition_image {α : Type*} {φ : α → V} {U : Finset α}
    (hφ : Set.InjOn φ U) {w : Finset α → R} {w' : Finset V → R}
    (h : ∀ S ⊆ U, w' (S.image φ) = w S) : E[w', U.image φ] = E[w, U] := by
  classical
  rw [powerset_image, sum_image (injOn_image_powerset hφ)]
  refine sum_congr rfl fun S hS ↦ ?_
  have hS' := mem_powerset.1 hS
  rw [h S hS', card_image_of_injOn (hφ.mono (coe_subset.2 hS'))]

/-- The partition function of two sets without bonds between them is the product. -/
private lemma partition_union {w : Finset V → R} {A B : Finset V} (hAB : Disjoint A B)
    (hw : ∀ S ⊆ A, ∀ T ⊆ B, w (S ∪ T) = w S * w T) : E[w, A ∪ B] = E[w, A] * E[w, B] := by
  rw [sum_mul_sum, ← sum_product']
  refine (sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun S ↦ (S ∩ A, S ∩ B)) (fun p hp ↦ ?_)
    (fun S _ ↦ ?_) (fun p hp ↦ ?_) (fun S hS ↦ ?_) fun p hp ↦ ?_).symm
  · simp only [mem_product, mem_powerset] at hp
    exact mem_powerset.2 (union_subset_union hp.1 hp.2)
  · exact mem_product.2 ⟨mem_powerset.2 inter_subset_right, mem_powerset.2 inter_subset_right⟩
  · simp only [mem_product, mem_powerset] at hp
    have h1 : p.2 ∩ A = ∅ := disjoint_iff_inter_eq_empty.1 (hAB.symm.mono_left hp.2)
    have h2 : p.1 ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (hAB.mono_left hp.1)
    refine Prod.ext ?_ ?_
    · simp only [union_inter_distrib_right, h1, union_empty, inter_eq_left.2 hp.1]
    · simp only [union_inter_distrib_right, h2, empty_union, inter_eq_left.2 hp.2]
  · rw [← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hS)]
  · simp only [mem_product, mem_powerset] at hp
    rw [hw _ hp.1 _ hp.2, card_union_of_disjoint (hAB.mono hp.1 hp.2),
      monomial_mul_monomial]

/-- **The logarithmic derivative is additive** over sets without bonds between them. -/
theorem coeff_logDeriv_union {w : Finset V → R} (hw0 : w ∅ = 1) {H : Finset V → R⟦X⟧}
    (hH : ∀ W, X * d⁄dX E[w, W] = E[w, W] * H W) {A B : Finset V} (hAB : Disjoint A B)
    (hw : ∀ S ⊆ A, ∀ T ⊆ B, w (S ∪ T) = w S * w T) : H (A ∪ B) = H A + H B := by
  have hunit : IsUnit E[w, A ∪ B] := by
    refine isUnit_iff_constantCoeff.2 ?_
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_partition, sum_eq_single ∅]
    · simp [hw0]
    · exact fun S _ hS ↦ ite_eq_right (by simpa using hS)
    · simp
  refine hunit.mul_left_cancel ?_
  rw [← hH, partition_union hAB hw, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination E[w, A] * hH B + E[w, B] * hH A

/-- **Coefficients of the logarithmic derivative are polynomial** in a parameter of the weight,
if the weights are. -/
theorem exists_polynomial_coeff_logDeriv {V K : Type*} [Field K]
    (w : Finset V → Polynomial K) (hw : w ∅ = 1) (W : Finset V) (m : ℕ) :
    ∃ P : Polynomial K, ∀ y : K, coeff m (X *
      d⁄dX (∑ S ∈ W.powerset, monomial #S ((w S).eval y)) *
        (∑ S ∈ W.powerset, monomial #S ((w S).eval y))⁻¹) = P.eval y := by
  set F : (Polynomial K)⟦X⟧ := ∑ S ∈ W.powerset, monomial #S (w S) with hF
  have h1 : constantCoeff F = ((1 : (Polynomial K)ˣ) : Polynomial K) := by
    rw [← coeff_zero_eq_constantCoeff_apply, hF, map_sum, sum_eq_single ∅]
    · simp [hw]
    · intro S _ hS
      rw [coeff_monomial, ite_eq_right]
      simpa [eq_comm] using hS
    · simp
  refine ⟨coeff m (X * d⁄dX F * invOfUnit F 1), fun y ↦ ?_⟩
  set φ := Polynomial.evalRingHom y
  have hmap : PowerSeries.map φ F = ∑ S ∈ W.powerset, monomial #S ((w S).eval y) := by
    rw [hF, map_sum]
    refine sum_congr rfl fun S _ ↦ PowerSeries.ext fun k ↦ ?_
    simp [coeff_monomial, apply_ite φ, φ]
  have hd : PowerSeries.map φ (d⁄dX F) = d⁄dX (PowerSeries.map φ F) := by
    ext k
    simp [coeff_derivative]
  have h0 : constantCoeff (PowerSeries.map φ F) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h1]
    simp
  have hinv : PowerSeries.map φ (invOfUnit F 1) = (PowerSeries.map φ F)⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one h0, mul_comm, ← map_mul, mul_invOfUnit F 1 h1, map_one]
  change _ = φ (coeff m (X * d⁄dX F * invOfUnit F 1))
  rw [← coeff_map]
  congr 1
  rw [map_mul, map_mul, PowerSeries.map_X, hd, hinv, hmap]

/-- **A set function additive over two pieces** has vanishing Möbius transform on their union. -/
theorem moebius_eq_zero_of_union {f : Finset V → R} {A B : Finset V} (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hf : ∀ S ⊆ A, ∀ T ⊆ B, f (S ∪ T) = f S + f T) : μ̂[f, A ∪ B] = 0 := by
  have hsplit (g : Finset V → R) (C D : Finset V) (hCD : Disjoint C D) (hD : D.Nonempty)
      (hg : ∀ S ⊆ C, ∀ T ⊆ D, g (S ∪ T) = g S) : μ̂[g, C ∪ D] = 0 := by
    have h : ∀ W ⊆ C ∪ D, g W = ∑ S ∈ W.powerset, if S ⊆ C then μ̂[g, S] else 0 := by
      intro W hW
      have hWCD : W = W ∩ C ∪ W ∩ D := by
        rw [← inter_union_distrib_left, inter_eq_left.2 hW]
      rw [← sum_filter]
      have hf : W.powerset.filter (· ⊆ C) = (W ∩ C).powerset := by
        ext S
        simp [subset_inter_iff]
      rw [hf, ← eq_sum_moebius]
      conv_lhs => rw [hWCD]
      exact hg _ inter_subset_right _ inter_subset_right
    have hcongr : μ̂[g, C ∪ D] =
        μ̂[fun W ↦ ∑ S ∈ W.powerset, if S ⊆ C then μ̂[g, S] else 0, C ∪ D] :=
      sum_congr rfl fun T hT ↦ congrArg _ (h T (mem_powerset.1 hT))
    rw [hcongr, moebius_sum (fun S ↦ if S ⊆ C then μ̂[g, S] else 0), ite_eq_right]
    intro hsub
    obtain ⟨x, hx⟩ := hD
    exact disjoint_left.1 hCD (hsub (mem_union_right _ hx)) hx
  have h : ∀ W ∈ (A ∪ B).powerset, f W = f (W ∩ A) + f (W ∩ B) := fun W hW ↦ by
    conv_lhs => rw [← inter_eq_left.2 (mem_powerset.1 hW), inter_union_distrib_left]
    exact hf _ inter_subset_right _ inter_subset_right
  rw [sum_congr rfl fun W hW ↦ by rw [h W hW, smul_add], sum_add_distrib,
    hsplit (fun W ↦ f (W ∩ A)) A B hAB hB, zero_add, union_comm,
    hsplit (fun W ↦ f (W ∩ B)) B A hAB.symm hA]
  · intro S hS T hT
    simp only [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.1 (hAB.mono_left hT), union_empty]
  · intro S hS T hT
    simp only [union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.1 (hAB.symm.mono_left hT), union_empty]

/-- If `G F = X F'` with `F 0 = 1` and the `k`-th coefficient of `F` has degree at most `d k`,
so has that of `G`. -/
theorem natDegree_coeff_le_of_mul_eq {R : Type*} [CommRing R] {F G : PowerSeries (Polynomial R)}
    {d : ℕ}
    (hF0 : constantCoeff F = 1) (h : G * F = X * d⁄dX F)
    (hF : ∀ k, (coeff k F).natDegree ≤ d * k) (m : ℕ) : (coeff m G).natDegree ≤ d * m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := congrArg (coeff m) h
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hF0, mul_one] at h1
    have hX : (coeff m (X * d⁄dX F)).natDegree ≤ d * m := by
      cases m with
      | zero => simp
      | succ k =>
        rw [coeff_succ_X_mul, coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have : (k + 1 : Polynomial R).natDegree = 0 := by
          exact_mod_cast Polynomial.natDegree_natCast (R := R) (k + 1)
        rw [this, add_zero]
        exact hF _
    rw [eq_sub_of_add_eq' h1]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hX ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    refine Polynomial.natDegree_mul_le.trans ((add_le_add (ih i hi') (hF _)).trans_eq ?_)
    rw [← mul_add, Nat.add_sub_cancel' hi'.le]

/-- **Integrality and degree of the cluster coefficients.** If a set `S` has weight `y ^ e S`
with `e S ≤ d * #S`, the `m`-th coefficient of the logarithmic derivative of the partition
polynomial is one integer polynomial in `y`, of degree at most `d * m`, over every field. -/
theorem exists_intPolynomial_coeff_logDeriv {V : Type*} (e : Finset V → ℕ) {d : ℕ} (h0 : e ∅ = 0)
    (he : ∀ S, e S ≤ d * #S) (W : Finset V) (m : ℕ) :
    ∃ P : Polynomial ℤ, P.natDegree ≤ d * m ∧ ∀ (K : Type*) [Field K] (y : K),
      coeff m (X * d⁄dX (∑ S ∈ W.powerset, monomial #S (y ^ e S)) *
        (∑ S ∈ W.powerset, monomial #S (y ^ e S) : PowerSeries K)⁻¹) =
          P.eval₂ (Int.castRingHom K) y := by
  set F : PowerSeries (Polynomial ℤ) := ∑ S ∈ W.powerset, monomial #S (Polynomial.X ^ e S) with hF
  have hF0 : constantCoeff F = 1 := by
    rw [hF, map_sum, sum_eq_single ∅]
    · rw [← coeff_zero_eq_constantCoeff_apply, card_empty, coeff_monomial_same, h0, pow_zero]
    · exact fun S _ hS ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, ite_eq_right]
        exact fun h ↦ hS (card_eq_zero.1 h.symm)
    · exact fun h ↦ absurd (empty_mem_powerset W) h
  set G := X * d⁄dX F * invOfUnit F 1 with hG
  have hGF : G * F = X * d⁄dX F := by
    rw [hG, mul_assoc, mul_comm (invOfUnit F 1), mul_invOfUnit F 1 hF0, mul_one]
  have hdF (k : ℕ) : (coeff k F).natDegree ≤ d * k := by
    rw [hF, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
    rw [coeff_monomial]
    split_ifs with h
    · exact (Polynomial.natDegree_X_pow_le _).trans (h ▸ he S)
    · simp
  refine ⟨coeff m G, natDegree_coeff_le_of_mul_eq hF0 hGF hdF m, fun K _ y ↦ ?_⟩
  set φ : Polynomial ℤ →+* K := Polynomial.eval₂RingHom (Int.castRingHom K) y with hφ
  have hFφ : PowerSeries.map φ F = ∑ S ∈ W.powerset, monomial #S (y ^ e S) := by
    rw [hF, map_sum]
    refine sum_congr rfl fun S _ ↦ PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_map, coeff_monomial, coeff_monomial]
    split_ifs <;> simp [hφ]
  have hne : constantCoeff (PowerSeries.map φ F) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        coeff_zero_eq_constantCoeff_apply, hF0,
      map_one]
    exact one_ne_zero
  have hd : PowerSeries.map φ (d⁄dX F) = d⁄dX (PowerSeries.map φ F) := PowerSeries.ext fun k ↦ by
    simp [coeff_derivative]
  have hX : PowerSeries.map φ (X * d⁄dX F) = X * d⁄dX (PowerSeries.map φ F) := by
    rw [map_mul, PowerSeries.map_X, hd]
  have h := congrArg (PowerSeries.map φ) hGF
  rw [map_mul, hX] at h
  rw [← hFφ, ← h, mul_assoc, PowerSeries.mul_inv_cancel _ hne, mul_one, PowerSeries.coeff_map]
  rfl

end Finset

