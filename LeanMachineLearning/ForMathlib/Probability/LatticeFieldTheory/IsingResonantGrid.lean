/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingResonantCoupling

/-!
# The first residue of the Ising transfer matrix in the square grid is nonzero

The sum of squares of the tree sums at `exp (π i / r)` has a nonzero coefficient as soon as the
lattice contains a caterpillar with `2 r` sites. A comb in a strip of length `r` and height `1`
is one, with `r` bonds in one direction and `r - 1` in the other.

## Main results

* `Matrix.coeff_aeval_sum_sq_trees_ne_zero_of_caterpillar`: the criterion on any lattice with at
  most four bonds per site.
* `Matrix.sum_neg_one_pow_coeff_aeval_sum_sq_trees_ne_zero`: the alternating sum over the boxes
  keeps the first residue.
* `Ising.coeff_aeval_sum_sq_trees_grid_ne_zero`: in the square grid the coefficient of
  `w₀ ^ (2 r) w₁ ^ (2 r - 2)` is nonzero.

## References

* Jinzheng Li, Yuqi Li, Yidi Qi, Hao-Yu Sun, *Differential transcendence and non-holonomicity of the
  three-dimensional Ising model*, arXiv:2612.02396, proof of Proposition A.1. The paper takes a
  zigzag tree, so that no further bonds join its sites. Nonvanishing needs only one tree, because
  all terms have the same sign.
-/

public section

open Finset MvPolynomial
open scoped Matrix.TreeSum

namespace Matrix

variable {V E ι : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Inclusion and exclusion**: the alternating sum over `T` of the sums over the elements with all
the properties in `T` is the sum over the elements with none of the properties. -/
private lemma sum_neg_one_pow_mul_sum_filter_eq {α κ R : Type*} [Fintype α] [Fintype κ]
    [DecidableEq κ] [CommRing R] (p : α → Prop) [DecidablePred p] (Z : κ → α → Prop)
    [∀ i, DecidablePred (Z i)] (q : α → R) :
    ∑ T : Finset κ, (-1) ^ #T * ∑ x with p x ∧ ∀ i ∈ T, Z i x, q x =
      ∑ x with p x ∧ ∀ i, ¬Z i x, q x := by
  have key (x : α) : ∑ T : Finset κ, (-1 : R) ^ #T * (if ∀ i ∈ T, Z i x then 1 else 0) =
      if ∀ i, ¬Z i x then 1 else 0 := by
    have h := prod_add (fun i ↦ -(if Z i x then 1 else 0 : R)) (fun _ ↦ 1) univ
    simp only [powerset_univ, prod_const_one, mul_one, prod_neg, prod_boole] at h
    refine (sum_congr rfl fun T _ ↦ ?_).trans (h.symm.trans ?_)
    · congr 1
      split_ifs <;> rfl
    rw [show (∏ i, (-(if Z i x then 1 else 0 : R) + 1)) = ∏ i, if ¬Z i x then 1 else 0 from
      prod_congr rfl fun i _ ↦ by split_ifs <;> simp, prod_boole]
    simp only [mem_univ, forall_true_left]
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x
  · have := congrArg (· * q x) (key x)
    simp only [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul] at this
    simpa [hx, ite_and] using this
  · simp [hx]

omit [Fintype V] in
/-- The indicator modulo two of distinct sites is nonzero exactly at these sites. -/
private lemma sum_apply_single_ne_zero_iff {X : Type*} [Fintype X] {f : X → V}
    (hf : Function.Injective f) {v : V} :
    (∑ x, Pi.single (f x) 1 : V → ZMod 2) v ≠ 0 ↔ v ∈ univ.image f := by
  rw [← sum_image (s := univ) (g := f) (f := fun u ↦ (Pi.single u 1 : V → ZMod 2)) hf.injOn,
    Finset.sum_apply, Finset.sum_pi_single]
  split_ifs with hv <;> simp [hv]

/-- The indicator modulo two of distinct sites has as many flipped spins as there are sites. -/
private lemma hammingNorm_sum_single {X : Type*} [Fintype X] {f : X → V}
    (hf : Function.Injective f) :
    hammingNorm (∑ x, Pi.single (f x) 1 : V → ZMod 2) = Fintype.card X := by
  rw [hammingNorm, ← card_univ, ← card_image_of_injective _ hf]
  congr 1
  ext v
  rw [mem_filter_univ, sum_apply_single_ne_zero_iff hf]

/-- **The first residue survives equal couplings when the lattice contains a caterpillar**: take a
path `s 0, …, s (n + 1)`, `n ≥ 1`, and a pendant site `t i` at each inner site, all different, with
bonds `h` along the path and `w` to the pendant sites. When no site has more than four bonds and all
bonds of a direction share one variable, the sum of squares of the tree sums with `2 (n + 1)`
flipped spins, over any set `𝒰` containing the boundary of the caterpillar, has a nonzero
coefficient at the square of the monomial of the caterpillar. -/
theorem coeff_aeval_sum_sq_trees_ne_zero_of_caterpillar (a b : E → V) (dir : E → ι)
    (hdeg : ∀ v, #{e | a e = v ∨ b e = v} ≤ 4) {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 2) → V)
    (t : Fin n → V) (hinj : Function.Injective (Sum.elim s t)) (h : Fin (n + 1) → E)
    (w : Fin n → E) (hh : ∀ i, s(a (h i), b (h i)) = s(s i.castSucc, s i.succ))
    (hw : ∀ i, s(a (w i), b (w i)) = s(s i.castSucc.succ, t i)) {𝒰 : Finset (V → ZMod 2)}
    (h𝒰 : ∀ u ∈ 𝒰, hammingNorm u = 2 * (n + 1))
    (hmem : (∑ x, Pi.single (Sum.elim s t x) 1 : V → ZMod 2) ∈ 𝒰) :
    (aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
      (∑ u ∈ 𝒰, 𝒫[a, b, Complex.exp (Real.pi * Complex.I / (n + 1 : ℕ)), u] ^ 2)).coeff
      (((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1) +
        ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1)) ≠ 0 := by
  classical
  obtain ⟨F, ⟨hg, hF⟩, hsplit, hcard, hcard', himage, hsum⟩ :=
    exists_allOdd_tree_of_caterpillar a b s t hinj h w hh hw
  have hone (v : V) : (∑ x, Pi.single (Sum.elim s t x) 1 : V → ZMod 2) v ≠ 0 ↔
      v ∈ univ.image (Sum.elim s t) := sum_apply_single_ne_zero_iff hinj
  have hn' : ∑ e ∈ F, Finsupp.single (dir e) 1 =
      (∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1 := by
    rw [hF, sum_map, Fintype.sum_sum_type]
    rfl
  rw [← hn']
  refine coeff_aeval_sum_sq_trees_ne_zero a b dir hdeg (by omega) h𝒰 hmem hsum (fun e he ↦ ?_)
    hsplit hcard
  rw [hone, hone, ← himage]
  exact ⟨mem_union_left _ (mem_image_of_mem a he), mem_union_right _ (mem_image_of_mem b he)⟩

/-- **The alternating sum over the boxes keeps the first residue** (the four box difference of Li,
Li, Qi and Sun, proof of Proposition A.1): let `Φ i` be sets of sites, the far faces of a box, and
let the caterpillar meet every one of them. A configuration lies in the smaller boxes of `T` when it
vanishes on the faces in `T`. Then the alternating sum over `T` of the coefficient is nonzero,
because it is the sum over the configurations which meet every face, and these all have the same
sign. -/
theorem sum_neg_one_pow_coeff_aeval_sum_sq_trees_ne_zero (a b : E → V) (dir : E → ι)
    (hdeg : ∀ v, #{e | a e = v ∨ b e = v} ≤ 4) {n : ℕ} (hn : 1 ≤ n) (s : Fin (n + 2) → V)
    (t : Fin n → V) (hinj : Function.Injective (Sum.elim s t)) (h : Fin (n + 1) → E)
    (w : Fin n → E) (hh : ∀ i, s(a (h i), b (h i)) = s(s i.castSucc, s i.succ))
    (hw : ∀ i, s(a (w i), b (w i)) = s(s i.castSucc.succ, t i)) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (Φ : κ → Finset V) (hΦ : ∀ i, ∃ x, Sum.elim s t x ∈ Φ i) :
    ∑ T : Finset κ, (-1) ^ #T * (aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
      (∑ u : V → ZMod 2 with hammingNorm u = 2 * (n + 1) ∧ ∀ i ∈ T, ∀ v ∈ Φ i, u v = 0,
        𝒫[a, b, Complex.exp (Real.pi * Complex.I / (n + 1 : ℕ)), u] ^ 2)).coeff
      (((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1) +
        ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1)) ≠ 0 := by
  classical
  set d := ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1) +
    ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1)
  set q : (V → ZMod 2) → ℂ := fun u ↦ (aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
    (𝒫[a, b, Complex.exp (Real.pi * Complex.I / (n + 1 : ℕ)), u] ^ 2)).coeff d with hq
  have hcoeff (S : Finset (V → ZMod 2)) : (aeval (fun e ↦ (X (dir e) : MvPolynomial ι ℂ))
      (∑ u ∈ S, 𝒫[a, b, Complex.exp (Real.pi * Complex.I / (n + 1 : ℕ)), u] ^ 2)).coeff d =
      ∑ u ∈ S, q u := by
    rw [map_sum, AddMonoidAlgebra.coeff_sum, sum_apply]
  simp only [hcoeff]
  rw [sum_neg_one_pow_mul_sum_filter_eq (fun u : V → ZMod 2 ↦ hammingNorm u = 2 * (n + 1))
    (fun i u ↦ ∀ v ∈ Φ i, u v = 0) q, ← hcoeff]
  refine coeff_aeval_sum_sq_trees_ne_zero_of_caterpillar a b dir hdeg hn s t hinj h w hh hw
    (fun u hu ↦ (mem_filter.1 hu).2.1) (mem_filter.2 ⟨mem_univ _, ?_, fun i hi ↦ ?_⟩)
  · rw [hammingNorm_sum_single hinj, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    ring
  obtain ⟨x, hx⟩ := hΦ i
  exact (sum_apply_single_ne_zero_iff hinj).2 (mem_image_of_mem _ (mem_univ x)) (hi _ hx)

end Matrix

namespace Ising

open scoped Classical in
/-- **The first residue of the square grid is nonzero** (Li, Li, Qi and Sun, Proposition A.1,
equation (A.9)): take a finite set `Λ` of sites containing the points `(x, y)` with `x ≤ r` and `y ≤
1`, and a finite type `E` of its nearest neighbour bonds, each from `a e` in direction `dir e` to `b
e`. Give the bonds of each direction one variable. Then the sum of squares of the tree sums with `2
r` flipped spins at `exp (π i / r)` has a nonzero coefficient at `w₀ ^ (2 r) w₁ ^ (2 r - 2)`. -/
theorem coeff_aeval_sum_sq_trees_grid_ne_zero {E : Type*} [Fintype E] [DecidableEq E] {r : ℕ}
    (hr : 2 ≤ r) {Λ : Finset (Fin 2 → ℤ)} (hΛ : ∀ x y : ℕ, x ≤ r → y ≤ 1 → ![(x : ℤ), y] ∈ Λ)
    (a b : E → Λ) (dir : E → Fin 2) (hb : ∀ e, (b e).val = (a e).val + Pi.single (dir e) 1)
    (hinje : Function.Injective fun e ↦ (a e, dir e))
    (hbonds : ∀ (u v : Λ) (d : Fin 2), v.val = u.val + Pi.single d 1 →
      ∃ e, a e = u ∧ b e = v ∧ dir e = d) :
    (aeval (fun e ↦ (X (dir e) : MvPolynomial (Fin 2) ℂ))
      (∑ u : Λ → ZMod 2 with hammingNorm u = 2 * r,
        𝒫[a, b, Complex.exp (Real.pi * Complex.I / r), u] ^ 2)).coeff
      (Finsupp.single 0 (2 * r) + Finsupp.single 1 (2 * r - 2)) ≠ 0 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h0' (x y : ℤ) : ![x, y] + Pi.single (0 : Fin 2) 1 = ![x + 1, y] := by
    ext i; fin_cases i <;> simp
  have h1' (x : ℤ) : ![x, 0] + Pi.single (1 : Fin 2) 1 = ![x, 1] := by
    ext i; fin_cases i <;> simp
  let s (i : Fin (n + 2)) : Λ := ⟨_, hΛ i 0 (by omega) (by omega)⟩
  let t (i : Fin n) : Λ := ⟨_, hΛ (i + 1) 1 (by omega) le_rfl⟩
  have hh (i : Fin (n + 1)) : ∃ e, a e = s i.castSucc ∧ b e = s i.succ ∧ dir e = 0 :=
    hbonds _ _ 0 (by simp [s, h0'])
  have hw (i : Fin n) : ∃ e, a e = s i.castSucc.succ ∧ b e = t i ∧ dir e = 1 :=
    hbonds _ _ 1 (by simp [s, t, h1'])
  choose h hha hhb hhd using hh
  choose w hwa hwb hwd using hw
  have hinj : Function.Injective (Sum.elim s t) := by
    refine Function.Injective.sumElim (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) fun i j hij ↦ ?_
    · simpa [s, Fin.val_inj] using hij
    · simpa [t, Fin.val_inj] using hij
    · simp [s, t] at hij
  have hsupp : hammingNorm (∑ x, Pi.single (Sum.elim s t x) 1 : Λ → ZMod 2) = 2 * (n + 1) := by
    rw [Matrix.hammingNorm_sum_single hinj, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hdeg (v : Λ) : #{e : E | a e = v ∨ b e = v} ≤ 4 := by
    refine (card_le_card_of_injOn (fun e ↦ (dir e, decide (a e = v)))
      (t := (univ : Finset (Fin 2 × Bool))) (fun _ _ ↦ mem_univ _) fun e he f hf hef ↦ ?_).trans
      (by simp)
    obtain ⟨hd, hside⟩ := Prod.ext_iff.1 hef
    refine hinje (Prod.ext ?_ hd)
    rw [coe_filter_univ] at he hf
    by_cases hav : a e = v
    · have hav' : a f = v := by simpa [hav] using hside.symm
      exact hav.trans hav'.symm
    · have hav' : a f ≠ v := by simpa [hav] using hside.symm
      have hbv := congrArg Subtype.val ((he.resolve_left hav).trans (hf.resolve_left hav').symm)
      rw [hb, hb, show dir e = dir f from hd] at hbv
      exact Subtype.ext (add_right_cancel hbv)
  have key := Matrix.coeff_aeval_sum_sq_trees_ne_zero_of_caterpillar a b dir hdeg
    (n := n) (by omega) s t hinj h w (fun i ↦ by rw [hha, hhb]) (fun i ↦ by rw [hwa, hwb])
    (𝒰 := {u : Λ → ZMod 2 | hammingNorm u = 2 * (n + 1)}) (fun u hu ↦ (mem_filter.1 hu).2)
    (mem_filter.2 ⟨mem_univ _, hsupp⟩)
  have hexp : (Finsupp.single 0 (2 * (n + 1)) + Finsupp.single 1 (2 * (n + 1) - 2) :
      Fin 2 →₀ ℕ) =
      ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1) +
        ((∑ i, Finsupp.single (dir (h i)) 1) + ∑ i, Finsupp.single (dir (w i)) 1) := by
    simp only [hhd, hwd, sum_const, card_univ, Fintype.card_fin]
    ext i
    fin_cases i <;> simp <;> omega
  rw [hexp]
  convert key

end Ising
