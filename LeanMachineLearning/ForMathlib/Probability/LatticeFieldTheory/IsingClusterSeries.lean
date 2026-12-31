/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.ClusterDecomposition
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.CayleyCluster
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.MayerExpansion
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.CayleyCluster
public import Mathlib.Algebra.BigOperators.Field

/-!
# The fugacity coefficients of the Ising model as cluster integrals

The cluster coefficient `c m` of the low temperature series of the Ising pressure on `ℤ ^ ι` is
`A ^ m` times the `m`-th coefficient of the series `∑ n * (connected cluster sums) z ^ n / n!`,
where `A = ∏ i, a i ^ 2` and the pair weight is `-1` on equal points, `(a i)⁻² - 1` on neighbours
in the direction `i` and `0` otherwise.

## Main results

* `Ising.clusterCoefficient_eq_coeff_clusterWeight`: the identification.

## References

* J. E. Mayer, M. G. Mayer, *Statistical Mechanics*, Wiley, 1940, Chapter 13.
* J. Li, Y. Li, Y. Qi, H.-Y. Sun, arXiv:2612.31314 (2026), §6, equations (6.21)–(6.23), for the
  cubic lattice with isotropic coupling.
-/

public section

open Finset PowerSeries TauCeti SimpleGraph

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube `[-m, m]^ι`. -/
local notation "B " m:max => Fintype.piFinset fun _ : ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^ι`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The cluster coefficient `c m` for the bond weights `a`. -/
local notation "C[" a ", " m "]" => ∑ U ∈ Finset.powerset (B (m - 1)) with 0 ∈ U,
  (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / Finset.card U

/-- The pair weight of the lattice gas of reversed spins. -/
local notation "φ[" a "]" => fun e : Sym2 (ι → ℤ) ↦
  ite (Sym2.IsDiag e) (-1 : ℝ) ((∏ i, @ite ℝ (∃ x : ι → ℤ, e = s(x, x + Pi.single i 1))
    (Classical.propDecidable _) ((a i ^ 2)⁻¹) 1) - 1)

/-- The sum over the connected graphs on `m` vertices of the edge products of a placement. -/
local notation "F[" a ", " m ", " x "]" =>
  ∑ G ∈ @Finset.filter _ (fun G : SimpleGraph (Fin m) ↦ G.Connected) (Classical.decPred _)
    Finset.univ, ∏ᶠ e ∈ G.edgeSet, φ[a] (Sym2.map x e)

variable (a : ι → ℝ)

/-- Two points that interact differ by at most one in each coordinate. -/
private lemma abs_sub_le_one_of_weight_ne_zero {x y : ι → ℤ} (h : φ[a] s(x, y) ≠ 0) (j : ι) :
    |x j - y j| ≤ 1 := by
  by_cases hxy : x = y
  · simp [hxy]
  have hstep (i : ι) (z : ι → ℤ) : |z j - (z + Pi.single i 1 : ι → ℤ) j| ≤ 1 := by
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  obtain ⟨i, z, hz⟩ : ∃ i z, s(x, y) = s(z, z + Pi.single i 1) := by
    by_contra hc
    push Not at hc
    refine h ?_
    simp only [Sym2.mk_isDiag_iff, hxy, ite_false]
    rw [prod_eq_one fun i _ ↦ ite_eq_right (not_exists.2 (hc i)), sub_self]
  rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hstep i x
  · rw [abs_sub_comm]
    exact hstep i y

/-- A placement of a connected graph with nonzero weight has diameter less than the number of
vertices. -/
private lemma abs_sub_lt_of_prod_ne_zero {m : ℕ} {x : Fin m → ι → ℤ} {G : SimpleGraph (Fin m)}
    (hG : G.Connected) (hG0 : ∏ᶠ e ∈ G.edgeSet, φ[a] (Sym2.map x e) ≠ 0) (u v : Fin m) (j : ι) :
    |x u j - x v j| < m := by
  have hedge {b c : Fin m} (hbc : G.Adj b c) : |x b j - x c j| ≤ 1 := by
    refine abs_sub_le_one_of_weight_ne_zero a (fun h0 ↦ hG0 ?_) j
    rw [finprod_mem_eq_finite_toFinset_prod _ G.edgeSet.toFinite]
    exact prod_eq_zero (i := s(b, c)) ((Set.Finite.mem_toFinset _).2 hbc) h0
  have hwalk {b c : Fin m} (p : G.Walk b c) : |x b j - x c j| ≤ p.length := by
    induction p with
    | nil => simp
    | @cons b d c h p ih =>
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
      exact (abs_sub_le _ (x d j) _).trans (add_le_add (hedge h) ih)
  obtain ⟨p, hp⟩ := (hG.preconnected u v).exists_isPath
  exact (hwalk p).trans_lt (by exact_mod_cast hp.length_lt.trans_eq (Fintype.card_fin m))

omit [Fintype ι] [DecidableEq ι] in
/-- Being a bond with a given step is invariant under translation. -/
lemma exists_eq_bond_map_add_iff {G : Type*} [AddCommGroup G] (v t : G) (e : Sym2 G) :
    (∃ x, e.map (v + ·) = s(x, x + t)) ↔ ∃ x, e = s(x, x + t) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨-v + x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨v + x, ?_⟩⟩
  · have := congrArg (Sym2.map (-v + ·)) hx
    simpa [Sym2.map_map, Function.comp_def, add_assoc] using this
  · simp [hx, add_assoc]

/-- The pair weight is invariant under translation. -/
private lemma weight_add (v : ι → ℤ) (e : Sym2 (ι → ℤ)) : φ[a] (e.map (v + ·)) = φ[a] e := by
  classical
  have h (i : ι) := exists_eq_bond_map_add_iff v (Pi.single i 1 : ι → ℤ) e
  simp only [Sym2.isDiag_map (add_right_injective v)]
  refine ite_congr rfl (fun _ ↦ rfl) fun _ ↦ congrArg (· - (1 : ℝ)) ?_
  exact prod_congr rfl fun i _ ↦ ite_congr (propext (h i)) (fun _ ↦ rfl) fun _ ↦ rfl

omit [DecidableEq ι] in
/-- Grouping the words through the origin by their set of letters. -/
private lemma sum_fiber_div_card_eq {m : ℕ} (T : Finset (ι → ℤ)) (g : (Fin m → ι → ℤ) → ℝ) :
    ∑ U ∈ T.powerset with 0 ∈ U,
        (∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ U) with univ.image x = U, g x) / #U =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ T) with 0 ∈ univ.image x,
        g x / #(univ.image x) := by
  rw [← sum_fiberwise_of_maps_to (s := {x ∈ Fintype.piFinset (fun _ : Fin m ↦ T) |
    0 ∈ univ.image x}) (g := fun x : Fin m → ι → ℤ ↦ univ.image x)
    (t := {U ∈ T.powerset | 0 ∈ U})]
  · refine sum_congr rfl fun U hU ↦ ?_
    obtain ⟨hU1, hU2⟩ := mem_filter.1 hU
    rw [sum_div]
    refine sum_congr ?_ fun x hx ↦ by rw [(mem_filter.1 hx).2]
    ext x
    simp only [mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨⟨fun i ↦ mem_powerset.1 hU1 (mem_image_of_mem x (mem_univ i)), hU2⟩, rfl⟩
    · rintro ⟨-, rfl⟩
      exact ⟨fun i ↦ mem_image_of_mem x (mem_univ i), rfl⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_powerset.2 (image_subset_iff.2 fun i _ ↦
      Fintype.mem_piFinset.1 hx1 i), hx2⟩

/-- **Counting modulo translation.** A translation invariant weight of placements of diameter less
than `m`, summed over the placements through the origin divided by the size of the image, is its
sum over the placements with a given vertex at the origin. -/
private lemma sum_div_card_image_eq {m : ℕ} (r : Fin m) (g : (Fin m → ι → ℤ) → ℝ)
    (hg : ∀ (v : ι → ℤ) x, g (fun i ↦ x i - v) = g x)
    (hd : ∀ x, g x ≠ 0 → ∀ u v j, |x u j - x v j| < m) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) with 0 ∈ univ.image x,
        g x / #(univ.image x) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) with x r = 0, g x := by
  have hbox {x : Fin m → ι → ℤ} (hx : g x ≠ 0) (w : Fin m) :
      (fun i ↦ x i - x w) ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) := by
    refine Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_
    have := abs_lt.1 (hd x hx i w j)
    simp only [Pi.sub_apply]
    omega
  have himage (x : Fin m → ι → ℤ) (v : ι → ℤ) :
      univ.image (fun i ↦ x i - v) = (univ.image x).image (· - v) := by
    rw [image_image, Function.comp_def]
  have hcard (x : Fin m → ι → ℤ) (v : ι → ℤ) :
      #(univ.image fun i ↦ x i - v) = #(univ.image x) := by
    rw [himage, card_image_of_injective _ (sub_left_injective (b := v))]
  have h1 : ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) with x r = 0, g x =
      ∑ y ∈ {x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) | x r = 0}.sigma
        fun x ↦ univ.image x, g y.1 / #(univ.image y.1) := by
    rw [sum_sigma]
    refine sum_congr rfl fun x _ ↦ ?_
    have : #(univ.image x) ≠ 0 :=
      card_ne_zero.2 ⟨x r, mem_image_of_mem x (mem_univ r)⟩
    dsimp only
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 this)]
  rw [h1]
  symm
  refine sum_bij_ne_zero (fun y _ _ i ↦ y.1 i - y.2) (fun y hy h0 ↦ ?_)
    (fun y hy _ z hz _ h ↦ ?_) (fun x hx h0 ↦ ?_) fun y _ _ ↦ ?_
  · obtain ⟨-, hv⟩ := mem_sigma.1 hy
    obtain ⟨w, -, hw⟩ := mem_image.1 hv
    refine mem_filter.2 ⟨hw ▸ hbox (div_ne_zero_iff.1 h0).1 w, ?_⟩
    exact mem_image.2 ⟨w, mem_univ _, by rw [hw, sub_self]⟩
  · have hy0 := (mem_filter.1 (mem_sigma.1 hy).1).2
    have hz0 := (mem_filter.1 (mem_sigma.1 hz).1).2
    obtain ⟨x, v⟩ := y
    obtain ⟨x', v'⟩ := z
    have hr := congrFun h r
    dsimp only at hr hy0 hz0
    rw [hy0, hz0, zero_sub, zero_sub, neg_inj] at hr
    subst hr
    obtain rfl : x = x' := funext fun i ↦ sub_left_injective (congrFun h i)
    rfl
  · have hx0 := (mem_filter.1 hx).2
    obtain ⟨w, -, hw⟩ := mem_image.1 hx0
    have hg0 : g x ≠ 0 := (div_ne_zero_iff.1 h0).1
    have hmem : (⟨fun i ↦ x i - x r, -x r⟩ : Σ _ : Fin m → ι → ℤ, ι → ℤ) ∈
        {x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) | x r = 0}.sigma
          fun x ↦ univ.image x :=
      mem_sigma.2 ⟨mem_filter.2 ⟨hbox hg0 r, sub_self _⟩,
        mem_image.2 ⟨w, mem_univ _, show x w - x r = -x r by rw [hw, zero_sub]⟩⟩
    refine ⟨_, hmem, ?_, funext fun i ↦ by simp⟩
    simpa only [hg, hcard] using h0
  · simp only [hg, hcard]

/-- The bonds of one direction that a set away from the boundary of the cube cuts. -/
private lemma prod_cut_direction_eq (b : ℝ) (hb : b ≠ 0) {m : ℕ} (hm : 0 < m) (i : ι)
    {S : Finset (ι → ℤ)} (hS : S ⊆ B (m - 1)) :
    ∏ x ∈ B m, ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) b =
      (b ^ 2) ^ #S * ((b ^ 2)⁻¹) ^ #{x ∈ S | x + Pi.single i 1 ∈ S} := by
  have hbox (x : ι → ℤ) (hx : x ∈ S) (y : ι → ℤ) (hy : ∀ j, |y j - x j| ≤ 1) : y ∈ B m := by
    refine Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_
    have h1 := mem_Icc.1 (Fintype.mem_piFinset.1 (hS hx) j)
    have h2 := abs_le.1 (hy j)
    omega
  set t : ι → ℤ := Pi.single i 1 with ht
  have h1 (j : ι) : |t j| ≤ 1 := by
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  have hA : {x ∈ B m | x ∈ S} = S := by
    rw [filter_mem_eq_inter, inter_eq_right]
    exact fun x hx ↦ hbox x hx x (by simp)
  have hB : #{x ∈ B m | x + t ∈ S} = #S := by
    refine card_bij (fun x _ ↦ x + t) (fun x hx ↦ (mem_filter.1 hx).2)
      (fun _ _ _ _ h ↦ add_right_cancel h) fun y hy ↦ ⟨y - t, mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · exact hbox y hy _ fun j ↦ by simpa [abs_sub_comm] using h1 j
    all_goals simp [hy]
  have hAB : {x ∈ B m | x ∈ S ∧ x + t ∈ S} = {x ∈ S | x + t ∈ S} := by
    rw [← filter_filter, hA]
  have hpow (x : ι → ℤ) : ite (x ∈ S ↔ x + t ∈ S) (1 : ℝ) (b) *
      b ^ (2 * (if x ∈ S ∧ x + t ∈ S then 1 else 0)) =
        b ^ ((if x ∈ S then 1 else 0) + if x + t ∈ S then 1 else 0) := by
    by_cases h1 : x ∈ S <;> by_cases h2 : x + t ∈ S <;> simp [h1, h2]
  have h := prod_congr rfl fun x (_ : x ∈ B m) ↦ hpow x
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← mul_sum, sum_add_distrib,
    ← card_filter, ← card_filter, ← card_filter, hA, hB, hAB, ← two_mul, pow_mul] at h
  rw [← pow_mul, inv_pow, ← pow_mul, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ (hb)), pow_mul]
  exact h

/-- The pairs of a set that are bonds of one direction. -/
private lemma prod_pair_direction_eq (b : ℝ) (i : ι) (S : Finset (ι → ℤ)) :
    (∏ e ∈ S.sym2 with ¬e.IsDiag, @ite ℝ (∃ x, e = s(x, x + Pi.single i 1))
      (Classical.propDecidable _) b 1) = b ^ #{x ∈ S | x + Pi.single i 1 ∈ S} := by
  classical
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  congr 1
  set t : ι → ℤ := Pi.single i 1 with ht
  have ht0 : t ≠ 0 := by simp [ht]
  have hne (x : ι → ℤ) : x ≠ x + t := fun h ↦ ht0 (left_eq_add.1 h)
  symm
  refine card_bij (fun x _ ↦ s(x, x + t)) (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_) fun e he ↦ ?_
  · rw [mem_filter] at hx
    simp [hx.1, hx.2, ht0]
  · rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    have h3 : t + t = 0 := by
      rw [h1, add_assoc, add_eq_left] at h2
      exact h2
    refine (ht0 (funext fun j ↦ ?_)).elim
    have := congrFun h3 j
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega
  · obtain ⟨h1, x, rfl⟩ := mem_filter.1 he
    rw [mem_filter, mk_mem_sym2_iff] at h1
    exact ⟨x, mem_filter.2 h1.1, rfl⟩

/-- The cut weight of a set away from the boundary of the cube is the lattice gas weight. -/
private lemma cut_weight_eq (ha : ∀ i, a i ≠ 0) {m : ℕ} (hm : 0 < m) {S : Finset (ι → ℤ)}
    (hS : S ⊆ B (m - 1)) : w∞[a, m, S] =
      (∏ i, a i ^ 2) ^ #S * ∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + φ[a] e) := by
  classical
  have h1 : ∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + φ[a] e) =
      ∏ i, ((a i ^ 2)⁻¹) ^ #{x ∈ S | x + Pi.single i 1 ∈ S} := by
    simp_rw [← prod_pair_direction_eq]
    rw [prod_comm]
    refine prod_congr rfl fun e he ↦ ?_
    simp only [(mem_filter.1 he).2, ite_false, add_sub_cancel]
  rw [h1, ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ prod_cut_direction_eq _ (ha i) hm i hS

/-- The operator `X d/dX` commutes with rescaling. -/
private lemma X_mul_derivative_rescale (c : ℝ) (Z : ℝ⟦X⟧) :
    X * d⁄dX (rescale c Z) = rescale c (X * d⁄dX Z) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_rescale, coeff_rescale, coeff_succ_X_mul,
      coeff_derivative, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Placements in a finite set of sites, seen as a type or as a subset. -/
private lemma sum_subtype_placement {m : ℕ} (W : Finset (ι → ℤ)) (G : SimpleGraph (Fin m))
    (f : Sym2 (ι → ℤ) → ℝ) :
    ∑ x : Fin m → W, ∏ᶠ e ∈ G.edgeSet, f ((e.map x).map Subtype.val) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ W), ∏ᶠ e ∈ G.edgeSet, f (e.map x) := by
  refine sum_bij (fun x _ i ↦ (x i).val)
    (fun x _ ↦ Fintype.mem_piFinset.2 fun i ↦ (x i).property) (fun x _ y _ h ↦ ?_)
    (fun y hy ↦ ⟨fun i ↦ ⟨y i, Fintype.mem_piFinset.1 hy i⟩, mem_univ _, rfl⟩)
    fun x _ ↦ finprod_mem_congr rfl fun e _ ↦ ?_
  · exact funext fun i ↦ Subtype.ext (congrFun h i)
  · simp only [Sym2.map_map, Function.comp_def]

/-- The coefficient of the logarithmic derivative on a finite set of sites away from the boundary
is a sum over the placements in that set. -/
private lemma logDeriv_coeff_eq (ha : ∀ i, a i ≠ 0) {m : ℕ} (hm : 0 < m) {W : Finset (ι → ℤ)}
    (hW : W ⊆ B (m - 1)) : H[(fun S ↦ w∞[a, m, S]), m, W] =
      (∏ i, a i ^ 2) ^ m * (m.factorial : ℝ)⁻¹ * m *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ W), F[a, m, x] := by
  classical
  set f : Sym2 W → ℝ := fun e ↦ φ[a] (e.map Subtype.val) with hf
  have hf1 (w : W) : f s(w, w) = -1 := by simp [hf]
  set Z : ℝ⟦X⟧ := ∑ S : Finset W, monomial #S (∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e)) with hZ
  have hprod (S : Finset W) : ∏ e ∈ S.sym2 with ¬e.IsDiag, (1 + f e) =
      ∏ e ∈ (S.map (.subtype _)).sym2 with ¬e.IsDiag, (1 + φ[a] e) := by
    rw [sym2_map, filter_map, prod_map]
    refine prod_congr (filter_congr fun e _ ↦ ?_) fun _ _ ↦ rfl
    exact (Sym2.isDiag_map Subtype.val_injective).symm.not
  have hE : E[(fun S ↦ w∞[a, m, S]), W] = rescale (∏ i, a i ^ 2) Z := by
    rw [hZ, map_sum]
    symm
    refine sum_bij (fun S _ ↦ S.map (.subtype _))
      (fun S _ ↦ mem_powerset.2 fun x hx ↦ by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact y.property)
      (fun S _ T _ h ↦ map_injective _ h) (fun T hT ↦ ?_) fun S _ ↦ ?_
    · refine ⟨T.subtype (· ∈ W), mem_univ _, ?_⟩
      exact subtype_map_of_mem fun x hx ↦ mem_powerset.1 hT hx
    · have hS : S.map (.subtype _) ⊆ B (m - 1) := fun x hx ↦ by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hx
        exact hW y.property
      beta_reduce
      rw [cut_weight_eq a ha hm hS, card_map, hprod]
      ext k
      rw [coeff_rescale, coeff_monomial, coeff_monomial, mul_ite, mul_zero]
      exact ite_congr rfl (fun h ↦ by rw [h]) fun _ ↦ rfl
  have hE0 : constantCoeff (E[(fun S ↦ w∞[a, m, S]), W] : ℝ⟦X⟧) ≠ 0 := by
    rw [hE, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, hZ, map_sum,
      sum_eq_single ∅]
    · simp
    · exact fun S _ hS ↦ by
        rw [coeff_monomial, ite_eq_right]
        exact fun h ↦ hS (card_eq_zero.1 h.symm)
    · simp
  have hmain := X_mul_derivative_gas f hf1
  rw [← hZ] at hmain
  rw [hE] at hE0 ⊢
  rw [X_mul_derivative_rescale, hmain, map_mul (rescale _), mul_assoc,
    PowerSeries.mul_inv_cancel _ hE0, mul_one, coeff_rescale, coeff_egf, eq_ratCast]
  have h := fun G : SimpleGraph (Fin m) ↦ sum_subtype_placement W G (φ[a])
  simp only [hf, h]
  rw [sum_comm]
  push_cast
  ring

/-- **The Möbius transform of the coefficients** counts the placements with a given image. -/
private lemma moebius_coeff_eq (ha : ∀ i, a i ≠ 0) {m : ℕ} (hm : 0 < m) {U : Finset (ι → ℤ)}
    (hU : U ⊆ B (m - 1)) : μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] =
      (∏ i, a i ^ 2) ^ m * (m.factorial : ℝ)⁻¹ * m *
        ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ U) with univ.image x = U, F[a, m, x] := by
  set c : Finset (ι → ℤ) → ℝ := fun V ↦ (∏ i, a i ^ 2) ^ m * (m.factorial : ℝ)⁻¹ * m *
    ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ V) with univ.image x = V, F[a, m, x] with hc
  have h (W : Finset (ι → ℤ)) (hW : W ⊆ U) :
      H[(fun S ↦ w∞[a, m, S]), m, W] = ∑ V ∈ W.powerset, c V := by
    rw [logDeriv_coeff_eq a ha hm (hW.trans hU), hc, ← mul_sum,
      ← sum_fiberwise_of_maps_to (g := fun x : Fin m → ι → ℤ ↦ univ.image x) (t := W.powerset)
        fun x hx ↦ mem_powerset.2 (image_subset_iff.2 fun i _ ↦ Fintype.mem_piFinset.1 hx i)]
    refine congrArg _ (sum_congr rfl fun V hV ↦ sum_congr ?_ fun _ _ ↦ rfl)
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, and_congr_left_iff]
    rintro rfl
    exact ⟨fun _ i ↦ mem_image_of_mem x (mem_univ i), fun _ i ↦
      mem_powerset.1 hV (mem_image_of_mem x (mem_univ i))⟩
  beta_reduce at h ⊢
  rw [sum_congr rfl fun W hW ↦ by rw [h W (mem_powerset.1 hW)]]
  exact moebius_sum c U

/-- The cluster sum of a connected graph in `ℤ ^ ι` is a sum over a box. -/
private lemma clusterWeight_eq_sum_box {m : ℕ} (hm : 0 < m) {G : SimpleGraph (Fin m)}
    (hG : G.Connected) :
    clusterWeight (Γ := Multiplicative (ι → ℤ)) (fun e ↦ φ[a] (e.map Multiplicative.toAdd))
        (Fin m) G =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) with x ⟨0, hm⟩ = 0,
        ∏ᶠ e ∈ G.edgeSet, φ[a] (e.map x) := by
  classical
  set r : Fin m := ⟨0, hm⟩
  set Q := {x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) | x r = 0} with hQ
  set f : Sym2 (Multiplicative (ι → ℤ)) → ℝ := fun e ↦ φ[a] (e.map Multiplicative.toAdd) with hf
  have hinv (g : Multiplicative (ι → ℤ)) (e) : f (e.map (g * ·)) = f e := by
    change φ[a] ((e.map (g * ·)).map Multiplicative.toAdd) = _
    rw [Sym2.map_map, show Multiplicative.toAdd ∘ (g * ·) =
      (g.toAdd + ·) ∘ Multiplicative.toAdd from rfl, ← Sym2.map_map]
    exact weight_add a _ _
  set E : (Fin m → ι → ℤ) ≃ (Fin m → Multiplicative (ι → ℤ)) :=
    (Equiv.refl _).arrowCongr Multiplicative.ofAdd
  have hE (x : Fin m → ι → ℤ) : ∏ᶠ e ∈ G.edgeSet, f (e.map (E x)) =
      ∏ᶠ e ∈ G.edgeSet, φ[a] (e.map x) :=
    finprod_mem_congr rfl fun e _ ↦ by simp only [hf, Sym2.map_map]; rfl
  rw [clusterWeight_eq hinv hG r, finsum_mem_eq_sum_of_subset (t := Q.map E.toEmbedding),
    sum_map]
  · exact sum_congr rfl fun x _ ↦ hE x
  · rintro x ⟨hx1, hx⟩
    rw [coe_map]
    refine ⟨E.symm x, mem_filter.2 ⟨?_, congrArg Multiplicative.toAdd hx1⟩, E.apply_symm_apply x⟩
    have h0 : E.symm x r = 0 := congrArg Multiplicative.toAdd hx1
    rw [Function.mem_support, ← E.apply_symm_apply x, hE] at hx
    refine Fintype.mem_piFinset.2 fun i ↦ Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_
    have h := abs_lt.1 (abs_sub_lt_of_prod_ne_zero a hG hx i r j)
    rw [h0, Pi.zero_apply, sub_zero] at h
    omega
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact congrArg Multiplicative.ofAdd (mem_filter.1 hy).2

open Classical in
/-- **The fugacity coefficients are cluster integrals.** The coefficient `c m` of the low
temperature series is `A ^ m`, `A = ∏ i, a i ^ 2`, times the `m`-th coefficient of the series of
`n` times the connected cluster sums of `ℤ ^ ι`. -/
theorem clusterCoefficient_eq_coeff_clusterWeight (ha : ∀ i, a i ≠ 0) {m : ℕ} (hm : 0 < m) :
    C[a, m] = (∏ i, a i ^ 2) ^ m * coeff m (egf fun n ↦ (n : ℝ) *
      ∑ G : SimpleGraph (Fin n) with G.Connected,
        clusterWeight (Γ := Multiplicative (ι → ℤ))
          (fun e ↦ φ[a] (e.map Multiplicative.toAdd)) (Fin n) G) := by
  set r : Fin m := ⟨0, hm⟩
  set Q := {x ∈ Fintype.piFinset (fun _ : Fin m ↦ B (m - 1)) | x r = 0} with hQ
  set f : Sym2 (Multiplicative (ι → ℤ)) → ℝ := fun e ↦ φ[a] (e.map Multiplicative.toAdd) with hf
  obtain ⟨g, hg⟩ : ∃ g : (Fin m → ι → ℤ) → ℝ, ∀ x, F[a, m, x] = g x := ⟨_, fun _ ↦ rfl⟩
  have hsum : ∑ U ∈ (B (m - 1)).powerset with 0 ∈ U,
      (∑ x ∈ Fintype.piFinset (fun _ : Fin m ↦ U) with univ.image x = U, g x) / #U =
        ∑ x ∈ Q, g x := by
    refine (sum_fiber_div_card_eq (B (m - 1)) g).trans (sum_div_card_image_eq r g
      (fun v x ↦ ?_) fun x hx u v j ↦ ?_)
    · rw [← hg, ← hg]
      refine sum_congr rfl fun G _ ↦ finprod_mem_congr rfl fun e _ ↦ ?_
      have h := weight_add a (-v) (e.map x)
      rw [Sym2.map_map] at h
      simpa only [neg_add_eq_sub, Function.comp_def] using h
    · rw [← hg] at hx
      obtain ⟨G, hG, hG0⟩ := exists_ne_zero_of_sum_ne_zero hx
      exact abs_sub_lt_of_prod_ne_zero a (mem_filter.1 hG).2 hG0 u v j
  have hR : ∑ G : SimpleGraph (Fin m) with G.Connected, clusterWeight f (Fin m) G =
      ∑ x ∈ Q, g x := by
    simp only [← hg]
    rw [sum_comm]
    exact sum_congr rfl fun G hG ↦ clusterWeight_eq_sum_box a hm (mem_filter.1 hG).2
  rw [coeff_egf, hR, eq_ratCast, ← hsum]
  push_cast
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun U hU ↦ ?_
  rw [moebius_coeff_eq a ha hm (mem_powerset.1 (mem_filter.1 hU).1)]
  simp only [hg]
  ring

end Ising
