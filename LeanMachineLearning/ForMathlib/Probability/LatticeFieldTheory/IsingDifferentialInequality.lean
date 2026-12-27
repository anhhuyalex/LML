/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCurrentCluster

/-!
# The finite-volume differential inequality of Duminil-Copin and Tassion

For a ferromagnetic Ising model on a finite set `V` of sites with a ghost site `none`, a lower bound
for the truncated correlation `⟨σ_o σ_x σ_y⟩ - ⟨σ_o⟩ ⟨σ_x σ_y⟩` by the correlations inside the
random set of sites which are not connected to the ghost. No lattice is assumed: the edges form any
finite set of non-loop pairs.

## Main results

* `Ising.sum_cluster_mul_le`: the bound for one orientation of an edge.
* `Ising.truncated_eq_add`: the truncated correlation as the sum of the two orientations.
* `Ising.sum_cluster_eq`: the total weight of the clusters, `1 - ⟨σ_o⟩²` after division.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.6.
-/

public section

open Finset SimpleGraph MeasureTheory.Current
open scoped Nat

namespace Ising

variable {V : Type*} [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)]
  {F : Finset (Sym2 (Option V))}

/-- The spin at a site of `V` or at the ghost site, as a character of the configurations. -/
local notation "χ₁ " x:max =>
  Option.elim x (1 : (V → ℤˣ) →* ℤˣ) (Pi.evalMonoidHom fun _ : V ↦ ℤˣ)

/-- The character of an edge: the product of the spins at its ends. -/
local notation "χE " e:max =>
  Sym2.lift (Subtype.mk (fun a b ↦ (χ₁ a) * χ₁ b) (fun _ _ ↦ mul_comm _ _)) (Subtype.val e)

/-- The graph of the edges on which the current `N` is positive. -/
local notation "𝔾 " N:max =>
  fromEdgeSet (Set.image Subtype.val (Set.ofPred fun e : F ↦ (N : F → ℕ) e ≠ 0))

variable (J : F → ℝ)

/-- The source of a current. -/
local notation "∂ " n:max => ∏ e : F, (χE e) ^ (n : F → ℕ) e

/-- The weight of a current. -/
local notation "w " n:max => ∏ e : F, J e ^ (n : F → ℕ) e / ((n : F → ℕ) e)!

/-- The sum of the weights of the currents with source `ψ`. -/
local notation "Z " ψ:max => ∑' n : F → ℕ, ite (Eq (∂ n) ψ) (w n) 0

/-- The indicator of an event of currents. -/
local notation "𝟙 " P:max => Set.indicator (Set.ofPred P) (fun _ : F → ℕ ↦ (1 : ℝ))

/-- The double current with sources `ψ₁`, `ψ₂` on the event `P` of the total current. -/
local notation "T " ψ₁:max ψ₂:max P:max => ∑' p : (F → ℕ) × (F → ℕ),
  ite (And (Eq (∂ (Prod.fst p)) ψ₁) (Eq (∂ (Prod.snd p)) ψ₂))
    ((w (Prod.fst p)) * (w (Prod.snd p)) * (𝟙 P) (HAdd.hAdd (Prod.fst p) (Prod.snd p))) 0

/-- The event that the sites which are not connected to `z` are those of `S`. -/
local notation "𝔼 " z:max S:max =>
  fun N : F → ℕ ↦
    Eq (SetLike.coe (S : Finset (Option V))) (Set.ofPred fun u ↦ ¬SimpleGraph.Reachable (𝔾 N) z u)

/-- The edges with both ends in `S`. -/
local notation "𝔸 " S:max =>
  Finset.filter (fun e : F ↦
    Membership.mem (Finset.sym2 (S : Finset (Option V))) (Subtype.val e)) Finset.univ

/-- The correlation of `ψ` for the model on the edges inside `S`. -/
local notation "⟨" ψ "⟩ₛ " S:max =>
  (∑' m : {e // e ∈ 𝔸 S} → ℕ, ite (Eq (∏ a, (χE (Subtype.val a)) ^ m a) ψ)
      (∏ a, J (Subtype.val a) ^ m a / (m a)!) 0) /
    ∑' m : {e // e ∈ 𝔸 S} → ℕ, ite (Eq (∏ a, (χE (Subtype.val a)) ^ m a) 1)
      (∏ a, J (Subtype.val a) ^ m a / (m a)!) 0

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
private lemma character_mul_self (ψ : (V → ℤˣ) →* ℤˣ) : ψ * ψ = 1 :=
  MonoidHom.ext fun x ↦ Int.units_mul_self (ψ x)

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
private lemma indicator_le_one (P : (F → ℕ) → Prop) (n : F → ℕ) : |(𝟙 P) n| ≤ 1 := by
  by_cases h : n ∈ Set.ofPred P <;> simp [h]

omit [Fintype V] [DecidableEq V] in
private lemma summable_double (ψ₁ ψ₂ : (V → ℤˣ) →* ℤˣ) (P : (F → ℕ) → Prop) :
    Summable fun p : (F → ℕ) × (F → ℕ) ↦ ite (And (Eq (∂ p.1) ψ₁) (Eq (∂ p.2) ψ₂))
      ((w p.1) * (w p.2) * (𝟙 P) (p.1 + p.2)) 0 := by
  have h : Summable fun n : F → ℕ ↦ |w n| :=
    (summable_prod_pi (f := fun e k ↦ J e ^ k / k !)
      fun e ↦ Real.summable_pow_div_factorial (J e)).abs
  refine Summable.of_norm_bounded
    (h.mul_of_nonneg h (fun _ ↦ abs_nonneg _) fun _ ↦ abs_nonneg _) fun p ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (indicator_le_one P _)
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

omit [Fintype V] [DecidableEq V] in
/-- Events which agree on the currents with the given sources give the same double current. -/
private lemma double_congr (ψ₁ ψ₂ : (V → ℤˣ) →* ℤˣ) {P Q : (F → ℕ) → Prop}
    (h : ∀ p : (F → ℕ) × (F → ℕ), (∂ p.1) = ψ₁ → (∂ p.2) = ψ₂ →
      (P (p.1 + p.2) ↔ Q (p.1 + p.2))) : (T ψ₁ ψ₂ P) = T ψ₁ ψ₂ Q := by
  refine tsum_congr fun p ↦ ?_
  split_ifs with hp
  swap
  · rfl
  have := h p hp.1 hp.2
  congr 1
  by_cases hP : P (p.1 + p.2)
  · rw [Set.indicator_of_mem (show p.1 + p.2 ∈ Set.ofPred P from hP),
      Set.indicator_of_mem (show p.1 + p.2 ∈ Set.ofPred Q from this.1 hP)]
  · rw [Set.indicator_of_notMem (show p.1 + p.2 ∉ Set.ofPred P from hP),
      Set.indicator_of_notMem (show p.1 + p.2 ∉ Set.ofPred Q from mt this.2 hP)]

omit [Fintype V] [DecidableEq V] in
/-- Summing over the possible sets of sites not connected to `z`. -/
private lemma sum_double_cluster (ψ₁ ψ₂ : (V → ℤˣ) →* ℤˣ) (z : Option V)
    (𝒮 : Finset (Finset (Option V))) (P : (F → ℕ) → Prop) :
    ∑ S ∈ 𝒮, (T ψ₁ ψ₂ (fun N ↦ (𝔼 z S) N ∧ P N)) =
      T ψ₁ ψ₂ (fun N ↦ (∃ S ∈ 𝒮, (𝔼 z S) N) ∧ P N) := by
  rw [← Summable.tsum_finsetSum fun S _ ↦ summable_double J ψ₁ ψ₂ _]
  refine tsum_congr fun p ↦ ?_
  split_ifs with hp
  swap
  · exact sum_const_zero
  rw [← mul_sum]
  congr 1
  set N := p.1 + p.2
  have huniq {S S' : Finset (Option V)} (h : (𝔼 z S) N) (h' : (𝔼 z S') N) : S = S' :=
    Finset.coe_injective (h.trans h'.symm)
  by_cases hN : (∃ S ∈ 𝒮, (𝔼 z S) N) ∧ P N
  swap
  · rw [Set.indicator_of_notMem (by exact hN)]
    exact sum_eq_zero fun S hS ↦ Set.indicator_of_notMem (fun h ↦ hN
      ⟨⟨S, hS, (show _ ∧ _ from h).1⟩, (show _ ∧ _ from h).2⟩) _
  obtain ⟨⟨S, hS, hES⟩, hP⟩ := hN
  rw [Set.indicator_of_mem (by exact ⟨⟨S, hS, hES⟩, hP⟩),
    sum_eq_single_of_mem S hS fun S' _ hne ↦
      Set.indicator_of_notMem (fun h ↦ hne (huniq (show _ ∧ _ from h).1 hES)) _]
  exact Set.indicator_of_mem (by exact ⟨hES, hP⟩) _

/-- The characters of the spins inside `S`. -/
local notation "ℍ " S:max => MonoidHom.ker (MonoidHom.compHom' (N := V → ℤˣ) (P := ℤˣ)
  (Subgroup.subtype (Subgroup.pi (Set.ofPred fun v : V ↦ some v ∈ (S : Set (Option V)))
    fun _ ↦ ⊥)))

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
private lemma spin_mem {S : Set (Option V)} {a : Option V} (ha : a ∈ S) : (χ₁ a) ∈ ℍ S := by
  cases a with
  | none => exact one_mem _
  | some v =>
    exact MonoidHom.ext fun s ↦ Subgroup.mem_bot.1 (Subgroup.mem_pi _ |>.1 s.property v ha)

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
private lemma disjoint_spin (S : Set (Option V)) : Disjoint (ℍ S) (ℍ (Sᶜ)) := by
  classical
  refine Subgroup.disjoint_def.2 fun {ψ} h1 h2 ↦ MonoidHom.ext fun s ↦ ?_
  set s₁ : V → ℤˣ := fun v ↦ if some v ∈ S then 1 else s v with hs₁
  set s₂ : V → ℤˣ := fun v ↦ if some v ∈ S then s v else 1 with hs₂
  have hs : s = s₁ * s₂ := funext fun v ↦ by
    by_cases h : some v ∈ S <;> simp [hs₁, hs₂, h]
  have e1 := DFunLike.congr_fun (show _ = _ from h1) ⟨s₁, (Subgroup.mem_pi _).2 fun v hv ↦
    Subgroup.mem_bot.2 (ite_eq_left hv)⟩
  have e2 := DFunLike.congr_fun (show _ = _ from h2) ⟨s₂, (Subgroup.mem_pi _).2 fun v hv ↦
    Subgroup.mem_bot.2 (ite_eq_right hv)⟩
  replace e1 : ψ s₁ = 1 := e1
  replace e2 : ψ s₂ = 1 := e2
  rw [hs, map_mul, e1, e2, one_mul, one_apply]

omit [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- The hypotheses of the factorization theorem for the event `𝔼 z S`. -/
private lemma factor_hyps (z : Option V) (S : Finset (Option V)) :
    let B : Finset F := {e | ∀ a ∈ e.val, a ∉ S}
    Disjoint (𝔸 S) B ∧ (∀ e ∈ 𝔸 S, (χE e) ∈ ℍ (S : Set (Option V))) ∧
      (∀ e ∈ B, (χE e) ∈ ℍ ((S : Set (Option V))ᶜ)) ∧
      (∀ n, (𝟙 (𝔼 z S)) n ≠ 0 → ∀ e ∉ 𝔸 S ∪ B, n e = 0) ∧
      ∀ n n', (∀ e ∉ 𝔸 S, n e = n' e) → (𝟙 (𝔼 z S)) n = (𝟙 (𝔼 z S)) n' := by
  intro B
  have hmem (e : Sym2 (Option V)) (R : Set (Option V)) (h : ∀ a ∈ e, a ∈ R) :
      Sym2.lift (Subtype.mk (fun a b ↦ (χ₁ a) * χ₁ b) (fun _ _ ↦ mul_comm _ _)) e ∈ ℍ R := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.lift_mk]
      exact mul_mem (spin_mem (h a (Sym2.mem_mk_left _ _))) (spin_mem (h b (Sym2.mem_mk_right _ _)))
  have hA (e : F) : e ∈ 𝔸 S ↔ ∀ a ∈ e.val, a ∈ S := by rw [mem_filter_univ, mem_sym2_iff]
  have hB (e : F) : e ∈ B ↔ ∀ a ∈ e.val, a ∉ S := mem_filter_univ e
  have hu (n : F → ℕ) (hE : (𝔼 z S) n) (u : Option V) :
      u ∈ (S : Set (Option V)) ↔ ¬(𝔾 n).Reachable z u := Set.ext_iff.1 hE u
  refine ⟨disjoint_left.2 fun e h1 h2 ↦ ?_, fun e he ↦ hmem _ _ ((hA e).1 he),
    fun e he ↦ hmem _ _ ((hB e).1 he), fun n hn e he ↦ ?_, fun n n' h ↦ ?_⟩
  · exact (hB e).1 h2 _ e.val.out_fst_mem ((hA e).1 h1 _ e.val.out_fst_mem)
  · have hE : (𝔼 z S) n := Set.mem_of_indicator_ne_zero hn
    by_contra h0
    have key {a b : Option V} (ha : a ∈ e.val) (hb : b ∈ e.val) : a ∈ S ↔ b ∈ S :=
      cluster_ne_zero_imp (S := (S : Set (Option V))) (hu n hE) h0 ha hb
    refine he (mem_union.2 ?_)
    by_cases h1 : e.val.out.1 ∈ S
    · exact .inl ((hA e).2 fun a ha ↦ (key e.val.out_fst_mem ha).1 h1)
    · exact .inr ((hB e).2 fun a ha haS ↦ h1 ((key ha e.val.out_fst_mem).1 haS))
  have hiff : (𝔼 z S) n ↔ (𝔼 z S) n' := by
    have hN (e : F) : (∀ a ∈ e.val, a ∈ (S : Set (Option V))) ∨ n e = n' e := by
      by_cases he : e ∈ 𝔸 S
      · exact .inl ((hA e).1 he)
      · exact .inr (h e he)
    exact ⟨fun hE ↦ Set.ext (cluster_congr hN (hu n hE)),
      fun hE ↦ Set.ext (cluster_congr (fun e ↦ (hN e).imp_right Eq.symm) (hu n' hE))⟩
  by_cases hE : (𝔼 z S) n
  · rw [Set.indicator_of_mem (by exact hE), Set.indicator_of_mem (by exact hiff.1 hE)]
  · rw [Set.indicator_of_notMem (by exact hE),
      Set.indicator_of_notMem (by exact mt hiff.2 hE)]

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
private lemma double_mono (hJ : ∀ e, 0 ≤ J e) (ψ₁ ψ₂ : (V → ℤˣ) →* ℤˣ) {P Q : (F → ℕ) → Prop}
    [DecidableEq ((V → ℤˣ) →* ℤˣ)] (h : ∀ N, P N → Q N) : (T ψ₁ ψ₂ P) ≤ T ψ₁ ψ₂ Q := by
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_double J ψ₁ ψ₂ P)
    (summable_double J ψ₁ ψ₂ Q)
  have hw (n : F → ℕ) : 0 ≤ w n :=
    prod_nonneg fun e _ ↦ div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)
  split_ifs
  swap
  · exact le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw _) (hw _))
  exact Set.indicator_le_indicator_of_subset (s := Set.ofPred P) (t := Set.ofPred Q) h
    (fun _ ↦ zero_le_one) _

omit [Fintype V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- A current has a sub-current with source `σ_u σ_v` if and only if `u` and `v` are connected. -/
private lemma exists_source_iff [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (N : F → ℕ)
    (u v : Option V) :
    (∃ k ∈ Iic N, (∂ k) = (χ₁ u) * χ₁ v) ↔ SimpleGraph.Reachable (𝔾 N) u v := by
  rcases eq_or_ne u v with rfl | huv
  · refine iff_of_true ⟨0, mem_Iic.2 zero_le, ?_⟩ .rfl
    rw [character_mul_self]
    exact prod_eq_one fun _ _ ↦ pow_zero _
  simp only [mem_Iic]
  rw [exists_le_prod_spinCharacter_eq_iff_reachable hF N huv, coe_image, coe_filter_univ]

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- The sources of one current connect them in the total current. -/
private lemma reachable_of_source [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) {k N : F → ℕ}
    (hk : k ≤ N) {u v : Option V} (h : (∂ k) = (χ₁ u) * χ₁ v) :
    SimpleGraph.Reachable (𝔾 N) u v := by
  classical
  exact (exists_source_iff hF N u v).1 ⟨k, mem_Iic.2 hk, h⟩

omit [Fintype V] in
/-- **Claim 2 for a cluster**: the source `σ_o σ_x` inside the sites which are not connected to the
ghost contributes the correlation of the model on the edges inside them. -/
private lemma double_cluster_eq [Finite V] {o x : Option V} {S : Finset (Option V)}
    (ho : o ∈ S) (hx : x ∈ S) :
    (T ((χ₁ o) * χ₁ x) 1 (𝔼 none S)) =
      (T 1 1 (𝔼 none S)) * ⟨(χ₁ o) * χ₁ x⟩ₛ S := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hAB, hH, hK, hsupp, hdep⟩ := factor_hyps (F := F) none S
  have h := tsum_pair_mul_tsum_eq (fun e : F ↦ χE e) J hAB hH hK
    (disjoint_spin (S : Set (Option V))) (α := (χ₁ o) * χ₁ x) (β := 1)
    (mul_mem (spin_mem ho) (spin_mem hx)) (one_mem _) (indicator_le_one (𝔼 none S)) hsupp hdep
  rw [mul_one] at h
  rw [mul_div_assoc', eq_div_iff]
  · exact h
  · exact (tsum_current_one_pos (fun a : {e // e ∈ 𝔸 S} ↦ χE a.val) fun a ↦ J a.val).ne'

omit [Fintype V] [DecidableEq V] in
/-- **Claim 1 for a cluster**: among the sites not connected to `o`, the source `σ_y` of the second
current costs at most the correlation of `σ_y`. -/
private lemma double_cluster_le [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e)
    {o x y : Option V} {S : Finset (Option V)} (ho : o ∉ S) (hx : x ∉ S) (hy : y ∈ S) :
    (T ((χ₁ o) * χ₁ x) 1 (fun N ↦ (𝔼 o S) N ∧ SimpleGraph.Reachable (𝔾 N) y none)) *
        (Z (1 : (V → ℤˣ) →* ℤˣ)) ≤
      (T ((χ₁ y) * ((χ₁ o) * χ₁ x)) 1 (𝔼 o S)) * Z (χ₁ y) := by
  classical
  have := Fintype.ofFinite V
  classical
  obtain ⟨hAB, hH, hK, hsupp, hdep⟩ := factor_hyps (F := F) o S
  have h := tsum_pair_mul_tsum_le (fun e : F ↦ χE e) J hAB hH hK
    (disjoint_spin (S : Set (Option V))) (α := χ₁ y) (β := (χ₁ o) * χ₁ x) (spin_mem hy)
    (mul_mem (spin_mem (S := (S : Set (Option V))ᶜ) ho) (spin_mem hx))
    (indicator_le_one (𝔼 o S)) hsupp hdep hJ fun n ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n
  have hsw := tsum_switching (fun e : F ↦ χE e) J ((χ₁ y) * ((χ₁ o) * χ₁ x)) (χ₁ y)
    (F := 𝟙 (𝔼 o S)) (C := 1) (indicator_le_one _)
  have hψ : (χ₁ y) * ((χ₁ o) * χ₁ x) * χ₁ y = (χ₁ o) * χ₁ x := by
    rw [mul_right_comm, character_mul_self, one_mul]
  have hind (n : F → ℕ) :
      (𝟙 (𝔼 o S)) n * (if ∃ k ∈ Iic n, (∂ k) = χ₁ y then 1 else 0) =
        (𝟙 (fun N ↦ (𝔼 o S) N ∧ SimpleGraph.Reachable (𝔾 N) y none)) n := by
    have hex : (∃ k ∈ Iic n, (∂ k) = χ₁ y) ↔ SimpleGraph.Reachable (𝔾 n) y none := by
      rw [← exists_source_iff hF n y none]
      simp only [Option.elim_none, mul_one]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hex, ite_and]
    split_ifs <;> simp
  simp only [hψ, hind] at hsw
  rwa [hsw] at h

/-- The clusters of the ghost and the clusters of `o` describe the same event: `y`, but not `o`, is
connected to the ghost. -/
private lemma sum_cluster_exchange (hF : ∀ e ∈ F, ¬e.IsDiag) (o x y : Option V) :
    ∑ S : Finset (Option V) with o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ none ∉ S,
        (T ((χ₁ o) * χ₁ x) 1 (𝔼 none S)) =
      ∑ S : Finset (Option V) with o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ none ∈ S,
        (T ((χ₁ o) * χ₁ x) 1 (fun N ↦ (𝔼 o S) N ∧ SimpleGraph.Reachable (𝔾 N) y none)) := by
  classical
  set 𝒮 : Finset (Finset (Option V)) := {S | o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ none ∉ S} with h𝒮
  set 𝒯 : Finset (Finset (Option V)) := {S | o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ none ∈ S} with h𝒯
  set β := (χ₁ o) * χ₁ x with hβ
  have hnr {z : Option V} {N : F → ℕ} {S : Finset (Option V)} (h : (𝔼 z S) N) (u : Option V) :
      u ∈ S ↔ ¬SimpleGraph.Reachable (𝔾 N) z u := Set.ext_iff.1 h u
  have h1 := sum_double_cluster J β 1 none 𝒮 fun _ ↦ True
  simp only [and_true] at h1
  rw [h1, sum_double_cluster J β 1 o 𝒯]
  refine double_congr J β 1 fun p hp _ ↦ ?_
  have hox := reachable_of_source hF (le_self_add : p.1 ≤ p.1 + p.2) hp
  set N := p.1 + p.2
  constructor
  · rintro ⟨S, hS, hE⟩
    obtain ⟨ho, -, hy, -⟩ := (mem_filter_univ S).1 hS
    have hyg := not_not.1 (mt (hnr hE y).2 hy)
    have hog : ¬SimpleGraph.Reachable (𝔾 N) o none := fun h ↦ (hnr hE o).1 ho h.symm
    set R : Finset (Option V) := {u | ¬SimpleGraph.Reachable (𝔾 N) o u} with hR
    have hmem (u) : u ∈ R ↔ ¬SimpleGraph.Reachable (𝔾 N) o u := mem_filter_univ u
    refine ⟨⟨R, (mem_filter_univ R).2 ⟨?_, ?_, ?_, ?_⟩, Set.ext hmem⟩, hyg.symm⟩
    · exact fun h ↦ (hmem o).1 h .rfl
    · exact fun h ↦ (hmem x).1 h hox
    · exact (hmem y).2 fun h ↦ hog (h.trans hyg.symm)
    · exact (hmem none).2 hog
  · rintro ⟨⟨S, hS, hE⟩, hyg⟩
    obtain ⟨-, -, -, hg⟩ := (mem_filter_univ S).1 hS
    have hog := (hnr hE none).1 hg
    set R : Finset (Option V) := {u | ¬SimpleGraph.Reachable (𝔾 N) none u} with hR
    have hmem (u) : u ∈ R ↔ ¬SimpleGraph.Reachable (𝔾 N) none u := mem_filter_univ u
    refine ⟨R, (mem_filter_univ R).2 ⟨?_, ?_, ?_, ?_⟩, Set.ext hmem⟩
    · exact (hmem o).2 fun h ↦ hog h.symm
    · exact (hmem x).2 fun h ↦ hog (hox.trans h.symm)
    · exact fun h ↦ (hmem y).1 h hyg.symm
    · exact fun h ↦ (hmem none).1 h .rfl

/-- **One orientation of an edge** (Duminil-Copin and Tassion, Lemma 2.6): the clusters which
contain `o` and `x` but not `y`, weighted by the correlation `⟨σ_o σ_x⟩` inside them, are bounded
by `⟨σ_y⟩` times the current sum in which `o` is connected neither to `y` nor to the ghost. -/
theorem sum_cluster_mul_le (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e) (o x y : Option V) :
    (∑ S : Finset (Option V) with o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ none ∉ S,
        (T 1 1 (𝔼 none S)) * ⟨(χ₁ o) * χ₁ x⟩ₛ S) * (Z (1 : (V → ℤˣ) →* ℤˣ)) ≤
      (T ((χ₁ y) * ((χ₁ o) * χ₁ x)) 1
        (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧ ¬SimpleGraph.Reachable (𝔾 N) o y)) *
        Z (χ₁ y) := by
  classical
  set 𝒮 : Finset (Finset (Option V)) := {S | o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ none ∉ S} with h𝒮
  set 𝒯 : Finset (Finset (Option V)) := {S | o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ none ∈ S} with h𝒯
  set β := (χ₁ o) * χ₁ x with hβ
  have hnr {z : Option V} {N : F → ℕ} {S : Finset (Option V)} (h : (𝔼 z S) N) (u : Option V) :
      u ∈ S ↔ ¬SimpleGraph.Reachable (𝔾 N) z u := Set.ext_iff.1 h u
  have hsum : ∑ S ∈ 𝒮, (T β 1 (𝔼 none S)) =
      ∑ S ∈ 𝒯, (T β 1 (fun N ↦ (𝔼 o S) N ∧ SimpleGraph.Reachable (𝔾 N) y none)) :=
    sum_cluster_exchange J hF o x y
  have hright : ∑ S ∈ 𝒯, (T ((χ₁ y) * β) 1 (𝔼 o S)) ≤ T ((χ₁ y) * β) 1
      (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧ ¬SimpleGraph.Reachable (𝔾 N) o y) := by
    have h1 := sum_double_cluster J ((χ₁ y) * β) 1 o 𝒯 fun _ ↦ True
    simp only [and_true] at h1
    rw [h1]
    refine double_mono J hJ _ _ fun N ⟨S, hS, hE⟩ ↦ ?_
    obtain ⟨-, -, hy, hg⟩ := (mem_filter_univ S).1 hS
    exact ⟨(hnr hE none).1 hg, (hnr hE y).1 hy⟩
  have hZy : 0 ≤ Z (χ₁ y) := tsum_nonneg fun n ↦ by
    split_ifs
    · exact prod_nonneg fun e _ ↦ div_nonneg (pow_nonneg (hJ e) _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hleft : ∑ S ∈ 𝒮, (T 1 1 (𝔼 none S)) * ⟨β⟩ₛ S = ∑ S ∈ 𝒮, (T β 1 (𝔼 none S)) :=
    sum_congr rfl fun S hS ↦ by
      obtain ⟨ho, hx, -, -⟩ := (mem_filter_univ S).1 hS
      exact (double_cluster_eq J ho hx).symm
  rw [hleft, hsum, sum_mul]
  refine (sum_le_sum fun S hS ↦ ?_).trans ((sum_mul _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right hright hZy))
  obtain ⟨ho, hx, hy, -⟩ := (mem_filter_univ S).1 hS
  exact double_cluster_le J hF hJ ho hx hy

omit [Fintype V] [DecidableEq V] in
/-- **The truncated correlation as a sum over the two orientations of an edge.** -/
theorem truncated_eq_add [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (o x y : Option V) :
    (Z ((χ₁ x) * (χ₁ y) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) -
        (Z ((χ₁ x) * χ₁ y)) * Z (χ₁ o) =
      (T ((χ₁ x) * (χ₁ y) * χ₁ o) 1
          (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧ ¬SimpleGraph.Reachable (𝔾 N) o y)) +
        T ((χ₁ x) * (χ₁ y) * χ₁ o) 1
          (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧ ¬SimpleGraph.Reachable (𝔾 N) o x) := by
  classical
  set ψ := (χ₁ x) * (χ₁ y) * χ₁ o with hψ
  have h1 : (Z ψ) * (Z (1 : (V → ℤˣ) →* ℤˣ)) - (Z ((χ₁ x) * χ₁ y)) * Z (χ₁ o) =
      T ψ 1 (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none) := by
    rw [hψ, tsum_current_mul_sub (fun e : F ↦ χE e) J]
    refine tsum_congr fun p ↦ if_congr Iff.rfl (congrArg _ ?_) rfl
    have hex : (∃ k ∈ Iic (p.1 + p.2), (∂ k) = χ₁ o) ↔
        SimpleGraph.Reachable (𝔾 (p.1 + p.2)) o none := by
      rw [← exists_source_iff hF (p.1 + p.2) o none]
      simp only [Option.elim_none, mul_one]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hex, ite_not]
  rw [h1, ← Summable.tsum_add (summable_double J _ _ _) (summable_double J _ _ _)]
  refine tsum_congr fun p ↦ ?_
  split_ifs with hp
  swap
  · rw [add_zero]
  rw [← mul_add]
  congr 1
  set N := p.1 + p.2 with hN
  by_cases hog : SimpleGraph.Reachable (𝔾 N) o none
  · simp [hog]
  -- flipping the cluster of `o` shows that exactly one of `x`, `y` belongs to it
  have hxy : SimpleGraph.Reachable (𝔾 N) o x ↔ ¬SimpleGraph.Reachable (𝔾 N) o y := by
    set C : Set (Option V) := {u | SimpleGraph.Reachable (𝔾 N) o u} with hC
    have h := character_current_flip p.1 C hog fun e he a ha b hb haC ↦
      haC.trans (reachable_of_current_ne_zero (N := N) (fun h0 ↦
        he (Nat.add_eq_zero_iff.1 h0).1) ha hb)
    have hval (u : Option V) :
        (χ₁ u) (fun v ↦ if some v ∈ C then -1 else 1) = if u ∈ C then -1 else 1 := by
      cases u with
      | none => simp [show none ∉ C from hog]
      | some v => simp
    have hoC : o ∈ C := SimpleGraph.Reachable.refl _
    rw [hp.1, hψ, mul_apply, mul_apply, hval, hval, hval, ite_eq_left hoC] at h
    change x ∈ C ↔ y ∉ C
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy] at h ⊢
  by_cases hx : SimpleGraph.Reachable (𝔾 N) o x
  · simp [hog, hx, hxy.1 hx]
  · have hy : SimpleGraph.Reachable (𝔾 N) o y := by rwa [hxy, not_not] at hx
    simp [hog, hx, hy]

/-- **The total weight of the clusters** which contain `o` and not the ghost. -/
theorem sum_cluster_eq (hF : ∀ e ∈ F, ¬e.IsDiag) (o : Option V) :
    ∑ S : Finset (Option V) with o ∈ S ∧ none ∉ S, (T 1 1 (𝔼 none S)) =
      (Z (1 : (V → ℤˣ) →* ℤˣ)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) - (Z (χ₁ o)) * Z (χ₁ o) := by
  classical
  have h1 := sum_double_cluster J (1 : (V → ℤˣ) →* ℤˣ) 1 none
    {S : Finset (Option V) | o ∈ S ∧ none ∉ S} fun _ ↦ True
  simp only [and_true] at h1
  have h2 := tsum_current_mul_sub (fun e : F ↦ χE e) J (χ₁ o) (χ₁ o)
  rw [character_mul_self] at h2
  rw [h1, h2]
  refine tsum_congr fun p ↦ if_congr Iff.rfl (congrArg _ ?_) rfl
  set N := p.1 + p.2
  have hex : (∃ k ∈ Iic N, (∂ k) = χ₁ o) ↔ SimpleGraph.Reachable (𝔾 N) o none := by
    rw [← exists_source_iff hF N o none]
    simp only [Option.elim_none, mul_one]
  have hev : (∃ S ∈ ({S | o ∈ S ∧ none ∉ S} : Finset (Finset (Option V))), (𝔼 none S) N) ↔
      ¬SimpleGraph.Reachable (𝔾 N) o none := by
    constructor
    · rintro ⟨S, hS, hE⟩ h
      exact (Set.ext_iff.1 hE o).1 ((mem_filter_univ S).1 hS).1 h.symm
    · intro h
      set R : Finset (Option V) := {u | ¬SimpleGraph.Reachable (𝔾 N) none u} with hR
      have hmem (u) : u ∈ R ↔ ¬SimpleGraph.Reachable (𝔾 N) none u := mem_filter_univ u
      exact ⟨R, (mem_filter_univ R).2 ⟨(hmem o).2 fun h' ↦ h h'.symm, fun h' ↦
        (hmem none).1 h' .rfl⟩, Set.ext hmem⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hex, hev, ite_not]

end Ising
