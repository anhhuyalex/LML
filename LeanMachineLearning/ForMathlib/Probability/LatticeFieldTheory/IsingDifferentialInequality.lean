/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
public import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCurrentCluster
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrent
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RandomCurrentCorrelation
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCurrent

/-!
# The finite-volume differential inequality of Duminil-Copin and Tassion

For a ferromagnetic Ising model on a finite set `V` of sites with a ghost site `none`, a lower bound
for the truncated correlation `⟨σ_o σ_x σ_y⟩ - ⟨σ_o⟩ ⟨σ_x σ_y⟩` by the correlations inside the
random set of sites which are not connected to the ghost. No lattice is assumed: the edges form any
finite set of non-loop pairs.

## Main results

* `Ising.mul_one_sub_sq_le_mul_deriv`: the differential inequality
  `c (1 - ⟨σ_o⟩²) ≤ m · d⟨σ_o⟩/dt` along couplings `J + t J'`.
* `Ising.ghs_inequality`: the GHS inequality on any finite graph with nonnegative fields.
* `Ising.concaveOn_magnetization`: the magnetization is concave in the field.
* `Ising.sum_mul_truncated_le`: the truncated correlations with the field edges are at most the
  increment of the magnetization.
* `Ising.sum_cluster_mul_le`: the bound for one orientation of an edge.
* `Ising.truncated_eq_add`: the truncated correlation as the sum of the two orientations.
* `Ising.sum_cluster_eq`: the total weight of the clusters, `1 - ⟨σ_o⟩²` after division.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745, Lemma 2.6 and (2.13).
* R. B. Griffiths, C. A. Hurst, S. Sherman, *Concavity of magnetization of an Ising ferromagnet in
  a positive external field*, J. Math. Phys. 11 (1970), 790–795.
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
private lemma indicator_le_one (P : (F → ℕ) → Prop) (n : F → ℕ) : |(𝟙 P) n| ≤ 1 := by
  by_cases h : n ∈ Set.ofPred P <;> simp [h]

omit [Fintype V] [DecidableEq V] in
private lemma summable_double (ψ₁ ψ₂ : (V → ℤˣ) →* ℤˣ) (P : (F → ℕ) → Prop) :
    Summable fun p : (F → ℕ) × (F → ℕ) ↦ ite (And (Eq (∂ p.1) ψ₁) (Eq (∂ p.2) ψ₂))
      ((w p.1) * (w p.2) * (𝟙 P) (p.1 + p.2)) 0 :=
  summable_current_pair J (indicator_le_one P)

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
  split_ifs
  swap
  · exact le_rfl
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (current_weight_nonneg J hJ _) (current_weight_nonneg J hJ _))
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

omit [Fintype V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- A current has a sub-current with source `σ_u` if and only if `u` is connected to the ghost. -/
private lemma exists_source_iff_none [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (N : F → ℕ)
    (u : Option V) :
    (∃ k ∈ Iic N, (∂ k) = χ₁ u) ↔ SimpleGraph.Reachable (𝔾 N) u none := by
  rw [← exists_source_iff hF N u none]
  simp only [Option.elim_none, mul_one]

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- The sources of one current connect them in the total current. -/
private lemma reachable_of_source [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) {k N : F → ℕ}
    (hk : k ≤ N) {u v : Option V} (h : (∂ k) = (χ₁ u) * χ₁ v) :
    SimpleGraph.Reachable (𝔾 N) u v := by
  classical
  exact (exists_source_iff hF N u v).1 ⟨k, mem_Iic.2 hk, h⟩

omit [Fintype V] in
/-- **Claim 2 for a cluster**: a source `α` inside the sites which are not connected to `z`
contributes the correlation of the model on the edges inside them. -/
private lemma double_cluster_eq [Finite V] {z : Option V} {S : Finset (Option V)}
    {α β : (V → ℤˣ) →* ℤˣ} (hα : α ∈ ℍ S) (hβ : β ∈ ℍ ((S : Set (Option V))ᶜ)) :
    (T (α * β) 1 (𝔼 z S)) = (T β 1 (𝔼 z S)) * ⟨α⟩ₛ S := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hAB, hH, hK, hsupp, hdep⟩ := factor_hyps (F := F) z S
  have h := tsum_pair_mul_tsum_eq (fun e : F ↦ χE e) J hAB hH hK
    (disjoint_spin (S : Set (Option V))) (α := α) (β := β) hα hβ (indicator_le_one (𝔼 z S))
    hsupp hdep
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
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, exists_source_iff_none hF n y, ite_and]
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
  have hZy : 0 ≤ Z (χ₁ y) := tsum_current_nonneg J hJ _
  have hleft : ∑ S ∈ 𝒮, (T 1 1 (𝔼 none S)) * ⟨β⟩ₛ S = ∑ S ∈ 𝒮, (T β 1 (𝔼 none S)) :=
    sum_congr rfl fun S hS ↦ by
      obtain ⟨ho, hx, -, -⟩ := (mem_filter_univ S).1 hS
      have h := double_cluster_eq J (z := none) (α := β) (β := 1)
        (mul_mem (spin_mem (S := (S : Set (Option V))) ho) (spin_mem hx)) (one_mem _)
      rw [mul_one] at h
      exact h.symm
  rw [hleft, hsum, sum_mul]
  refine (sum_le_sum fun S hS ↦ ?_).trans ((sum_mul _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right hright hZy))
  obtain ⟨ho, hx, hy, -⟩ := (mem_filter_univ S).1 hS
  exact double_cluster_le J hF hJ ho hx hy

omit [Fintype V] [DecidableEq V] in
/-- A truncated correlation is the double current in which `o` is not connected to the ghost. -/
private lemma sub_eq_double_ghost [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (o x y : Option V) :
    (Z ((χ₁ x) * (χ₁ y) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) -
        (Z ((χ₁ x) * χ₁ y)) * Z (χ₁ o) =
      T ((χ₁ x) * (χ₁ y) * χ₁ o) 1 (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none) := by
  classical
  rw [tsum_current_mul_sub (fun e : F ↦ χE e) J]
  refine tsum_congr fun p ↦ if_congr Iff.rfl (congrArg _ ?_) rfl
  simp only [Set.indicator_apply, Set.mem_ofPred_eq,
    exists_source_iff_none hF (p.1 + p.2) o, ite_not]

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- Flipping the cluster of `o` shows that, if `o` is not connected to the ghost and a current has
source `σ_x σ_y σ_o`, then exactly one of `x`, `y` is connected to `o`. -/
private lemma reachable_iff_not_reachable {k N : F → ℕ} (hk : k ≤ N) {o x y : Option V}
    (hsrc : (∂ k) = (χ₁ x) * (χ₁ y) * χ₁ o) (hog : ¬SimpleGraph.Reachable (𝔾 N) o none) :
    SimpleGraph.Reachable (𝔾 N) o x ↔ ¬SimpleGraph.Reachable (𝔾 N) o y := by
  classical
  set C : Set (Option V) := {u | SimpleGraph.Reachable (𝔾 N) o u} with hC
  have h := character_current_flip k C hog fun e he a ha b hb haC ↦
    haC.trans (reachable_of_current_ne_zero (N := N) (fun h0 ↦
      he (Nat.eq_zero_of_le_zero (h0 ▸ hk e))) ha hb)
  have hval (u : Option V) :
      (χ₁ u) (fun v ↦ if some v ∈ C then -1 else 1) = if u ∈ C then -1 else 1 := by
    cases u with
    | none => simp [show none ∉ C from hog]
    | some v => simp
  have hoC : o ∈ C := SimpleGraph.Reachable.refl _
  rw [hsrc, mul_apply, mul_apply, hval, hval, hval, ite_eq_left hoC] at h
  change x ∈ C ↔ y ∉ C
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy] at h ⊢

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
  rw [sub_eq_double_ghost J hF o x y,
    ← Summable.tsum_add (summable_double J _ _ _) (summable_double J _ _ _)]
  refine tsum_congr fun p ↦ ?_
  split_ifs with hp
  swap
  · rw [add_zero]
  rw [← mul_add]
  congr 1
  set N := p.1 + p.2 with hN
  by_cases hog : SimpleGraph.Reachable (𝔾 N) o none
  · simp [hog]
  have hxy := reachable_iff_not_reachable (N := N) le_self_add hp.1 hog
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
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, exists_source_iff_none hF N o, hev, ite_not]

omit [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- The crossing terms of an edge `s(a, b)`: one for each end lying in `S` with the other end
outside. -/
private lemma sum_sum_ite_mk_eq {a b : Option V} (hab : a ≠ b)
    (S : Finset (Option V)) (v : Option V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ Sᶜ, (if s(a, b) = s(x, y) then v x else 0) =
      (if a ∈ S ∧ b ∉ S then v a else 0) + if b ∈ S ∧ a ∉ S then v b else 0 := by
  have h (x y : Option V) : (if s(a, b) = s(x, y) then v x else 0) =
      (if a = x then if b = y then v x else 0 else 0) +
        if b = x then if a = y then v x else 0 else 0 := by
    simp only [Sym2.eq_iff]
    by_cases h1 : a = x
    · subst h1
      have h2 : b ≠ a := hab.symm
      simp [h2]
    · by_cases h2 : b = x <;> simp [h1, h2, and_comm]
  simp only [h, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_compl, ite_and]

/-- The Gibbs average of a character for the couplings `K` on the edges `E`. -/
local notation "𝔾𝔼[" E ", " K "] " ψ:max => ∫ x, (((ψ : (V → ℤˣ) →* ℤˣ) x : ℤ) : ℝ)
  ∂MeasureTheory.Measure.tilted MeasureTheory.Measure.count
    (fun x ↦ ∑ e ∈ E, (K : F → ℝ) e * (((χE e) x : ℤ) : ℝ))

/-- The per-edge form of the differential inequality, between sums over currents. -/
private lemma sum_cluster_edge_le (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e)
    (o : Option V) (e : F) {m : ℝ} (hm : ∀ x ∈ e.val, Z (χ₁ x) ≤ m * Z (1 : (V → ℤˣ) →* ℤˣ)) :
    ∑ S : Finset (Option V) with o ∈ S ∧ none ∉ S, (T 1 1 (𝔼 none S)) *
        ∑ x ∈ S, ∑ y ∈ Sᶜ, (if e.val = s(x, y) then ⟨(χ₁ o) * χ₁ x⟩ₛ S else 0) ≤
      m * ((Z ((χE e) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) - (Z (χE e)) * Z (χ₁ o)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := fun h ↦ hF _ he (Sym2.mk_isDiag_iff.2 h)
  have hone := tsum_current_one_pos (fun e : F ↦ χE e) J
  have hside (x y : Option V) (hy : y ∈ s(a, b)) :
      ∑ S : Finset (Option V) with o ∈ S ∧ none ∉ S,
          (T 1 1 (𝔼 none S)) * (if x ∈ S ∧ y ∉ S then ⟨(χ₁ o) * χ₁ x⟩ₛ S else 0) ≤
        m * (T ((χ₁ x) * (χ₁ y) * χ₁ o) 1
          (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧
            ¬SimpleGraph.Reachable (𝔾 N) o y)) := by
    have h := sum_cluster_mul_le J hF hJ o x y
    have hψ : (χ₁ y) * ((χ₁ o) * χ₁ x) = (χ₁ x) * (χ₁ y) * χ₁ o := by
      rw [mul_comm (χ₁ o), ← mul_assoc, mul_comm (χ₁ y)]
    rw [hψ] at h
    have hT : 0 ≤ T ((χ₁ x) * (χ₁ y) * χ₁ o) 1
        (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧
          ¬SimpleGraph.Reachable (𝔾 N) o y) :=
      tsum_current_pair_nonneg J hJ _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hsets : ({S | o ∈ S ∧ none ∉ S} : Finset (Finset (Option V))).filter
        (fun S ↦ x ∈ S ∧ y ∉ S) =
          ({S | o ∈ S ∧ x ∈ S ∧ y ∉ S ∧ none ∉ S} : Finset (Finset (Option V))) := by
      rw [filter_filter]
      exact filter_congr fun S _ ↦ by tauto
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, hsets]
    refine le_of_mul_le_mul_right (h.trans ?_) hone
    exact (mul_le_mul_of_nonneg_left (hm y hy) hT).trans_eq (by ring)
  have h1 := hside a b (Sym2.mem_mk_right _ _)
  have h2 := hside b a (Sym2.mem_mk_left _ _)
  rw [mul_comm (χ₁ b)] at h2
  have htr := truncated_eq_add J hF o a b
  simp only [sum_sum_ite_mk_eq hab, mul_add, sum_add_distrib]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← mul_add, ← htr]
  rfl

omit [Fintype V] [DecidableEq V] in
/-- The derivative of a correlation along the couplings `J + t J'`, between sums over currents. -/
private lemma deriv_correlation (J' : F → ℝ) (ψ : (V → ℤˣ) →* ℤˣ)
    [Finite V] :
    deriv (fun t : ℝ ↦ 𝔾𝔼[univ, fun e ↦ J e + t * J' e] ψ) 0 =
      ∑ e, J' e * ((Z ((χE e) * ψ)) / Z (1 : (V → ℤˣ) →* ℤˣ) -
        (Z ψ) / (Z (1 : (V → ℤˣ) →* ℤˣ)) * ((Z (χE e)) / Z (1 : (V → ℤˣ) →* ℤˣ))) := by
  have := Fintype.ofFinite V
  have hC (ρ : (V → ℤˣ) →* ℤˣ) : 𝔾𝔼[univ, J] ρ = (Z ρ) / Z (1 : (V → ℤˣ) →* ℤˣ) :=
    integral_tilted_count_character (fun e : F ↦ χE e) J ρ
  rw [(hasDerivAt_integral_tilted_character (fun e : F ↦ χE e) J J' ψ 0).deriv]
  simp only [zero_mul, add_zero]
  exact sum_congr rfl fun e _ ↦ by rw [← hC, ← hC, ← hC]

/-- The correlations of `o` and `x` inside the clusters average to at most the truncated
correlation. -/
private lemma sum_cluster_correlation_le [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e)
    (o x : Option V) :
    ∑ S : Finset (Option V) with o ∈ S ∧ none ∉ S,
        (T 1 1 (𝔼 none S)) * (if x ∈ S then ⟨(χ₁ x) * χ₁ o⟩ₛ S else 0) ≤
      (Z ((χ₁ x) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) - (Z (χ₁ x)) * Z (χ₁ o) := by
  classical
  have h := sub_eq_double_ghost J hF o x none
  simp only [Option.elim_none, mul_one] at h
  rw [h]
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, filter_filter]
  set 𝒮 : Finset (Finset (Option V)) := {S | (o ∈ S ∧ none ∉ S) ∧ x ∈ S} with h𝒮
  have h1 := sum_double_cluster J ((χ₁ x) * χ₁ o) 1 none 𝒮 fun _ ↦ True
  simp only [and_true] at h1
  refine le_of_eq_of_le (sum_congr rfl fun S hS ↦ ?_) (h1.le.trans
    (double_mono J hJ _ _ fun N ⟨S, hS, hE⟩ ↦ ?_))
  · obtain ⟨⟨ho, -⟩, hx⟩ := (mem_filter_univ S).1 hS
    have h2 := double_cluster_eq J (z := none) (α := (χ₁ x) * χ₁ o) (β := 1)
      (mul_mem (spin_mem (S := (S : Set (Option V))) hx) (spin_mem ho)) (one_mem _)
    rw [mul_one] at h2
    exact h2.symm
  · exact fun h ↦ (Set.ext_iff.1 hE o).1 ((mem_filter_univ S).1 hS).1.1 h.symm

/-- The flux inequality summed over the edges, between sums over currents. -/
private lemma sum_cluster_flux_le (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e) (J' : F → ℝ)
    (hJ' : ∀ e, 0 ≤ J' e) (o : Option V) {c : Finset (Option V) → ℝ} {m : ℝ}
    (hm : ∀ e, J' e ≠ 0 → ∀ x ∈ e.val, Z (χ₁ x) ≤ m * Z (1 : (V → ℤˣ) →* ℤˣ))
    (hc : ∀ S : Finset (Option V), o ∈ S → none ∉ S →
      c S ≤ ∑ e, J' e * ∑ x ∈ S, ∑ y ∈ Sᶜ,
        (if e.val = s(x, y) then ⟨(χ₁ o) * χ₁ x⟩ₛ S else 0)) :
    ∑ S : Finset (Option V) with o ∈ S ∧ none ∉ S, (T 1 1 (𝔼 none S)) * c S ≤
      ∑ e, J' e * (m * ((Z ((χE e) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) -
        (Z (χE e)) * Z (χ₁ o))) := by
  refine (sum_le_sum (g := fun S ↦ ∑ e, J' e * ((T 1 1 (𝔼 none S)) *
    ∑ x ∈ S, ∑ y ∈ Sᶜ, (if e.val = s(x, y) then ⟨(χ₁ o) * χ₁ x⟩ₛ S else 0))) fun S h ↦ ?_).trans
    ?_
  · obtain ⟨ho, hg⟩ := (mem_filter_univ S).1 h
    have hP : 0 ≤ T 1 1 (𝔼 none S) :=
      tsum_current_pair_nonneg J hJ _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    refine (mul_le_mul_of_nonneg_left (hc S ho hg) hP).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun e _ ↦ mul_left_comm _ _ _
  rw [sum_comm]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← mul_sum]
  rcases eq_or_ne (J' e) 0 with h0 | h0
  · simp [h0]
  exact mul_le_mul_of_nonneg_left (sum_cluster_edge_le J hF hJ o e (hm e h0)) (hJ' e)

omit [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- **The differential inequality of Duminil-Copin and Tassion** on a finite graph (Lemma 2.6).
The couplings move along `J + t J'`, `m` bounds the magnetizations at the ends of the moving edges,
and `c` bounds from below the flux out of every set of sites `S` which contains `o` and not the
ghost, up to the boundary term `∑_{x ∈ S} b_x ⟨σ_x σ_o⟩_S`. The boundary term then appears with the
truncated correlations `⟨σ_x ; σ_o⟩`. -/
theorem mul_one_sub_sq_le_mul_deriv (hF : ∀ e ∈ F, ¬e.IsDiag) (J' : F → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (hJ' : ∀ e, 0 ≤ J' e) (o : Option V) {c m : ℝ}
    (b : Option V → ℝ) (hb : ∀ x, 0 ≤ b x)
    (hm : ∀ e, J' e ≠ 0 → ∀ x ∈ e.val, 𝔾𝔼[univ, J] (χ₁ x) ≤ m)
    (hc : ∀ S : Finset (Option V), o ∈ S → none ∉ S →
      c ≤ ∑ e, J' e * ∑ x ∈ S, ∑ y ∈ Sᶜ,
          (if e.val = s(x, y) then 𝔾𝔼[𝔸 S, J] ((χ₁ o) * χ₁ x) else 0) +
        ∑ x ∈ S, b x * 𝔾𝔼[𝔸 S, J] ((χ₁ x) * χ₁ o)) :
    c * (1 - (𝔾𝔼[univ, J] (χ₁ o)) ^ 2) ≤
      m * deriv (fun t : ℝ ↦ 𝔾𝔼[univ, fun e ↦ J e + t * J' e] (χ₁ o)) 0 +
        ∑ x, b x * (𝔾𝔼[univ, J] ((χ₁ x) * χ₁ o) - 𝔾𝔼[univ, J] (χ₁ x) * 𝔾𝔼[univ, J] (χ₁ o)) := by
  classical
  have hone := tsum_current_one_pos (fun e : F ↦ χE e) J
  have hC (ψ : (V → ℤˣ) →* ℤˣ) : 𝔾𝔼[univ, J] ψ = (Z ψ) / Z (1 : (V → ℤˣ) →* ℤˣ) :=
    integral_tilted_count_character (fun e : F ↦ χE e) J ψ
  have hS (S : Finset (Option V)) (ψ : (V → ℤˣ) →* ℤˣ) : 𝔾𝔼[𝔸 S, J] ψ = ⟨ψ⟩ₛ S := by
    simp only [← sum_coe_sort (𝔸 S)]
    exact integral_tilted_count_character (fun a : {e // e ∈ 𝔸 S} ↦ χE a.val)
      (fun a ↦ J a.val) ψ
  simp only [hS] at hc
  have hsum := sum_cluster_flux_le J hF hJ J' hJ' o
    (c := fun S ↦ c - ∑ x ∈ S, b x * ⟨(χ₁ x) * χ₁ o⟩ₛ S) (fun e h x hx ↦ by
      have := hm e h x hx
      rwa [hC, div_le_iff₀ hone] at this) fun S ho hg ↦ sub_le_iff_le_add.2 (hc S ho hg)
  have hbdry : ∑ S : Finset (Option V) with o ∈ S ∧ none ∉ S,
        (T 1 1 (𝔼 none S)) * ∑ x ∈ S, b x * ⟨(χ₁ x) * χ₁ o⟩ₛ S ≤
      ∑ x, b x * ((Z ((χ₁ x) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) -
        (Z (χ₁ x)) * Z (χ₁ o)) := by
    refine le_of_eq_of_le ?_ (sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (sum_cluster_correlation_le J hF hJ o x) (hb x))
    simp only [mul_sum]
    rw [sum_comm' (t' := univ) (s' := fun x ↦
      {S : Finset (Option V) | (o ∈ S ∧ none ∉ S) ∧ x ∈ S})]
    swap
    · simp
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, filter_filter]
    exact sum_congr rfl fun S _ ↦ mul_left_comm _ _ _
  have hsplit (P X : Finset (Option V) → ℝ) (A : Finset (Finset (Option V))) :
      ∑ S ∈ A, P S * (c - X S) = (∑ S ∈ A, P S) * c - ∑ S ∈ A, P S * X S := by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  rw [hsplit, sum_cluster_eq J hF o] at hsum
  have key := (sub_le_sub_left hbdry _).trans hsum
  rw [deriv_correlation J J' (χ₁ o)]
  simp only [hC]
  have hZ := hone.ne'
  rw [← sub_le_iff_le_add]
  refine le_of_mul_le_mul_right ?_ (mul_pos hone hone)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · rw [sub_mul, sum_mul]
    congr 1
    · field_simp
    · exact sum_congr rfl fun x _ ↦ by field_simp
  · rw [mul_sum, sum_mul]
    exact sum_congr rfl fun e _ ↦ by field_simp

omit [Fintype V] [DecidableEq V] in
/-- One orientation of the GHS inequality: grouping by the cluster of `o` and Griffiths'
inequality outside it. -/
private lemma double_orientation_le [Finite V] (hJ : ∀ e, 0 ≤ J e) (o x y : Option V) :
    (T ((χ₁ x) * (χ₁ y) * χ₁ o) 1
        (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧ ¬SimpleGraph.Reachable (𝔾 N) o y)) *
        (Z (1 : (V → ℤˣ) →* ℤˣ)) ≤
      (T ((χ₁ x) * χ₁ o) 1 (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none)) * Z (χ₁ y) := by
  have := Fintype.ofFinite V
  classical
  set 𝒯 : Finset (Finset (Option V)) := {S | o ∉ S ∧ x ∉ S ∧ y ∈ S ∧ none ∈ S} with h𝒯
  set ψ := (χ₁ x) * (χ₁ y) * χ₁ o with hψ
  set β := (χ₁ x) * χ₁ o with hβ
  have hsplit : (T ψ 1 (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none ∧
      ¬SimpleGraph.Reachable (𝔾 N) o y)) = ∑ S ∈ 𝒯, (T ψ 1 (𝔼 o S)) := by
    have h1 := sum_double_cluster J ψ 1 o 𝒯 fun _ ↦ True
    simp only [and_true] at h1
    rw [h1]
    refine double_congr J ψ 1 fun p hp _ ↦ ⟨fun ⟨hog, hoy⟩ ↦ ?_, fun ⟨S, hS, hE⟩ ↦ ?_⟩
    · have hox := (reachable_iff_not_reachable (N := p.1 + p.2) le_self_add hp hog).2 hoy
      set R : Finset (Option V) := {u | ¬SimpleGraph.Reachable (𝔾 (p.1 + p.2)) o u} with hR
      have hmem (u) : u ∈ R ↔ ¬SimpleGraph.Reachable (𝔾 (p.1 + p.2)) o u := mem_filter_univ u
      exact ⟨R, (mem_filter_univ R).2 ⟨fun h ↦ (hmem o).1 h .rfl, fun h ↦ (hmem x).1 h hox,
        (hmem y).2 hoy, (hmem none).2 hog⟩, Set.ext hmem⟩
    · obtain ⟨-, -, hy, hg⟩ := (mem_filter_univ S).1 hS
      exact ⟨(Set.ext_iff.1 hE none).1 hg, (Set.ext_iff.1 hE y).1 hy⟩
  have hsum : ∑ S ∈ 𝒯, (T β 1 (𝔼 o S)) ≤
      T β 1 (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none) := by
    have h1 := sum_double_cluster J β 1 o 𝒯 fun _ ↦ True
    simp only [and_true] at h1
    rw [h1]
    refine double_mono J hJ _ _ fun N ⟨S, hS, hE⟩ ↦ ?_
    exact (Set.ext_iff.1 hE none).1 ((mem_filter_univ S).1 hS).2.2.2
  rw [hsplit, sum_mul]
  refine le_trans (sum_le_sum fun S hS ↦ ?_) ((sum_mul _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_right hsum (tsum_current_nonneg J hJ _)))
  obtain ⟨ho, hx, hy, -⟩ := (mem_filter_univ S).1 hS
  have h := double_cluster_eq J (z := o) (α := χ₁ y) (β := β)
    (spin_mem (S := (S : Set (Option V))) hy) (mul_mem (spin_mem (S := (S : Set (Option V))ᶜ)
      hx) (spin_mem ho))
  have hα : (χ₁ y) * β = ψ := by rw [hβ, hψ, ← mul_assoc, mul_comm (χ₁ y)]
  rw [hα] at h
  rw [h, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (tsum_current_pair_nonneg J hJ _ fun _ ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [div_mul_eq_mul_div, div_le_iff₀]
  · exact tsum_current_subset_mul_le (fun e : F ↦ χE e) J hJ (𝔸 S) (χ₁ y)
  · exact tsum_current_one_pos (fun a : {e // e ∈ 𝔸 S} ↦ χE a.val) fun a ↦ J a.val

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- **The GHS inequality** (Griffiths, Hurst and Sherman), in the form of Duminil-Copin and
Tassion, (2.13): for a ferromagnet with nonnegative fields, encoded by the edges to the ghost site,
the truncated correlation `⟨σ_x σ_y σ_o⟩ - ⟨σ_x σ_y⟩ ⟨σ_o⟩` is at most the sum of the two
products of a truncated two-point function and a magnetization. -/
theorem ghs_inequality [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e) (o x y : Option V) :
    𝔾𝔼[univ, J] ((χ₁ x) * (χ₁ y) * χ₁ o) -
        𝔾𝔼[univ, J] ((χ₁ x) * χ₁ y) * 𝔾𝔼[univ, J] (χ₁ o) ≤
      (𝔾𝔼[univ, J] ((χ₁ x) * χ₁ o) - 𝔾𝔼[univ, J] (χ₁ x) * 𝔾𝔼[univ, J] (χ₁ o)) *
          𝔾𝔼[univ, J] (χ₁ y) +
        (𝔾𝔼[univ, J] ((χ₁ y) * χ₁ o) - 𝔾𝔼[univ, J] (χ₁ y) * 𝔾𝔼[univ, J] (χ₁ o)) *
          𝔾𝔼[univ, J] (χ₁ x) := by
  have := Fintype.ofFinite V
  classical
  have hone := tsum_current_one_pos (fun e : F ↦ χE e) J
  have hC (ψ : (V → ℤˣ) →* ℤˣ) : 𝔾𝔼[univ, J] ψ = (Z ψ) / Z (1 : (V → ℤˣ) →* ℤˣ) :=
    integral_tilted_count_character (fun e : F ↦ χE e) J ψ
  have htwo (u : Option V) :
      (Z ((χ₁ u) * χ₁ o)) * (Z (1 : (V → ℤˣ) →* ℤˣ)) - (Z (χ₁ u)) * Z (χ₁ o) =
        T ((χ₁ u) * χ₁ o) 1 (fun N ↦ ¬SimpleGraph.Reachable (𝔾 N) o none) := by
    have h := sub_eq_double_ghost J hF o u none
    simp only [Option.elim_none, mul_one] at h
    exact h
  have hyx := double_orientation_le J hJ o y x
  rw [mul_comm (χ₁ y) (χ₁ x), ← htwo y] at hyx
  have hxy := double_orientation_le J hJ o x y
  rw [← htwo x] at hxy
  have key := add_le_add hxy hyx
  rw [← add_mul, ← truncated_eq_add J hF o x y] at key
  simp only [hC]
  have hZ := hone.ne'
  refine le_of_mul_le_mul_right ?_ (pow_pos hone 3)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;> field_simp

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- An edge ending at the ghost carries the character of a single spin. -/
private lemma exists_spin_of_ghost {e : F} (h : none ∈ e.val) : ∃ a : Option V, (χE e) = χ₁ a := by
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 h
  exact ⟨a, by rw [ha, Sym2.lift_mk]; exact one_mul _⟩

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- **The magnetization is concave in the field.** The couplings move along `J + t J'`, where `J'`
is carried by the edges to the ghost site. -/
theorem concaveOn_magnetization [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (hJ : ∀ e, 0 ≤ J e)
    (J' : F → ℝ) (hJ' : ∀ e, 0 ≤ J' e) (hfield : ∀ e, J' e ≠ 0 → none ∈ e.val) (o : Option V) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ 𝔾𝔼[univ, fun e ↦ J e + t * J' e] (χ₁ o)) := by
  have := Fintype.ofFinite V
  classical
  have h1 := fun (ψ : (V → ℤˣ) →* ℤˣ) (t : ℝ) ↦
    hasDerivAt_integral_tilted_character (fun e : F ↦ χE e) J J' ψ t
  have h2 := fun t : ℝ ↦ HasDerivAt.fun_sum (u := univ) fun (e : F) _ ↦
    ((h1 ((χE e) * χ₁ o) t).fun_sub ((h1 (χ₁ o) t).fun_mul (h1 (χE e) t))).const_mul (J' e)
  have hd := funext fun t ↦ (h1 (χ₁ o) t).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Ici 0)
    (fun t _ ↦ (h1 (χ₁ o) t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (h1 (χ₁ o) t).differentiableAt.differentiableWithinAt) ?_ fun t ht ↦ ?_
  · rw [hd]
    exact fun t _ ↦ (h2 t).differentiableAt.differentiableWithinAt
  rw [Function.iterate_succ_apply, Function.iterate_one, hd, (h2 t).deriv]
  have ht' : 0 ≤ t := (interior_subset ht : t ∈ Set.Ici (0 : ℝ))
  refine sum_nonpos fun e _ ↦ ?_
  rcases eq_or_ne (J' e) 0 with he | he
  · simp [he]
  refine mul_nonpos_of_nonneg_of_nonpos (hJ' e) ?_
  rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_nonpos fun f _ ↦ ?_
  rcases eq_or_ne (J' f) 0 with hf | hf
  · simp [hf]
  obtain ⟨x, hx⟩ := exists_spin_of_ghost (hfield e he)
  obtain ⟨y, hy⟩ := exists_spin_of_ghost (hfield f hf)
  have h := ghs_inequality (fun e ↦ J e + t * J' e) hF
    (fun e ↦ add_nonneg (hJ e) (mul_nonneg ht' (hJ' e))) o x y
  rw [hx, hy, show (χ₁ y) * ((χ₁ x) * χ₁ o) = (χ₁ x) * (χ₁ y) * χ₁ o by
    rw [← mul_assoc, mul_comm (χ₁ y)], mul_comm (χ₁ y) (χ₁ x)]
  have key (A B c d C : ℝ) (h : A - (B * d + c * C) ≤ 0) :
      J' f * A - (J' f * B * d + c * (J' f * C)) ≤ 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (hJ' f) h]
  refine key _ _ _ _ _ ?_
  linarith

omit [Fintype V] [DecidableEq V] [DecidableEq ((V → ℤˣ) →* ℤˣ)] in
/-- **The susceptibility bound.** If `J'` is the part of the couplings `K` carried by the edges to
the ghost site, or less, then `∑ₑ J'ₑ ⟨σ_o ; σₑ⟩_K ≤ ⟨σ_o⟩_K - ⟨σ_o⟩_{K - J'}`. For a uniform
field `h` this gives `h ∑ₓ ⟨σ_o ; σ_x⟩ ≤ ⟨σ_o⟩`. -/
theorem sum_mul_truncated_le [Finite V] (hF : ∀ e ∈ F, ¬e.IsDiag) (K J' : F → ℝ)
    (hJ' : ∀ e, 0 ≤ J' e) (hle : ∀ e, J' e ≤ K e) (hfield : ∀ e, J' e ≠ 0 → none ∈ e.val)
    (o : Option V) :
    ∑ e, J' e * (𝔾𝔼[univ, K] ((χE e) * χ₁ o) - 𝔾𝔼[univ, K] (χ₁ o) * 𝔾𝔼[univ, K] (χE e)) ≤
      𝔾𝔼[univ, K] (χ₁ o) - 𝔾𝔼[univ, fun e ↦ K e - J' e] (χ₁ o) := by
  have := Fintype.ofFinite V
  classical
  set J : F → ℝ := fun e ↦ K e - J' e with hJdef
  have hJ (e : F) : 0 ≤ J e := sub_nonneg.2 (hle e)
  have hK (e : F) : J e + 1 * J' e = K e := by rw [hJdef, one_mul, sub_add_cancel]
  have hd := hasDerivAt_integral_tilted_character (fun e : F ↦ χE e) J J' (χ₁ o) 1
  have hs := (concaveOn_magnetization J hF hJ J' hJ' hfield o).le_slope_of_hasDerivAt
    (Set.self_mem_Ici (a := (0 : ℝ))) (Set.mem_Ici.2 zero_le_one) zero_lt_one hd
  rw [slope_def_field, sub_zero, div_one] at hs
  simp only [hK, zero_mul, add_zero] at hs
  exact hs

end Ising
