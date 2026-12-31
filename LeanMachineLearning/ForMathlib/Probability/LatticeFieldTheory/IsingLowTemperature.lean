/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.BoxContours
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSpontaneousMagnetization
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph

/-!
# Spontaneous magnetization at low temperature

For the nearest-neighbour ferromagnet on `ℤ^d`, `d ≥ 2`, at low temperature the pressure has a
right derivative `m ≥ 1/2` in the field at `h = 0`. Hence the pressure is not differentiable
there, and the coefficients of the high-field series decay exactly like `m / √(π n)`.

The proof is Peierls's: with plus spins on the boundary of a cube each spin has mean at least
`1/2`, convexity turns this into a lower bound for the pressure with a field, and the boundary
condition changes the pressure by a surface term only.

## Main results

* `Ising.sum_minus_le_div_four`: under plus boundary condition, `P(σ_x = -1) ≤ 1/4`.
* `Ising.log_partition_sub_ge`: the finite-volume bound, with its surface error.
* `Ising.exists_spontaneous_magnetization_ge_half`: `m ≥ 1/2` in every dimension `d ≥ 2`.

## References

* R. Peierls, Proc. Cambridge Philos. Soc. 32 (1936), 477–481.
* R. B. Griffiths, Phys. Rev. 136 (1964), A437–A439.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorem 3.25.
-/

public section

open Filter Real Finset SimpleGraph TauCeti TauCeti.LatticeFieldTheory
open scoped Topology

namespace Ising

variable {d n : ℕ}

/-- The sites of the cube of side `n`. -/
local notation "Λ" => (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (n : ℤ))

/-- The nearest-neighbour graph of the cube. -/
local notation "𝔾" => (SimpleGraph.comap (Subtype.val : Λ → Fin d → ℤ) (latticeGraph d))

/-- The sites on the boundary of the cube. -/
local notation "𝔅" =>
  (Finset.filter (fun x : Λ ↦ ∃ i, (x : Fin d → ℤ) i = 0 ∨ (x : Fin d → ℤ) i = (n : ℤ) - 1)
    Finset.univ)

/-- The number of edges whose ends have different spins. -/
local notation "N[" σ "]" => (Finset.card
  (Finset.filter (fun e ↦ ¬Sym2.IsDiag (Sym2.map σ e)) (SimpleGraph.edgeFinset 𝔾)))

/-- The configurations with plus spins on the boundary. -/
local notation "Ω⁺" =>
  (Fintype.piFinset (Finset.piecewise 𝔅 (fun _ ↦ ({1} : Finset ℤˣ)) fun _ ↦ Finset.univ))

/-- The total spin. -/
local notation "𝕄 " σ:max => (∑ x, ((σ x : ℤ) : ℝ))

private lemma mem_plus {σ : Λ → ℤˣ} : σ ∈ Ω⁺ ↔ ∀ b ∈ 𝔅, σ b = 1 := by
  refine Fintype.mem_piFinset.trans (forall_congr' fun v ↦ ?_)
  by_cases h : v ∈ 𝔅
  · rw [piecewise_eq_of_mem _ _ _ h, Finset.mem_singleton]
    exact ⟨fun h' _ ↦ h', fun h' ↦ h' h⟩
  · rw [piecewise_eq_of_notMem _ _ _ h]
    exact iff_of_true (Finset.mem_univ _) fun h' ↦ absurd h' h

/-- **Peierls.** With plus boundary condition at low temperature, each spin is `-1` with
probability at most `1/4`. -/
theorem sum_minus_le_div_four (hn : 0 < n) (hd : 2 ≤ d) {β : ℝ}
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) (x : Λ) :
    ∑ σ ∈ Ω⁺ with σ x = -1, exp (-(2 * β) * N[σ]) ≤
      1 / 4 * ∑ σ ∈ Ω⁺, exp (-(2 * β) * N[σ]) := by
  classical
  have h0 : (0 : Fin d → ℤ) ∈ Λ := Fintype.mem_piFinset.2 fun _ ↦ by simpa using hn
  have hne : (𝔅).Nonempty :=
    ⟨⟨0, h0⟩, mem_filter.2 ⟨mem_univ _, ⟨0, by omega⟩, .inl rfl⟩⟩
  have hP := (𝔾).sum_minus_le_sum_contour_mul 𝔅 (preconnected_box hn)
    (preconnected_boxBoundary hn hd) hne β x
  exact hP.trans (mul_le_mul_of_nonneg_right (sum_contour_exp_le hn hd hβ x)
    (sum_nonneg fun _ _ ↦ (exp_pos _).le))

/-- With plus boundary condition at low temperature, every spin has mean at least `1/2`. -/
private lemma half_le_sum_spin (hn : 0 < n) (hd : 2 ≤ d) {β : ℝ}
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) (x : Λ) :
    (∑ σ ∈ Ω⁺, exp (-(2 * β) * N[σ])) / 2 ≤
      ∑ σ ∈ Ω⁺, ((σ x : ℤ) : ℝ) * exp (-(2 * β) * N[σ]) := by
  have hsplit : ∑ σ ∈ Ω⁺, ((σ x : ℤ) : ℝ) * exp (-(2 * β) * N[σ]) =
      ∑ σ ∈ Ω⁺, exp (-(2 * β) * N[σ]) -
        2 * ∑ σ ∈ Ω⁺ with σ x = -1, exp (-(2 * β) * N[σ]) := by
    rw [sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (σ x) with h | h
    · rw [h, ite_eq_right (by decide : (1 : ℤˣ) ≠ -1)]
      simp
    · rw [h, ite_eq_left rfl, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring
  have := sum_minus_le_div_four hn hd hβ x
  rw [hsplit]
  linarith

/-- Jensen's inequality for weights: a weighted mean of `M` of at least `s` gives
`∑ w e^{h M} ≥ e^{h s} ∑ w`. -/
private lemma exp_mul_sum_le_sum_exp {α : Type*} (t : Finset α) (w M : α → ℝ)
    (hw : ∀ a ∈ t, 0 < w a) (ht : t.Nonempty) {s h : ℝ} (hh : 0 ≤ h)
    (hM : s * ∑ a ∈ t, w a ≤ ∑ a ∈ t, M a * w a) :
    exp (h * s) * ∑ a ∈ t, w a ≤ ∑ a ∈ t, w a * exp (h * M a) := by
  have hZ : 0 < ∑ a ∈ t, w a := sum_pos hw ht
  have key := convexOn_exp.map_centerMass_le (t := t) (w := w) (p := fun a ↦ h * M a)
    (fun a ha ↦ (hw a ha).le) hZ fun _ _ ↦ Set.mem_univ _
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at key
  rw [inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ hZ] at key
  refine le_trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) hZ.le) key
  rw [le_div_iff₀ hZ, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hM hh).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ ↦ by ring

/-- Imposing plus spins on the boundary costs at most a surface factor. -/
private lemma sum_le_mul_sum_plus {β : ℝ} (hβ : 0 ≤ β) :
    ∑ σ : Λ → ℤˣ, exp (-(2 * β) * N[σ]) ≤
      (2 * exp (4 * d * β)) ^ (𝔅).card * ∑ σ ∈ Ω⁺, exp (-(2 * β) * N[σ]) := by
  classical
  set R : (Λ → ℤˣ) → Λ → ℤˣ := fun σ x ↦ if x ∈ 𝔅 then 1 else σ x with hR
  have hmaps (σ : Λ → ℤˣ) (_ : σ ∈ Finset.univ) : R σ ∈ Ω⁺ :=
    mem_plus.2 fun b hb ↦ ite_eq_left hb
  have hdeg (x : Λ) : (𝔾).degree x ≤ 2 * d := by
    rw [← card_neighborFinset_eq_degree, ← latticeGraph_degree x.val,
      ← card_neighborFinset_eq_degree]
    exact card_le_card_of_injOn Subtype.val (fun y hy ↦ Finset.mem_coe.2 <|
      (mem_neighborFinset _ _ _).2 <| comap_adj.1 <| (mem_neighborFinset _ _ _).1 <|
        Finset.mem_coe.1 hy) Subtype.val_injective.injOn
  have hcut (σ : Λ → ℤˣ) : N[R σ] ≤ N[σ] + 2 * d * (𝔅).card := by
    refine (card_le_card (t := (SimpleGraph.edgeFinset 𝔾).filter
      (fun e ↦ ¬Sym2.IsDiag (Sym2.map σ e)) ∪ (𝔅).biUnion fun b ↦ (𝔾).incidenceFinset b)
      fun e he ↦ ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (card_biUnion_le.trans ((sum_le_sum fun b _ ↦
          (card_incidenceFinset_eq_degree _ _).trans_le (hdeg b)).trans_eq
          (by rw [sum_const, smul_eq_mul, mul_comm]))) _))
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_filter] at he
      by_cases hx : x ∈ 𝔅
      · refine mem_union_right _ (mem_biUnion.2 ⟨x, hx, ?_⟩)
        rw [mem_incidenceFinset]
        exact ⟨mem_edgeFinset.1 he.1, Sym2.mem_mk_left _ _⟩
      by_cases hy : y ∈ 𝔅
      · refine mem_union_right _ (mem_biUnion.2 ⟨y, hy, ?_⟩)
        rw [mem_incidenceFinset]
        exact ⟨mem_edgeFinset.1 he.1, Sym2.mem_mk_right _ _⟩
      refine mem_union_left _ (mem_filter.2 ⟨he.1, ?_⟩)
      simpa only [Sym2.map_mk, hR, ite_eq_right hx, ite_eq_right hy] using he.2
  have hfib (τ : Λ → ℤˣ) : (Finset.univ.filter fun σ ↦ R σ = τ).card ≤ 2 ^ (𝔅).card := by
    refine (card_le_card_of_injOn (fun σ (b : 𝔅) ↦ σ b) (t := Finset.univ)
      (fun _ _ ↦ mem_univ _) fun σ hσ σ' hσ' h ↦ funext fun x ↦ ?_).trans_eq ?_
    · by_cases hx : x ∈ 𝔅
      · exact congrFun h ⟨x, hx⟩
      have h1 := congrFun ((mem_filter.1 hσ).2.trans (mem_filter.1 hσ').2.symm) x
      simpa only [hR, ite_eq_right hx] using h1
    · rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_units_int]
  have hweight (σ : Λ → ℤˣ) : exp (-(2 * β) * N[σ]) ≤
      exp (4 * d * β) ^ (𝔅).card * exp (-(2 * β) * N[R σ]) := by
    rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
    have h : (N[R σ] : ℝ) ≤ N[σ] + 2 * d * (𝔅).card := by exact_mod_cast hcut σ
    nlinarith [mul_le_mul_of_nonneg_left h hβ]
  refine (sum_le_sum fun σ _ ↦ hweight σ).trans ?_
  rw [← mul_sum, mul_pow, mul_comm ((2 : ℝ) ^ (𝔅).card), mul_assoc (exp (4 * d * β) ^ (𝔅).card)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (exp_pos _).le _)
  rw [mul_sum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun τ _ ↦ ?_
  rw [sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.1 hσ).2], sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib τ) (exp_pos _).le

/-- The energy of a configuration counts the disagreeing edges. -/
private lemma sum_nearestNeighbour_eq (β : ℝ) (σ : Λ → ℤˣ) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 Λ ↦ ¬e.IsDiag),
        (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
          Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) =
      β * (SimpleGraph.edgeFinset 𝔾).card + -(2 * β) * N[σ] := by
  have hJ (x y : Λ) : nearestNeighbourCoupling (fun _ : Fin d ↦ β) s(x.val, y.val) =
      if (𝔾).Adj x y then β else 0 := by
    rw [nearestNeighbourCoupling_apply]
    have hadj : (𝔾).Adj x y ↔
        ∃ i, y.val - x.val = Pi.single i 1 ∨ x.val - y.val = Pi.single i 1 := by
      change (latticeGraph d).Adj x.val y.val ↔ _
      rw [latticeGraph_adj_iff_exists]
      refine exists_congr fun i ↦ or_congr (by rw [sub_eq_iff_eq_add']) ?_
      rw [sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]
    split_ifs with h
    · obtain ⟨i, hi⟩ := hadj.1 h
      rw [Fintype.sum_eq_single i fun j hj ↦ ite_eq_right fun h' ↦ ?_, ite_eq_left hi]
      have key : ∀ u v : Fin d → ℤ, u = -v → ∀ i j : Fin d, i ≠ j →
          u = Pi.single i 1 → v = Pi.single j 1 → False := fun u v huv i j hij hu hv ↦ by
        have := congrFun huv i
        rw [hu, hv, Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
        simp at this
      have same : ∀ u : Fin d → ℤ, u = Pi.single i 1 → u = Pi.single j 1 → False :=
        fun u h1 h2 ↦ by
          have := congrFun (h1.symm.trans h2) i
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hj.symm] at this
          exact one_ne_zero this
      rcases hi with hi | hi <;> rcases h' with h' | h'
      exacts [same _ hi h', key _ _ (neg_sub _ _).symm i j hj.symm hi h',
        key _ _ (neg_sub _ _).symm i j hj.symm hi h', same _ hi h']
    · exact sum_eq_zero fun i _ ↦ ite_eq_right fun h' ↦ h (hadj.2 ⟨i, h'⟩)
  have hsub : SimpleGraph.edgeFinset 𝔾 ⊆ Finset.univ.filter fun e : Sym2 Λ ↦ ¬e.IsDiag :=
    fun e he ↦ mem_filter.2 ⟨mem_univ _, not_isDiag_of_mem_edgeSet _ (mem_edgeFinset.1 he)⟩
  rw [← sum_subset hsub fun e _ he ↦ ?_]
  swap
  · induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [Function.comp_apply, Sym2.map_mk, hJ, ite_eq_right he, zero_mul]
  have hval (e) (he : e ∈ SimpleGraph.edgeFinset 𝔾) :
      (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
        Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) =
      β + -(2 * β) * (if ¬Sym2.IsDiag (Sym2.map σ e) then 1 else 0) := by
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [Function.comp_apply, Sym2.map_mk, hJ, ite_eq_left he]
      simp only [Sym2.map_mk, Sym2.mul_mk, Sym2.mk_isDiag_iff]
      rcases Int.units_eq_one_or (σ x) with h1 | h1 <;>
        rcases Int.units_eq_one_or (σ y) with h2 | h2 <;>
        simp [h1, h2, show (-1 : ℤˣ) ≠ 1 by decide, show (1 : ℤˣ) ≠ -1 by decide] <;> ring
  rw [sum_congr rfl hval, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm β,
    card_filter]
  push_cast
  ring

/-- **The finite-volume Peierls bound for the pressure**: at low temperature the field `h ≥ 0`
raises the log-partition function of the cube by at least `h n^d / 2`, up to a surface term. -/
theorem log_partition_sub_ge (hn : 0 < n) (hd : 2 ≤ d) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) {h : ℝ} (hh : 0 ≤ h) :
    h * (Fintype.card Λ / 2) - (𝔅).card * (log 2 + 4 * d * β) ≤
      log (∑ σ : Λ → ℤˣ, exp (∑ e ∈ Finset.univ.filter (fun e : Sym2 Λ ↦ ¬e.IsDiag),
          (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
            Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) + h * 𝕄 σ)) -
      log (∑ σ : Λ → ℤˣ, exp (∑ e ∈ Finset.univ.filter (fun e : Sym2 Λ ↦ ¬e.IsDiag),
          (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
            Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) + 0 * 𝕄 σ)) := by
  set w : (Λ → ℤˣ) → ℝ := fun σ ↦ exp (-(2 * β) * N[σ]) with hw
  set C := β * (SimpleGraph.edgeFinset 𝔾).card
  have hZ (t : ℝ) : ∑ σ : Λ → ℤˣ, exp (∑ e ∈ Finset.univ.filter (fun e : Sym2 Λ ↦ ¬e.IsDiag),
      (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
        Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) + t * 𝕄 σ) =
      exp C * ∑ σ, w σ * exp (t * 𝕄 σ) := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [sum_nearestNeighbour_eq, exp_add, exp_add, mul_assoc]
  have hne : (Ω⁺).Nonempty := ⟨fun _ ↦ 1, mem_plus.2 fun _ _ ↦ rfl⟩
  have hZp : 0 < ∑ σ ∈ Ω⁺, w σ := sum_pos (fun _ _ ↦ exp_pos _) hne
  have hmean : Fintype.card Λ / 2 * ∑ σ ∈ Ω⁺, w σ ≤ ∑ σ ∈ Ω⁺, 𝕄 σ * w σ := by
    simp only [sum_mul]
    rw [sum_comm]
    refine le_of_eq_of_le ?_ (sum_le_sum fun x _ ↦ half_le_sum_spin hn hd hβ x)
    rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [hw]
    ring
  have hlow : exp (h * (Fintype.card Λ / 2)) * ∑ σ ∈ Ω⁺, w σ ≤ ∑ σ, w σ * exp (h * 𝕄 σ) :=
    (exp_mul_sum_le_sum_exp Ω⁺ w _ (fun _ _ ↦ exp_pos _) hne hh hmean).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)
  have hupp : ∑ σ, w σ * exp (0 * 𝕄 σ) ≤
      (2 * exp (4 * d * β)) ^ (𝔅).card * ∑ σ ∈ Ω⁺, w σ := by
    simpa only [zero_mul, exp_zero, mul_one] using sum_le_mul_sum_plus hβ0
  have hpos (t : ℝ) : 0 < ∑ σ, w σ * exp (t * 𝕄 σ) :=
    sum_pos (fun _ _ ↦ mul_pos (exp_pos _) (exp_pos _)) univ_nonempty
  have h1 := log_le_log (mul_pos (exp_pos _) hZp) hlow
  have h2 := log_le_log (hpos 0) hupp
  rw [log_mul (exp_pos _).ne' hZp.ne', log_exp] at h1
  rw [log_mul (by positivity) hZp.ne', log_pow, log_mul two_ne_zero (exp_pos _).ne',
    log_exp] at h2
  rw [hZ h, hZ 0, log_mul (exp_pos _).ne' (hpos h).ne', log_mul (exp_pos _).ne' (hpos 0).ne']
  linarith

/-- The number of sites on the boundary of the cube is at most `2 d n^{d-1}`. -/
private lemma card_boundary_le : (𝔅).card ≤ 2 * d * n ^ (d - 1) := by
  set face : Fin d × Bool → Finset (Fin d → ℤ) := fun p ↦ Fintype.piFinset
    (Function.update (fun _ ↦ Finset.Ico (0 : ℤ) n) p.1 {if p.2 then 0 else (n : ℤ) - 1})
  have hcard (p : Fin d × Bool) : (face p).card = n ^ (d - 1) := by
    rw [Fintype.card_piFinset, ← prod_erase_mul _ _ (Finset.mem_univ p.1), Function.update_self,
      card_singleton, mul_one, prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_erase hi), Int.card_Ico]]
    simp
  have hsub : (𝔅).image Subtype.val ⊆ Finset.univ.biUnion face := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨i, hi⟩ := (mem_filter.1 hx).2
    have hmem (b : Bool) (hb : x.val i = if b then 0 else (n : ℤ) - 1) :
        x.val ∈ face (i, b) := Fintype.mem_piFinset.2 fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self, Finset.mem_singleton, hb]
      · rw [Function.update_of_ne hj]
        exact Fintype.mem_piFinset.1 x.property j
    rcases hi with hi | hi
    exacts [mem_biUnion.2 ⟨_, Finset.mem_univ _, hmem true hi⟩,
      mem_biUnion.2 ⟨_, Finset.mem_univ _, hmem false hi⟩]
  rw [← card_image_of_injective _ Subtype.val_injective]
  refine (card_le_card hsub).trans (card_biUnion_le.trans_eq ?_)
  rw [sum_congr rfl fun p _ ↦ hcard p, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul, mul_comm d]

/-- The finite-volume bound per site. -/
private lemma div_sub_div_le_of_cube (hd : 2 ≤ d) (hn : 0 < n) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) {h : ℝ} (hh : 0 ≤ h) :
    h / 2 - 2 * d * (log 2 + 4 * d * β) / n ≤
      log (∑ σ : Λ → ℤˣ, exp (∑ e ∈ Finset.univ.filter (fun e : Sym2 Λ ↦ ¬e.IsDiag),
          (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
            Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) + h * 𝕄 σ)) / Fintype.card Λ -
      log (∑ σ : Λ → ℤˣ, exp (∑ e ∈ Finset.univ.filter (fun e : Sym2 Λ ↦ ¬e.IsDiag),
          (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
            Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) + 0 * 𝕄 σ)) / Fintype.card Λ := by
  have hcard : Fintype.card Λ = n ^ d := by
    rw [Fintype.card_coe, Fintype.card_piFinset]
    simp
  have hV : (0 : ℝ) < Fintype.card Λ := by
    rw [hcard]
    exact_mod_cast pow_pos hn d
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsurf : ((𝔅).card : ℝ) * n ≤ 2 * d * Fintype.card Λ := by
    have : (𝔅).card * n ≤ 2 * d * n ^ d := by
      refine (Nat.mul_le_mul_right n card_boundary_le).trans_eq ?_
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hcard]
    exact_mod_cast this
  have hC : 0 ≤ log 2 + 4 * d * β :=
    add_nonneg (log_nonneg one_le_two) (mul_nonneg (by positivity) hβ0)
  have key := log_partition_sub_ge hn hd hβ0 hβ hh
  rw [← sub_div, le_div_iff₀ hV]
  refine le_trans ?_ key
  have : (𝔅).card * (log 2 + 4 * d * β) ≤
      2 * d * (log 2 + 4 * d * β) / n * Fintype.card Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn']
    nlinarith [mul_le_mul_of_nonneg_right hsurf hC]
  nlinarith

/-- The series `∑_{k ≥ 1} aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

/-- **Spontaneous magnetization at low temperature**, in every dimension `d ≥ 2`: if
`512 d² e^{-2β} ≤ 1`, the pressure of the nearest-neighbour ferromagnet has a right derivative
`m ≥ 1/2` at `h = 0`, its high-field coefficients satisfy `√n μ n → m / √π`, and `√N` times the
error of order `N` of the series at `h = 0` tends to `m / √π`. -/
theorem exists_spontaneous_magnetization_ge_half (hd : 2 ≤ d) {β : ℝ}
    (hβ : 512 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1) :
    ∃ (c : ℝ) (μ : ℕ → ℝ) (p : ℝ → ℝ) (m : ℝ), 1 / 2 ≤ m ∧
      (∀ h, p h = c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) ∧
      (∀ h, Tendsto (fun n : Fin d → ℕ ↦
        log (∑ σ : (Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i)) → ℤˣ,
          exp (∑ e ∈ Finset.univ.filter
                (fun e : Sym2 (Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i)) ↦ ¬e.IsDiag),
              (nearestNeighbourCoupling (fun _ : Fin d ↦ β) ∘ Sym2.map Subtype.val) e *
                Sym2.mul (Sym2.map (fun x ↦ ((σ x : ℤ) : ℝ)) e) + h * ∑ x, ((σ x : ℤ) : ℝ))) /
          Fintype.card (Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i))) atTop (𝓝 (p h))) ∧
      HasDerivWithinAt p m (Set.Ici 0) 0 ∧
      Tendsto (fun n : ℕ ↦ √n * μ n) atTop (𝓝 (m / √π)) ∧
      Tendsto (fun N : ℕ ↦ √N * ∑' k : ℕ, μ (k + N + 1) / (2 * ((k + N : ℕ) + 1))) atTop
        (𝓝 (m / √π)) := by
  have hd0 : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
    positivity
  have hsmall : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8 := by linarith
  have hβ0 : 0 ≤ β := by
    by_contra h
    have h1 : 1 ≤ exp (-(2 * β)) := one_le_exp (by linarith [not_le.1 h])
    have h2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    nlinarith [mul_le_mul h2 h1 zero_le_one hd0.le]
  have hJ (e : Sym2 (Fin d → ℤ)) : 0 ≤ nearestNeighbourCoupling (fun _ : Fin d ↦ β) e := by
    induction e using Sym2.ind with
    | _ x y =>
      rw [nearestNeighbourCoupling_apply]
      exact sum_nonneg fun i _ ↦ by split_ifs <;> [exact hβ0; exact le_rfl]
  have hsum : Summable fun v : Fin d → ℤ ↦
      nearestNeighbourCoupling (fun _ : Fin d ↦ β) s(0, v) :=
    Summable.of_abs <| by
      simpa using summable_abs_nearestNeighbourCoupling_mul (fun _ : Fin d ↦ β) fun _ ↦ 1
  obtain ⟨c, μ, p, m, -, hpform, hp, -, hder, hcoef, htail⟩ := exists_spontaneous_magnetization _
    (nearestNeighbourCoupling_map_add_right _) hsum hJ
  refine ⟨c, μ, p, m, ?_, hpform, hp, hder, hcoef, htail⟩
  have hgap (h : ℝ) (hh : 0 ≤ h) : h / 2 ≤ p h - p 0 := by
    have hcube : Tendsto (fun n : ℕ ↦ fun _ : Fin d ↦ n) atTop atTop :=
      tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (Finset.univ.sup b)).mono fun n hn i ↦
        (le_sup (Finset.mem_univ i)).trans hn
    have hlim := ((hp h).comp hcube).sub ((hp 0).comp hcube)
    have herr : Tendsto (fun n : ℕ ↦ h / 2 - 2 * d * (log 2 + 4 * d * β) / n) atTop
        (𝓝 (h / 2)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat _).const_sub (h / 2)
    refine le_of_tendsto_of_tendsto herr hlim ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    exact div_sub_div_le_of_cube hd hn hβ0 hsmall hh
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hder)
  rw [Set.Ici_sdiff_left] at hslope
  refine ge_of_tendsto hslope (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) ↦ ?_)
  rw [slope_def_field, sub_zero, le_div_iff₀ hh]
  linarith [hgap h hh.le]

end Ising
