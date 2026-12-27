/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingLowTemperature
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPlusBoundary
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
public import TauCeti.Probability.Gibbs.Ising.PlusState
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The Ising model on `ℤ^d`, `d ≥ 2`, has a phase transition

Tau Ceti defines the critical inverse temperature `β_c(d) = TauCeti.isingCriticalBeta d` as the
supremum of the `β ≥ 0` at which the zero-field Ising model has a unique Gibbs measure, and proves
`β_c(d) > 0` by Dobrushin's condition. Here Peierls's estimate gives `β_c(d) < ∞` for `d ≥ 2`.

The finite-volume measure with plus boundary condition is computed on a translated cube, where
the estimate `Ising.sum_minus_le_div_four` applies. Monotonicity in the volume then gives it for
every finite volume, hence for the plus state; the spin flip of the plus state is a second Gibbs
measure.

## Main results

* `TauCeti.gibbsDistribution_isingPotential_minus_le`: `P(σ_0 = -1) ≤ 1/4` in every finite volume
  with plus boundary condition.
* `TauCeti.not_existsUnique_isIsingGibbs_of_le`: non-uniqueness at low temperature.
* `TauCeti.isingCriticalBeta_le_log`, `TauCeti.isingCriticalBeta_lt_top`: `β_c(d) < ∞`.

## References

* R. Peierls, Proc. Cambridge Philos. Soc. 32 (1936), 477–481.
* R. L. Dobrushin, Teor. Verojatnost. i Primenen. 10 (1965), 209–230.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorem 3.25.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function Set TauCeti.LatticeFieldTheory
open scoped Topology ENNReal

namespace TauCeti

variable {d n : ℕ} {β : ℝ}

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

/-- The interior of the cube of side `n`, translated by `v`. -/
local notation "I[" v "]" => (Finset.image (fun x : Λ ↦ (x : Fin d → ℤ) + v)
  (Finset.univ \ 𝔅))

/-- A lattice neighbour of an interior site of the cube belongs to the cube. -/
private lemma mem_cube_of_adj {v a b : Fin d → ℤ} (ha : a ∈ I[v])
    (hab : (latticeGraph d).Adj a b) : ∃ x y : Λ, (x : Fin d → ℤ) + v = a ∧
      (y : Fin d → ℤ) + v = b ∧ (𝔾).Adj x y := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  have hxi (i : Fin d) : 0 < x.val i ∧ x.val i < n - 1 := by
    have h := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 x.property i)
    have h' := (Finset.mem_sdiff.1 hx).2
    rw [Finset.mem_filter, not_and, not_exists] at h'
    have := h' (mem_univ x) i
    omega
  have hadj : (latticeGraph d).Adj x.val (b - v) := by
    rw [latticeGraph_adj] at hab ⊢
    refine Eq.trans (sum_congr rfl fun i _ ↦ congrArg abs ?_) hab
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hy : b - v ∈ Λ := Fintype.mem_piFinset.2 fun i ↦ by
    have h1 : |x.val i - (b - v) i| ≤ 1 := (latticeGraph_adj.1 hadj) ▸
      single_le_sum (f := fun j ↦ |x.val j - (b - v) j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    rw [abs_le] at h1
    rw [Finset.mem_Ico]
    have := hxi i
    omega
  exact ⟨x, ⟨_, hy⟩, rfl, sub_add_cancel _ _, hadj⟩

/-- A site of the translated cube is interior if and only if it is off the boundary. -/
private lemma add_mem_interior_iff (v : Fin d → ℤ) (x : Λ) :
    (x : Fin d → ℤ) + v ∈ I[v] ↔ x ∉ 𝔅 := by
  rw [(show Injective fun x : Λ ↦ (x : Fin d → ℤ) + v from
    fun a b h ↦ Subtype.ext (add_right_cancel h)).mem_finset_image]
  simp

/-- The interior of the cube is isomorphic, as a graph, to its translate in the lattice. -/
private lemma exists_iso_interior (v : Fin d → ℤ) :
    ∃ φ : (𝔾).induce (↑(Finset.univ \ 𝔅) : Set Λ) ≃g
        SimpleGraph.comap (Subtype.val : I[v] → Fin d → ℤ) (latticeGraph d),
      ∀ a, (φ a : Fin d → ℤ) = a.val.val + v := by
  classical
  have hmem (a : (↑(Finset.univ \ 𝔅) : Set Λ)) : (a.val : Fin d → ℤ) + v ∈ I[v] :=
    mem_image_of_mem (fun x : Λ ↦ (x : Fin d → ℤ) + v) a.property
  set e : (↑(Finset.univ \ 𝔅) : Set Λ) → I[v] := fun a ↦ ⟨_, hmem a⟩ with he
  have hbij : Bijective e := by
    refine ⟨fun a b h ↦ Subtype.ext (Subtype.ext (add_right_cancel (congrArg Subtype.val h))),
      fun b ↦ ?_⟩
    obtain ⟨x, hx, hxb⟩ := mem_image.1 b.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxb⟩
  refine ⟨⟨Equiv.ofBijective e hbij, fun {a b} ↦ ?_⟩, fun a ↦ rfl⟩
  change (latticeGraph d).Adj (a.val.val + v) (b.val.val + v) ↔
    (latticeGraph d).Adj a.val.val b.val.val
  simp only [latticeGraph_adj, Pi.add_apply, add_sub_add_right_eq_sub]

/-- A boundary neighbour in the cube is the same as a lattice neighbour outside the interior. -/
private lemma card_neighbors_boundary (v : Fin d → ℤ) {x : Λ} (hx : x ∉ 𝔅) :
    ((𝔾).neighborFinset x |>.filter fun k ↦ k ∉ Finset.univ \ 𝔅).card =
      ((latticeGraph d).neighborFinset (x.val + v) \ I[v]).card := by
  refine card_bij (fun k _ ↦ k.val + v) (fun k hk ↦ ?_)
    (fun a _ b _ h ↦ Subtype.ext (add_right_cancel h)) fun b hb ↦ ?_
  · rw [mem_filter, mem_neighborFinset] at hk
    have hkB : k ∈ 𝔅 := by
      by_contra h
      exact hk.2 (mem_sdiff.2 ⟨mem_univ _, h⟩)
    refine mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 ?_,
      fun h ↦ (add_mem_interior_iff v k).1 h hkB⟩
    have h : (latticeGraph d).Adj x.val k.val := comap_adj.1 hk.1
    rw [latticeGraph_adj] at h ⊢
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h
  · obtain ⟨hb1, hb2⟩ := mem_sdiff.1 hb
    obtain ⟨x', y, hx', hy, hxy⟩ := mem_cube_of_adj
      ((add_mem_interior_iff v x).2 hx) ((mem_neighborFinset _ _ _).1 hb1)
    obtain rfl : x' = x := Subtype.ext (add_right_cancel hx')
    refine ⟨y, mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hxy, fun h ↦ ?_⟩, hy⟩
    exact hb2 (hy ▸ (add_mem_interior_iff v y).2 (Finset.mem_sdiff.1 h).2)

/-- With coupling `β` and no field, the energy counts the disagreeing edges. -/
private lemma isingEnergy_zero_const (β : ℝ) (σ : Λ → ℤˣ) :
    (𝔾).isingEnergy (fun _ ↦ 0) (fun _ ↦ β) σ =
      β * (SimpleGraph.edgeFinset 𝔾).card + -(2 * β) * N[σ] := by
  have hterm (e : Sym2 Λ) : β * (e.map fun v ↦ ((σ v : ℤ) : ℝ)).mul =
      β + -(2 * β) * if (e.map σ).IsDiag then 0 else 1 := by
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.map_mk, Sym2.mul_mk, Sym2.mk_isDiag_iff]
      rcases Int.units_eq_one_or (σ x) with hx | hx <;>
        rcases Int.units_eq_one_or (σ y) with hy | hy <;>
        simp [hx, hy, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide] <;> ring
  rw [isingEnergy_apply]
  simp only [zero_mul, sum_const_zero, zero_add, hterm, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_not]
  ring

/-- **Peierls's estimate** in the interior of the cube, as a model on the induced graph. -/
private lemma sum_interior_le (hn : 0 < n) (hd : 2 ≤ d)
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) (x : Λ)
    (hx : x ∈ (↑(Finset.univ \ 𝔅) : Set Λ)) :
    let E := ((𝔾).induce (↑(Finset.univ \ 𝔅) : Set Λ)).isingEnergy
      (fun i ↦ β * ((𝔾).neighborFinset i.val |>.filter fun k ↦ k ∉ Finset.univ \ 𝔅).card)
      fun _ ↦ β
    ∑ y, (if y ⟨x, hx⟩ = -1 then (1 : ℝ) else 0) * exp (E y) ≤ 1 / 4 * ∑ y, exp (E y) := by
  classical
  intro E
  obtain ⟨C, hC, h⟩ := (𝔾).exists_sum_piFinset_exp_isingEnergy_eq (Finset.univ \ 𝔅)
    (fun _ ↦ 0) (fun _ ↦ β) fun _ ↦ 1
  have hΩ : Fintype.piFinset (fun i ↦ if i ∈ Finset.univ \ 𝔅 then Finset.univ else {1}) = Ω⁺ := by
    refine congrArg _ (funext fun i ↦ ?_)
    by_cases hi : i ∈ 𝔅
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi, ite_eq_right fun h ↦ (Finset.mem_sdiff.1 h).2 hi]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, ite_eq_left (mem_sdiff.2 ⟨mem_univ _, hi⟩)]
  have hE (f : ((↑(Finset.univ \ 𝔅) : Set Λ) → ℤˣ) → ℝ) :
      ∑ y, f y * exp (E y) = C⁻¹ * (exp (β * (SimpleGraph.edgeFinset 𝔾).card) *
        ∑ σ ∈ Ω⁺, f (fun i ↦ σ i) * exp (-(2 * β) * N[σ])) := by
    have h1 := h f
    rw [hΩ] at h1
    have hfield : (fun i : (↑(Finset.univ \ 𝔅) : Set Λ) ↦ (0 : ℝ) +
        ∑ k ∈ (𝔾).neighborFinset i.val with k ∉ Finset.univ \ 𝔅, β * (((1 : ℤˣ) : ℤ) : ℝ)) =
        fun i ↦ β * ((𝔾).neighborFinset i.val |>.filter fun k ↦ k ∉ Finset.univ \ 𝔅).card :=
      funext fun i ↦ by
        rw [zero_add, sum_const, nsmul_eq_mul, Units.val_one, Int.cast_one, mul_one, mul_comm]
    rw [hfield] at h1
    rw [eq_inv_mul_iff_mul_eq₀ hC.ne', ← h1, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [isingEnergy_zero_const, exp_add]
    ring
  have h1 := hE fun _ ↦ 1
  simp only [one_mul] at h1
  rw [hE, h1]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Ising.sum_minus_le_div_four hn hd hβ x) (exp_pos _).le) (inv_pos.2 hC).le).trans_eq ?_
  ring

/-- **Peierls's estimate** in the interior of a translated cube. -/
private lemma gibbsDistribution_cube_le (hn : 0 < n) (hd : 2 ≤ d)
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) (v : Fin d → ℤ) (x : Λ) (hx : x ∉ 𝔅) :
    ((isingPotential d β 0).gibbsDistribution I[v] ⊥).real {η | η (x.val + v) = true} ≤
      1 / 4 := by
  classical
  have hxS : x ∈ (↑(Finset.univ \ 𝔅) : Set Λ) := mem_sdiff.2 ⟨mem_univ _, hx⟩
  obtain ⟨φ, hφ⟩ := exists_iso_interior (d := d) (n := n) v
  have hv : x.val + v ∈ I[v] := (add_mem_interior_iff v x).2 hx
  have hS : MeasurableSet {η : Site d → Bool | η (x.val + v) = true} :=
    measurableSet_eq_fun (measurable_pi_apply (x.val + v : Site d)) measurable_const
  have hind (σ : I[v] → ℤˣ) : {η : Site d → Bool | η (x.val + v) = true}.indicator
      (1 : (Site d → Bool) → ℝ) (updateFinset ⊥ I[v] fun a ↦ decide (σ a = -1)) =
      if σ (φ ⟨x, hxS⟩) = -1 then 1 else 0 := by
    have h1 : φ ⟨x, hxS⟩ = ⟨x.val + v, hv⟩ := Subtype.ext (hφ _)
    have h2 : updateFinset (⊥ : Site d → Bool) I[v] (fun a ↦ decide (σ a = -1)) (x.val + v) =
        decide (σ ⟨x.val + v, hv⟩ = -1) := by
      rw [updateFinset_def]
      exact dite_eq_left hv
    rw [Set.indicator_apply, h1]
    refine if_congr ?_ rfl rfl
    rw [Set.mem_ofPred_eq, h2, decide_eq_true_eq]
  rw [← integral_indicator_one hS, integral_gibbsDistribution_isingPotential_bot,
    integral_congr_ae (.of_forall hind),
    integral_count_tilted_equiv (Equiv.arrowCongr φ.toEquiv (Equiv.refl ℤˣ))]
  have hcomp (y : (↑(Finset.univ \ 𝔅) : Set Λ) → ℤˣ) (a) :
      (Equiv.arrowCongr φ.toEquiv (Equiv.refl ℤˣ)) y (φ a) = y a :=
    congrArg y (φ.toEquiv.symm_apply_apply a)
  have henergy (y : (↑(Finset.univ \ 𝔅) : Set Λ) → ℤˣ) :
      (SimpleGraph.comap (Subtype.val : I[v] → Fin d → ℤ) (latticeGraph d)).isingEnergy
        (fun a ↦ 0 + β * ((latticeGraph d).neighborFinset a.val \ I[v]).card) (fun _ ↦ β)
        ((Equiv.arrowCongr φ.toEquiv (Equiv.refl ℤˣ)) y) =
      ((𝔾).induce (↑(Finset.univ \ 𝔅) : Set Λ)).isingEnergy
        (fun i ↦ β * ((𝔾).neighborFinset i.val |>.filter fun k ↦ k ∉ Finset.univ \ 𝔅).card)
        (fun _ ↦ β) y := by
    rw [isingEnergy_iso _ φ]
    congr 1
    · funext a
      rw [zero_add, hφ, card_neighbors_boundary v (Finset.mem_sdiff.1 a.property).2]
    · exact funext fun a ↦ hcomp y a
  simp only [henergy, hcomp]
  rw [integral_tilted, integral_count]
  simp only [integral_count, smul_eq_mul, div_mul_eq_mul_div, ← sum_div]
  rw [div_le_iff₀ (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty)]
  refine (sum_congr rfl fun y _ ↦ mul_comm _ _).trans_le ?_
  exact sum_interior_le hn hd hβ x hxS

/-- A cube translated so that its centre is near the origin contains a given finite set of
sites in its interior. -/
private lemma subset_interior {m : ℕ} (hn : n = 2 * m + 3) (Δ : Finset (Site d))
    (hΔ : ∀ a ∈ Δ, ∀ i, (a i).natAbs ≤ m) :
    Δ ⊆ I[fun _ ↦ -((m : ℤ) + 1)] ∧
      ∃ x : Λ, x ∉ 𝔅 ∧ (x : Fin d → ℤ) + (fun _ ↦ -((m : ℤ) + 1)) = 0 := by
  have hmem (a : Site d) (ha : ∀ i, (a i).natAbs ≤ m) : ∃ x : Λ, x ∈ Finset.univ \ 𝔅 ∧
      (x : Fin d → ℤ) + (fun _ ↦ -((m : ℤ) + 1)) = a := by
    have hx : (a - fun _ ↦ -((m : ℤ) + 1)) ∈ Λ := Fintype.mem_piFinset.2 fun i ↦ by
      have := ha i
      simp only [Finset.mem_Ico, Pi.sub_apply]
      omega
    refine ⟨⟨_, hx⟩, mem_sdiff.2 ⟨mem_univ _, fun h ↦ ?_⟩, sub_add_cancel _ _⟩
    obtain ⟨i, hi⟩ := (mem_filter.1 h).2
    have := ha i
    simp only [Pi.sub_apply] at hi
    omega
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hmem a (hΔ a ha)
    exact mem_image_of_mem (fun x : Λ ↦ (x : Fin d → ℤ) + fun _ ↦ -((m : ℤ) + 1)) hx
  · obtain ⟨x, hx, hx0⟩ := hmem 0 fun _ ↦ by simp
    exact ⟨x, (Finset.mem_sdiff.1 hx).2, hx0⟩

/-- **Peierls's estimate.** For `d ≥ 2` at low temperature, in every finite volume with plus
boundary condition the spin at the origin is `-1` with probability at most `1/4`. -/
theorem gibbsDistribution_isingPotential_minus_le (hd : 2 ≤ d)
    (hβ0 : 0 ≤ β) (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) (Δ : Finset (Site d)) :
    ((isingPotential d β 0).gibbsDistribution Δ ⊥).real {η | η 0 = true} ≤ 1 / 4 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ Δ, ∀ i, (a i).natAbs ≤ m :=
    ⟨Δ.sup fun a ↦ Finset.univ.sup fun i ↦ (a i).natAbs, fun a ha i ↦
      (le_sup (f := fun i ↦ (a i).natAbs) (mem_univ i)).trans
        (le_sup (f := fun a : Site d ↦ Finset.univ.sup fun i ↦ (a i).natAbs) ha)⟩
  obtain ⟨hΔ, x, hxB, hx0⟩ := subset_interior (d := d) (n := 2 * m + 3) rfl Δ hm
  have hf : Monotone ({η : Site d → Bool | η 0 = true}.indicator (1 : (Site d → Bool) → ℝ)) := by
    intro η η' h
    refine indicator_apply_le' (fun hη ↦ ?_) fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [indicator_of_mem (show η' ∈ {η : Site d → Bool | η 0 = true} from
      Bool.le_iff_imp.1 (h 0) hη)]
    rfl
  have hmono := Potential.integral_gibbsDistribution_bot_mono_volume
    (isAbsSummable_isingPotential d β 0) (isSubmodular_isingPotential d hβ0 0) hΔ hf
  have hS : MeasurableSet {η : Site d → Bool | η 0 = true} :=
    measurableSet_eq_fun (measurable_pi_apply (0 : Site d)) measurable_const
  rw [integral_indicator_one hS, integral_indicator_one hS] at hmono
  refine hmono.trans ?_
  have := gibbsDistribution_cube_le (n := 2 * m + 3) (by omega) hd hβ (fun _ ↦ -((m : ℤ) + 1)) x hxB
  rwa [hx0] at this

/-- **Non-uniqueness at low temperature.** For `d ≥ 2`, the zero-field Ising model on `ℤ^d` has
more than one Gibbs measure if `512 d² e^{-2β} ≤ 1`. -/
theorem not_existsUnique_isIsingGibbs_of_le (hd : 2 ≤ d)
    (hβ : 512 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1) : ¬∃! ν, IsIsingGibbs d β 0 ν := by
  intro huniq
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ0 : 0 ≤ β := by
    by_contra h
    have h1 : (1 : ℝ) ≤ exp (-(2 * β)) := one_le_exp (by linarith [not_le.1 h])
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 512 * d ^ 2)]
  obtain ⟨μ, hμ, hμG, -⟩ := exists_isPlusState (d := d) hβ0 0
  have := hμ.isProbabilityMeasure
  have hmG := hμ.isMinusState_map_spinFlip.isIsingGibbs
  rw [neg_zero] at hmG
  have heq := huniq.unique hμG hmG
  set A : Set (Site d → Bool) := {η | η 0 = true}
  have hA : A ∈ measurableCylinders (fun _ : Site d ↦ Bool) :=
    cylinder_mem_measurableCylinders (α := fun _ : Site d ↦ Bool) {0}
      {f | f ⟨0, mem_singleton_self 0⟩ = true} (Set.toFinite _).measurableSet
  have hS : MeasurableSet (Subtype.val ⁻¹' A : Set (IsingConfig d)) :=
    measurable_subtypeVal (MeasurableSet.of_mem_measurableCylinders hA)
  have hle : μ.real (Subtype.val ⁻¹' A) ≤ 1 / 4 := by
    obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
    have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      ((isPlusState_def.1 hμ).2 Δ hΔ A hA)
    refine le_of_tendsto' hlim fun k ↦ ?_
    have h := integral_isingKernel (β := β) (h := 0) (Δ k) (plusConfig d)
      ((Subtype.val ⁻¹' A).indicator 1)
    rw [integral_indicator_one hS, plusConfig_val] at h
    refine h.trans_le ((le_of_eq ?_).trans
      (gibbsDistribution_isingPotential_minus_le hd hβ0 (by linarith) (Δ k)))
    exact integral_indicator_one
      (measurableSet_eq_fun (measurable_pi_apply (0 : Site d)) measurable_const)
  have hflip : (μ.map spinFlip).real (Subtype.val ⁻¹' A) = 1 - μ.real (Subtype.val ⁻¹' A) := by
    rw [map_measureReal_apply measurable_spinFlip hS, ← probReal_compl_eq_one_sub hS]
    congr 1
    ext ω
    simp [A, spinFlip_apply]
  rw [← heq] at hflip
  linarith

/-- For `d ≥ 2`, `β_c(d) ≤ log (512 d²) / 2`. -/
theorem isingCriticalBeta_le_log (hd : 2 ≤ d) :
    isingCriticalBeta d ≤ ENNReal.ofReal (log (512 * (d : ℝ) ^ 2) / 2) := by
  refine isingCriticalBeta_le_iff.2 fun β _ huniq ↦
    ENNReal.ofReal_le_ofReal (not_lt.1 fun h ↦ ?_)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0 : ℝ) < 512 * d ^ 2 := by positivity
  refine not_existsUnique_isIsingGibbs_of_le hd ?_ huniq
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact ((log_le_iff_le_exp hc).1 (by linarith))

/-- **The Ising model on `ℤ^d`, `d ≥ 2`, has a finite critical inverse temperature.** -/
theorem isingCriticalBeta_lt_top (hd : 2 ≤ d) : isingCriticalBeta d < ⊤ :=
  (isingCriticalBeta_le_log hd).trans_lt ENNReal.ofReal_lt_top

end TauCeti
