/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingLowTemperature
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
public import TauCeti.Probability.Gibbs.Ising.PlusState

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

/-- The finite set of sites of an edge of the translated cube. -/
local notation "F[" v "]" => (fun e : Sym2 Λ ↦
  Sym2.toFinset (Sym2.map (fun x : Λ ↦ (x : Fin d → ℤ) + v) e))

private lemma injective_toFinset_map (v : Fin d → ℤ) : Injective F[v] := by
  intro e e' h
  refine Sym2.map.injective (f := fun x : Λ ↦ (x : Fin d → ℤ) + v)
    (fun x y hxy ↦ Subtype.ext (add_right_cancel hxy)) (Sym2.ext fun a ↦ ?_)
  simpa only [Sym2.mem_toFinset] using Finset.ext_iff.1 h a

/-- At zero field the Hamiltonian of the interior is the sum over the edges of the cube which
meet the interior. -/
private lemma hamiltonian_eq_sum (v : Fin d → ℤ) (ω : Site d → Bool) :
    (isingPotential d β 0).hamiltonian I[v] ω =
      ∑ e ∈ (SimpleGraph.edgeFinset 𝔾).filter (fun e ↦ ¬Disjoint (F[v] e) I[v]),
        isingPotential d β 0 (F[v] e) ω := by
  classical
  rw [Potential.hamiltonian_def,
    tsum_subtype {B : Finset (Site d) | ¬Disjoint B I[v]} fun B ↦ isingPotential d β 0 B ω,
    tsum_eq_sum (s := ((SimpleGraph.edgeFinset 𝔾).filter
      (fun e ↦ ¬Disjoint (F[v] e) I[v])).image F[v]) fun B hB ↦ ?_]
  · rw [sum_image (injective_toFinset_map v).injOn]
    exact sum_congr rfl fun e he ↦ indicator_of_mem (s := {B | ¬Disjoint B I[v]})
      (mem_filter.1 he).2 _
  refine indicator_apply_eq_zero.2 fun hmeet ↦ ?_
  rcases exists_eq_pair_or_exists_eq_singleton_or_isingPotential_eq_zero d β 0 B with
    ⟨a, b, rfl, hab⟩ | ⟨a, rfl⟩ | h0
  · refine absurd (mem_image.2 ?_) hB
    obtain ⟨c, hc, hcI⟩ := not_disjoint_iff.1 hmeet
    obtain ⟨c', hcc', hpair⟩ : ∃ c', (latticeGraph d).Adj c c' ∧
        ({a, b} : Finset (Site d)) = {c, c'} := by
      rcases mem_insert.1 hc with rfl | h
      · exact ⟨b, hab, rfl⟩
      · obtain rfl := mem_singleton.1 h
        exact ⟨a, hab.symm, pair_comm _ _⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := mem_cube_of_adj hcI hcc'
    have hF : F[v] s(x, y) = {a, b} := by
      rw [hpair]
      simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, hx, hy]
    exact ⟨s(x, y), mem_filter.2 ⟨mem_edgeFinset.2 hxy, hF ▸ hmeet⟩, hF⟩
  · rw [isingPotential_singleton, neg_zero, zero_mul]
  · exact congrFun h0 ω

/-- The configuration of the lattice equal to `-1` where `σ` is `-1` in the translated cube. -/
local notation "X[" v ", " σ "]" => (fun a : Site d ↦
  decide (∃ x : Λ, (x : Fin d → ℤ) + v = a ∧ σ x = -1))

private lemma cube_apply (v : Fin d → ℤ) (σ : Λ → ℤˣ) (x : Λ) :
    decide (∃ y : Λ, (y : Fin d → ℤ) + v = (x : Fin d → ℤ) + v ∧ σ y = -1) =
      decide (σ x = -1) := by
  refine decide_eq_decide.2 ⟨fun ⟨y, hy, h⟩ ↦ ?_, fun h ↦ ⟨x, rfl, h⟩⟩
  rwa [← Subtype.ext (add_right_cancel hy : (y : Fin d → ℤ) = x)]

/-- The Boltzmann weight of the interior of the cube with plus boundary condition is a constant
times `exp (-2β #{disagreeing edges})`. -/
private lemma exists_exp_neg_hamiltonian (v : Fin d → ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Ω⁺, exp (-(isingPotential d β 0).hamiltonian I[v] X[v, σ]) =
      C * exp (-(2 * β) * N[σ]) := by
  classical
  set E := SimpleGraph.edgeFinset 𝔾 with hE
  set P : Sym2 Λ → Prop := fun e ↦ ¬Disjoint (F[v] e) I[v] with hP
  refine ⟨exp (β * E.card - β * (E.filter fun e ↦ ¬P e).card), exp_pos _, fun σ hσ ↦ ?_⟩
  have hplus (x : Λ) (hx : x ∈ 𝔅) : σ x = 1 := by
    have := Fintype.mem_piFinset.1 hσ x
    rwa [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.mem_singleton] at this
  have hterm (e) (he : e ∈ E) : isingPotential d β 0 (F[v] e) X[v, σ] =
      -β + 2 * β * (if (e.map σ).IsDiag then 0 else 1) := by
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : (latticeGraph d).Adj (x.val + v) (y.val + v) := by
        have h : (latticeGraph d).Adj x.val y.val := comap_adj.1 (mem_edgeFinset.1 he)
        rw [latticeGraph_adj] at h ⊢
        simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h
      simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, Sym2.mk_isDiag_iff]
      rw [isingPotential_pair hxy, spin_def, spin_def, cube_apply, cube_apply]
      rcases Int.units_eq_one_or (σ x) with hx | hx <;>
        rcases Int.units_eq_one_or (σ y) with hy | hy <;>
        simp [hx, hy, show (1 : ℤˣ) ≠ -1 by decide,
          show (-1 : ℤˣ) ≠ 1 by decide] <;> ring
  have hout (e) (he : e ∈ E) (h : ¬P e) : (e.map σ).IsDiag := by
    induction e using Sym2.ind with
    | _ x y =>
      have key (z : Λ) (hz : z ∈ s(x, y)) : z ∈ 𝔅 := by
        by_contra hz'
        refine h (not_disjoint_iff.2 ⟨z.val + v, Sym2.mem_toFinset.2 (Sym2.mem_map.2 ⟨z, hz, rfl⟩),
          mem_image.2 ⟨z, mem_sdiff.2 ⟨mem_univ _, hz'⟩, rfl⟩⟩)
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff, hplus x (key x (Sym2.mem_mk_left _ _)),
        hplus y (key y (Sym2.mem_mk_right _ _))]
  have hcount : (N[σ] : ℝ) = ∑ e ∈ E with P e, if (e.map σ).IsDiag then (0 : ℝ) else 1 := by
    rw [← hE, sum_filter_of_ne fun e he h ↦ by_contra fun hP' ↦ h (ite_eq_left (hout e he hP')),
      card_filter, Nat.cast_sum]
    exact sum_congr rfl fun e _ ↦ by split_ifs <;> simp_all
  have hcard : ((E.filter P).card : ℝ) + (E.filter fun e ↦ ¬P e).card = E.card := by
    exact_mod_cast card_filter_add_card_filter_not _
  rw [← exp_add, exp_eq_exp, hamiltonian_eq_sum, ← hE,
    sum_congr rfl fun e he ↦ hterm e (mem_filter.1 he).1, sum_add_distrib, sum_const,
    nsmul_eq_mul, ← mul_sum, ← hcount, ← hcard]
  ring

/-- A site of the translated cube is interior if and only if it is off the boundary. -/
private lemma add_mem_interior_iff (v : Fin d → ℤ) (x : Λ) :
    (x : Fin d → ℤ) + v ∈ I[v] ↔ x ∉ 𝔅 := by
  rw [(show Injective fun x : Λ ↦ (x : Fin d → ℤ) + v from
    fun a b h ↦ Subtype.ext (add_right_cancel h)).mem_finset_image]
  simp

/-- With plus spins on the boundary, the configuration of the lattice is plus off the
interior. -/
private lemma updateFinset_config (v : Fin d → ℤ) {σ : Λ → ℤˣ} (hσ : σ ∈ Ω⁺) :
    updateFinset (⊥ : Site d → Bool) I[v] (fun a ↦ X[v, σ] a) = X[v, σ] := by
  funext a
  by_cases ha : a ∈ I[v]
  · simp only [updateFinset_def, dite_eq_left ha]
  have : X[v, σ] a = false := by
    refine decide_eq_false fun ⟨x, hx, h⟩ ↦
      ha (hx ▸ (add_mem_interior_iff v x).2 fun hb ↦ ?_)
    have h1 := Fintype.mem_piFinset.1 hσ x
    rw [Finset.piecewise_eq_of_mem _ _ _ hb, Finset.mem_singleton] at h1
    rw [h1] at h
    exact absurd h (by decide)
  rw [updateFinset_def]
  exact (dite_eq_right ha).trans this.symm

/-- A sum over the spins in the interior is the sum over the configurations of the cube with plus
spins on the boundary. -/
private lemma sum_updateFinset_eq (v : Fin d → ℤ) (g : (Site d → Bool) → ℝ) :
    ∑ ζ : I[v] → Bool, g (updateFinset ⊥ I[v] ζ) = ∑ σ ∈ Ω⁺, g X[v, σ] := by
  classical
  have hI := add_mem_interior_iff (d := d) (n := n) v
  have hplus {σ : Λ → ℤˣ} (hσ : σ ∈ Ω⁺) (x : Λ) (hx : x ∈ 𝔅) : σ x = 1 := by
    have := Fintype.mem_piFinset.1 hσ x
    rwa [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.mem_singleton] at this
  obtain ⟨X, hXdef⟩ : ∃ X : (Λ → ℤˣ) → Site d → Bool, X = fun σ ↦ X[v, σ] := ⟨_, rfl⟩
  have happ (σ : Λ → ℤˣ) (x : Λ) : X σ (x.val + v) = decide (σ x = -1) := by
    rw [hXdef]; exact cube_apply v σ x
  have hX {σ : Λ → ℤˣ} (hσ : σ ∈ Ω⁺) : updateFinset ⊥ I[v] (fun a ↦ X σ a) = X σ := by
    rw [hXdef]; exact updateFinset_config v hσ
  rw [show (∑ σ ∈ Ω⁺, g X[v, σ]) = ∑ σ ∈ Ω⁺, g (X σ) by rw [hXdef]]
  symm
  refine sum_bij (fun σ _ a ↦ X σ a) (fun _ _ ↦ mem_univ _) (fun σ hσ τ hτ h ↦ ?_)
    (fun ζ _ ↦ ?_) fun σ hσ ↦ by rw [hX hσ]
  · funext x
    by_cases hx : x ∈ 𝔅
    · rw [hplus hσ x hx, hplus hτ x hx]
    have := congrFun h ⟨_, (hI x).2 hx⟩
    simp only [happ, decide_eq_decide] at this
    rcases Int.units_eq_one_or (σ x) with h1 | h1 <;>
      rcases Int.units_eq_one_or (τ x) with h2 | h2
    · rw [h1, h2]
    · exact absurd (h1.symm.trans (this.2 h2)) (by decide)
    · exact absurd (h2.symm.trans (this.1 h1)) (by decide)
    · rw [h1, h2]
  obtain ⟨σ, hσdef⟩ : ∃ σ : Λ → ℤˣ,
      σ = fun x ↦ if updateFinset (⊥ : Site d → Bool) I[v] ζ (x.val + v) then -1 else 1 :=
    ⟨_, rfl⟩
  have hσ : σ ∈ Ω⁺ := Fintype.mem_piFinset.2 fun x ↦ by
    by_cases hx : x ∈ 𝔅
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.mem_singleton]
      have h' : x.val + v ∉ I[v] := fun h ↦ (hI x).1 h hx
      simp only [hσdef, updateFinset_def, dite_eq_right h', Pi.bot_apply]
      rfl
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact Finset.mem_univ _
  refine ⟨σ, hσ, funext fun a ↦ ?_⟩
  obtain ⟨x, hx, hxa⟩ := mem_image.1 a.property
  have ha : updateFinset (⊥ : Site d → Bool) I[v] ζ (x.val + v) = ζ a := by
    rw [hxa, updateFinset_def]
    exact dite_eq_left a.property
  change X σ a.val = ζ a
  rw [← hxa, happ, ← ha]
  simp only [hσdef]
  cases updateFinset (⊥ : Site d → Bool) I[v] ζ (x.val + v) <;> decide

/-- **Peierls's estimate** in the interior of a translated cube. -/
private lemma gibbsDistribution_cube_le (hn : 0 < n) (hd : 2 ≤ d)
    (hβ : 64 * (d : ℝ) ^ 2 * exp (-(2 * β)) ≤ 1 / 8) (v : Fin d → ℤ) (x : Λ) :
    ((isingPotential d β 0).gibbsDistribution I[v] ⊥).real {η | η (x.val + v) = true} ≤
      1 / 4 := by
  set Φ := isingPotential d β 0
  set w : (Site d → Bool) → ℝ := fun η ↦ exp (-Φ.hamiltonian I[v] η) with hw
  have hZ := Φ.partitionFunction_pos I[v] ⊥
  have hmass : (Φ.gibbsDistribution I[v] ⊥).real {η | η (x.val + v) = true} =
      (∑ ζ : I[v] → Bool, {η : Site d → Bool | η (x.val + v) = true}.indicator w
        (updateFinset ⊥ I[v] ζ)) / Φ.partitionFunction I[v] ⊥ := by
    have hterm (ζ : I[v] → Bool) : {η : Site d → Bool | η (x.val + v) = true}.indicator
        (fun y ↦ ENNReal.ofReal (exp (-Φ.hamiltonian I[v] y) / Φ.partitionFunction I[v] y))
          (updateFinset ⊥ I[v] ζ) = ENNReal.ofReal
        ({η : Site d → Bool | η (x.val + v) = true}.indicator w (updateFinset ⊥ I[v] ζ) /
          Φ.partitionFunction I[v] ⊥) := by
      have hc : Φ.partitionFunction I[v] (updateFinset ⊥ I[v] ζ) =
          Φ.partitionFunction I[v] ⊥ :=
        Φ.partitionFunction_congr fun _ hi ↦ updateFinset_apply_of_notMem hi
      simp only [Set.indicator_apply, hc, hw]
      split_ifs <;> simp
    rw [measureReal_def, Φ.gibbsDistribution_apply_eq_sum_updateFinset, sum_congr rfl
      fun ζ _ ↦ hterm ζ, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg
        (indicator_nonneg (fun _ _ ↦ (exp_pos _).le) _) hZ.le, ← sum_div,
      ENNReal.toReal_ofReal (div_nonneg (sum_nonneg fun _ _ ↦
        indicator_nonneg (fun _ _ ↦ (exp_pos _).le) _) hZ.le)]
  rw [hmass, div_le_iff₀ hZ, Φ.partitionFunction_eq_sum_updateFinset,
    sum_updateFinset_eq v w, sum_updateFinset_eq v
      ({η : Site d → Bool | η (x.val + v) = true}.indicator w)]
  obtain ⟨C, hC, hH⟩ := exists_exp_neg_hamiltonian (d := d) (n := n) (β := β) v
  have hmem (σ : Λ → ℤˣ) : X[v, σ] ∈ {η : Site d → Bool | η (x.val + v) = true} ↔
      σ x = -1 := by
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [cube_apply, decide_eq_true_eq]
  have hind : ∀ σ ∈ Ω⁺, {η : Site d → Bool | η (x.val + v) = true}.indicator w X[v, σ] =
      if σ x = -1 then C * exp (-(2 * β) * N[σ]) else 0 := fun σ hσ ↦ by
    by_cases h : σ x = -1
    · rw [indicator_of_mem ((hmem σ).2 h), ite_eq_left h, ← hH σ hσ]
    · rw [indicator_of_notMem (mt (hmem σ).1 h), ite_eq_right h]
  rw [sum_congr rfl fun σ hσ ↦ hH σ hσ, sum_congr rfl hind, ← sum_filter, ← mul_sum, ← mul_sum,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Ising.sum_minus_le_div_four hn hd hβ x) hC.le

/-- A cube translated so that its centre is near the origin contains a given finite set of
sites in its interior. -/
private lemma subset_interior {m : ℕ} (hn : n = 2 * m + 3) (Δ : Finset (Site d))
    (hΔ : ∀ a ∈ Δ, ∀ i, (a i).natAbs ≤ m) :
    Δ ⊆ I[fun _ ↦ -((m : ℤ) + 1)] ∧ ∃ x : Λ, (x : Fin d → ℤ) + (fun _ ↦ -((m : ℤ) + 1)) = 0 := by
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
  · obtain ⟨x, -, hx0⟩ := hmem 0 fun _ ↦ by simp
    exact ⟨x, hx0⟩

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
  obtain ⟨hΔ, x, hx0⟩ := subset_interior (d := d) (n := 2 * m + 3) rfl Δ hm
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
  have := gibbsDistribution_cube_le (n := 2 * m + 3) (by omega) hd hβ (fun _ ↦ -((m : ℤ) + 1)) x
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
