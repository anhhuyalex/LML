/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighFieldSeries
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPressureDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
public import TauCeti.Probability.Gibbs.Ising.CriticalBeta
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
import TauCeti.Probability.Gibbs.Ising.Magnetization

/-!
# Uniqueness of the Ising Gibbs measure in a nonzero field

The pressure of the ferromagnetic nearest-neighbour Ising model on `ℤ^d` along the cubes is given
away from `h = 0` by the Lee-Yang series, so it is differentiable there. Since differentiability of
the pressure is equivalent to uniqueness of the Gibbs measure, there is exactly one Gibbs measure
at every `β ≥ 0` and `h ≠ 0`. At `h = 0` and above the critical temperature, the pressure is not
differentiable.

## Main results

* `TauCeti.existsUnique_isIsingGibbs_of_ne_zero`: uniqueness in a nonzero field.
* `TauCeti.exists_isingPressure_and_differentiableAt_iff`: the pressure along the cubes exists,
  it is differentiable exactly where the Gibbs measure is unique, and at every `h ≠ 0`.
* `TauCeti.not_differentiableAt_isingPressure_of_criticalBeta_lt`: above the critical temperature
  the pressure has a kink at `h = 0`.

## References

* C. J. Preston, *An application of the GHS inequalities to show the absence of phase transition
  for Ising spin systems*, Comm. Math. Phys. 35 (1974), 253–255.
* J. L. Lebowitz, A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising spin
  systems*, Comm. Math. Phys. 25 (1972), 276–282.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorem 3.25.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- The cube `{0, …, n - 1}^d`. -/
local notation "C[" n "]" => Fintype.piFinset fun _ : Fin d ↦ Ico (0 : ℤ) (n : ℕ)

private lemma card_cube (n : ℕ) : #(C[n]) = n ^ d := by
  simp [Fintype.card_piFinset]

/-- At most `∑ |aᵢ| n^(d - 1)` points of the cube leave it under translation by `a`. -/
private lemma card_filter_add_notMem_le (n : ℕ) (a : Site d) :
    #{x ∈ C[n] | x + a ∉ C[n]} ≤ ∑ i, (a i).natAbs * n ^ (d - 1) := by
  set S : Fin d → Finset ℤ := fun i ↦ {t ∈ Ico (0 : ℤ) n | t + a i ∉ Ico (0 : ℤ) n} with hS
  have hsub : {x ∈ C[n] | x + a ∉ C[n]} ⊆
      univ.biUnion fun i ↦ Fintype.piFinset (update (fun _ ↦ Ico (0 : ℤ) n) i (S i)) := by
    intro x hx
    obtain ⟨hx, hxa⟩ := mem_filter.1 hx
    rw [Fintype.mem_piFinset] at hx hxa
    obtain ⟨i, hi⟩ := not_forall.1 hxa
    refine mem_biUnion.2 ⟨i, mem_univ _, Fintype.mem_piFinset.2 fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact mem_filter.2 ⟨hx j, hi⟩
    · rw [update_of_ne hj]
      exact hx j
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun i _ ↦ ?_))
  have hSi : #(S i) ≤ (a i).natAbs := by
    have : S i ⊆ Ico 0 (-a i) ∪ Ico (n - a i) n := fun t ht ↦ by
      simp only [hS, mem_filter, mem_Ico, mem_union] at ht ⊢
      omega
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    simp only [Int.card_Ico]
    omega
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), update_self]
  refine Nat.mul_le_mul hSi (le_of_eq ?_)
  rw [prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]]
  simp [card_erase_of_mem (mem_univ i)]

/-- The cubes are a Følner sequence. -/
theorem tendsto_card_filter_add_notMem_div (a : Site d) :
    Tendsto (fun n : ℕ ↦ (#{x ∈ C[n] | x + a ∉ C[n]} : ℝ) / #(C[n])) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity)
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (∑ i, ((a i).natAbs : ℝ)))
  have hn' : (0 : ℝ) < n := mod_cast hn
  rw [card_cube, div_le_div_iff₀ (by positivity) hn']
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_add_notMem_le n a))
    hn'.le).trans_eq ?_
  push_cast
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have : (n : ℝ) ^ (d - 1) * n = (n : ℝ) ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 i.pos.ne')]
  rw [mul_assoc, this]

/-- The nearest-neighbour partition function on a finite set of sites, as an Ising model on the
induced graph. -/
theorem sum_exp_nearestNeighbour_eq (Δ : Finset (Site d)) (β h : ℝ) :
    ∑ s : Δ → ℤˣ, exp (∑ e ∈ univ.filter (fun e : Sym2 Δ ↦ ¬e.IsDiag),
        (nearestNeighbourCoupling (fun _ ↦ β) ∘ Sym2.map Subtype.val) e *
          Sym2.mul (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e) + h * ∑ x, ((s x : ℤ) : ℝ)) =
      ∫ s, exp (((latticeGraph d).comap (Subtype.val : Δ → Site d)).isingEnergy
        (fun _ ↦ h) (fun _ ↦ β) s) ∂Measure.count := by
  classical
  rw [integral_count]
  refine sum_congr rfl fun s _ ↦ congrArg exp ?_
  rw [isingEnergy_apply, add_comm, mul_sum]
  congr 1
  have hJ (x y : Δ) (hxy : x ≠ y) :
      nearestNeighbourCoupling (fun _ : Fin d ↦ β) s((x : Site d), (y : Site d)) =
        if (latticeGraph d).Adj x y then β else 0 := by
    rw [nearestNeighbourCoupling_apply]
    have hstep (i : Fin d) : ((y : Site d) - (x : Site d) = Pi.single i 1 ∨
        (x : Site d) - (y : Site d) = Pi.single i 1) ↔
        ((y : Site d) = (x : Site d) + Pi.single i 1 ∨
          (y : Site d) = (x : Site d) - Pi.single i 1) := by
      rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq,
        eq_comm (a := (x : Site d))]
    split_ifs with hadj
    · obtain ⟨i, hi⟩ := latticeGraph_adj_iff_exists.1 hadj
      rw [sum_eq_single i, ite_eq_left ((hstep i).2 hi)]
      · intro j _ hj
        refine ite_eq_right fun h' ↦ hj ?_
        have h1 := (hstep j).1 h'
        have key : Pi.single (M := fun _ : Fin d ↦ ℤ) i 1 j ≠ 0 := by
          intro h0
          rcases h1 with h1 | h1 <;> rcases hi with hi | hi <;>
            have := congrFun (h1.symm.trans hi) j <;>
            simp [h0] at this
        by_contra hne
        exact key (Pi.single_eq_of_ne hne _)
      · simp
    · exact sum_eq_zero fun i _ ↦
        ite_eq_right fun h' ↦ hadj (latticeGraph_adj_iff_exists.2 ⟨i, (hstep i).1 h'⟩)
  have hsplit : (((latticeGraph d).comap (Subtype.val : Δ → Site d)).edgeFinset) =
      (univ.filter fun e : Sym2 Δ ↦ ¬e.IsDiag).filter
        (· ∈ ((latticeGraph d).comap (Subtype.val : Δ → Site d)).edgeSet) := by
    ext e
    simp only [mem_edgeFinset, mem_filter, mem_univ, true_and, iff_and_self]
    exact fun he ↦ not_isDiag_of_mem_edgeSet _ he
  rw [hsplit]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa using (mem_filter.1 he).2
    simp only [Function.comp_apply, Sym2.map_mk, hJ x y hxy, mem_edgeSet, comap_adj, ite_mul,
      zero_mul]

/-- The free-boundary pressure along the cubes exists and is differentiable away from `h = 0`. -/
private lemma exists_tendsto_cube_pressure (hβ : 0 ≤ β) :
    ∃ p : ℝ → ℝ, (∀ h, Tendsto (fun n : ℕ ↦ Real.log (∫ s, exp
        (((latticeGraph d).comap (Subtype.val : ↥(C[n]) → Site d)).isingEnergy
          (fun _ ↦ h) (fun _ ↦ β) s) ∂Measure.count) / #(C[n])) atTop (𝓝 (p h))) ∧
      ∀ h ≠ 0, DifferentiableAt ℝ p h := by
  obtain ⟨μ, -, hμ, -, hp, -⟩ := Ising.exists_highField_series_nearestNeighbour
    (fun _ : Fin d ↦ β) fun _ ↦ hβ
  refine ⟨fun h ↦ ∑ _ : Fin d, β + log (2 * cosh h) -
      ∑' k : ℕ, μ (k + 1) * (1 / cosh h ^ 2) ^ (k + 1) / (2 * (k + 1)), fun h ↦ ?_,
    fun h hh ↦ (Ising.hasDerivAt_highField_pressure hμ (∑ _ : Fin d, β) hh).differentiableAt⟩
  have hdiag : Tendsto (fun n : ℕ ↦ fun _ : Fin d ↦ n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨univ.sup b, fun n hn i ↦ (le_sup (mem_univ i)).trans hn⟩
  refine ((hp h).comp hdiag).congr fun n ↦ ?_
  rw [Function.comp_apply, Fintype.card_coe]
  exact congrArg (fun z ↦ Real.log z / _) (sum_exp_nearestNeighbour_eq _ β h)

/-- **The pressure along the cubes**: it exists, it is differentiable exactly where the Gibbs
measure is unique, and it is differentiable at every `h ≠ 0`. -/
theorem exists_isingPressure_and_differentiableAt_iff (hβ : 0 ≤ β) :
    ∃ p : ℝ → ℝ, (∀ h, Tendsto (fun n : ℕ ↦ Real.log (∫ s, exp
        (((latticeGraph d).comap (Subtype.val : ↥(C[n]) → Site d)).isingEnergy
          (fun _ ↦ h) (fun _ ↦ β) s) ∂Measure.count) / #(C[n])) atTop (𝓝 (p h))) ∧
      (∀ h, DifferentiableAt ℝ p h ↔ ∃! ν, IsIsingGibbs d β h ν) ∧
      ∀ h ≠ 0, DifferentiableAt ℝ p h := by
  obtain ⟨p, hp, hd⟩ := exists_tendsto_cube_pressure (d := d) hβ
  refine ⟨p, hp, fun h ↦ ?_, hd⟩
  refine differentiableAt_isingPressure_iff_existsUnique hβ
    ((eventually_gt_atTop 0).mono fun n hn ↦ ?_) tendsto_card_filter_add_notMem_div hp h
  exact Fintype.piFinset_nonempty.2 fun _ ↦ nonempty_Ico.2 (mod_cast hn)

/-- **Uniqueness in a nonzero field.** -/
theorem existsUnique_isIsingGibbs_of_ne_zero (hβ : 0 ≤ β) (hh : h ≠ 0) :
    ∃! ν, IsIsingGibbs d β h ν := by
  obtain ⟨p, -, hiff, hd⟩ := exists_isingPressure_and_differentiableAt_iff (d := d) hβ
  exact (hiff h).1 (hd h hh)

/-- **The kink of the pressure.** Above the critical temperature the zero-field pressure is not
differentiable. -/
theorem not_differentiableAt_isingPressure_of_criticalBeta_lt (hβ : 0 ≤ β)
    (hc : isingCriticalBeta d < ENNReal.ofReal β) {p : ℝ → ℝ}
    (hp : ∀ h, Tendsto (fun n : ℕ ↦ Real.log (∫ s, exp
      (((latticeGraph d).comap (Subtype.val : ↥(C[n]) → Site d)).isingEnergy
        (fun _ ↦ h) (fun _ ↦ β) s) ∂Measure.count) / #(C[n])) atTop (𝓝 (p h))) :
    ¬DifferentiableAt ℝ p 0 := by
  obtain ⟨q, hq, hiff, -⟩ := exists_isingPressure_and_differentiableAt_iff (d := d) hβ
  obtain rfl : p = q := funext fun h ↦ tendsto_nhds_unique (hp h) (hq h)
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ 0
  rw [hiff, existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ]
  exact (hμ.integral_spin_pos_of_criticalBeta_lt hc).ne'

end TauCeti
