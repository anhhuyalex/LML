/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCylinderLimit
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingOnsagerIntegral
import TauCeti.Probability.LatticeFieldTheory.Ising.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Onsager's formula

The pressure of the two-dimensional nearest-neighbour Ising model on growing boxes with free
boundary conditions, for couplings `K : Fin 2 → ℝ` of either sign and spins distributed by the
Rademacher law, is
`1 / (8 π²) ∫∫ log (cosh 2K₀ cosh 2K₁ - sinh 2K₁ cos θ - sinh 2K₀ cos φ) dφ dθ`.
(With the counting measure on the spins one adds `log 2`.)

The proof compares a box with an even row length with the cylinder obtained by joining the two
ends of each row, whose partition function is computed exactly by the transfer matrix.

## Main results

* `Ising.tendsto_log_partitionFunction_square_div`: Onsager's formula for free boxes.
* `Ising.tendsto_log_sum_exp_square_div`: the same for the sum over the configurations.
* `Ising.tendsto_log_sum_exp_square_div_isotropic`: equal couplings, in the form of the theorem
  `main_free_energy` of Atlas (<https://github.com/facebookresearch/atlas-lean>, commit
  `59c15124`), which takes periodic boundary conditions and `β ≥ 0`.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117–149.
-/

public section

open Filter MeasureTheory Real Finset TauCeti TauCeti.Probability TauCeti.LatticeFieldTheory
open scoped Topology

namespace Ising

/-- A sum over a cycle is the sum over the open path plus the closing bond. -/
private lemma sum_finRotate {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (k + 1) → Fin (k + 1) → M) :
    ∑ j, f j (finRotate _ j) = ∑ j : Fin k, f j.castSucc j.succ + f (Fin.last k) 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [finRotate_apply]

/-- The sum over the pairs of consecutive elements of `Fin (k + 1)`. -/
private lemma sum_sum_ite_val_eq_succ {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (k + 1) → Fin (k + 1) → M) :
    ∑ a : Fin (k + 1), ∑ b : Fin (k + 1), (if (b : ℕ) = a + 1 then f a b else 0) =
      ∑ a : Fin k, f a.castSucc a.succ := by
  have h (a : Fin k) (b : Fin (k + 1)) : (b : ℕ) = (a : ℕ) + 1 ↔ b = a.succ := by
    simp [Fin.ext_iff]
  have hlast (b : Fin (k + 1)) : ¬(b : ℕ) = k + 1 := by
    exact b.is_lt.ne
  simp [Fin.sum_univ_castSucc (fun a ↦ ∑ b : Fin (k + 1),
      if (b : ℕ) = a + 1 then f a b else 0), h, hlast]

/-- The sites of the rectangle with side lengths `a` and `b`. -/
private def boxEquiv (a b : ℕ) :
    Fin a × Fin b ≃ Fintype.piFinset (fun i ↦ Ico (0 : ℤ) ((![a, b] : Fin 2 → ℕ) i)) where
  toFun p := ⟨![((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)], Fintype.mem_piFinset.2 fun i ↦ by
    fin_cases i <;> simp⟩
  invFun x :=
    (⟨(x.val 0).toNat, by
      have h := mem_Ico.1 (Fintype.mem_piFinset.1 x.property 0)
      simp only [Matrix.cons_val_zero] at h; lia⟩,
     ⟨(x.val 1).toNat, by
      have h := mem_Ico.1 (Fintype.mem_piFinset.1 x.property 1)
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h; lia⟩)
  left_inv p := by simp
  right_inv x := by
    refine Subtype.ext (funext fun i ↦ ?_)
    have h := (mem_Ico.1 (Fintype.mem_piFinset.1 x.property i)).left
    fin_cases i <;> simpa using h

/-- The energy of a spin configuration on a rectangle with free boundary conditions. -/
private lemma hamiltonian_box (K : Fin 2 → ℝ) (m k : ℕ)
    (s : Fin (m + 1) → Fin (k + 1) → ℝ) :
    -hamiltonian (nearestNeighbourCoupling K ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) ((![m + 1, k + 1] : Fin 2 → ℕ) i)) → _))
        (fun x ↦ s ((boxEquiv _ _).symm x).1 ((boxEquiv _ _).symm x).2) =
      K 0 * ∑ y : Fin m, ∑ j, s y.castSucc j * s y.succ j +
        K 1 * ∑ y, ∑ j : Fin k, s y j.castSucc * s y j.succ := by
  have h0 (p q : Fin (m + 1) × Fin (k + 1)) :
      ((boxEquiv _ _ q : Fin 2 → ℤ) = (boxEquiv _ _ p : Fin 2 → ℤ) + Pi.single 0 1) ↔
        (q.1 : ℕ) = p.1 + 1 ∧ q.2 = p.2 := by
    suffices ((q.1 : ℤ) = p.1 + 1 ∧ (q.2 : ℤ) = p.2) ↔ (q.1 : ℕ) = p.1 + 1 ∧ q.2 = p.2 by
      simpa [boxEquiv, funext_iff, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail] using this
    rw [Fin.ext_iff]; lia
  have h1 (p q : Fin (m + 1) × Fin (k + 1)) :
      ((boxEquiv _ _ q : Fin 2 → ℤ) = (boxEquiv _ _ p : Fin 2 → ℤ) + Pi.single 1 1) ↔
        (q.2 : ℕ) = p.2 + 1 ∧ q.1 = p.1 := by
    suffices ((q.1 : ℤ) = p.1 ∧ (q.2 : ℤ) = p.2 + 1) ↔ (q.2 : ℕ) = p.2 + 1 ∧ q.1 = p.1 by
      simpa [boxEquiv, funext_iff, Fin.forall_fin_two, Matrix.vecHead, Matrix.vecTail] using this
    rw [Fin.ext_iff]; lia
  rw [hamiltonian_nearestNeighbourCoupling, neg_neg, Fin.sum_univ_two]
  simp only [← (boxEquiv (m + 1) (k + 1)).sum_comp, Equiv.symm_apply_apply, h0, h1,
    Fintype.sum_prod_type, ite_and]
  refine congrArg₂ (· + ·) (congrArg (K 0 * ·) ?_) (congrArg (K 1 * ·) ?_)
  · simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm, sum_congr rfl fun j _ ↦
      sum_sum_ite_val_eq_succ fun a b ↦ s a j * s b j, sum_comm]
  · rw [sum_congr rfl fun y _ ↦ sum_congr rfl fun j _ ↦ sum_comm]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    exact sum_congr rfl fun y _ ↦ sum_sum_ite_val_eq_succ fun a b ↦ s y a * s y b

/-- Closing the rows of a box changes its energy by at most the number of rows times the
coupling. -/
private lemma abs_log_sum_exp_cylinder_sub_le (K : Fin 2 → ℝ) (m k : ℕ) :
    |log (∑ s : Fin (m + 1) → Fin (k + 1) → ℤˣ,
        (∏ y, exp (∑ j, K 1 * (s y j : ℝ) * (s y (finRotate _ j) : ℝ))) *
          ∏ y : Fin m, exp (∑ i, K 0 * (s y.castSucc i : ℝ) * (s y.succ i : ℝ))) -
      log (partitionFunction (nearestNeighbourCoupling K ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) ((![m + 1, k + 1] : Fin 2 → ℕ) i)) → _))
        rademacherMeasure).toReal - ((m + 1) * (k + 1) : ℕ) * log 2| ≤ (m + 1) * |K 1| := by
  set J := nearestNeighbourCoupling K ∘ Sym2.map
    ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) ((![m + 1, k + 1] : Fin 2 → ℕ) i)) → _) with hJ
  set e := boxEquiv (m + 1) (k + 1) with he
  set E : (Fin (m + 1) → Fin (k + 1) → ℤˣ) → ℝ := fun s ↦
    -hamiltonian J fun x ↦ ((s (e.symm x).1 (e.symm x).2 : ℤ) : ℝ) with hE
  set W : (Fin (m + 1) → Fin (k + 1) → ℤˣ) → ℝ := fun s ↦
    ∑ y, K 1 * (s y (Fin.last k) : ℝ) * (s y 0 : ℝ) with hW
  have hZ : (partitionFunction J rademacherMeasure).toReal =
      (2 ^ ((m + 1) * (k + 1)))⁻¹ * ∑ s, exp (E s) := by
    rw [toReal_partitionFunction_rademacherMeasure, ← Fintype.card_congr e,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact congrArg (((2 : ℝ) ^ ((m + 1) * (k + 1)))⁻¹ * ·) (Fintype.sum_equiv
      ((Equiv.curry _ _ _).symm.trans (e.arrowCongr (Equiv.refl _))) _ _ fun _ ↦ rfl).symm
  have hcyl (s : Fin (m + 1) → Fin (k + 1) → ℤˣ) :
      (∏ y, exp (∑ j, K 1 * (s y j : ℝ) * (s y (finRotate _ j) : ℝ))) *
        ∏ y : Fin m, exp (∑ i, K 0 * (s y.castSucc i : ℝ) * (s y.succ i : ℝ)) =
      exp (E s + W s) := by
    have hE' := hamiltonian_box K m k fun y j ↦ ((s y j : ℤ) : ℝ)
    rw [← exp_sum, ← exp_sum, ← exp_add]
    refine congrArg exp ?_
    have hrow (y : Fin (m + 1)) :
        ∑ j, K 1 * (s y j : ℝ) * (s y (finRotate _ j) : ℝ) =
          ∑ j : Fin k, K 1 * (s y j.castSucc : ℝ) * (s y j.succ : ℝ) +
            K 1 * (s y (Fin.last k) : ℝ) * (s y 0 : ℝ) :=
      sum_finRotate fun a b ↦ K 1 * (s y a : ℝ) * (s y b : ℝ)
    simp only [hE, hW, hJ, he, hE', hrow, sum_add_distrib]
    simp only [mul_sum, mul_assoc]
    ring
  have hpos : (0 : ℝ) < ∑ s, exp (E s) := sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hW' (s : Fin (m + 1) → Fin (k + 1) → ℤˣ) : |E s + W s - E s| ≤ (m + 1) * |K 1| := by
    have h1 (u : ℤˣ) : |(u : ℝ)| = 1 := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    rw [add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    simp [abs_mul, h1]
  have h := abs_log_sum_exp_sub_le_of_forall (fun _ ↦ 0) (fun s ↦ E s + W s) E hW'
  simp only [add_zero] at h
  rw [hZ, sum_congr rfl fun s _ ↦ hcyl s, log_mul (by positivity) hpos.ne', log_inv, log_pow]
  convert h using 2
  ring

/-- The pressures of the cylinder and of the free box with `m + 1` rows of `N` spins differ by at
most `|K 1| / N`. -/
private lemma abs_cylinder_sub_box_le (K : Fin 2 → ℝ) (m : ℕ) {N : ℕ} (hN : 0 < N) :
    |log (∑ s : Fin (m + 1) → Fin N → ℤˣ,
        (∏ y, exp (∑ j, K 1 * (s y j : ℝ) * (s y (finRotate _ j) : ℝ))) *
          ∏ y : Fin m, exp (∑ i, K 0 * (s y.castSucc i : ℝ) * (s y.succ i : ℝ))) / (m + 1) / N -
      log 2 -
      log (partitionFunction (nearestNeighbourCoupling K ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) ((![m + 1, N] : Fin 2 → ℕ) i)) → _))
        rademacherMeasure).toReal / ∏ i, (((![m + 1, N] : Fin 2 → ℕ) i : ℕ) : ℝ)| ≤
      |K 1| / N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have h := abs_log_sum_exp_cylinder_sub_le K m k
  set X := log (∑ s : Fin (m + 1) → Fin (k + 1) → ℤˣ,
    (∏ y, exp (∑ j, K 1 * (s y j : ℝ) * (s y (finRotate _ j) : ℝ))) *
      ∏ y : Fin m, exp (∑ i, K 0 * (s y.castSucc i : ℝ) * (s y.succ i : ℝ)))
  set Y := log (partitionFunction (nearestNeighbourCoupling K ∘ Sym2.map
    ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) ((![m + 1, k + 1] : Fin 2 → ℕ) i)) → _))
    rademacherMeasure).toReal
  have hprod : ∏ i, (((![m + 1, k + 1] : Fin 2 → ℕ) i : ℕ) : ℝ) = (m + 1) * (k + 1) := by
    simp [Fin.prod_univ_two]
  have heq : X / (m + 1) / (k + 1 : ℕ) - log 2 - Y / ((m + 1) * (k + 1)) =
      (X - Y - ((m + 1) * (k + 1) : ℕ) * log 2) / ((m + 1) * (k + 1)) := by
    push_cast
    field_simp
    ring
  rw [Nat.succ_eq_add_one, hprod, heq, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (m + 1) * (k + 1))]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  push_cast
  field_simp

/-- **Onsager's formula for free boxes.** The pressure of the two-dimensional nearest-neighbour
Ising model, with couplings of either sign, on boxes whose two side lengths tend to infinity. -/
theorem tendsto_log_partitionFunction_square_div (K : Fin 2 → ℝ) :
    Tendsto (fun n : Fin 2 → ℕ ↦
      log (partitionFunction (nearestNeighbourCoupling K ∘ Sym2.map
        ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → Fin 2 → ℤ))
        rademacherMeasure).toReal / ∏ i, (n i : ℝ)) atTop
      (𝓝 ((∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
        log (cosh (2 * K 0) * cosh (2 * K 1) - sinh (2 * K 1) * cos θ - sinh (2 * K 0) * cos φ)) /
          (8 * π ^ 2))) := by
  have hρ : ∀ᵐ x ∂rademacherMeasure, |x| ≤ (1 : ℝ) :=
    (ProbabilityTheory.HasLaw.id.ae_norm_eq_one_of_rademacherMeasure).mono fun x h ↦
      (Real.norm_eq_abs x ▸ h).le
  obtain ⟨p, hp⟩ := exists_tendsto_log_partitionFunction_nearestNeighbourCoupling_div K hρ
  have hlim := (tendsto_momentum_sum_onsager (K 1) (K 0)).sub_const (log 2)
  rw [add_sub_cancel_left, mul_comm (cosh (2 * K 1))] at hlim
  suffices h : Tendsto _ atTop (𝓝 p) by rwa [← tendsto_nhds_unique h hlim]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hp (ε / 4) (by positivity)
  have hK : ∀ᶠ q : ℕ in atTop, |K 1| / (q + q : ℕ) < ε / 4 :=
    ((tendsto_const_div_atTop_nhds_zero_nat (|K 1|)).comp
      (tendsto_id.atTop_add_atTop tendsto_id)).eventually_lt_const (by positivity)
  filter_upwards [hK, eventually_ge_atTop (max (max (n₀ 0) (n₀ 1)) 1)] with q hqK hq
  have hN : 0 < q + q := by lia
  have hcyl := ((tendsto_log_sum_exp_cylinder_div (K 1) (K 0) q).div_const
    (q + q : ℕ)).sub_const (log 2)
  have hval (f : ℕ → ℝ) :
      ((q + q : ℕ) * log (2 * cosh (K 0)) + ∑ i : Fin q, f i) / (q + q : ℕ) =
        log (2 * cosh (K 0)) + (∑ i ∈ range q, f i) / (q + q : ℕ) := by
    rw [add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hN.ne'), Fin.sum_univ_eq_sum_range]
  rw [hval fun i ↦
    let θ : ℝ := (2 * i + 1) * π / (q + q : ℕ)
    let T := (1 + tanh (K 0) ^ 2) * cosh (2 * K 1) -
      (1 - tanh (K 0) ^ 2) * sinh (2 * K 1) * cos θ
    log ((T + √(T ^ 2 - 4 * tanh (K 0) ^ 2)) / 2)] at hcyl
  refine (le_of_tendsto (hcyl.dist tendsto_const_nhds) (b := ε / 2) ?_).trans_lt (half_lt_self hε)
  filter_upwards [eventually_ge_atTop (n₀ 0)] with m hm
  have hn : n₀ ≤ ![m + 1, q + q] := by
    intro i
    fin_cases i
    · exact hm.trans (Nat.le_succ _)
    · change n₀ 1 ≤ q + q
      lia
  have h1 := abs_le.1 ((abs_cylinder_sub_box_le K m hN).trans hqK.le)
  have h2 := abs_lt.1 (Real.dist_eq _ _ ▸ hn₀ _ hn)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Onsager's formula for free boxes**, summed over the spin configurations, for couplings of
either sign. -/
theorem tendsto_log_sum_exp_square_div (K : Fin 2 → ℝ) :
    Tendsto (fun n : Fin 2 → ℕ ↦
      log (∑ s : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → ℤˣ,
        exp (-hamiltonian (nearestNeighbourCoupling K ∘ Sym2.map
          ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → Fin 2 → ℤ))
          fun x ↦ ((s x : ℤ) : ℝ))) / ∏ i, (n i : ℝ)) atTop
      (𝓝 (log 2 + (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
        log (cosh (2 * K 0) * cosh (2 * K 1) - sinh (2 * K 1) * cos θ - sinh (2 * K 0) * cos φ)) /
          (8 * π ^ 2))) := by
  rw [add_comm (log 2)]
  refine ((tendsto_log_partitionFunction_square_div K).add_const (log 2)).congr' ?_
  filter_upwards [eventually_ge_atTop fun _ ↦ 1] with n hn
  have hcard : (Fintype.card (Fintype.piFinset fun i ↦ Ico (0 : ℤ) (n i)) : ℝ) =
      ∏ i, (n i : ℝ) := by simp
  have hpos : (0 : ℝ) < ∏ i, (n i : ℝ) := prod_pos fun i _ ↦ Nat.cast_pos.2 (hn i)
  rw [toReal_partitionFunction_rademacherMeasure, log_mul (by positivity)
    (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty).ne', log_inv, log_pow, hcard]
  field_simp
  ring

/-- **Onsager's formula for equal couplings**, summed over the spin configurations of free boxes:
`log 2 + (1 / 8 π²) ∫∫ log (cosh² 2β - sinh 2β (cos k₁ + cos k₂))` over `[-π, π]²`, for `β` of
either sign. -/
theorem tendsto_log_sum_exp_square_div_isotropic (β : ℝ) :
    Tendsto (fun n : Fin 2 → ℕ ↦
      log (∑ s : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → ℤˣ,
        exp (-hamiltonian (nearestNeighbourCoupling (fun _ ↦ β) ∘ Sym2.map
          ((↑) : Fintype.piFinset (fun i ↦ Ico (0 : ℤ) (n i)) → Fin 2 → ℤ))
          fun x ↦ ((s x : ℤ) : ℝ))) / ∏ i, (n i : ℝ)) atTop
      (𝓝 (log 2 + (∫ k₁ in -π..π, ∫ k₂ in -π..π,
        log (cosh (2 * β) ^ 2 - sinh (2 * β) * (cos k₁ + cos k₂))) / (8 * π ^ 2))) := by
  have hshift (f : ℝ → ℝ) (hf : Function.Periodic f (2 * π)) :
      ∫ x in (0 : ℝ)..2 * π, f x = ∫ x in -π..π, f x := by
    have h := Function.Periodic.intervalIntegral_add_eq hf 0 (-π)
    rwa [zero_add, show -π + 2 * π = π by ring] at h
  have hint : (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
        log (cosh (2 * β) * cosh (2 * β) - sinh (2 * β) * cos θ - sinh (2 * β) * cos φ)) =
      ∫ k₁ in -π..π, ∫ k₂ in -π..π,
        log (cosh (2 * β) ^ 2 - sinh (2 * β) * (cos k₁ + cos k₂)) := by
    have h (θ φ : ℝ) : cosh (2 * β) * cosh (2 * β) - sinh (2 * β) * cos θ - sinh (2 * β) * cos φ
        = cosh (2 * β) ^ 2 - sinh (2 * β) * (cos θ + cos φ) := by ring
    simp only [h]
    rw [hshift _ fun θ ↦ by simp only [cos_add_two_pi]]
    exact intervalIntegral.integral_congr fun θ _ ↦ hshift _ fun φ ↦ by simp only [cos_add_two_pi]
  rw [← hint]
  exact tendsto_log_sum_exp_square_div fun _ ↦ β

end Ising
