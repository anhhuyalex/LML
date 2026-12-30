/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The weight of an Ising spin with given neighbours

An Ising spin `s = ±1` in a field `h`, coupled with strength `J i` to neighbours of magnetizations
`y i`, has the weight `exp (s h) ∏ i, (cosh (J i) + s y i sinh (J i))`.

* `Real.exists_pos_forall_exp_mul_prod_cosh_add_mul_sinh`: the neighbours act as the field
  `∑ i, artanh (tanh (J i) * y i)`;
* `Real.log_sum_units_exp_mul_prod_succAbove`: removing a neighbour from the partition function;
* `Real.abs_log_sum_units_exp_mul_prod_le`: a bound for the logarithm of the partition function;
* `Real.tendsto_nat_mul_log_cosh_add_mul_sinh`: many weak links amount to a field.
-/

@[expose] public section

open Set Finset

namespace Real

/-- `n log (cosh (β / n) + a sinh (β / n)) → β a`: `n` weak links of coupling `β / n` to spins of
magnetization `a` amount to the field `β a`. -/
theorem tendsto_nat_mul_log_cosh_add_mul_sinh (β a : ℝ) :
    Filter.Tendsto (fun n : ℕ => n * log (cosh (β / n) + a * sinh (β / n))) Filter.atTop
      (nhds (β * a)) := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
  have hd : HasDerivAt (fun x => log (cosh (β * x) + a * sinh (β * x))) (β * a) 0 := by
    have h := (hlin.cosh.add (hlin.sinh.const_mul a)).log (by simp)
    exact h.congr_deriv (by simp [mul_comm])
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop,
      (Filter.eventually_ne_atTop 0).mono fun n hn => inv_ne_zero (Nat.cast_ne_zero.2 hn)⟩
  refine (hd.tendsto_slope_zero.comp h0).congr fun n => ?_
  simp [div_eq_mul_inv]

/-- **The neighbours of an Ising spin act as a field.** In a field `h` and with neighbours of
couplings `J i` and magnetizations `y i`, the weights of the two values `s = ±1` of the spin are
proportional to those of a spin in the field `h + ∑ i, artanh (tanh (J i) * y i)`. -/
theorem exists_pos_forall_exp_mul_prod_cosh_add_mul_sinh {ι : Type*} [Fintype ι] (h : ℝ)
    (J : ι → ℝ) {y : ι → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    ∃ R, 0 < R ∧ ∀ s : ℤˣ, exp ((s : ℝ) * h) * ∏ i, (cosh (J i) + (s : ℝ) * y i * sinh (J i)) =
      R * exp ((s : ℝ) * (h + ∑ i, artanh (tanh (J i) * y i))) := by
  have hsgn (s : ℤˣ) : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  refine ⟨∏ i, exp (log (cosh (J i)) + log (1 - (tanh (J i) * y i) ^ 2) / 2),
    prod_pos fun i _ => exp_pos _, fun s => ?_⟩
  have hfac (i : ι) : cosh (J i) + (s : ℝ) * y i * sinh (J i) =
      exp (log (cosh (J i)) + log (1 - (tanh (J i) * y i) ^ 2) / 2) *
        exp ((s : ℝ) * artanh (tanh (J i) * y i)) := by
    have hu : |tanh (J i) * y i| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hy i)).trans_lt (abs_tanh_lt_one _)
    have hsu : (s : ℝ) * (tanh (J i) * y i) ∈ Ioo (-1 : ℝ) 1 := by
      rcases hsgn s with hs | hs <;> rw [hs] <;> constructor <;> linarith [abs_lt.1 hu]
    have hsq : ((s : ℝ) * (tanh (J i) * y i)) ^ 2 = (tanh (J i) * y i) ^ 2 := by
      rcases hsgn s with hs | hs <;> rw [hs] <;> ring
    have hodd : artanh ((s : ℝ) * (tanh (J i) * y i)) = (s : ℝ) * artanh (tanh (J i) * y i) := by
      rcases hsgn s with hs | hs <;> simp [hs, artanh_neg_eq_neg_artanh]
    have hlog := log_one_add_eq_log_one_sub_sq_div_two_add_artanh hsu
    rw [hsq, hodd] at hlog
    calc _ = cosh (J i) * (1 + (s : ℝ) * (tanh (J i) * y i)) := by rw [cosh_add_mul_sinh]; ring
      _ = exp (log (cosh (J i)) + log (1 + (s : ℝ) * (tanh (J i) * y i))) := by
          rw [exp_add, exp_log (cosh_pos _), exp_log (by linarith [hsu.1])]
      _ = _ := by rw [hlog, ← exp_add, add_assoc]
  simp only [hfac, prod_mul_distrib, ← exp_sum, ← mul_sum, mul_add, exp_add]
  ring

/-- **Adding a neighbour to an Ising spin** of effective field `θ` multiplies its partition
function by that of a link between the new neighbour and a spin of magnetization `tanh θ`. -/
theorem sum_units_exp_mul_cosh_add_mul_sinh (θ J x : ℝ) :
    ∑ s : ℤˣ, exp ((s : ℝ) * θ) * (cosh J + (s : ℝ) * x * sinh J) =
      (∑ s : ℤˣ, exp ((s : ℝ) * θ)) * (cosh J + x * tanh θ * sinh J) := by
  have hc := (cosh_pos θ).ne'
  rw [Real.sum_units_int_exp_mul, sum_units_int, tanh_eq_sinh_div_cosh]
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  rw [← cosh_add_sinh θ, ← cosh_sub_sinh θ]
  field_simp
  ring

/-- **Peeling a site**: the logarithm of the partition function of an Ising spin with `n + 1`
neighbours is that of the spin without the neighbour `i` plus that of a link between the
neighbour `i` and a spin of the magnetization produced by the other neighbours. -/
theorem log_sum_units_exp_mul_prod_succAbove {n : ℕ} (h J : ℝ) {y : Fin (n + 1) → ℝ}
    (hy : ∀ j, |y j| ≤ 1) (i : Fin (n + 1)) :
    log (∑ s : ℤˣ, exp ((s : ℝ) * h) * ∏ j, (cosh J + (s : ℝ) * y j * sinh J)) =
      log (∑ s : ℤˣ, exp ((s : ℝ) * h) *
        ∏ j, (cosh J + (s : ℝ) * y (i.succAbove j) * sinh J)) +
      log (cosh J + y i * tanh (h + ∑ j, artanh (tanh J * y (i.succAbove j))) * sinh J) := by
  obtain ⟨R, hR0, hR⟩ := exists_pos_forall_exp_mul_prod_cosh_add_mul_sinh h (fun _ => J)
    (y := fun j => y (i.succAbove j)) fun j => hy _
  set θ := h + ∑ j, artanh (tanh J * y (i.succAbove j)) with hθ
  have hlink : 0 < cosh J + y i * tanh θ * sinh J := cosh_add_mul_sinh_pos (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_lt_one θ).le).trans (hy i)) J
  have hZ : (0 : ℝ) < ∑ s : ℤˣ, exp ((s : ℝ) * θ) :=
    sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have hsplit (s : ℤˣ) : exp ((s : ℝ) * h) * ∏ j, (cosh J + (s : ℝ) * y j * sinh J) =
      R * (exp ((s : ℝ) * θ) * (cosh J + (s : ℝ) * y i * sinh J)) := by
    rw [Fin.prod_univ_succAbove _ i, mul_left_comm, hR]
    ring
  simp only [hsplit, hR, ← mul_sum]
  rw [sum_units_exp_mul_cosh_add_mul_sinh, ← mul_assoc, log_mul (mul_pos hR0 hZ).ne' hlink.ne']

/-- The logarithm of the partition function of an Ising spin in a field `h`, with neighbours of
coupling `J` and arbitrary magnetizations, is at most `log 2 + |h| + |J| n` in absolute value,
where `n` is the number of neighbours. -/
theorem abs_log_sum_units_exp_mul_prod_le {ι : Type*} [Fintype ι] (h J : ℝ) {y : ι → ℝ}
    (hy : ∀ i, |y i| ≤ 1) :
    |log (∑ s : ℤˣ, exp ((s : ℝ) * h) * ∏ i, (cosh J + (s : ℝ) * y i * sinh J))| ≤
      log 2 + |h| + |J| * Fintype.card ι := by
  have hsgn (s : ℤˣ) : |(s : ℝ)| = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hsy (s : ℤˣ) i : |(s : ℝ) * y i| ≤ 1 := by
    rw [abs_mul, hsgn, one_mul]
    exact hy i
  have hpos (s : ℤˣ) i : 0 < cosh J + (s : ℝ) * y i * sinh J := cosh_add_mul_sinh_pos (hsy s i) J
  have hcard : Fintype.card ℤˣ = 2 := rfl
  have hb := abs_log_sum_exp_mul_le_of_forall (u := fun s : ℤˣ => (s : ℝ) * h) (M := |h|)
    (p := fun s => ∏ i, (cosh J + (s : ℝ) * y i * sinh J)) (b := |J| * Fintype.card ι)
    (fun s => by rw [abs_mul, hsgn, one_mul]) (fun s => prod_pos fun i _ => hpos s i) fun s => by
      rw [log_prod fun i _ => (hpos s i).ne', mul_comm]
      exact Finset.abs_sum_le_card_mul_of_abs_le _ fun i => abs_log_cosh_add_mul_sinh_le (hsy s i) J
  rwa [hcard, Nat.cast_ofNat] at hb

end Real
