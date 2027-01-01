/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Moments.SubGamma
import TauCeti.Analysis.Real.Pi.Wallis
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Bernstein.Basic

/-!
# Upper tails of the binomial law

De Moivre's identity for the truncated first moment of the binomial law bounds its upper tail by the
first term. For fair coin tosses this gives a tail with the order of the Gaussian tail, and with the
factor `1 / w` in front of the exponential function. For a general success probability the law is
sub-gamma with its variance as the variance factor.

## Main results

* `ProbabilityTheory.setIntegral_Ici_sub_binomial`: de Moivre's identity.
* `ProbabilityTheory.sub_mul_binomial_real_Ici_le`: the tail by the first term.
* `Nat.choose_two_mul_add_le_centralBinom_mul_exp`: the decay of the binomial coefficients.
* `ProbabilityTheory.binomial_half_real_le`: the tail of fair coin tosses.
* `ProbabilityTheory.hasSubgammaMGF_sub_map_cast_binomial`: Bernstein's condition.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 2.8, for sub-gamma variables.
-/

open MeasureTheory Set Real unitInterval TauCeti TauCeti.Probability
open scoped NNReal

public section

namespace ProbabilityTheory

/-- **De Moivre's identity** for the truncated first moment of the binomial law:
`∑_{k ≥ j} (k - n p) P (k) = j (1 - p) P (j)`. -/
theorem setIntegral_Ici_sub_binomial (n j : ℕ) (p : I) :
    ∫ k in Ici j, ((k : ℝ) - n * p) ∂Bin(n, p) = j * (1 - p) * Bin(n, p).real {j} := by
  set f : ℕ → ℝ := fun k ↦ k * (1 - p) * (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) with hf
  have hstep (k : ℕ) (hk : k ≤ n) :
      (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) * (k - n * p) = f k - f (k + 1) := by
    rcases hk.eq_or_lt with rfl | hk
    · simp only [hf, Nat.choose_self, Nat.choose_succ_self, Nat.sub_self]
      push_cast
      ring
    · have h1 : ((n.choose (k + 1) : ℕ) : ℝ) * (k + 1) = n.choose k * (n - k) := by
        have h := Nat.choose_succ_right_eq n k
        rw [← Nat.cast_sub hk.le]
        exact_mod_cast h
      have h2 : n - k = n - (k + 1) + 1 := by omega
      simp only [hf]
      rw [h2, pow_succ, pow_succ]
      push_cast
      linear_combination ((1 - p : ℝ) * p ^ k * p * (1 - p) ^ (n - (k + 1))) * h1
  rw [← integral_indicator measurableSet_Ici, integral_binomial, binomial_real_singleton]
  have hsum : ∑ k ∈ Finset.Iic n, (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) •
      (Ici j).indicator (fun k : ℕ ↦ (k : ℝ) - n * p) k =
      ∑ k ∈ Finset.Ico j (n + 1), (f k - f (k + 1)) := by
    have hI : Finset.Ico j (n + 1) = (Finset.Iic n).filter (j ≤ ·) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Iic]
      omega
    rw [hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [indicator_apply, smul_eq_mul]
    simp only [mem_Ici, mul_ite, mul_zero]
    exact if_congr Iff.rfl (hstep k (Finset.mem_Iic.1 hk)) rfl
  rw [hsum]
  have h0 : f (n + 1) = 0 := by simp [hf]
  rcases le_or_gt j (n + 1) with h | h
  · rw [← neg_inj, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
    rw [Finset.sum_Ico_sub f h, h0, zero_sub]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **The upper tail of the binomial law by its first term**: above the mean,
`P (k ≥ j) ≤ j (1 - p) P (j) / (j - n p)`. The product form holds for all `j`. -/
theorem sub_mul_binomial_real_Ici_le (n j : ℕ) (p : I) :
    ((j : ℝ) - n * p) * Bin(n, p).real (Ici j) ≤ j * (1 - p) * Bin(n, p).real {j} := by
  rw [← setIntegral_Ici_sub_binomial, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn ?_ measurableSet_Ici fun k hk ↦
    sub_le_sub_right (Nat.cast_le.2 hk) _
  exact (integrable_binomial _).integrableOn

/-- **The decay of the binomial coefficients** from the middle one:
`C(2 m, m + y) ≤ C(2 m, m) exp (-y ^ 2 / (m + y))`. -/
theorem _root_.Nat.choose_two_mul_add_le_centralBinom_mul_exp (m y : ℕ) :
    ((2 * m).choose (m + y) : ℝ) ≤ m.centralBinom * exp (-((y : ℝ) ^ 2 / (m + y))) := by
  induction y with
  | zero => simp [Nat.centralBinom_eq_two_mul_choose]
  | succ y ih =>
    have h1 : ((2 * m).choose (m + y + 1) : ℝ) * (m + y + 1) =
        (2 * m).choose (m + y) * (m - y) := by
      rcases le_or_gt y m with h | h
      · have h := Nat.choose_succ_right_eq (2 * m) (m + y)
        have h2 : ((2 * m - (m + y) : ℕ) : ℝ) = m - y := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [← h2]
        exact_mod_cast h
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
        simp
    have hpos : (0 : ℝ) < m + y + 1 := by positivity
    have h3 : ((m : ℝ) - y) / (m + y + 1) ≤ exp (-((2 * y + 1) / (m + y + 1))) := by
      refine le_trans (le_of_eq ?_) (add_one_le_exp _)
      field_simp
      ring
    have h4 : (y : ℝ) ^ 2 / (m + y + 1) ≤ (y : ℝ) ^ 2 / (m + y) := by
      rcases y.eq_zero_or_pos with rfl | hy
      · simp
      · have : (0 : ℝ) < y := Nat.cast_pos.2 hy
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc ((2 * m).choose (m + (y + 1)) : ℝ)
        = (2 * m).choose (m + y) * (((m : ℝ) - y) / (m + y + 1)) := by
          rw [← mul_div_assoc, ← h1, ← add_assoc, mul_div_cancel_right₀ _ hpos.ne']
      _ ≤ (2 * m).choose (m + y) * exp (-((2 * y + 1) / (m + y + 1))) := by gcongr
      _ ≤ m.centralBinom * exp (-((y : ℝ) ^ 2 / (m + y))) *
          exp (-((2 * y + 1) / (m + y + 1))) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        gcongr
        push_cast
        have : ((y : ℝ) + 1) ^ 2 / (m + (y + 1)) =
            (y : ℝ) ^ 2 / (m + y + 1) + (2 * y + 1) / (m + y + 1) := by
          rw [← add_div, ← add_assoc]
          ring
        linarith

/-- The upper tail of `2 m` fair coin tosses, in a product form:
`P (k ≥ m + y) ≤ (m + y) / (2 y √(π m)) exp (-y ^ 2 / (m + y))`. -/
theorem mul_binomial_half_real_Ici_le (m y : ℕ) :
    y * √(π * m) * Bin(2 * m, half).real (Ici (m + y)) ≤
      (m + y) / 2 * exp (-((y : ℝ) ^ 2 / (m + y))) := by
  have h1 := sub_mul_binomial_real_Ici_le (2 * m) (m + y) half
  have h2 := Nat.choose_two_mul_add_le_centralBinom_mul_exp m y
  have h3 := Nat.centralBinom_mul_sqrt_pi_mul_le_four_pow m
  have h4 : Bin(2 * m, half).real {m + y} = (2 * m).choose (m + y) / 4 ^ m := by
    rw [binomial_half_real_singleton, pow_mul]
    norm_num
  rw [h4, coe_half] at h1
  push_cast at h1
  have h5 : (2 * m).choose (m + y) / 4 ^ m * √(π * m) ≤ exp (-((y : ℝ) ^ 2 / (m + y))) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ m.centralBinom * exp (-((y : ℝ) ^ 2 / (m + y))) * √(π * m) := by gcongr
      _ = m.centralBinom * √(π * m) * exp (-((y : ℝ) ^ 2 / (m + y))) := by ring
      _ ≤ _ := by rw [mul_comm (exp _)]; gcongr
  calc _ = √(π * m) * ((m + y - 2 * m * (1 / 2)) * Bin(2 * m, half).real (Ici (m + y))) := by ring
    _ ≤ √(π * m) * ((m + y) * (1 - 1 / 2) * ((2 * m).choose (m + y) / 4 ^ m)) := by gcongr
    _ = (m + y) / 2 * ((2 * m).choose (m + y) / 4 ^ m * √(π * m)) := by ring
    _ ≤ _ := by gcongr

/-- **Bernstein's condition for the binomial law**: after centring it is sub-gamma with its variance
`n p (1 - p)` as the variance factor and the scale `1 / 3`. -/
theorem hasSubgammaMGF_sub_map_cast_binomial (n : ℕ) (p : I) :
    TauCeti.HasSubgammaMGF (fun x : ℝ ↦ x - n * p)
      (n * (unitInterval.toNNReal p * unitInterval.toNNReal (σ p))) 3⁻¹ Bin(ℝ, n, p) := by
  have hmgf (n : ℕ) (t : ℝ) : mgf (fun x : ℝ ↦ x - n * p) Bin(ℝ, n, p) t =
      (exp (-(t * p)) * (1 - p + p * exp t)) ^ n := by
    have h := mgf_id_map_cast_binomial n p t
    have h' : (fun x : ℝ ↦ x - n * p) = fun x ↦ id x + -((n : ℝ) * p) := rfl
    rw [h', mgf_add_const, h]
    rw [mul_pow, ← exp_natCast_mul, mul_comm]
    congr 2
    ring
  refine ⟨fun t _ _ ↦ integrable_map_cast_binomial _, fun t ht hct ↦ ?_⟩
  have hct' : t * 1 < 3 := by
    push_cast at hct
    linarith
  have h1 : exp (-(t * p)) * (1 - p + p * exp t) ≤
      exp (p * (1 - p) * t ^ 2 / (2 * (1 - t * 1 / 3))) := by
    have hm : ∫ x : ℝ, x ∂Bin(ℝ, 1, p) = p := by
      simpa using integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, 1, p)))
    have hv : ∫ x : ℝ, (x - (1 : ℕ) * p) ^ 2 ∂Bin(ℝ, 1, p) = p * (1 - p) := by
      have h := variance_id_map_cast_binomial 1 p
      rw [variance_eq_integral aemeasurable_id] at h
      simpa only [id_eq, hm, Nat.cast_one, one_mul, mul_one] using h
    have h := MemLp.mgf_le_exp_of_ae_le (X := fun x : ℝ ↦ x - (1 : ℕ) * p) (μ := Bin(ℝ, 1, p))
      (b := 1) (t := t) ((memLp_two_iff_integrable_sq (by fun_prop)).2
        (integrable_map_cast_binomial _)) ?_ ?_ ht hct'
    · rwa [hv, hmgf, pow_one] at h
    · rw [integral_sub (integrable_map_cast_binomial _) (integrable_const _), hm]
      simp
    · refine (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).2 ?_
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(1, p)))] with k hk
      have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      have := p.property.1
      push_cast
      linarith
  rw [hmgf]
  refine (pow_le_pow_left₀ ?_ h1 n).trans_eq ?_
  · have := p.property.1
    have := sub_nonneg.2 p.property.2
    positivity
  · rw [← exp_natCast_mul]
    congr 1
    push_cast
    rw [unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, coe_symm_eq]
    ring

/-- **The upper tail of `2 m` fair coin tosses** at a real distance `w > 0` from the mean. It has
the order of the Gaussian tail, with the factor `1 / w`, which the exponential moment bounds miss.
-/
theorem binomial_half_real_le (m : ℕ) {w : ℝ} (hw : 0 < w) :
    Bin(2 * m, half).real {k | m + w ≤ k} ≤
      (1 + m / w) / (2 * √(π * m)) * exp (-(w ^ 2 / (m + w))) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have : {k : ℕ | ((0 : ℕ) : ℝ) + w ≤ k} ⊆ {0}ᶜ := fun k hk h ↦ by
      rw [mem_singleton_iff.1 h] at hk
      simp only [mem_ofPred_eq, Nat.cast_zero, zero_add] at hk
      linarith
    have h0 : Bin(2 * 0, half).real {k : ℕ | ((0 : ℕ) : ℝ) + w ≤ k} ≤ 0 := by
      refine (measureReal_mono this).trans_eq ?_
      simp [binomial_zero]
    exact h0.trans (by positivity)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set y := ⌈w⌉₊ with hy
  have hwy : w ≤ y := Nat.le_ceil w
  have hy0 : (0 : ℝ) < y := hw.trans_le hwy
  have hsub : {k : ℕ | m + w ≤ k} ⊆ Ici (m + y) := fun k hk ↦ by
    have h1 : (m : ℝ) ≤ k := by linarith [mem_ofPred_eq ▸ hk]
    have h2 : w ≤ ((k - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.cast_le.1 h1)]
      linarith [mem_ofPred_eq ▸ hk]
    have h3 := Nat.ceil_le.2 h2
    have h4 := Nat.cast_le.1 h1
    exact mem_Ici.2 (by omega)
  have h := mul_binomial_half_real_Ici_le m y
  have hexp : w ^ 2 / (m + w) ≤ (y : ℝ) ^ 2 / (m + y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hw.le hy0.le) (sub_nonneg.2 hwy),
      mul_nonneg hm'.le (mul_nonneg (sub_nonneg.2 hwy) (add_pos hw hy0).le)]
  calc _ ≤ Bin(2 * m, half).real (Ici (m + y)) := measureReal_mono hsub
    _ ≤ (m + y) / 2 * exp (-((y : ℝ) ^ 2 / (m + y))) / (y * √(π * m)) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h
    _ = (1 + m / y) / (2 * √(π * m)) * exp (-((y : ℝ) ^ 2 / (m + y))) := by
      field_simp
      ring
    _ ≤ _ := by gcongr

end ProbabilityTheory
