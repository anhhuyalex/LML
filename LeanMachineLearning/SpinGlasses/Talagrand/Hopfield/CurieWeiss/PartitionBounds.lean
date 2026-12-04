/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogCoshQuadratic
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GaussianIntegral

/-!
# Lemma 4.1.2: the one-pattern partition function

For `β > 0`, `h ≥ 0` and a positive root `m` of `m = tanh (β m + h)`, the Curie--Weiss partition
function `Z_N = ∑_σ exp (β / (2 N) (∑ σ i)² + h ∑ σ i)` satisfies
`|log Z_N - N (log 2 + b*)| ≤ K` with `K` independent of `N`, where
`b* = log cosh (β m + h) - β m² / 2` (Talagrand, Section 4.1, Lemma 4.1.2 and (4.27)).

* `sum_exp_sq_add_eq_sqrt_mul_integral_exp`: the Lebesgue form (4.29) of `Z_N`.
* `abs_log_sum_exp_sq_add_sub_le`: Lemma 4.1.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u

/-- **Lebesgue form (4.29) of the one-pattern partition function.** For `β > 0` and a finite
nonempty spin index type with `N` elements,
`Z_N = 2^N √(N β / (2π)) ∫ exp (N (log cosh (β z + h) - β z² / 2)) dz`. -/
theorem sum_exp_sq_add_eq_sqrt_mul_integral_exp {ι : Type u} [Fintype ι] [DecidableEq ι]
    (hN : 0 < Fintype.card ι) {β : ℝ} (hβ : 0 < β) (h : ℝ) :
    ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ)) =
      2 ^ Fintype.card ι * (√(Fintype.card ι * β / (2 * Real.pi)) *
        ∫ z : ℝ, Real.exp (Fintype.card ι *
          (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2))) := by
  set N : ℕ := Fintype.card ι with hNdef
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hc : 0 ≤ β / N := by positivity
  have e1 : ∀ σ : ι → ℤˣ, β / (2 * (N : ℝ)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      h * ∑ i, ((σ i : ℤ) : ℝ) = β / N / 2 * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      h * ∑ i, ((σ i : ℤ) : ℝ) := fun σ => by ring_nf
  simp_rw [e1]
  rw [sum_exp_sq_add_eq_card_pow_mul_integral_cosh_pow hc,
    integral_gaussianReal_eq_sqrt_mul_integral (a := N * β) (by positivity)]
  rw [smul_eq_mul]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  have h1 : √(β / N) * √(N * β) = β := by
    rw [← Real.sqrt_mul hc]
    have : β / N * (N * β) = β ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hβ.le]
  rw [← mul_assoc, h1, ← hNdef, ← Real.exp_log (Real.cosh_pos (β * z + h)), ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_log (Real.cosh_pos (β * z + h))]
  congr 1
  ring

/-- **Lemma 4.1.2, in terms of the quadratic bound** (Talagrand, Section 4.1): let `β > 0` and let
`m` be a root of `m = tanh (β m + h)` with `Φ z - Φ m ≤ -c (z ∓ m)²` for all `z`, where
`Φ z = log cosh (β z + h) - β z² / 2`. Then `|log Z_N - N (log 2 + Φ m)| ≤ K` with `K`
independent of the number `N ≥ 1` of spins, for the partition function `Z_N` of the Curie--Weiss
energy. -/
theorem abs_log_sum_exp_sq_add_sub_le_of_quadratic_bound {β h m : ℝ} (hβ : 0 < β)
    (hroot : Real.tanh (β * m + h) = m)
    (hq : ∃ c > 0, ∀ z : ℝ,
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -c * (z - m) ^ 2 ∨
      Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 -
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) ≤ -c * (z + m) ^ 2) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], 0 < Fintype.card ι →
      |Real.log (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
          (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) -
        Fintype.card ι * (Real.log 2 +
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))| ≤ K := by
  obtain ⟨U, hU⟩ := Real.exists_forall_one_le_and_le_sqrt_mul_integral_exp_mul hβ hroot hq
  refine ⟨Real.log U, fun ι _ _ hN => ?_⟩
  set N : ℕ := Fintype.card ι with hNdef
  set b : ℝ := Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2 with hb
  obtain ⟨hA1, hAU⟩ := hU N hN
  set A : ℝ := √(N * β / (2 * Real.pi)) * ∫ z : ℝ, Real.exp (N *
    (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 - b)) with hA
  have hApos : 0 < A := lt_of_lt_of_le one_pos hA1
  have hZ : ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
      (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ)) = 2 ^ N * (Real.exp (N * b) * A) := by
    rw [sum_exp_sq_add_eq_sqrt_mul_integral_exp hN hβ h, hA]
    have hint : ∫ z : ℝ, Real.exp (N * (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2)) =
        Real.exp (N * b) * ∫ z : ℝ, Real.exp (N *
          (Real.log (Real.cosh (β * z + h)) - β * z ^ 2 / 2 - b)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hint]
    ring
  rw [hZ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    hApos.ne', Real.log_exp, Real.log_pow]
  have hU1 : 1 ≤ U := hA1.trans hAU
  have h1 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have h2 : Real.log A ≤ Real.log U := Real.log_le_log hApos hAU
  rw [show (N : ℝ) * Real.log 2 + (N * b + Real.log A) - N * (Real.log 2 + b) = Real.log A by ring,
    abs_of_nonneg h1]
  exact h2

/-- **Lemma 4.1.2** (Talagrand, Section 4.1) for `β > 0`, `h ≥ 0` and a positive root `m` of
`m = tanh (β m + h)`: `|log Z_N - N (b* + log 2)| ≤ K` with `K` independent of `N`, where
`b* = log cosh (β m + h) - β m² / 2` (4.27). -/
theorem abs_log_sum_exp_sq_add_sub_le {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], 0 < Fintype.card ι →
      |Real.log (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
          (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) -
        Fintype.card ι * (Real.log 2 +
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))| ≤ K :=
  abs_log_sum_exp_sq_add_sub_le_of_quadratic_bound hβ hroot
    (Real.exists_pos_forall_log_cosh_sub_sq_le hβ hh hm hroot)

/-- **The pressure limit (4.7) from Lemma 4.1.2** for `β > 0`, `h ≥ 0` and a positive root `m` of
`m = tanh (β m + h)`: `N⁻¹ log Z_N → log 2 + b*`, where `b* = log cosh (β m + h) - β m² / 2` and
`Z_N` is the Curie--Weiss partition function of `N` spins. -/
theorem tendsto_inv_mul_log_sum_exp_sq_add_of_root {β h m : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      Filter.atTop (nhds (Real.log 2 +
        (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) := by
  obtain ⟨K, hK⟩ := abs_log_sum_exp_sq_add_sub_le hβ hh hm hroot
  set c : ℝ := Real.log 2 + (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2) with hc
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => dist_nonneg)
    ((Filter.eventually_gt_atTop 0).mono fun N hN => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat K)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 := hK (Fin N) (by simpa using hN)
  rw [Fintype.card_fin] at h1
  rw [Real.dist_eq, show (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
      Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) - c =
      (Real.log (∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) - N * c) / N by field_simp, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right h1 hNr.le

/-- **Lemma 4.1.2 for `0 < β < 1`** (the remark after Lemma 4.1.2 in the book; also the
exercise for subcritical inverse temperature): for every `h` and every root `m` of
`m = tanh (β m + h)`, `|log Z_N - N (log 2 + b*)| ≤ K` with `K` independent of `N`. -/
theorem abs_log_sum_exp_sq_add_sub_le_of_lt_one {β h m : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hroot : Real.tanh (β * m + h) = m) :
    ∃ K : ℝ, ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], 0 < Fintype.card ι →
      |Real.log (∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) *
          (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) -
        Fintype.card ι * (Real.log 2 +
          (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))| ≤ K :=
  abs_log_sum_exp_sq_add_sub_le_of_quadratic_bound hβ hroot
    ⟨β * (1 - β) / 2, by nlinarith, fun z => Or.inl
      (by simpa using Real.log_cosh_sub_sq_sub_le_of_root hβ hroot z)⟩

/-- **Lemma 4.1.2 at `β = 0`**: the partition function of independent spins in a field `h` is
`2^N cosh h ^ N`, so `log Z_N = N (log 2 + log cosh h)` exactly. -/
theorem log_sum_exp_sq_add_zero_eq {ι : Type u} [Fintype ι] [DecidableEq ι] (h : ℝ) :
    Real.log (∑ σ : ι → ℤˣ, Real.exp ((0 : ℝ) / (2 * Fintype.card ι) *
        (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))) =
      Fintype.card ι * (Real.log 2 + Real.log (Real.cosh h)) := by
  have := sum_exp_sq_add_eq_card_pow_mul_integral_cosh_pow (ι := ι) (c := 0) (h := h) le_rfl
  simp only [zero_div, zero_mul, zero_add, Real.sqrt_zero] at this ⊢
  rw [this]
  simp only [integral_const, probReal_univ, one_smul]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  ring

end SpinGlasses
