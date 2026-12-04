/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GroupedBounds

/-!
# The pressure of the Curie--Weiss model

For all real `β` and `h` (Talagrand, Section 4.1, (4.7), (4.12)):
`N⁻¹ log Z_N(β, h) → max_{t ∈ [-1, 1]} (β t² / 2 + h t + binEntropy ((1 + t) / 2))`, the maximum
being `log 2 + max F` in the notation of the book.
-/

@[expose] public section

open Filter Topology Set

namespace SpinGlasses

/-- The exponent of the `j`-th term of the grouped partition function, plus the entropy of the
count, is `N φ (t_j)` for `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` (that is `log 2` plus
the objective `F_{β,h}` of the book) and the grid point `t_j = (2 j - N) / N`. -/
theorem sum_exp_sq_add_exponent_eq (β h : ℝ) {N j : ℕ} (hN : 0 < N) :
    β / (2 * N) * (2 * (j : ℝ) - N) ^ 2 + h * (2 * (j : ℝ) - N) +
        N * Real.binEntropy (j / N) =
      N * (β * ((2 * (j : ℝ) - N) / N) ^ 2 / 2 + h * ((2 * (j : ℝ) - N) / N) +
        Real.binEntropy ((1 + (2 * (j : ℝ) - N) / N) / 2)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : (1 + (2 * (j : ℝ) - N) / N) / 2 = j / N := by field_simp; ring
  rw [h1]
  field_simp

/-- **Pressure of the Curie--Weiss model** (Talagrand, Section 4.1, (4.7), (4.12)): for all real
`β` and `h`, if `t₀ ∈ [-1, 1]` maximizes `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` on
`[-1, 1]`, then `N⁻¹ log Z_N → φ t₀`, where `Z_N` is the partition function of `N` spins. -/
theorem tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn (β h : ℝ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t₀) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      atTop (𝓝 (β * t₀ ^ 2 / 2 + h * t₀ + Real.binEntropy ((1 + t₀) / 2))) := by
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) with hφ
  have hcont : Continuous φ := by
    have := Real.binEntropy_continuous
    fun_prop
  have hgrid : ∀ N j : ℕ, 0 < N → j ≤ N → (2 * (j : ℝ) - N) / N ∈ Icc (-1 : ℝ) 1 := by
    intro N j hN hj
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hjr : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨by rw [le_div_iff₀ hNr]; linarith, by rw [div_le_one hNr]; linarith⟩
  refine tendsto_inv_mul_log_of_le_of_le_sqrt_mul (L := Real.exp 2 / (2 * √(2 * Real.pi))) ht₀
    hcont.continuousWithinAt (by positivity) (fun N hN => ?_) (fun N j hN hj => ?_)
  · have := sum_exp_sq_add_le_card_add_one_mul_exp (ι := Fin N) (c := β / (2 * N)) (h := h)
      (b := N * φ t₀) (fun j hj => by
        simp only [Fintype.card_fin] at hj ⊢
        rw [sum_exp_sq_add_exponent_eq β h hN]
        exact mul_le_mul_of_nonneg_left (hmax (hgrid N j hN hj)) (Nat.cast_nonneg N))
    simpa only [Fintype.card_fin] using this
  · have := exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add (ι := Fin N)
      (c := β / (2 * N)) (h := h) (j := j) (by simpa using hN) (by simpa using hj)
    simp only [Fintype.card_fin] at this
    rw [sum_exp_sq_add_exponent_eq β h hN] at this
    exact this

/-- **Pressure of the Curie--Weiss model, as a supremum**: for all real `β` and `h`,
`N⁻¹ log Z_N → sup_{t ∈ [-1, 1]} (β t² / 2 + h t + binEntropy ((1 + t) / 2))`. -/
theorem tendsto_inv_mul_log_sum_exp_sq_add (β h : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      atTop (𝓝 (sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1))) := by
  have hcont : Continuous fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) := by
    have := Real.binEntropy_continuous
    fun_prop
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hcont.continuousOn
  have hsup : sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
      Icc (-1 : ℝ) 1) = β * t₀ ^ 2 / 2 + h * t₀ + Real.binEntropy ((1 + t₀) / 2) :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, by
      rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩
  rw [hsup]
  exact tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn β h ht₀ hmax

end SpinGlasses
