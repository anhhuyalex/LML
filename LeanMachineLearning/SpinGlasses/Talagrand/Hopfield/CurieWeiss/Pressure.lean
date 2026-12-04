/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumLimit
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GroupedBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Maximizers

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

/-- Every point of `[-1, 1]` is a limit of the grid points `(2 j - N) / N`, `j ≤ N`. -/
theorem exists_tendsto_grid_point {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1) :
    ∃ j : ℕ → ℕ, (∀ N, j N ≤ N) ∧
      Tendsto (fun N : ℕ => (2 * ((j N : ℕ) : ℝ) - N) / N) atTop (𝓝[Icc (-1 : ℝ) 1] t₀) := by
  let j : ℕ → ℕ := fun N => ⌊(N : ℝ) * (1 + t₀) / 2⌋₊
  have hj_le : ∀ N : ℕ, j N ≤ N := fun N => Nat.floor_le_of_le (by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [ht₀.2])
  have hj_lo : ∀ N : ℕ, ((j N : ℕ) : ℝ) ≤ (N : ℝ) * (1 + t₀) / 2 := fun N =>
    Nat.floor_le (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith [ht₀.1])
  have hj_hi : ∀ N : ℕ, (N : ℝ) * (1 + t₀) / 2 < (j N : ℕ) + 1 := fun N => Nat.lt_floor_add_one _
  set s : ℕ → ℝ := fun N => (2 * ((j N : ℕ) : ℝ) - N) / N with hs
  have hs_mem : ∀ N : ℕ, 0 < N → s N ∈ Icc (-1 : ℝ) 1 := fun N hN => by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h0 : (0 : ℝ) ≤ ((j N : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((j N : ℕ) : ℝ) ≤ N := by exact_mod_cast hj_le N
    refine ⟨?_, ?_⟩
    · rw [hs, le_div_iff₀ hNr]; linarith
    · rw [hs, div_le_one hNr]; linarith
  have hs_close : ∀ N : ℕ, 0 < N → |s N - t₀| ≤ 2 / N := fun N hN => by
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h1 := hj_lo N
    have h2 := hj_hi N
    have hsN : s N - t₀ = (2 * ((j N : ℕ) : ℝ) - N * (1 + t₀)) / N := by
      rw [hs]; field_simp; ring
    rw [hsN, abs_div, abs_of_pos hNr, div_le_div_iff_of_pos_right hNr, abs_le]
    constructor <;> linarith
  refine ⟨j, hj_le, tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_gt_atTop 0).mono fun N hN =>
    hs_mem N hN⟩⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => dist_nonneg)
    ((eventually_gt_atTop 0).mono fun N hN => ?_) (tendsto_const_div_atTop_nhds_zero_nat 2)
  rw [Real.dist_eq]; exact hs_close N hN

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
  have hcont : Continuous φ := continuous_sq_add_binEntropy β h
  have hgrid : ∀ N j : ℕ, 0 < N → j ≤ N → (2 * (j : ℝ) - N) / N ∈ Icc (-1 : ℝ) 1 := by
    intro N j hN hj
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hjr : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact ⟨by rw [le_div_iff₀ hNr]; linarith, by rw [div_le_one hNr]; linarith⟩
  obtain ⟨j, hj, hjt⟩ := exists_tendsto_grid_point ht₀
  refine tendsto_inv_mul_log_of_le_of_le_sqrt_mul (L := Real.exp 2 / (2 * √(2 * Real.pi)))
    hcont.continuousWithinAt hjt (by positivity) (fun N hN => ?_) (fun N hN => ?_)
  · have := sum_exp_sq_add_le_card_add_one_mul_exp (ι := Fin N) (c := β / (2 * N)) (h := h)
      (b := N * φ t₀) (fun j hj => by
        simp only [Fintype.card_fin] at hj ⊢
        rw [sum_exp_sq_add_exponent_eq β h hN]
        exact mul_le_mul_of_nonneg_left (hmax (hgrid N j hN hj)) (Nat.cast_nonneg N))
    simpa only [Fintype.card_fin] using this
  · have := exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add (ι := Fin N)
      (c := β / (2 * N)) (h := h) (j := j N) (by simpa using hN) (by simpa using hj N)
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
  obtain ⟨t₀, ht₀, hmax⟩ := exists_isMaxOn_sq_add_binEntropy β h
  have hsup : sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
      Icc (-1 : ℝ) 1) = β * t₀ ^ 2 / 2 + h * t₀ + Real.binEntropy ((1 + t₀) / 2) :=
    IsGreatest.csSup_eq ⟨⟨t₀, ht₀, rfl⟩, by
      rintro _ ⟨t, ht, rfl⟩; exact hmax ht⟩
  rw [hsup]
  exact tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn β h ht₀ hmax

/-- **Pressure along any sequence of finite spin index types**: the partition function depends
only on the number of spins, so for any filter `l` and finite types `ι n` whose cardinalities
tend to infinity along `l`, `|ι n|⁻¹ log Z(ι n) → sup_{t ∈ [-1, 1]} φ t`. -/
theorem tendsto_inv_card_mul_log_sum_exp_sq_add {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) (β h : ℝ) :
    Tendsto (fun n => (Fintype.card (ι n) : ℝ)⁻¹ * Real.log (∑ σ : ι n → ℤˣ,
        Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
          h * ∑ i, ((σ i : ℤ) : ℝ)))) l
      (𝓝 (sSup ((fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)) ''
        Icc (-1 : ℝ) 1))) := by
  refine (tendsto_inv_mul_log_sum_exp_sq_add β h).comp hcard |>.congr fun n => ?_
  simp only [Function.comp]
  congr 2
  rw [sum_exp_sq_add_eq_sum_choose, sum_exp_sq_add_eq_sum_choose, Fintype.card_fin]

/-- **The value of the pressure** (Talagrand, Section 4.1, (4.12), (4.27)): for `β ≥ 0`, if
`t₀ ∈ [-1, 1]` maximizes `φ` on `[-1, 1]`, then
`N⁻¹ log Z_N → log 2 + (log cosh (β t₀ + h) - β t₀² / 2)`, the value `log 2 + b*` of the book. -/
theorem tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn_of_nonneg {β h t₀ : ℝ} (hβ : 0 ≤ β)
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hmax : IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
      (Icc (-1 : ℝ) 1) t₀) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      atTop (𝓝 (Real.log 2 + (Real.log (Real.cosh (β * t₀ + h)) - β * t₀ ^ 2 / 2))) := by
  have := tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn β h ht₀ hmax
  rwa [(tanh_mul_add_eq_of_isMaxOn hβ ht₀ hmax).2.1] at this

/-- **The pressure at a positive root** (Talagrand, Section 4.1, (4.12), (4.27)): for `β ≥ 0`,
`h ≥ 0` and a positive root `m = tanh (β m + h)`,
`N⁻¹ log Z_N → log 2 + (log cosh (β m + h) - β m² / 2)`. -/
theorem tendsto_inv_mul_log_sum_exp_sq_add_of_root {β h m : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hm : 0 < m) (hroot : Real.tanh (β * m + h) = m) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      atTop (𝓝 (Real.log 2 + (Real.log (Real.cosh (β * m + h)) - β * m ^ 2 / 2))) := by
  have hmem : m ∈ Icc (-1 : ℝ) 1 := by
    have := (abs_le.1 (Real.abs_tanh_lt_one (β * m + h)).le)
    rw [hroot] at this
    exact ⟨this.1, this.2⟩
  refine tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn_of_nonneg hβ hmem ?_
  rcases hh.eq_or_lt with rfl | hh'
  · have hβ' : 0 < β := by
      refine hβ.lt_of_ne fun h0 => ?_
      rw [← h0] at hroot
      simp at hroot
      linarith
    exact (isMaxOn_sq_add_binEntropy_iff_of_one_lt (Real.one_lt_of_root_of_eq_zero hβ' hm
      (by simpa using hroot)) hm (by simpa using hroot) hmem).2 (Or.inl rfl)
  · exact (isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh' hm hroot hmem).2 rfl

/-- **The pressure without field up to the critical point** (Talagrand, Section 4.1, (4.12) for
`β ≤ 1`): for `0 ≤ β ≤ 1` and `h = 0`, `N⁻¹ log Z_N → log 2` (the maximizer of `φ` is `0`). -/
theorem tendsto_inv_mul_log_sum_exp_sq_add_of_le_one {β h : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hh : h = 0) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (∑ σ : Fin N → ℤˣ,
        Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))))
      atTop (𝓝 (Real.log 2)) := by
  subst hh
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have := tendsto_inv_mul_log_sum_exp_sq_add_of_isMaxOn_of_nonneg hβ h0
    ((isMaxOn_sq_add_binEntropy_iff_of_le_one hβ hβ1 h0).2 rfl)
  simpa using this

end SpinGlasses
