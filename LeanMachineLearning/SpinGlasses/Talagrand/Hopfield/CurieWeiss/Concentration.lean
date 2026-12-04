/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure

/-!
# Concentration of the magnetization of the Curie--Weiss model

Let `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` and let `m_N (σ) = N⁻¹ ∑ σ i` be the
magnetization. If `φ ≤ b` on `S ∩ [-1, 1]` and `b` is below the maximum of `φ` on `[-1, 1]`, the
Gibbs probability of `{m_N ∈ S}` tends to `0` (Talagrand, Section 4.1, (4.13), (4.14)):

* `SpinGlasses.tendsto_gibbs_mass_of_lt` is this statement for an arbitrary `S ⊆ ℝ` and all real
  `β`, `h`;
* the corollaries about neighbourhoods of the maximizers follow with the classification of
  `Maximizers.lean`.
-/

@[expose] public section

open Filter Topology Set

namespace SpinGlasses

/-- The polynomial factor is absorbed by an exponential decay: `(N + 1)² e^{-δ N} → 0` for
`δ > 0`. -/
theorem tendsto_natCast_add_one_sq_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 2 * Real.exp (-(δ * N))) atTop (𝓝 0) := by
  have hy : Tendsto (fun N : ℕ => δ * ((N : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop |>.const_mul_atTop hδ
  have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hy).mul_const
    (Real.exp δ / δ ^ 2)
  rw [zero_mul] at this
  refine this.congr fun N => ?_
  simp only [Function.comp]
  rw [mul_pow, show -(δ * ((N : ℝ) + 1)) = -(δ * N) + -δ by ring, Real.exp_add]
  have : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
  have h2 : δ ^ 2 * (δ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hδ.ne')
  calc _ = ((N + 1) ^ 2 * Real.exp (-(δ * N))) * (Real.exp (-δ) * Real.exp δ) *
        (δ ^ 2 * (δ ^ 2)⁻¹) := by ring
    _ = _ := by rw [this, h2]; ring

/-- **Concentration of the magnetization** (Talagrand, Section 4.1, (4.13), (4.14)): let
`φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)`, let `S ⊆ ℝ` and `b ∈ ℝ` with `φ ≤ b` on
`S ∩ [-1, 1]`, and suppose some `t₀ ∈ [-1, 1]` has `b < φ t₀` (for instance a maximizer, when `b`
is below the maximum). Then the Gibbs probability of `{N⁻¹ ∑ σ i ∈ S}` tends to `0`. -/
theorem tendsto_gibbs_mass_of_lt {β h t₀ b : ℝ} {S : Set ℝ} [DecidablePred (· ∈ S)]
    (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hS : ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) ≤ b)
    (hb : b < β * t₀ ^ 2 / 2 + h * t₀ + Real.binEntropy ((1 + t₀) / 2)) :
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ S then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 0) := by
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) with hφ
  obtain ⟨j, hj, hjt⟩ := exists_tendsto_grid_point ht₀
  have hφs : Tendsto (fun N : ℕ => φ ((2 * ((j N : ℕ) : ℝ) - N) / N)) atTop (𝓝 (φ t₀)) :=
    (continuous_sq_add_binEntropy β h).continuousWithinAt.tendsto.comp hjt
  have hb' : b < φ t₀ := hb
  set δ : ℝ := (φ t₀ - b) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hev : ∀ᶠ N : ℕ in atTop, b + δ ≤ φ ((2 * ((j N : ℕ) : ℝ) - N) / N) :=
    hφs.eventually_const_le (by rw [hδ]; linarith)
  set L : ℝ := Real.exp 2 / (2 * √(2 * Real.pi)) with hL
  have hL0 : 0 < L := by positivity
  refine squeeze_zero' (Eventually.of_forall fun N => ?_)
    ((hev.and (eventually_gt_atTop 0)).mono fun N ⟨hN1, hN⟩ => ?_)
    (by simpa using (tendsto_natCast_add_one_sq_mul_exp_neg hδ0).const_mul L)
  · refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Finset.sum_nonneg fun σ _ => ?_)
    · split_ifs <;> positivity
    · positivity
  · have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    -- the numerator
    have hnum := sum_ite_exp_sq_add_le_card_add_one_mul_exp (ι := Fin N) (c := β / (2 * N))
      (h := h) (b := N * b) (P := fun k : ℤ => ((k : ℝ) / N) ∈ S) (fun i hi hP => by
        simp only [Fintype.card_fin] at hi hP ⊢
        rw [sum_exp_sq_add_exponent_eq β h hN]
        refine mul_le_mul_of_nonneg_left (hS _ ⟨?_, ?_⟩) hNr.le
        · simpa using hP
        · have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
          have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          exact ⟨by rw [le_div_iff₀ hNr]; linarith, by rw [div_le_one hNr]; linarith⟩)
    simp only [Int.cast_sum, Fintype.card_fin] at hnum
    -- the denominator
    have hden := exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add (ι := Fin N)
      (c := β / (2 * N)) (h := h) (j := j N) (by simpa using hN) (by simpa using hj N)
    simp only [Fintype.card_fin] at hden
    rw [sum_exp_sq_add_exponent_eq β h hN] at hden
    set Z : ℝ := ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      h * ∑ i, ((σ i : ℤ) : ℝ)) with hZ
    set A : ℝ := ∑ σ : Fin N → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ S then
      Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0 with hA
    have hZ0 : 0 < Z := Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
    have hsqrt0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNr
    have hsqrt1 : √(N : ℝ) ≤ N + 1 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith
    have hden' : Real.exp (N * (b + δ)) ≤ L * √(N : ℝ) * Z :=
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hN1 hNr.le)).trans hden
    rw [div_le_iff₀ hZ0]
    refine le_of_mul_le_mul_right ?_ hsqrt0
    have hexp : Real.exp (N * (b + δ)) = Real.exp (N * b) * Real.exp (δ * N) := by
      rw [← Real.exp_add]; ring_nf
    have hcancel : Real.exp (-(δ * N)) * Real.exp (δ * N) = 1 := by
      rw [← Real.exp_add]; simp
    calc A * √(N : ℝ) ≤ ((N + 1) * Real.exp (N * b)) * (N + 1) := by
          gcongr
      _ = ((N + 1) ^ 2 * Real.exp (-(δ * N))) * (Real.exp (N * b) * Real.exp (δ * N)) := by
          linear_combination ((N + 1) ^ 2 * Real.exp (N * b)) * hcancel.symm
      _ = ((N + 1) ^ 2 * Real.exp (-(δ * N))) * Real.exp (N * (b + δ)) := by rw [hexp]
      _ ≤ ((N + 1) ^ 2 * Real.exp (-(δ * N))) * (L * √(N : ℝ) * Z) := by gcongr
      _ = L * ((N + 1) ^ 2 * Real.exp (-(δ * N))) * Z * √(N : ℝ) := by ring

end SpinGlasses
