/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulExpNegBound
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.Pressure
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyQuadraticMax
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurieWeiss.GroupedBounds

/-!
# Concentration of the magnetization of the Curie--Weiss model

Let `φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)` and let `m_N (σ) = N⁻¹ ∑ σ i` be the
magnetization. If `φ ≤ b` on `S ∩ [-1, 1]` and `b` is below the maximum of `φ` on `[-1, 1]`, the
Gibbs probability of `{m_N ∈ S}` tends to `0` (Talagrand, Section 4.1, (4.13), (4.14)):

* `SpinGlasses.tendsto_gibbs_mass_of_lt` is this statement for an arbitrary `S ⊆ ℝ` and all real
  `β`, `h`;
* `SpinGlasses.eventually_gibbs_mass_le_exp` is the exponential bound behind it, for any family of
  finite spin types; the upper bound of the large deviation principle uses it too;
* `SpinGlasses.tendsto_gibbs_mass_of_isClosed` is the form for a closed set without maximizer;
* the corollaries about neighbourhoods of the maximizers follow with the classification of
  `Maximizers.lean`.
-/

@[expose] public section

open Filter Topology Set

namespace SpinGlasses

/-- **The finite estimate (4.14) for an arbitrary event.** Let `φ t = β t² / 2 + h t +
binEntropy ((1 + t) / 2)`, let `ι` be a finite spin type with `0 < N = card ι`, let `S ⊆ ℝ` with
`φ ≤ b` on `S ∩ [-1, 1]`, and let `0 ≤ j ≤ N`. Then the Gibbs mass of `{N⁻¹ ∑ σ i ∈ S}` is at most
`(e² / (2 √(2 π))) (N + 1)² exp (N b - N φ ((2 j - N) / N))`. -/
theorem gibbs_mass_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {β h b : ℝ}
    {S : Set ℝ} [DecidablePred (· ∈ S)] {j : ℕ} (hN : 0 < Fintype.card ι)
    (hj : j ≤ Fintype.card ι)
    (hS : ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) ≤ b) :
    (∑ σ : ι → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card ι ∈ S then
          Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : ι → ℤˣ, Real.exp (β / (2 * Fintype.card ι) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ)) ≤
    Real.exp 2 / (2 * √(2 * Real.pi)) * ((Fintype.card ι : ℝ) + 1) ^ 2 *
      Real.exp (Fintype.card ι * b - Fintype.card ι *
        (β * ((2 * (j : ℝ) - Fintype.card ι) / Fintype.card ι) ^ 2 / 2 +
          h * ((2 * (j : ℝ) - Fintype.card ι) / Fintype.card ι) +
          Real.binEntropy ((1 + (2 * (j : ℝ) - Fintype.card ι) / Fintype.card ι) / 2))) := by
  set N : ℕ := Fintype.card ι
  set φj : ℝ := β * ((2 * (j : ℝ) - N) / N) ^ 2 / 2 + h * ((2 * (j : ℝ) - N) / N) +
    Real.binEntropy ((1 + (2 * (j : ℝ) - N) / N) / 2)
  set L : ℝ := Real.exp 2 / (2 * √(2 * Real.pi))
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnum := sum_ite_exp_sq_add_le_card_add_one_mul_exp (ι := ι) (c := β / (2 * N))
    (h := h) (b := N * b) (P := fun k : ℤ => ((k : ℝ) / N) ∈ S) (fun i hi hP => by
      rw [sum_exp_sq_add_exponent_eq β h hN]
      refine mul_le_mul_of_nonneg_left (hS _ ⟨?_, two_mul_sub_div_mem_Icc hN hi⟩) hNr.le
      simpa using hP)
  simp only [Int.cast_sum] at hnum
  have hden := exp_add_mul_binEntropy_le_mul_sqrt_mul_sum_exp_sq_add (ι := ι)
    (c := β / (2 * N)) (h := h) (j := j) hN hj
  rw [sum_exp_sq_add_exponent_eq β h hN] at hden
  set Z : ℝ := ∑ σ : ι → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
    h * ∑ i, ((σ i : ℤ) : ℝ))
  set A : ℝ := ∑ σ : ι → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ S then
    Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
      else 0
  have hZ0 : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hsqrt0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNr
  have hsqrt1 : √(N : ℝ) ≤ N + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [div_le_iff₀ hZ0]
  refine le_of_mul_le_mul_right ?_ hsqrt0
  have hsplit : Real.exp (N * b) = Real.exp (N * b - N * φj) * Real.exp (N * φj) := by
    rw [← Real.exp_add]; ring_nf
  calc A * √(N : ℝ) ≤ ((N + 1) * Real.exp (N * b)) * (N + 1) := by gcongr
    _ = ((N + 1) ^ 2 * Real.exp (N * b - N * φj)) * Real.exp (N * φj) := by
        rw [hsplit]; ring
    _ ≤ ((N + 1) ^ 2 * Real.exp (N * b - N * φj)) * (L * √(N : ℝ) * Z) := by gcongr
    _ = L * ((N + 1) ^ 2) * Real.exp (N * b - N * φj) * Z * √(N : ℝ) := by ring

/-- **Exponential bound on the Gibbs mass of an event** (Talagrand, Section 4.1, (4.14)): let
`φ t = β t² / 2 + h t + binEntropy ((1 + t) / 2)`, let `φ ≤ b` on `S ∩ [-1, 1]` and let
`t₀ ∈ [-1, 1]`. For every `d < φ t₀ - b` the Gibbs probability of `{N⁻¹ ∑ σ i ∈ S}` is at most
`exp (-N d)` as soon as the number `N` of spins is large. -/
theorem eventually_gibbs_mass_le_exp {κ : Type*} {l : Filter κ} {ι : κ → Type*}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (hcard : Tendsto (fun n => Fintype.card (ι n)) l atTop) {β h t₀ b d : ℝ} {S : Set ℝ}
    [DecidablePred (· ∈ S)] (ht₀ : t₀ ∈ Icc (-1 : ℝ) 1)
    (hS : ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) ≤ b)
    (hd : d < β * t₀ ^ 2 / 2 + h * t₀ + Real.binEntropy ((1 + t₀) / 2) - b) :
    ∀ᶠ n in l,
      (∑ σ : ι n → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / Fintype.card (ι n) ∈ S then
          Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
            h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : ι n → ℤˣ, Real.exp (β / (2 * Fintype.card (ι n)) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ)) ≤ Real.exp (-(Fintype.card (ι n) * d)) := by
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)
  replace hd : d < φ t₀ - b := hd
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, b + d + δ < φ t₀ :=
    ⟨(φ t₀ - b - d) / 2, by linarith, by linarith⟩
  obtain ⟨j, hj, hjt⟩ := exists_tendsto_grid_point ht₀
  -- the grid point next to `t₀` loses at most `δ`, which absorbs the polynomial factor
  have hgrid := ((Real.continuous_sq_add_binEntropy β h).continuousWithinAt.tendsto.comp
    hjt).eventually_const_le hδd
  have hpoly := ((Real.tendsto_natCast_add_one_pow_mul_exp_neg 2 hδ).const_mul
    (Real.exp 2 / (2 * √(2 * Real.pi)))).eventually_le_const (u := 1) (by simp)
  filter_upwards [hcard.eventually (eventually_gt_atTop 0), hcard.eventually hgrid,
    hcard.eventually hpoly] with n hN hgrid hpoly
  simp only [Function.comp_apply] at hgrid
  refine (gibbs_mass_le_of_le hN (hj _) hS).trans ?_
  set N : ℕ := Fintype.card (ι n)
  calc _ ≤ Real.exp 2 / (2 * √(2 * Real.pi)) * ((N : ℝ) + 1) ^ 2 *
          (Real.exp (-(δ * N)) * Real.exp (-(N * d))) := by
        rw [← Real.exp_add]
        gcongr
        linarith [mul_le_mul_of_nonneg_left hgrid N.cast_nonneg]
    _ = Real.exp 2 / (2 * √(2 * Real.pi)) * (((N : ℝ) + 1) ^ 2 * Real.exp (-(δ * N))) *
          Real.exp (-(N * d)) := by ring
    _ ≤ Real.exp (-(N * d)) := mul_le_of_le_one_left (Real.exp_pos _).le hpoly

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
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, d < φ t₀ - b := exists_between (sub_pos.2 hb)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd0)
  refine squeeze_zero' (.of_forall fun N => ?_) ?_ hexp
  · exact div_nonneg (Finset.sum_nonneg fun σ _ => by split_ifs <;> positivity) (by positivity)
  · simpa only [Fintype.card_fin, Function.comp_def] using
      eventually_gibbs_mass_le_exp (ι := fun N => Fin N)
        (by simp only [Fintype.card_fin]; exact tendsto_id) ht₀ hS hd

/-- **Concentration away from a closed set without maximizer.** Let `K` be closed and contain no
maximizer of `φ` on `[-1, 1]`. If `S ∩ [-1, 1] ⊆ K`, then the Gibbs probability of
`{N⁻¹ ∑ σ i ∈ S}` tends to `0` (Talagrand, Section 4.1, (4.13), (4.14)). -/
theorem tendsto_gibbs_mass_of_isClosed {β h : ℝ} {S K : Set ℝ} [DecidablePred (· ∈ S)]
    (hK : IsClosed K) (hSK : S ∩ Icc (-1 : ℝ) 1 ⊆ K)
    (hmax : ∀ t ∈ K ∩ Icc (-1 : ℝ) 1,
      ¬ IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t) :
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ S then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 0) := by
  obtain ⟨t₀, ht₀, hmax₀⟩ := Real.exists_isMaxOn_sq_add_binEntropy β h
  obtain ⟨c, hc, hcK⟩ := (isCompact_Icc.inter_left hK).exists_forall_le'
    (continuous_const.sub (Real.continuous_sq_add_binEntropy β h)).continuousOn
    fun t ht => sub_pos.2 <| lt_of_not_ge fun hle =>
      hmax t ht fun u hu => (isMaxOn_iff.1 hmax₀ u hu).trans hle
  exact tendsto_gibbs_mass_of_lt ht₀ (fun t ht => le_sub_comm.1 (hcK t ⟨hSK ht, ht.2⟩))
    (sub_lt_self _ hc)

/-- **Concentration away from the maximizers** (Talagrand, Section 4.1, (4.13), (4.14)): for all
real `β`, `h` and `ε > 0`, if every point of `S` is at distance at least `ε` from every maximizer
of `φ` on `[-1, 1]`, then the Gibbs probability of `{N⁻¹ ∑ σ i ∈ S}` tends to `0`. -/
theorem tendsto_gibbs_mass_of_dist_ge {β h ε : ℝ} (hε : 0 < ε) {S : Set ℝ}
    [DecidablePred (· ∈ S)]
    (hS : ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, ∀ t₀ ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t₀ → ε ≤ |t - t₀|) :
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ S then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 0) := by
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2)
  refine tendsto_gibbs_mass_of_isClosed
    (K := ⋂ t₁ ∈ {t₁ ∈ Icc (-1 : ℝ) 1 | IsMaxOn φ (Icc (-1 : ℝ) 1) t₁}, {t | ε ≤ |t - t₁|})
    (isClosed_biInter fun t₁ _ => isClosed_le continuous_const (by fun_prop))
    (fun t ht => mem_iInter₂.2 fun t₁ h₁ => hS t ht t₁ h₁.1 h₁.2) fun t ht hmax => ?_
  have h0 : ε ≤ |t - t| := mem_iInter₂.1 ht.1 t ⟨ht.2, hmax⟩
  rw [sub_self, abs_zero] at h0
  linarith

/-- **The Gibbs mass of a neighbourhood of a unique maximizer tends to one** (Talagrand,
Section 4.1, (4.13), (4.14)): if `m` is the only maximizer of `φ` on `[-1, 1]`, then for every
`ε > 0` the Gibbs probability of `{|N⁻¹ ∑ σ i - m| < ε}` tends to `1`. -/
theorem tendsto_gibbs_mass_ball_of_unique_maximizer {β h m ε : ℝ} (hε : 0 < ε)
    (hm : ∀ t₀ ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t₀ → t₀ = m) :
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 1) := by
  have h0 := tendsto_gibbs_mass_of_dist_ge (β := β) (h := h) (ε := ε) hε
    (S := {t : ℝ | ε ≤ |t - m|}) fun t ht t₀ ht₀ hmax => by
      rw [hm t₀ ht₀ hmax]; exact ht.1
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h1
  refine h1.congr fun N => ?_
  have hZ : ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      h * ∑ i, ((σ i : ℤ) : ℝ)) ≠ 0 :=
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have := Finset.sum_ite_div_add_sum_ite_not_div hZ
    (fun σ : Fin N → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ {t : ℝ | ε ≤ |t - m|})
  simp only [Set.mem_ofPred_eq, not_le] at this ⊢
  linarith

/-- **The two wells without field** (Talagrand, Section 4.1, after (4.14)): if `h = 0`, the only
maximizers of `φ` on `[-1, 1]` are `m` and `-m`, and `0 < ε ≤ m`, then the Gibbs probabilities of
`{|N⁻¹ ∑ σ i - m| < ε}` and of `{|N⁻¹ ∑ σ i + m| < ε}` are equal for every `N` and each tends
to `1 / 2`. -/
theorem tendsto_gibbs_mass_ball_of_two_maximizers {β m ε : ℝ} (hε : 0 < ε) (hεm : ε ≤ m)
    (hm : ∀ t₀ ∈ Icc (-1 : ℝ) 1,
      IsMaxOn (fun t : ℝ => β * t ^ 2 / 2 + 0 * t + Real.binEntropy ((1 + t) / 2))
        (Icc (-1 : ℝ) 1) t₀ → t₀ = m ∨ t₀ = -m) :
    (∀ N : ℕ, ∑ σ : Fin N → ℤˣ, (if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) =
      ∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - -m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) ∧
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        0 * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 (1 / 2)) := by
  have hsymm : ∀ N : ℕ, ∑ σ : Fin N → ℤˣ, (if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) =
      ∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - -m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0 := fun N => by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun σ => ?_
    simp only [Equiv.neg_apply, Pi.neg_apply, Units.val_neg, Int.cast_neg, Finset.sum_neg_distrib,
      neg_sq, zero_mul, neg_div, ← neg_sub', abs_neg]
  refine ⟨hsymm, ?_⟩
  have h0 := tendsto_gibbs_mass_of_dist_ge (β := β) (h := 0) (ε := ε) hε
    (S := {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|}) fun t ht t₀ ht₀ hmax => by
      rcases hm t₀ ht₀ hmax with rfl | rfl
      · exact ht.1.1
      · exact ht.1.2
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const 2
  rw [sub_zero] at h1
  refine h1.congr fun N => ?_
  have hZ : ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      0 * ∑ i, ((σ i : ℤ) : ℝ)) ≠ 0 :=
    (Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  -- the two wells are disjoint and have the same mass
  have hwell (t w : ℝ) : (if ¬ t ∈ {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|} then w else 0) =
      (if |t - m| < ε then w else 0) + if |t - -m| < ε then w else 0 := by
    have : |t - m| < ε → ¬ |t - -m| < ε := fun ha hb => by
      linarith [(abs_lt.1 ha).1, (abs_lt.1 hb).2]
    simp only [Set.mem_ofPred_eq, not_and_or, not_le]
    grind
  have hsum := Finset.sum_ite_div_add_sum_ite_not_div hZ
    (fun σ : Fin N → ℤˣ => (∑ i, ((σ i : ℤ) : ℝ)) / N ∈ {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|})
  simp only [hwell, Finset.sum_add_distrib, ← hsymm N, add_div] at hsum
  linarith

/-- **Concentration at the positive root for `h > 0`** (Talagrand, Section 4.1, after (4.14)): for
`β ≥ 0`, `h > 0` and the positive root `m = tanh (β m + h)`, the Gibbs probability of
`{|N⁻¹ ∑ σ i - m| < ε}` tends to `1`. -/
theorem tendsto_gibbs_mass_ball_of_pos {β h m ε : ℝ} (hβ : 0 ≤ β) (hh : 0 < h) (hm : 0 < m)
    (hroot : Real.tanh (β * m + h) = m) (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 1) :=
  tendsto_gibbs_mass_ball_of_unique_maximizer hε fun _ ht₀ hmax =>
    (Real.isMaxOn_sq_add_binEntropy_iff_of_pos hβ hh hm hroot ht₀).1 hmax

/-- **Concentration at the origin for `β ≤ 1`, `h = 0`** (Talagrand, Section 4.1, after (4.14)):
for `0 ≤ β ≤ 1` and `h = 0`, the Gibbs probability of `{|N⁻¹ ∑ σ i| < ε}` tends to `1`. -/
theorem tendsto_gibbs_mass_ball_of_le_one {β h ε : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hh : h = 0)
    (hε : 0 < ε) :
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - 0| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + h * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        h * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 1) := by
  subst hh
  exact tendsto_gibbs_mass_ball_of_unique_maximizer hε fun t₀ ht₀ hmax =>
    (Real.isMaxOn_sq_add_binEntropy_iff_of_le_one hβ hβ1 ht₀).1 hmax

/-- **The two wells for `β > 1`, `h = 0`** (Talagrand, Section 4.1, after (4.14)): for `β > 1`, a
positive root `m = tanh (β m)` and `0 < ε ≤ m`, the Gibbs probabilities of
`{|N⁻¹ ∑ σ i - m| < ε}` and `{|N⁻¹ ∑ σ i + m| < ε}` are equal for every `N` and each tends to
`1 / 2`. -/
theorem tendsto_gibbs_mass_ball_of_one_lt {β m ε : ℝ} (hβ : 1 < β)
    (hroot : Real.tanh (β * m) = m) (hε : 0 < ε) (hεm : ε ≤ m) :
    (∀ N : ℕ, ∑ σ : Fin N → ℤˣ, (if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) =
      ∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - -m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) ∧
    Tendsto (fun N : ℕ =>
      (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) /
      ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
        0 * ∑ i, ((σ i : ℤ) : ℝ))) atTop (𝓝 (1 / 2)) :=
  have hm : 0 < m := hε.trans_le hεm
  tendsto_gibbs_mass_ball_of_two_maximizers hε hεm fun _ ht₀ hmax =>
    (Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm hroot ht₀).1 hmax

end SpinGlasses
