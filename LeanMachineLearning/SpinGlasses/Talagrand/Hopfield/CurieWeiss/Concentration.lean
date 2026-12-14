/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Weights
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MulExpNegBound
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
    (Real.continuous_sq_add_binEntropy β h).continuousWithinAt.tendsto.comp hjt
  have hb' : b < φ t₀ := hb
  set δ : ℝ := (φ t₀ - b) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hev : ∀ᶠ N : ℕ in atTop, b + δ ≤ φ ((2 * ((j N : ℕ) : ℝ) - N) / N) :=
    hφs.eventually_const_le (by rw [hδ]; linarith)
  set L : ℝ := Real.exp 2 / (2 * √(2 * Real.pi)) with hL
  have hL0 : 0 < L := by positivity
  refine squeeze_zero' (Eventually.of_forall fun N => ?_)
    ((hev.and (eventually_gt_atTop 0)).mono fun N ⟨hN1, hN⟩ => ?_)
    (by simpa using (Real.tendsto_natCast_add_one_pow_mul_exp_neg 2 hδ0).const_mul L)
  · refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (Finset.sum_nonneg fun σ _ => ?_)
    · split_ifs <;> positivity
    · positivity
  · have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hmass := gibbs_mass_le_of_le (ι := Fin N) (by simpa using hN) (by simpa using hj N) hS
    simp only [Fintype.card_fin] at hmass
    refine hmass.trans ?_
    have : Real.exp (N * b - N * φ ((2 * ((j N : ℕ) : ℝ) - N) / N)) ≤ Real.exp (-(δ * N)) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc _ ≤ L * ((N : ℝ) + 1) ^ 2 * Real.exp (-(δ * N)) := by gcongr
      _ = _ := by ring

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
  set φ : ℝ → ℝ := fun t => β * t ^ 2 / 2 + h * t + Real.binEntropy ((1 + t) / 2) with hφ
  have hcont : Continuous φ := Real.continuous_sq_add_binEntropy β h
  obtain ⟨t₀, ht₀, hmax⟩ := Real.exists_isMaxOn_sq_add_binEntropy β h
  set K : Set ℝ := Icc (-1 : ℝ) 1 ∩ ⋂ t₁ ∈ {t₁ ∈ Icc (-1 : ℝ) 1 | IsMaxOn φ (Icc (-1 : ℝ) 1) t₁},
    {t | ε ≤ |t - t₁|} with hK
  have hKc : IsCompact K := isCompact_Icc.inter_right
    (isClosed_biInter fun t₁ _ => isClosed_le continuous_const (by fun_prop))
  have hSK : ∀ t ∈ S ∩ Icc (-1 : ℝ) 1, t ∈ K := fun t ⟨ht, ht1⟩ =>
    ⟨ht1, mem_iInter₂.2 fun t₁ h₁ => hS t ⟨ht, ht1⟩ t₁ h₁.1 h₁.2⟩
  by_cases hne : K.Nonempty
  · obtain ⟨t₁, ht₁K, ht₁⟩ := hKc.exists_isMaxOn hne hcont.continuousOn
    have hlt : φ t₁ < φ t₀ := by
      refine lt_of_le_of_ne (hmax ht₁K.1) fun heq => ?_
      have hmax₁ : IsMaxOn φ (Icc (-1 : ℝ) 1) t₁ := isMaxOn_iff.2 fun t ht =>
        (isMaxOn_iff.1 hmax t ht).trans_eq heq.symm
      have h0 : ε ≤ |t₁ - t₁| := (mem_iInter₂.1 ht₁K.2) t₁ ⟨ht₁K.1, hmax₁⟩
      rw [sub_self, abs_zero] at h0
      linarith
    exact tendsto_gibbs_mass_of_lt ht₀ (fun t ht => isMaxOn_iff.1 ht₁ t (hSK t ht)) hlt
  · exact tendsto_gibbs_mass_of_lt (b := φ t₀ - 1) ht₀
      (fun t ht => (hne ⟨t, hSK t ht⟩).elim) (by change φ t₀ - 1 < φ t₀; linarith)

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
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin N => Equiv.neg ℤˣ) _ _ fun σ => ?_
    simp only [Equiv.piCongrRight_apply, Equiv.neg_apply, Pi.map_apply, Units.val_neg,
      Int.cast_neg, Finset.sum_neg_distrib, neg_sq, zero_mul]
    have : (-(∑ i, ((σ i : ℤ) : ℝ))) / N - -m = -((∑ i, ((σ i : ℤ) : ℝ)) / N - m) := by ring
    rw [this, abs_neg]
  refine ⟨hsymm, ?_⟩
  have h0 := tendsto_gibbs_mass_of_dist_ge (β := β) (h := 0) (ε := ε) hε
    (S := {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|}) fun t ht t₀ ht₀ hmax => by
      rcases hm t₀ ht₀ hmax with rfl | rfl
      · exact ht.1.1
      · exact ht.1.2
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const 2
  rw [sub_zero] at h1
  refine h1.congr fun N => ?_
  have hZ : 0 < ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      0 * ∑ i, ((σ i : ℤ) : ℝ)) := Finset.sum_pos (fun σ _ => Real.exp_pos _)
        Finset.univ_nonempty
  rw [eq_div_iff hZ.ne']
  have hsum : ∑ σ : Fin N → ℤˣ, Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 +
      0 * ∑ i, ((σ i : ℤ) : ℝ)) = (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) + (∑ σ : Fin N → ℤˣ, if |(∑ i, ((σ i : ℤ) : ℝ)) / N - -m| < ε then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) + ∑ σ : Fin N → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈
          {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|} then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    set t := (∑ i, ((σ i : ℤ) : ℝ)) / N
    by_cases ha : |t - m| < ε
    · have hb : ¬ |t - -m| < ε := fun hb => by
        rw [abs_lt] at ha hb
        linarith [ha.1, ha.2, hb.1, hb.2]
      have hc : t ∉ {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|} := fun hc => absurd ha (not_lt.2 hc.1)
      simp only [ha, hb, hc, ↓reduceIte]
      ring
    · by_cases hb : |t - -m| < ε
      · have hc : t ∉ {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|} := fun hc => absurd hb (not_lt.2 hc.2)
        simp only [ha, hb, hc, ↓reduceIte]
        ring
      · have hc : t ∈ {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|} := ⟨not_lt.1 ha, not_lt.1 hb⟩
        simp only [ha, hb, hc, ↓reduceIte]
        ring
  have hr := div_mul_cancel₀ (∑ σ : Fin N → ℤˣ, if (∑ i, ((σ i : ℤ) : ℝ)) / N ∈
          {t : ℝ | ε ≤ |t - m| ∧ ε ≤ |t - -m|} then
          Real.exp (β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + 0 * ∑ i, ((σ i : ℤ) : ℝ))
        else 0) hZ.ne'
  linear_combination (-1 / 2) * hr + (1 / 2) * hsum + (-1 / 2) * hsymm N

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
theorem tendsto_gibbs_mass_ball_of_one_lt {β m ε : ℝ} (hβ : 1 < β) (hm : 0 < m)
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
  tendsto_gibbs_mass_ball_of_two_maximizers hε hεm fun _ ht₀ hmax =>
    (Real.isMaxOn_sq_add_binEntropy_iff_of_one_lt hβ hm hroot ht₀).1 hmax

end SpinGlasses
