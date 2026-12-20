/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Atom-preserving monotone grid rounding for overlap laws

For any probability measure `μ` on `[0, 1]`, rounding `x ↦ max 0 (min 1 (⌊(m + 1) x⌋ / (m + 1)))`
onto the uniform grid `{k / (m + 1) : 0 ≤ k ≤ m + 1}` and mixing with weight `1 / (m + 2)` on
`δ_0 + δ_1` produces probability measures `roundedCascadeMeasure μ m` that:
1. converge weakly to `μ`;
2. are exact overlap laws of finite Ruelle cascades with `0 < ζ 0 < … < ζ (r - 1) < 1` and
   `0 = q 0 < … < q r = 1`;
3. never split atoms of `μ`, so integrals against them rewrite directly as integrals against `μ`
   up to an `O(1 / (m + 2))` boundary term.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SpinGlasses

/-- Monotonicity of rounding onto the uniform grid `{k / (m + 1) : k = 0, …, m + 1}`. -/
theorem monotone_floor_div_grid (m : ℕ) :
    Monotone fun x : ℝ => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) :=
  fun _ _ hxy =>
    max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right
      (Int.cast_le.2 (Int.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity))))
      (by positivity)))

/-- Rounding error of the uniform grid `{k / (m + 1) : k = 0, …, m + 1}` on `[0, 1]`. -/
theorem abs_floor_div_grid_sub_le (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) - x| ≤ 1 / ((m : ℝ) + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfl_le : (⌊((m : ℝ) + 1) * x⌋ : ℝ) ≤ ((m : ℝ) + 1) * x := Int.floor_le _
  have hfl_lt : ((m : ℝ) + 1) * x < (⌊((m : ℝ) + 1) * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h0 : 0 ≤ (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1) :=
    div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (mul_nonneg hm.le hx.1))) hm.le
  have h1 : (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one hm).2 (hfl_le.trans (mul_le_of_le_one_right hm.le hx.2))
  have heq : max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) =
      (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1) := by
    simp [min_eq_right h1, max_eq_right h0]
  rw [heq, abs_of_nonpos (sub_nonpos.2 ((div_le_iff₀ hm).2 (by linarith)))]
  have : x - (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1) =
      (((m : ℝ) + 1) * x - (⌊((m : ℝ) + 1) * x⌋ : ℝ)) / ((m : ℝ) + 1) := by field_simp
  rw [neg_sub, this]
  exact div_le_div_of_nonneg_right (by linarith) hm.le

/-- Every value of the clamped grid rounding lies in `{k / (m + 1) : k ≤ m + 1}`. -/
theorem floor_div_grid_mem_finset (m : ℕ) (x : ℝ) :
    max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) ∈
      (Finset.range (m + 2)).image (fun k : ℕ => (k : ℝ) / ((m : ℝ) + 1)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases h0 : (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1) < 0
  · have : max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) = 0 := by
      simp [min_eq_right (h0.le.trans zero_le_one), h0.le]
    rw [this]
    exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  · push Not at h0
    by_cases h1 : 1 ≤ (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)
    · have : max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) = 1 := by
        simp [min_eq_left h1]
      rw [this]
      exact Finset.mem_image.2 ⟨m + 1, Finset.mem_range.2 (by omega), by
        push_cast; field_simp⟩
    · push Not at h1
      have hfl0 : 0 ≤ ⌊((m : ℝ) + 1) * x⌋ := by
        have := mul_nonneg h0 hm.le
        rw [div_mul_cancel₀ _ hm.ne'] at this
        exact_mod_cast this
      set k := ⌊((m : ℝ) + 1) * x⌋.toNat
      have hk_eq : (k : ℝ) = (⌊((m : ℝ) + 1) * x⌋ : ℝ) := by
        have : (k : ℤ) = ⌊((m : ℝ) + 1) * x⌋ := Int.toNat_of_nonneg hfl0
        exact_mod_cast this
      have hk_lt : k < m + 2 := by
        have hlt : (k : ℝ) < (m : ℝ) + 1 := by
          rw [hk_eq]; exact (div_lt_one hm).1 h1
        have : (k : ℝ) < ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk_lt, ?_⟩
      simp [min_eq_right h1.le, max_eq_right h0, hk_eq]

/-- Rounded probability measure on `[0, 1]` that preserves atoms of `μ` and places positive mass
on both endpoints `0` and `1`. -/
noncomputable def roundedCascadeMeasure (μ : ProbabilityMeasure ℝ) (m : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ •
      ((μ : Measure ℝ).map (fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 1), by
    refine ⟨?_⟩
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    have h1 : (0 : ℝ) < 1 + 2 * (1 / ((m : ℝ) + 2)) := by linarith
    simp only [smul_apply, add_apply,
      Measure.map_apply (monotone_floor_div_grid m).measurable MeasurableSet.univ,
      preimage_univ, measure_univ, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hε.le,
      ← ENNReal.ofReal_add (by linarith) hε.le,
      ← ENNReal.ofReal_mul (inv_nonneg.2 h1.le),
      show (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ *
        (1 + 1 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 2)) = 1 by field_simp; ring,
      ENNReal.ofReal_one]⟩

theorem integral_roundedCascadeMeasure (μ : ProbabilityMeasure ℝ) (m : ℕ)
    {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    ∫ x, g x ∂(roundedCascadeMeasure μ m : Measure ℝ) =
      (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ *
        ((∫ x, g (max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) ∂(μ : Measure ℝ)) +
          1 / ((m : ℝ) + 2) * (g 0 + g 1)) := by
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have h1 : 0 ≤ (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ := inv_nonneg.2 (by linarith)
  have hint_m : Integrable g
      ((μ : Measure ℝ).map fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) :=
    .of_bound hg.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have hint_0 : Integrable g (ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_1 : Integrable g (ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change ∫ x, g x ∂(ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ •
      ((μ : Measure ℝ).map (fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 1)) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal h1, smul_eq_mul,
    integral_add_measure (hint_m.add_measure hint_0) hint_1,
    integral_add_measure hint_m hint_0,
    integral_map (monotone_floor_div_grid m).measurable.aemeasurable hg.aestronglyMeasurable,
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hε.le, smul_eq_mul, smul_eq_mul,
    integral_dirac, integral_dirac]
  ring

theorem tendsto_roundedCascadeMeasure {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (0 : ℝ) 1) :
    Tendsto (roundedCascadeMeasure μ) atTop (𝓝 μ) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).2 fun φ => ?_
  have hε0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun m => by simp; ring
  have h1 : Tendsto (fun m : ℕ => (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ)).add (hε0.const_mul 2)).inv₀ (by norm_num)
    simpa using this
  have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2) * (φ 0 + φ 1)) atTop (𝓝 0) := by
    simpa using hε0.mul_const (φ 0 + φ 1)
  have h3 : Tendsto (fun m : ℕ =>
      ∫ x, φ (max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) ∂(μ : Measure ℝ))
      atTop (𝓝 (∫ x, φ x ∂(μ : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun m => (φ.continuous.measurable.comp
        (monotone_floor_div_grid m).measurable).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ fun x => φ.norm_coe_le_norm _) ?_
    filter_upwards [hμ] with x hx
    refine (φ.continuous.tendsto x).comp ?_
    have hsub0 : Tendsto (fun m : ℕ =>
        max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))) - x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => by
        simpa [Real.norm_eq_abs] using abs_floor_div_grid_sub_le m hx)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [sub_add_cancel] using hsub0.add_const x
  have heq : (fun m => ∫ x, φ x ∂(roundedCascadeMeasure μ m : Measure ℝ)) =
      fun m : ℕ => (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ *
        ((∫ x, φ (max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) ∂(μ : Measure ℝ)) +
          1 / ((m : ℝ) + 2) * (φ 0 + φ 1)) :=
    funext fun m => integral_roundedCascadeMeasure μ m φ.continuous.measurable
      (fun x => by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x)
  rw [heq]
  simpa using h1.mul (h3.add h2)

/-- Each `roundedCascadeMeasure μ m` is the exact overlap law of a finite Ruelle cascade with
`0 < ζ 0 < … < ζ (r - 1) < 1` and `0 = q 0 < … < q r = 1`. -/
theorem exists_cascade_of_roundedCascadeMeasure (μ : ProbabilityMeasure ℝ) (m : ℕ) :
    ∃ (r : ℕ) (ζ q : ℕ → ℝ) (Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
      StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
      IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)) ∧
      ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) = (roundedCascadeMeasure μ m : Measure ℝ) ∧
      ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
        Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
          ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
            Measure.dirac (q p)) := by
  classical
  let G : Finset ℝ :=
    (Finset.range (m + 2)).image (fun k : ℕ => (k : ℝ) / ((m : ℝ) + 1))
  let S : Finset ℝ := G.filter fun x => (roundedCascadeMeasure μ m : Measure ℝ) {x} ≠ 0
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
  have hmem_pos : ∀ x ∈ ({0, 1} : Set ℝ), (roundedCascadeMeasure μ m : Measure ℝ) {x} ≠ 0 := by
    intro x hx
    change ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ *
      (((μ : Measure ℝ).map fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))))
          {x} +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) * Measure.dirac 0 {x} +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) * Measure.dirac 1 {x}) ≠ 0
    have hc : ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.2 (inv_pos.2 (by linarith))).ne'
    have hε' : ENNReal.ofReal (1 / ((m : ℝ) + 2)) ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    refine mul_ne_zero hc ?_
    rcases hx with rfl | rfl
    · have : Measure.dirac (0 : ℝ) {0} = 1 := by simp
      positivity
    · have : Measure.dirac (1 : ℝ) {1} = 1 := by simp
      positivity
  have h0G : (0 : ℝ) ∈ G := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  have h1G : (1 : ℝ) ∈ G := Finset.mem_image.2 ⟨m + 1, Finset.mem_range.2 (by omega), by
    push_cast; field_simp⟩
  have h0S : (0 : ℝ) ∈ S := Finset.mem_filter.2 ⟨h0G, hmem_pos 0 (Or.inl rfl)⟩
  have h1S : (1 : ℝ) ∈ S := Finset.mem_filter.2 ⟨h1G, hmem_pos 1 (Or.inr rfl)⟩
  have hSI : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hx).1
    have hk' : k ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 ?_⟩
    exact_mod_cast hk'
  have haeG : ∀ᵐ x ∂(roundedCascadeMeasure μ m : Measure ℝ), x ∈ (G : Set ℝ) := by
    rw [ae_iff]
    change ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ *
      (((μ : Measure ℝ).map fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1))))
          (G : Set ℝ)ᶜ +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) * Measure.dirac 0 (G : Set ℝ)ᶜ +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) * Measure.dirac 1 (G : Set ℝ)ᶜ) = 0
    have hmap : ((μ : Measure ℝ).map
        fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) (G : Set ℝ)ᶜ = 0 := by
      rw [Measure.map_apply (monotone_floor_div_grid m).measurable G.measurableSet.compl]
      have : (fun x : ℝ => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) ⁻¹'
          (G : Set ℝ)ᶜ = ∅ :=
        eq_empty_iff_forall_notMem.2 fun x hx => hx (floor_div_grid_mem_finset m x)
      simp [this]
    simp [hmap, h0G, h1G]
  have haeS : ∀ᵐ x ∂(roundedCascadeMeasure μ m : Measure ℝ), x ∈ (S : Set ℝ) := by
    have hnull : (roundedCascadeMeasure μ m : Measure ℝ) ((G : Set ℝ) \ (S : Set ℝ)) = 0 := by
      have hfin : ((G : Set ℝ) \ (S : Set ℝ)).Countable :=
        (G.finite_toSet.sdiff).countable
      have heq : (G : Set ℝ) \ (S : Set ℝ) = ⋃ x ∈ (G : Set ℝ) \ (S : Set ℝ), {x} := by
        ext x; simp
      rw [heq, measure_biUnion_null_iff hfin]
      intro x hx
      by_contra hne
      exact hx.2 (Finset.mem_filter.2 ⟨hx.1, hne⟩)
    filter_upwards [haeG, compl_mem_ae_iff.2 hnull] with x hxG hxD
    by_contra hxS
    exact hxD ⟨hxG, hxS⟩
  obtain ⟨r, ζ, p, hζ0, hζ1, hmono, hp, hp0, hp1, hνp⟩ :=
    exists_parameters_eq_sum_dirac h0S h1S hSI haeS (fun x hx => (Finset.mem_filter.1 hx).2)
  let q : ℕ → ℝ := fun i => if h : i < r + 1 then p ⟨i, h⟩ else 1
  have hqp : ∀ i : Fin (r + 1), q i = p i := fun i => dite_eq_left i.isLt
  have hq : StrictMonoOn q (Iic r) := fun a ha b hb hab => by
    simp only [q, dite_eq_left (Nat.lt_succ_of_le (mem_Iic.1 ha)),
      dite_eq_left (Nat.lt_succ_of_le (mem_Iic.1 hb))]
    exact hp hab
  have hq0 : q 0 = 0 := (hqp 0).trans hp0
  have hqr : q r = 1 := (hqp (Fin.last r)).trans hp1
  obtain ⟨Γ, hΓ, h01⟩ := exists_isGhirlandaGuerraOverlapLaw_map_eq_sum_dirac
    hζ0 hζ1 hmono hq.monotoneOn hq0
  rw [hqr] at hΓ
  have h01' : ((Γ : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
      (roundedCascadeMeasure μ m : Measure ℝ) := by
    rw [h01, hνp]
    exact congrArg Measure.sum (funext fun i => by rw [hqp i])
  exact ⟨r, ζ, q, Γ, hζ0, hζ1, hmono, hq, hq0, hqr, hΓ, h01', h01⟩

/-- **Conditional-mean identification in `L²`.** If `R, B` are bounded measurable random variables
on a probability space `(Ω, P)`, `a : ℝ → ℝ` is bounded measurable, `𝔼[D(R) B] = 𝔼[D(R) a(R)]` for
every bounded continuous `D : ℝ →ᵇ ℝ`, and `𝔼[B²] = 𝔼[a(R)²]`, then `B = a(R)` almost surely. -/
theorem ae_eq_comp_of_forall_integral_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R B : Ω → ℝ} (hRm : Measurable R) (hBm : Measurable B)
    {a : ℝ → ℝ} (ham : Measurable a) {M : ℝ} (hM0 : 0 ≤ M) (hB : ∀ ω, |B ω| ≤ M)
    (ha : ∀ r, |a r| ≤ M)
    (hmul : ∀ D : ℝ →ᵇ ℝ, ∫ ω, D (R ω) * B ω ∂P = ∫ ω, D (R ω) * a (R ω) ∂P)
    (hsq : ∫ ω, B ω ^ 2 ∂P = ∫ ω, a (R ω) ^ 2 ∂P) :
    B =ᵐ[P] fun ω => a (R ω) := by
  -- Split `B` and `a` into nonnegative parts `B + M ≥ 0` and `a + M ≥ 0` to compare finite measures
  let μ₁ : Measure ℝ := (P.withDensity fun ω => ENNReal.ofReal (B ω + M)).map R
  let μ₂ : Measure ℝ := (P.withDensity fun ω => ENNReal.ofReal (a (R ω) + M)).map R
  have hBm' : ∀ ω, 0 ≤ B ω + M := fun ω => by linarith [(abs_le.1 (hB ω)).1]
  have ham' : ∀ ω, 0 ≤ a (R ω) + M := fun ω => by linarith [(abs_le.1 (ha (R ω))).1]
  have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by
    rw [Measure.map_apply hRm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ω, ENNReal.ofReal (B ω + M) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (2 * M) ∂P := lintegral_mono fun ω =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hB ω)).2])
      _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    rw [Measure.map_apply hRm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ ω, ENNReal.ofReal (a (R ω) + M) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (2 * M) ∂P := lintegral_mono fun ω =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (ha (R ω))).2])
      _ < ∞ := by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hint_wd : ∀ {g f : Ω → ℝ}, Measurable g → Measurable f → (∀ ω, 0 ≤ f ω) →
      ∫ ω, g ω ∂(P.withDensity fun ω => ENNReal.ofReal (f ω)) = ∫ ω, g ω * f ω ∂P :=
    fun {g f} _ hfm hf0 => by
      have h := integral_withDensity_eq_integral_toReal_smul (μ := P)
        (f := fun ω => ENNReal.ofReal (f ω)) (g := g)
        (ENNReal.measurable_ofReal.comp hfm) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
      rw [h]
      exact integral_congr_ae (ae_of_all _ fun ω => by
        simp [ENNReal.toReal_ofReal (hf0 ω), mul_comm])
  have hμ_eq : μ₁ = μ₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun D => by
    have hD_i : Integrable (fun ω => D (R ω)) P :=
      .of_bound (D.continuous.measurable.comp hRm).aestronglyMeasurable ‖D‖
        (ae_of_all _ fun ω => D.norm_coe_le_norm _)
    have hDB : Integrable (fun ω => D (R ω) * B ω) P :=
      .of_bound ((D.continuous.measurable.comp hRm).mul hBm).aestronglyMeasurable (‖D‖ * M)
        (ae_of_all _ fun ω => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul (D.norm_coe_le_norm _) (hB ω)
            (abs_nonneg _) (norm_nonneg _))
    have hDa : Integrable (fun ω => D (R ω) * a (R ω)) P :=
      .of_bound ((D.continuous.measurable.comp hRm).mul (ham.comp hRm)).aestronglyMeasurable
        (‖D‖ * M) (ae_of_all _ fun ω => by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul (D.norm_coe_le_norm _) (ha _)
            (abs_nonneg _) (norm_nonneg _))
    have h1 : ∫ r, D r ∂μ₁ = ∫ ω, D (R ω) * (B ω + M) ∂P := by
      rw [integral_map hRm.aemeasurable D.continuous.aestronglyMeasurable]
      exact hint_wd (D.continuous.measurable.comp hRm) (hBm.add_const M) hBm'
    have h2 : ∫ r, D r ∂μ₂ = ∫ ω, D (R ω) * (a (R ω) + M) ∂P := by
      rw [integral_map hRm.aemeasurable D.continuous.aestronglyMeasurable]
      exact hint_wd (D.continuous.measurable.comp hRm) ((ham.comp hRm).add_const M) ham'
    rw [h1, h2]
    simp_rw [mul_add]
    rw [integral_add hDB (hD_i.mul_const M), integral_add hDa (hD_i.mul_const M), hmul D]
  -- Evaluate both equal measures on the bounded measurable function `a`
  have ha_cross : ∫ ω, a (R ω) * B ω ∂P = ∫ ω, a (R ω) ^ 2 ∂P := by
    have h1 : ∫ r, a r ∂μ₁ = ∫ ω, a (R ω) * (B ω + M) ∂P := by
      rw [integral_map hRm.aemeasurable ham.aestronglyMeasurable]
      exact hint_wd (ham.comp hRm) (hBm.add_const M) hBm'
    have h2 : ∫ r, a r ∂μ₂ = ∫ ω, a (R ω) * (a (R ω) + M) ∂P := by
      rw [integral_map hRm.aemeasurable ham.aestronglyMeasurable]
      exact hint_wd (ham.comp hRm) ((ham.comp hRm).add_const M) ham'
    have heq : ∫ ω, a (R ω) * (B ω + M) ∂P = ∫ ω, a (R ω) * (a (R ω) + M) ∂P := by
      rw [← h1, hμ_eq, h2]
    have ha_i : Integrable (fun ω => a (R ω)) P :=
      .of_bound (ham.comp hRm).aestronglyMeasurable M (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact ha _)
    have haB : Integrable (fun ω => a (R ω) * B ω) P :=
      .of_bound ((ham.comp hRm).mul hBm).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (ha _) (hB _) (abs_nonneg _) hM0)
    have ha2 : Integrable (fun ω => a (R ω) ^ 2) P :=
      .of_bound ((ham.comp hRm).pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow, sq, sq]
        exact mul_le_mul (ha _) (ha _) (abs_nonneg _) hM0)
    simp_rw [mul_add] at heq
    rw [integral_add haB (ha_i.mul_const M), integral_add (by simpa only [sq] using ha2)
      (ha_i.mul_const M)] at heq
    simpa only [sq] using add_right_cancel heq
  -- Conclude `∫ (B - a(R))^2 = 0`
  have hB2 : Integrable (fun ω => B ω ^ 2) P :=
    .of_bound (hBm.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow, sq, sq]
      exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hM0)
  have ha2 : Integrable (fun ω => a (R ω) ^ 2) P :=
    .of_bound ((ham.comp hRm).pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_pow, sq, sq]
      exact mul_le_mul (ha _) (ha _) (abs_nonneg _) hM0)
  have haB : Integrable (fun ω => a (R ω) * B ω) P :=
    .of_bound ((ham.comp hRm).mul hBm).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (ha _) (hB _) (abs_nonneg _) hM0)
  have hdiff_i : Integrable (fun ω => (B ω - a (R ω)) ^ 2) P :=
    ((hB2.sub (haB.const_mul 2)).add ha2).congr (ae_of_all _ fun ω => by
      simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hzero : ∫ ω, (B ω - a (R ω)) ^ 2 ∂P = 0 := by
    have : (fun ω => (B ω - a (R ω)) ^ 2) =
        fun ω => (B ω ^ 2 - 2 * (a (R ω) * B ω)) + a (R ω) ^ 2 :=
      funext fun ω => by ring
    rw [this, integral_add (f := fun ω => B ω ^ 2 - 2 * (a (R ω) * B ω)) (g := fun ω => a (R ω) ^ 2)
        (hB2.sub (haB.const_mul 2)) ha2,
      integral_sub (f := fun ω => B ω ^ 2) (g := fun ω => 2 * (a (R ω) * B ω))
        hB2 (haB.const_mul 2),
      integral_const_mul, hsq, ha_cross]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hdiff_i).1 hzero
  exact hae.mono fun ω hω => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

end SpinGlasses
