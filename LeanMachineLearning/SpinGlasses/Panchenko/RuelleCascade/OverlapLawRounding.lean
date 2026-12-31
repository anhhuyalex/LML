/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.Topology.Order.Monotone.Helly
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.CountableSupport
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawSpace
import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.OverlapLawExistence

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

They live on the grid (`ae_roundedCascadeMeasure_mem_grid`) and have atoms at `0` and `1`
(`roundedCascadeMeasure_singleton_ne_zero`).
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

/-- Grid rounding fixes the endpoint `1`. -/
theorem floor_div_grid_one (m : ℕ) :
    max 0 (min 1 ((⌊((m : ℝ) + 1) * 1⌋ : ℝ) / ((m : ℝ) + 1))) = 1 := by
  have h : ((⌊((m : ℝ) + 1) * 1⌋ : ℤ) : ℝ) = (m : ℝ) + 1 := by
    rw [mul_one, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Int.floor_natCast]
    push_cast; ring
  rw [h, div_self (by positivity)]
  simp

/-- Grid rounding converges to the identity on `[0, 1]`, along any grid indices tending to
infinity. -/
theorem tendsto_floor_div_grid {ι : Type*} {l : Filter ι} {m : ι → ℕ} (hm : Tendsto m l atTop)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => max 0 (min 1 ((⌊((m i : ℝ) + 1) * x⌋ : ℝ) / ((m i : ℝ) + 1)))) l (𝓝 x) := by
  have hsub0 : Tendsto (fun i =>
      max 0 (min 1 ((⌊((m i : ℝ) + 1) * x⌋ : ℝ) / ((m i : ℝ) + 1))) - x) l (𝓝 0) :=
    squeeze_zero_norm (fun i => by
      simpa only [Real.norm_eq_abs, comp_apply] using abs_floor_div_grid_sub_le (m i) hx)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm)
  simpa only [sub_add_cancel, zero_add] using hsub0.add_const x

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
    have h2 : 1 + ENNReal.ofReal (1 / ((m : ℝ) + 2)) + ENNReal.ofReal (1 / ((m : ℝ) + 2)) =
        ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2))) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hε.le,
        ← ENNReal.ofReal_add (by linarith) hε.le]
      exact congrArg _ (by ring)
    rw [h2, ← ENNReal.ofReal_mul (inv_nonneg.2 h1.le), inv_mul_cancel₀ h1.ne',
      ENNReal.ofReal_one]⟩

lemma roundedCascadeMeasure_def (μ : ProbabilityMeasure ℝ) (m : ℕ) :
    (roundedCascadeMeasure μ m : Measure ℝ) = ENNReal.ofReal (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ •
      ((μ : Measure ℝ).map (fun x => max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))) +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 0 +
        ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac 1) := rfl

/-- The rounded measures live on the grid `{k / (m + 1) : k ≤ m + 1}`. -/
theorem ae_roundedCascadeMeasure_mem_grid (μ : ProbabilityMeasure ℝ) (m : ℕ) :
    ∀ᵐ x ∂(roundedCascadeMeasure μ m : Measure ℝ),
      x ∈ (Finset.range (m + 2)).image (fun k : ℕ => (k : ℝ) / ((m : ℝ) + 1)) := by
  have hG := ((Finset.range (m + 2)).image fun k : ℕ => (k : ℝ) / ((m : ℝ) + 1)).measurableSet
  have h0 : max 0 (min 1 ((⌊((m : ℝ) + 1) * 0⌋ : ℝ) / ((m : ℝ) + 1))) = 0 := by simp
  have h1 := floor_div_grid_mem_finset m 1
  rw [floor_div_grid_one] at h1
  rw [roundedCascadeMeasure_def]
  refine Measure.ae_smul_measure (ae_add_measure_iff.2 ⟨ae_add_measure_iff.2 ⟨?_, ?_⟩, ?_⟩) _
  · exact (ae_map_iff (monotone_floor_div_grid m).measurable.aemeasurable hG).2
      (.of_forall fun x => floor_div_grid_mem_finset m x)
  · exact Measure.ae_smul_measure ((ae_dirac_iff hG).2
      (h0 ▸ floor_div_grid_mem_finset m 0)) _
  · exact Measure.ae_smul_measure ((ae_dirac_iff hG).2
      h1) _

/-- The rounded measures have atoms at the endpoints `0` and `1`. -/
theorem roundedCascadeMeasure_singleton_ne_zero (μ : ProbabilityMeasure ℝ) (m : ℕ) {x : ℝ}
    (hx : x = 0 ∨ x = 1) : (roundedCascadeMeasure μ m : Measure ℝ) {x} ≠ 0 := by
  have h : (0 : ℝ) < (1 + 2 * (1 / ((m : ℝ) + 2)))⁻¹ := by positivity
  have h' : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  rw [roundedCascadeMeasure_def, smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.ofReal_pos.2 h).ne' fun h0 => ?_
  rcases hx with rfl | rfl <;>
  · simp at h0
    linarith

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
  have hdirac (a : ℝ) : ∫ x, g x ∂(ENNReal.ofReal (1 / ((m : ℝ) + 2)) • Measure.dirac a) =
      1 / ((m : ℝ) + 2) * g a := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hε.le, smul_eq_mul]
  have hmap := integral_map (μ := (μ : Measure ℝ))
    (monotone_floor_div_grid m).measurable.aemeasurable hg.aestronglyMeasurable
  have hsum := integral_add_measure (hint_m.add_measure hint_0) hint_1
  rw [integral_add_measure hint_m hint_0, hmap, hdirac, hdirac] at hsum
  rw [roundedCascadeMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal h1, hsum]
  exact (smul_eq_mul _ _).trans (by ring)

/-- Integrals of uniformly bounded, varying tests converge under grid rounding when their
pullbacks by the rounding maps converge almost everywhere. The added endpoint masses vanish,
also along any subsequence of grid indices tending to infinity. -/
theorem tendsto_integral_roundedCascadeMeasure_of_ae_tendsto {μ : ProbabilityMeasure ℝ}
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {m : ι → ℕ} (hm : Tendsto m l atTop)
    {g : ι → ℝ → ℝ} (hg : ∀ i, Measurable (g i)) {M : ℝ} (hM : ∀ i x, |g i x| ≤ M)
    {φ : ℝ → ℝ} (hφ : ∀ᵐ x ∂(μ : Measure ℝ),
      Tendsto (fun i => g i (max 0 (min 1 ((⌊((m i : ℝ) + 1) * x⌋ : ℝ) / ((m i : ℝ) + 1)))))
        l (𝓝 (φ x))) :
    Tendsto (fun i => ∫ x, g i x ∂(roundedCascadeMeasure μ (m i) : Measure ℝ))
      l (𝓝 (∫ x, φ x ∂(μ : Measure ℝ))) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n => by simp; ring
  have hε0 := hε.comp hm
  have h1 : Tendsto (fun i => (1 + 2 * (1 / ((m i : ℝ) + 2)))⁻¹) l (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hε0.const_mul 2)).inv₀ (by norm_num)
  have h2 : Tendsto (fun i => 1 / ((m i : ℝ) + 2) * (g i 0 + g i 1)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (by simpa only [zero_mul] using hε0.mul_const (M + M))
    have hnonneg : 0 ≤ (1 : ℝ) / ((m i : ℝ) + 2) := by positivity
    rw [norm_mul, Real.norm_of_nonneg hnonneg]
    apply mul_le_mul_of_nonneg_left _ hnonneg
    exact (norm_add_le (g i 0) (g i 1)).trans
      (add_le_add ((Real.norm_eq_abs _).trans_le (hM i 0))
        ((Real.norm_eq_abs _).trans_le (hM i 1)))
  have h3 := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (.of_forall fun i =>
      ((hg i).comp (monotone_floor_div_grid (m i)).measurable).aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun x => (Real.norm_eq_abs _).trans_le (hM i _))
    (integrable_const _) hφ
  exact (by simpa only [add_zero, one_mul, Function.comp_apply] using h1.mul (h3.add h2) :
    Tendsto _ l _).congr fun i => (integral_roundedCascadeMeasure μ (m i) (hg i) (hM i)).symm

theorem tendsto_roundedCascadeMeasure {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (0 : ℝ) 1) :
    Tendsto (roundedCascadeMeasure μ) atTop (𝓝 μ) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).2 fun φ =>
    tendsto_integral_roundedCascadeMeasure_of_ae_tendsto (m := id) tendsto_id
      (g := fun _ => φ) (fun _ => φ.continuous.measurable)
      (fun _ x => (Real.norm_eq_abs _).symm.trans_le (φ.norm_coe_le_norm x)) ?_
  filter_upwards [hμ] with x hx
  exact (φ.continuous.tendsto x).comp (tendsto_floor_div_grid tendsto_id hx)

/-- **Monotone limits of tests on rounded measures.** Let `μ` live on `[0, 1]`, and let each
`φ m` be nondecreasing with values in `[c, B]`. If for every test `Φ j`, jointly continuous and
bounded for second arguments in `[c, B]`, the integrals `∫ Φ j x (φ m x)` against the rounded
measures converge to `v j`, then one nondecreasing `a` with values in `[c, B]` gives all the
limits: `v j = ∫ Φ j x (a x) dμ`. Moreover `a` is the pointwise limit of the rounded functions
`φ m ∘ ρ_m` along a subsequence, so for example `φ m 1` tends to `a 1` along it. -/
theorem exists_monotone_integral_eq_of_tendsto_roundedCascadeMeasure {μ : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (0 : ℝ) 1) {c B : ℝ} {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ m, Monotone (φ m)) (hφB : ∀ m x, φ m x ∈ Icc c B) {J : Type*} {Φ : J → ℝ → ℝ → ℝ}
    (hΦ : ∀ j, Continuous (uncurry (Φ j))) (hΦB : ∀ j, ∃ C, ∀ x, ∀ y ∈ Icc c B, |Φ j x y| ≤ C)
    {v : J → ℝ}
    (hv : ∀ j, Tendsto (fun m => ∫ x, Φ j x (φ m x) ∂(roundedCascadeMeasure μ m : Measure ℝ))
      atTop (𝓝 (v j))) :
    ∃ a : ℝ → ℝ, Monotone a ∧ (∀ x, a x ∈ Icc c B) ∧
      (∀ j, v j = ∫ x, Φ j x (a x) ∂(μ : Measure ℝ)) ∧ ∃ θ : ℕ → ℕ, StrictMono θ ∧
        ∀ x, Tendsto (fun m =>
          φ (θ m) (max 0 (min 1 ((⌊((θ m : ℝ) + 1) * x⌋ : ℝ) / ((θ m : ℝ) + 1))))) atTop
          (𝓝 (a x)) := by
  obtain ⟨θ, hθ, a, hlim⟩ := TauCeti.exists_strictMono_forall_tendsto_of_monotoneOn (s := univ)
    (g := fun m x => φ m (max 0 (min 1 ((⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)))))
    (fun m => ((hφ m).comp (monotone_floor_div_grid m)).monotoneOn _)
    fun m x _ => abs_le_max_abs_abs (hφB m _).1 (hφB m _).2
  replace hlim := fun x => hlim x (mem_univ x)
  have ha : Monotone a := fun x y hxy => le_of_tendsto_of_tendsto' (hlim x) (hlim y) fun m =>
    hφ _ (monotone_floor_div_grid _ hxy)
  have haB : ∀ x, a x ∈ Icc c B := fun x =>
    isClosed_Icc.mem_of_tendsto (hlim x) (.of_forall fun m => hφB _ _)
  refine ⟨a, ha, haB, fun j => ?_, θ, hθ, hlim⟩
  obtain ⟨C, hC⟩ := hΦB j
  refine tendsto_nhds_unique ((hv j).comp hθ.tendsto_atTop) ?_
  exact tendsto_integral_roundedCascadeMeasure_of_ae_tendsto hθ.tendsto_atTop
    (fun m => (hΦ j).measurable.comp (measurable_id.prodMk (hφ (θ m)).measurable))
    (fun m x => hC x _ (hφB _ x))
    (by
      filter_upwards [hμ] with x hx
      exact ((hΦ j).tendsto (x, a x)).comp
        ((tendsto_floor_div_grid hθ.tendsto_atTop hx).prodMk_nhds (hlim x)))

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
  let G : Finset ℝ :=
    (Finset.range (m + 2)).image (fun k : ℕ => (k : ℝ) / ((m : ℝ) + 1))
  let S : Finset ℝ := {x ∈ G | (roundedCascadeMeasure μ m : Measure ℝ) {x} ≠ 0}
  have h0G : (0 : ℝ) ∈ G := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  have h1G : (1 : ℝ) ∈ G := Finset.mem_image.2 ⟨m + 1, Finset.mem_range.2 (by omega), by
    push_cast; field_simp⟩
  have h0S : (0 : ℝ) ∈ S := Finset.mem_filter.2 ⟨h0G,
    roundedCascadeMeasure_singleton_ne_zero μ m (.inl rfl)⟩
  have h1S : (1 : ℝ) ∈ S := Finset.mem_filter.2 ⟨h1G,
    roundedCascadeMeasure_singleton_ne_zero μ m (.inr rfl)⟩
  have hSI : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hx).1
    have hk' : k ≤ m + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    refine ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2 ?_⟩
    exact_mod_cast hk'
  have haeS : ∀ᵐ x ∂(roundedCascadeMeasure μ m : Measure ℝ), x ∈ (S : Set ℝ) :=
    (ae_mem_and_measure_singleton_ne_zero G.countable_toSet
      (ae_roundedCascadeMeasure_mem_grid μ m)).mono fun _ hx =>
      Finset.mem_filter.2 hx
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

/-- The arrays of the atom-preserving rounded cascades converge weakly to the original
Ghirlanda–Guerra overlap law. Their two-replica marginals are exactly the rounded measures,
including the added endpoint masses. -/
theorem exists_tendsto_roundedCascade_overlapLaw {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ))) :
    ∃ Γ' : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ), Tendsto Γ' atTop (𝓝 Γ) ∧
      ∀ m, IsGhirlandaGuerraOverlapLaw 1 (Γ' m : Measure (ℕ → ℕ → ℝ)) ∧
        (Γ' m).map (fun R => R 0 1) = roundedCascadeMeasure (Γ.map fun R => R 0 1) m ∧
        ∃ (r : ℕ) (ζ q : ℕ → ℝ), (∀ p < r, 0 < ζ p) ∧ (∀ p < r, ζ p < 1) ∧
          StrictMonoOn ζ (Iio r) ∧ StrictMonoOn q (Iic r) ∧ q 0 = 0 ∧ q r = 1 ∧
          ((Γ' m : Measure (ℕ → ℕ → ℝ)).map fun R => R 0 1) =
            Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
              ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
                Measure.dirac (q p)) := by
  choose r ζ q Γ' hζ0 hζ1 hζ hq hq0 hqr hΓ' hround hdirac using
    fun m => exists_cascade_of_roundedCascadeMeasure (Γ.map fun R => R 0 1) m
  have hmap m : (Γ' m).map (fun R => R 0 1) = roundedCascadeMeasure (Γ.map fun R => R 0 1) m :=
    ProbabilityMeasure.toMeasure_injective (hround m)
  have hsupp : ∀ᵐ x ∂(Γ.map (fun R => R 0 1) : Measure ℝ), x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Icc).2
      hΓ.ae_apply_zero_one_mem_Icc
  have hlim := tendsto_of_tendsto_map_apply_zero_one hΓ' hΓ
    (by simpa only [hmap] using tendsto_roundedCascadeMeasure hsupp)
  exact ⟨Γ', hlim, fun m => ⟨hΓ' m, hmap m, r m, ζ m, q m, hζ0 m, hζ1 m, hζ m, hq m,
    hq0 m, hqr m, hdirac m⟩⟩

end SpinGlasses
