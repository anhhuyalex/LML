/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Sigmoidal activations

## Main results

* `Sigmoidal.exists_sum_sub_le` : on a compact interval every continuous function is uniformly close
  to a combination of rescaled and translated copies of a sigmoidal function.
* `Sigmoidal.measure_ext` : a finite measure is determined by its integrals against the functions
  `σ(⟪w, x⟫ + b)`. This is the uniqueness statement in Cybenko's proof of universal approximation.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology RealInnerProductSpace

namespace Approximation

/-! ### Universal approximation on an interval -/

/-- A sigmoidal function is bounded. -/
theorem Sigmoidal.exists_abs_le {σ : ℝ → ℝ} (hσ : Sigmoidal σ) : ∃ M, ∀ z, |σ z| ≤ M := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hσ.tendsto_atTop.abs.eventually_le_const
    (show |(1 : ℝ)| < 2 by norm_num))
  obtain ⟨B, hB⟩ := eventually_atBot.1 (hσ.tendsto_atBot.abs.eventually_le_const
    (show |(0 : ℝ)| < 2 by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := B) (b := A)).exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  refine ⟨max 2 C, fun z => ?_⟩
  rcases le_total A z with h | h
  · exact (hA z h).trans (le_max_left _ _)
  rcases le_total z B with h' | h'
  · exact (hB z h').trans (le_max_left _ _)
  · exact (hC z ⟨h', h⟩).trans (le_max_right _ _)

/-- After a rescaling a sigmoidal function is close to a step function away from the step. -/
private lemma Sigmoidal.exists_scale {σ : ℝ → ℝ} (hσ : Sigmoidal σ) {θ h : ℝ} (hθ : 0 < θ)
    (hh : 0 < h) : ∃ K, |σ K - 1| ≤ θ ∧ (∀ y, h ≤ y → |σ (K * y) - 1| ≤ θ) ∧
      ∀ y, y ≤ -h → |σ (K * y)| ≤ θ := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (hσ.tendsto_atTop.eventually (Metric.closedBall_mem_nhds 1 hθ))
  obtain ⟨B, hB⟩ := eventually_atBot.1
    (hσ.tendsto_atBot.eventually (Metric.closedBall_mem_nhds 0 hθ))
  simp only [Real.dist_eq, sub_zero] at hA hB
  obtain ⟨R, hR⟩ : ∃ R, R = max (max A (-B)) 1 := ⟨_, rfl⟩
  have hRA : A ≤ R := hR ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hRB : -B ≤ R := hR ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := hR ▸ le_max_right _ _
  have hK : R ≤ max R (R / h) * h := by
    rw [← div_le_iff₀ hh]
    exact le_max_right _ _
  have hK0 : 0 ≤ max R (R / h) := (zero_le_one.trans hR1).trans (le_max_left _ _)
  refine ⟨max R (R / h), hA _ (hRA.trans (le_max_left _ _)), fun y hy => hA _ ?_,
    fun y hy => hB _ ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hy hK0]
  · nlinarith [mul_le_mul_of_nonneg_left hy hK0]

/-- The grid point to the left of a point of `[a, a + n h]`. -/
private lemma exists_grid_interval {a h x : ℝ} {n : ℕ} (hn : n ≠ 0) (h0 : a ≤ x)
    (h1 : x ≤ a + n * h) : ∃ j < n, a + j * h ≤ x ∧ x ≤ a + (j + 1 : ℕ) * h := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases le_total x (a + n * h) with h | h
    · rcases eq_or_ne n 0 with rfl | hn
      · exact ⟨0, one_pos, by simpa using h0, h1⟩
      · obtain ⟨j, hj, hjx⟩ := ih hn h
        exact ⟨j, hj.trans n.lt_succ_self, hjx⟩
    · exact ⟨n, n.lt_succ_self, h, h1⟩

/-- Summation by parts with approximate steps. If the factor `s i` is close to `1` for `i < j` and
close to `0` for `i ≥ j + 2`, then `G 0 + ∑ i < n, (G (i + 1) - G i) s i` is close to `G j`. -/
private lemma abs_add_sum_sub_mul_sub_le {n j : ℕ} (hj : j < n) {G s : ℕ → ℝ} {η M : ℝ}
    (hG : ∀ i < n, |G (i + 1) - G i| ≤ η) (hs : ∀ i, |s i| ≤ M)
    (h1 : ∀ i < j, |s i - 1| ≤ 1 / n) (h0 : ∀ i, j + 2 ≤ i → |s i| ≤ 1 / n) :
    |G 0 + ∑ i ∈ range n, (G (i + 1) - G i) * s i - G j| ≤ η * (2 * M + 3) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hM : 0 ≤ M := (abs_nonneg _).trans (hs 0)
  have hη : 0 ≤ η := (abs_nonneg _).trans (hG j hj)
  have htel : ∑ i ∈ range n, (G (i + 1) - G i) * (if i < j then 1 else 0) = G j - G 0 := by
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [show (range n).filter (· < j) = range j by ext i; simp; omega, sum_range_sub]
  have hterm : ∀ i ∈ range n, |(G (i + 1) - G i) * (s i - if i < j then 1 else 0)| ≤
      η * (1 / n + if i ∈ ({j, j + 1} : Finset ℕ) then M + 1 else 0) := by
    intro i hi
    rw [abs_mul]
    refine mul_le_mul (hG i (mem_range.1 hi)) ?_ (abs_nonneg _) hη
    have hn1 : (0 : ℝ) ≤ 1 / n := by positivity
    split_ifs with hij h2 h2
    · linarith [h1 i hij]
    · linarith [h1 i hij]
    · linarith [sub_zero (s i) ▸ hs i]
    · simp only [mem_insert, mem_singleton, not_or] at h2
      rw [add_zero, sub_zero]
      exact h0 i (by omega)
  have hsum : ∑ i ∈ range n, η * (1 / n + if i ∈ ({j, j + 1} : Finset ℕ) then M + 1 else 0) ≤
      η * (2 * M + 3) := by
    have hcount : ∑ i ∈ range n, η * (1 / n + if i ∈ ({j, j + 1} : Finset ℕ) then M + 1 else 0) =
        η * (1 + #(range n ∩ {j, j + 1}) * (M + 1)) := by
      simp only [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        mul_one_div_cancel hn.ne', sum_ite_mem]
      ring
    rw [hcount]
    have : (#(range n ∩ {j, j + 1}) : ℝ) ≤ 2 := by
      exact_mod_cast (card_le_card inter_subset_right).trans card_le_two
    refine mul_le_mul_of_nonneg_left ?_ hη
    nlinarith
  rw [show G 0 + ∑ i ∈ range n, (G (i + 1) - G i) * s i - G j =
      ∑ i ∈ range n, (G (i + 1) - G i) * (s i - if i < j then 1 else 0) by
    simp only [mul_sub, sum_sub_distrib] at htel ⊢
    linarith]
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)).trans hsum

/-- On a compact interval every continuous function is uniformly close to a combination of a
constant `σ K` and of functions `σ (K (x - t))`. The combination is the step function of `g` on a
fine grid, with the steps replaced by copies of `σ`. -/
theorem Sigmoidal.exists_sum_sub_le {σ : ℝ → ℝ} (hσ : Sigmoidal σ) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg : ContinuousOn g (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c t : ℕ → ℝ) (c₀ K : ℝ), ∀ x ∈ Set.Icc a b,
      |c₀ * σ K + ∑ i ∈ range n, c i * σ (K * (x - t i)) - g x| ≤ ε := by
  obtain ⟨M, hM⟩ := hσ.exists_abs_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (2 * M + 5) := ⟨_, rfl⟩
  have hη0 : 0 < η := hη ▸ by positivity
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη0
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : (0 : ℝ) < n := (div_pos (sub_pos.2 hab) hδ).trans hn
  obtain ⟨h, hh⟩ : ∃ h, h = (b - a) / n := ⟨_, rfl⟩
  have hh0 : 0 < h := hh ▸ div_pos (sub_pos.2 hab) hn0
  have hhδ : h ≤ δ := by
    rw [hh, div_le_iff₀ hn0, mul_comm]
    exact ((div_lt_iff₀ hδ).1 hn).le
  have hb : a + n * h = b := by rw [hh]; field_simp; ring
  obtain ⟨K, hK, hK1, hK2⟩ := hσ.exists_scale (θ := min (1 / n) (η / (|g a| + 1)))
    (by positivity) hh0
  have hstep {k l : ℕ} (hkl : k ≤ l) : a + k * h ≤ a + l * h := by gcongr
  have ht {i : ℕ} (hi : i ≤ n) : a + i * h ∈ Set.Icc a b :=
    ⟨by simpa using hstep i.zero_le, hb ▸ hstep hi⟩
  refine ⟨n, fun i => g (a + (i + 1 : ℕ) * h) - g (a + i * h), fun i => a + i * h, g a, K,
    fun x hx => ?_⟩
  obtain ⟨j, hj, hjx, hxj⟩ := exists_grid_interval (by exact_mod_cast hn0.ne') hx.1 (hb ▸ hx.2)
  have h1 : |g a * (σ K - 1)| ≤ η := by
    rw [abs_mul]
    calc |g a| * |σ K - 1| ≤ (|g a| + 1) * (η / (|g a| + 1)) := by
          gcongr
          · linarith
          · exact hK.trans (min_le_right _ _)
      _ = η := by field_simp
  have h2 : |g (a + j * h) - g x| ≤ η := by
    refine hgδ _ (ht hj.le) _ hx ?_
    rw [Real.dist_eq, abs_le]
    push_cast at hxj
    constructor <;> linarith
  have h3 := abs_add_sum_sub_mul_sub_le hj (G := fun i => g (a + i * h)) (η := η)
    (s := fun i => σ (K * (x - (a + i * h)))) (fun i hi => hgδ _ (ht hi) _ (ht hi.le) (by
      rw [Real.dist_eq, abs_le]; push_cast; constructor <;> linarith)) (fun i => hM _)
    (fun i hi => (hK1 _ (by
      have := hstep (Nat.succ_le_of_lt hi); push_cast at this; linarith)).trans (min_le_left _ _))
    (fun i hi => (hK2 _ (by have := hstep hi; push_cast at this hxj; linarith)).trans
      (min_le_left _ _))
  simp only [Nat.cast_zero, zero_mul, add_zero] at h3
  have h5 : η * (2 * M + 5) = ε := by rw [hη]; field_simp
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-! ### Uniqueness of measures -/

/-- **A finite measure is determined by its integrals against `σ(⟪w, x⟫ + b)`**, for a sigmoidal
`σ`. For the positive and the negative part of a finite signed measure `μ` this says that `μ = 0` if
all integrals `∫ σ(⟪w, x⟫ + b) dμ` are `0`. -/
theorem Sigmoidal.measure_ext {σ : ℝ → ℝ} (hσ : Sigmoidal σ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w b, ∫ x, σ (⟪w, x⟫ + b) ∂μ = ∫ x, σ (⟪w, x⟫ + b) ∂ν) : μ = ν := by
  obtain ⟨M, hM⟩ := hσ.exists_abs_le
  -- the integrals of `σ (n² (⟪w, x⟫ - c) + n)` converge to the measure of a closed half-space
  have key (ρ : Measure E) [IsFiniteMeasure ρ] (w : E) (c : ℝ) :
      Tendsto (fun n : ℕ => ∫ x, σ (⟪((n : ℝ) ^ 2) • w, x⟫ + (n - n ^ 2 * c)) ∂ρ) atTop
        (𝓝 (ρ.real {x | c ≤ ⟪w, x⟫})) := by
    have hm : MeasurableSet {x | c ≤ ⟪w, x⟫} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← integral_indicator_one hm]
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hσ.continuous.comp (by fun_prop)).aestronglyMeasurable) (integrable_const M)
      (fun n => .of_forall fun x => hM _) (.of_forall fun x => ?_)
    have e (n : ℕ) : ⟪((n : ℝ) ^ 2) • w, x⟫ + (n - n ^ 2 * c) = n * (n * (⟪w, x⟫ - c) + 1) := by
      rw [real_inner_smul_left]
      ring
    simp only [e]
    have hn := tendsto_natCast_atTop_atTop (R := ℝ)
    by_cases hx : c ≤ ⟪w, x⟫
    · rw [Set.indicator_of_mem hx]
      refine hσ.tendsto_atTop.comp (tendsto_atTop_mono (fun n => ?_) hn)
      exact le_mul_of_one_le_right n.cast_nonneg
        (by nlinarith [mul_nonneg n.cast_nonneg (sub_nonneg.2 hx)])
    · rw [Set.indicator_of_notMem hx]
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (⟪w, x⟫ - c) + 1) atTop atBot :=
        tendsto_atBot_add_const_right _ _ (hn.atTop_mul_const_of_neg (sub_neg.2 (not_le.1 hx)))
      exact hσ.tendsto_atBot.comp (hn.atTop_mul_atBot₀ h1)
  have hproj (w : E) : μ.map (⟪·, w⟫) = ν.map (⟪·, w⟫) := by
    refine Measure.ext_of_Ici _ _ fun c => ?_
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici,
      Measure.map_apply (by fun_prop) measurableSet_Ici]
    have h2 := tendsto_nhds_unique (key μ w c) (by simpa only [h] using key ν w c)
    simp only [real_inner_comm] at h2 ⊢
    exact (measureReal_eq_measureReal_iff).1 h2
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have e (ρ : Measure E) : charFun ρ t = charFun (ρ.map (⟪·, t⟫)) (1 : ℝ) := by
    simpa using charFun_map_eq_charFun_map_inner_one (μ := ρ) (Y := id) aemeasurable_id t
  rw [e, e, hproj]

end Approximation

end
