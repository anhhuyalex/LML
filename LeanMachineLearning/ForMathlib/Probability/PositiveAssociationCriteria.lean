/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PositiveAssociation
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import TauCeti.Topology.Order.OrderClosed

/-!
# Criteria for positive association

By definition, a probability measure is positively associated if bounded increasing measurable
functions are nonnegatively correlated. It suffices to check this for smaller classes: increasing
events, closed increasing events, and continuous increasing functions with values in `[0, 1]`.

## Main results

* `ProbabilityTheory.integral_mul_integral_le_of_tendsto`: the inequality passes to limits.
* `ProbabilityTheory.IsPositivelyAssociated.of_forall_isUpperSet`: increasing events.
* `ProbabilityTheory.IsPositivelyAssociated.of_forall_isCompact`: increasing hulls of compact sets.
* `ProbabilityTheory.IsPositivelyAssociated.of_forall_isClosed_isUpperSet`: closed increasing
  events, for measures that are inner regular with respect to compact sets.
* `ProbabilityTheory.IsPositivelyAssociated.of_forall_continuous`: continuous functions, in an
  ordered normed group.

## References

* J. D. Esary, F. Proschan and D. W. Walkup, *Association of random variables, with applications*,
  Ann. Math. Statist. 38 (1967), Section 3.
-/

open Filter MeasureTheory Set
open scoped Topology NNReal

public section

namespace ProbabilityTheory

/-- The inequality `∫ f * ∫ g ≤ ∫ f g` passes to pointwise limits of uniformly bounded functions. -/
theorem integral_mul_integral_le_of_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {u v : ℕ → α → ℝ} {f g : α → ℝ} {C D : ℝ}
    (hum : ∀ n, AEStronglyMeasurable (u n) μ) (hvm : ∀ n, AEStronglyMeasurable (v n) μ)
    (hu : ∀ n, ∀ᵐ x ∂μ, |u n x| ≤ C) (hv : ∀ n, ∀ᵐ x ∂μ, |v n x| ≤ D)
    (hlu : ∀ᵐ x ∂μ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)))
    (hlv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ v n x) atTop (𝓝 (g x)))
    (h : ∀ n, (∫ x, u n x ∂μ) * ∫ x, v n x ∂μ ≤ ∫ x, u n x * v n x ∂μ) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ := by
  refine le_of_tendsto_of_tendsto'
    ((tendsto_integral_of_dominated_convergence (fun _ ↦ C) hum (integrable_const _) hu hlu).mul
      (tendsto_integral_of_dominated_convergence (fun _ ↦ D) hvm (integrable_const _) hv hlv))
    (tendsto_integral_of_dominated_convergence (fun _ ↦ C * D) (fun n ↦ (hum n).mul (hvm n))
      (integrable_const _) (fun n ↦ ?_) ?_) h
  · filter_upwards [hu n, hv n] with x hx hy
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  · filter_upwards [hlu, hlv] with x hx hy using hx.mul hy

namespace IsPositivelyAssociated

variable {α : Type*} [Preorder α] [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

omit [Preorder α] in
/-- The inequality for averages of indicators is the average of the inequalities for the events. -/
private theorem integral_mul_le_average {n : ℕ} {A B : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k))
    (hB : ∀ k, MeasurableSet (B k)) (h : ∀ k l, μ.real (A k) * μ.real (B l) ≤ μ.real (A k ∩ B l)) :
    (∫ x, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (A k).indicator 1 x ∂μ) *
        ∫ x, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (B k).indicator 1 x ∂μ ≤
      ∫ x, ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (A k).indicator 1 x) *
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (B k).indicator 1 x) ∂μ := by
  have hi {S : Set α} (hS : MeasurableSet S) : Integrable (S.indicator (1 : α → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have hs {A : ℕ → Set α} (hA : ∀ k, MeasurableSet (A k)) :
      ∫ x, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (A k).indicator 1 x ∂μ =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, μ.real (A k) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hi (hA k)]
    simp_rw [integral_indicator_one (hA _)]
  have hp (x : α) : ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (A k).indicator 1 x) *
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (B k).indicator 1 x) = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ *
        ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, (A k ∩ B l).indicator 1 x := by
    simp only [inter_indicator_one, Pi.mul_apply, ← Finset.sum_mul_sum]
    ring
  simp_rw [hp]
  rw [hs hA, hs hB, mul_mul_mul_comm, Finset.sum_mul_sum]
  rw [integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi ((hA k).inter (hB l))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  rw [integral_finsetSum _ fun l _ ↦ hi ((hA k).inter (hB l))]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [integral_indicator_one ((hA k).inter (hB l))]
  exact h k l

/-- The case of functions with values in `[0, 1]`: approximate `f` by the average of the indicators
of the events `{k < n f}`, `k < n`. -/
private theorem integral_mul_le_of_mem_Icc (h : ∀ S T : Set α, MeasurableSet S → MeasurableSet T →
      IsUpperSet S → IsUpperSet T → μ.real S * μ.real T ≤ μ.real (S ∩ T)) {f g : α → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ := by
  let L (f : α → ℝ) (n k : ℕ) : Set α := {x | (k : ℝ) < f x * n}
  let u (f : α → ℝ) (n : ℕ) (x : α) : ℝ :=
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (L f n k).indicator 1 x
  have hLm {f : α → ℝ} (hfm : Measurable f) (n k : ℕ) : MeasurableSet (L f n k) :=
    measurableSet_lt measurable_const (hfm.mul_const _)
  have hLu {f : α → ℝ} (hf : Monotone f) (n k : ℕ) : IsUpperSet (L f n k) := fun x y hxy hx ↦
    hx.trans_le (mul_le_mul_of_nonneg_right (hf hxy) (Nat.cast_nonneg _))
  have hle {f : α → ℝ} (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (n : ℕ) (x : α) : ⌈f x * n⌉₊ ≤ n :=
    Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg _) (hf1 x).2)
  have hu {f : α → ℝ} (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (n : ℕ) (x : α) :
      u f n x = ⌈f x * n⌉₊ / n := by
    have hf : (Finset.range n).filter (fun k ↦ x ∈ L f n k) = Finset.range ⌈f x * n⌉₊ := by
      ext k
      simp only [L, Finset.mem_filter, Finset.mem_range, mem_ofPred_eq, ← Nat.lt_ceil]
      exact ⟨And.right, fun hk ↦ ⟨hk.trans_le (hle hf1 n x), hk⟩⟩
    simp only [u, indicator_apply, Pi.one_apply, Finset.sum_boole, hf, Finset.card_range,
      inv_mul_eq_div]
  have hu1 {f : α → ℝ} (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (n : ℕ) : ∀ᵐ x ∂μ, |u f n x| ≤ 1 :=
    ae_of_all _ fun x ↦ by
      rw [hu hf1, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by exact_mod_cast hle hf1 n x) (Nat.cast_nonneg _)
  have hum {f : α → ℝ} (hfm : Measurable f) (n : ℕ) : AEStronglyMeasurable (u f n) μ :=
    ((Finset.measurable_fun_sum _ fun k _ ↦
      measurable_one.indicator (hLm hfm n k)).const_mul _).aestronglyMeasurable
  have hlim {f : α → ℝ} (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ u f n x) atTop (𝓝 (f x)) := ae_of_all _ fun x ↦ by
    simp_rw [hu hf1]
    exact (tendsto_nat_ceil_mul_div_atTop (hf1 x).1).comp tendsto_natCast_atTop_atTop
  exact integral_mul_integral_le_of_tendsto (hum hfm) (hum hgm) (hu1 hf1) (hu1 hg1) (hlim hf1)
    (hlim hg1) fun n ↦ integral_mul_le_average (hLm hfm n) (hLm hgm n) fun k l ↦
      h _ _ (hLm hfm n k) (hLm hgm n l) (hLu hf n k) (hLu hg n l)

/-- **Increasing events suffice.** If increasing events are nonnegatively correlated, then so are
bounded increasing functions. -/
theorem of_forall_isUpperSet (h : ∀ S T : Set α, MeasurableSet S → MeasurableSet T →
      IsUpperSet S → IsUpperSet T → μ.real S * μ.real T ≤ μ.real (S ∩ T)) :
    IsPositivelyAssociated μ := by
  intro f g hf hg hfm hgm ⟨C, hC⟩ ⟨D, hD⟩
  -- Rescale both functions to `[0, 1]`.
  obtain ⟨M, hM, hCM, hDM⟩ : ∃ M : ℝ, 0 < M ∧ C ≤ M ∧ D ≤ M :=
    ⟨max (max C D) 1, by positivity, by simp, by simp⟩
  have hfi : Integrable f μ := .of_bound hfm.aestronglyMeasurable C (ae_of_all _ hC)
  have hgi : Integrable g μ := .of_bound hgm.aestronglyMeasurable D (ae_of_all _ hD)
  have hfgi : Integrable (fun x ↦ f x * g x) μ := hgi.bdd_mul hfm.aestronglyMeasurable
    (ae_of_all _ hC)
  have hs {f : α → ℝ} (hf : ∀ x, |f x| ≤ M) (x : α) : (2 * M)⁻¹ * (f x + M) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hf x)
    rw [← div_eq_inv_mul]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hm {f : α → ℝ} (hf : Monotone f) : Monotone fun x ↦ (2 * M)⁻¹ * (f x + M) := fun x y hxy ↦
    mul_le_mul_of_nonneg_left (by linarith [hf hxy]) (by positivity)
  have key := integral_mul_le_of_mem_Icc h (hm hf) (hm hg) ((hfm.add_const M).const_mul _)
    ((hgm.add_const M).const_mul _) (hs fun x ↦ (hC x).trans hCM) (hs fun x ↦ (hD x).trans hDM)
  have hprod (x : α) : (2 * M)⁻¹ * (f x + M) * ((2 * M)⁻¹ * (g x + M)) =
      (2 * M)⁻¹ * (2 * M)⁻¹ * (f x * g x + (M * f x + (M * g x + M * M))) := by ring
  have hg' : Integrable (fun x ↦ M * g x + M * M) μ := (hgi.const_mul M).add (integrable_const _)
  have hf' : Integrable (fun x ↦ M * f x + (M * g x + M * M)) μ := (hfi.const_mul M).add hg'
  simp_rw [hprod, integral_const_mul] at key
  rw [integral_add hfi (integrable_const M), integral_add hgi (integrable_const M),
    integral_add hfgi hf'] at key
  rw [integral_add (hfi.const_mul M) hg',
    integral_add (hgi.const_mul M) (integrable_const _)] at key
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at key
  have h2 : 0 < (2 * M)⁻¹ * (2 * M)⁻¹ := by positivity
  rw [mul_mul_mul_comm, mul_le_mul_iff_right₀ h2] at key
  linarith

/-- **Increasing hulls of compact sets suffice** for a measure that is inner regular with respect to
compact sets. -/
theorem of_forall_isCompact [TopologicalSpace α] [μ.InnerRegularCompactLTTop]
    (h : ∀ K L : Set α, IsCompact K → IsCompact L →
      μ.real (upperClosure K : Set α) * μ.real (upperClosure L : Set α) ≤
        μ.real (upperClosure K ∩ upperClosure L : Set α)) : IsPositivelyAssociated μ := by
  refine of_forall_isUpperSet fun S T hS hT hSu hTu ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Approximate an increasing event from inside by the increasing hull of a compact set.
  have happ {S : Set α} (hS : MeasurableSet S) (hSu : IsUpperSet S) :
      ∃ K : Set α, IsCompact K ∧ (upperClosure K : Set α) ⊆ S ∧
        μ.real S ≤ μ.real (upperClosure K : Set α) + ε / 2 := by
    obtain ⟨K, hKS, hK, h⟩ := hS.exists_isCompact_lt_add (measure_ne_top μ S)
      (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
    refine ⟨K, hK, upperClosure_min hKS hSu, ?_⟩
    have h1 : μ.real S ≤ μ.real K + ε / 2 := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (half_pos hε).le,
        ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
      exact ENNReal.toReal_mono (by finiteness) h.le
    exact h1.trans (add_le_add_left (measureReal_mono subset_upperClosure) _)
  obtain ⟨K, hK, hKS, hK'⟩ := happ hS hSu
  obtain ⟨L, hL, hLT, hL'⟩ := happ hT hTu
  have h1 := h K L hK hL
  have h2 : μ.real (upperClosure K ∩ upperClosure L : Set α) ≤ μ.real (S ∩ T) :=
    measureReal_mono (inter_subset_inter hKS hLT)
  have h3 : μ.real S * μ.real T ≤ (μ.real (upperClosure K : Set α) + ε / 2) * μ.real T := by gcongr
  have h4 : μ.real (upperClosure K : Set α) * μ.real T ≤
      μ.real (upperClosure K : Set α) * (μ.real (upperClosure L : Set α) + ε / 2) := by gcongr
  have h5 : μ.real (upperClosure K : Set α) * (ε / 2) ≤ ε / 2 :=
    mul_le_of_le_one_left (by linarith) measureReal_le_one
  have h6 : ε / 2 * μ.real T ≤ ε / 2 := mul_le_of_le_one_right (by linarith) measureReal_le_one
  linarith

/-- **Closed increasing events suffice** for a measure that is inner regular with respect to compact
sets: the increasing hull of a compact set is closed. -/
theorem of_forall_isClosed_isUpperSet [TopologicalSpace α] [OrderClosedTopology α]
    [μ.InnerRegularCompactLTTop]
    (h : ∀ S T : Set α, IsClosed S → IsClosed T → IsUpperSet S → IsUpperSet T →
      μ.real S * μ.real T ≤ μ.real (S ∩ T)) : IsPositivelyAssociated μ :=
  of_forall_isCompact fun K L hK hL ↦ h _ _ hK.isClosed_upperClosure hL.isClosed_upperClosure
    (upperClosure K).upper (upperClosure L).upper

/-- **Continuous functions suffice.** In an ordered normed group it is enough to check the
inequality for continuous increasing functions with values in `[0, 1]`. -/
theorem of_forall_continuous {E : Type*} [NormedAddCommGroup E] [Preorder E] [IsOrderedAddMonoid E]
    [OrderClosedTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    (h : ∀ f g : E → ℝ, Monotone f → Monotone g → Continuous f → Continuous g →
      (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      (∫ x, f x ∂μ) * ∫ x, g x ∂μ ≤ ∫ x, f x * g x ∂μ) : IsPositivelyAssociated μ := by
  refine of_forall_isClosed_isUpperSet fun S T hS hT hSu hTu ↦ ?_
  have hδ (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  let u (S : Set E) (n : ℕ) (x : E) : ℝ := thickenedIndicator (hδ n) S x
  -- The distance to an increasing set is decreasing, since translations are isometries.
  have hum {S : Set E} (hS : IsUpperSet S) (n : ℕ) : Monotone (u S n) := fun x y hxy ↦ by
    refine NNReal.coe_le_coe.2 (thickenedIndicator_mono_infEDist (hδ n) ?_)
    refine Metric.le_infEDist.2 fun z hz ↦ ?_
    have hz' : z + (y - x) ∈ S := hS (le_add_of_nonneg_right (sub_nonneg.2 hxy)) hz
    refine (Metric.infEDist_le_edist_of_mem hz').trans_eq ?_
    rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]
    congr 1
    abel
  have huc (S : Set E) (n : ℕ) : Continuous (u S n) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hδ n) S).continuous
  have hu1 (S : Set E) (n : ℕ) (x : E) : u S n x ∈ Icc (0 : ℝ) 1 :=
    ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (thickenedIndicator_le_one (hδ n) S x)⟩
  have hlim {S : Set E} (hS : IsClosed S) (x : E) :
      Tendsto (fun n ↦ u S n x) atTop (𝓝 (S.indicator 1 x)) := by
    have := (tendsto_pi_nhds.1 (thickenedIndicator_tendsto_indicator_closure hδ
      tendsto_one_div_add_atTop_nhds_zero_nat S)) x
    rw [hS.closure_eq] at this
    convert NNReal.tendsto_coe.2 this using 2
    by_cases hx : x ∈ S <;> simp [hx]
  have hu2 (S : Set E) (n : ℕ) : ∀ᵐ x ∂μ, |u S n x| ≤ 1 :=
    ae_of_all _ fun x ↦ (abs_of_nonneg (hu1 S n x).1).trans_le (hu1 S n x).2
  have := integral_mul_integral_le_of_tendsto (fun n ↦ (huc S n).aestronglyMeasurable)
    (fun n ↦ (huc T n).aestronglyMeasurable) (hu2 S) (hu2 T) (ae_of_all _ (hlim hS))
    (ae_of_all _ (hlim hT))
    fun n ↦ h _ _ (hum hSu n) (hum hTu n) (huc S n) (huc T n) (hu1 S n) (hu1 T n)
  have hST (x : E) : S.indicator (1 : E → ℝ) x * T.indicator 1 x = (S ∩ T).indicator 1 x := by
    rw [inter_indicator_one, Pi.mul_apply]
  simp_rw [hST] at this
  rwa [integral_indicator_one hS.measurableSet, integral_indicator_one hT.measurableSet,
    integral_indicator_one (hS.inter hT).measurableSet] at this

end IsPositivelyAssociated

end ProbabilityTheory
