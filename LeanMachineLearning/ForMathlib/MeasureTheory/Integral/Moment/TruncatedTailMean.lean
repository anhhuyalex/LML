/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# The mean of a truncated random variable from a bounded range of its tail

Let `V` be a random variable whose tail satisfies `P (t ≤ V) ≤ C t ^ (-r)` for `L ≤ t ≤ T`, with an
exponent `r > 1`. Nothing is assumed for `t > T`. Then the mean of `min K V` on the event `L ≤ V` is
at most `C r / (r - 1) L ^ (1 - r) + K C T ^ (-r)`. The first term is small for large `L`, and the
second one is small if `T ^ r` is large compared with `K`.

In the applications `V = -log Y` for a random variable `Y` with values in `(0, 1]`, and `K` is a
bound for `V` that comes from a truncation of `Y`.

## Main results

* `MeasureTheory.setIntegral_min_le_of_tail_le`: the bound.
* `MeasureTheory.integral_sq_le_of_tail_le`: the second moment of a bounded variable.
* `MeasureTheory.integral_exp_mul_le_of_tail_le`: the exponential moment of a bounded variable.
-/

public section

open Set

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → ℝ}
  {C K L T r : ℝ}

/-- The integral of the tail bound: `C L ^ (-r)` on `(0, L]` and `C t ^ (-r)` on `(L, T]`. -/
private theorem setIntegral_Ioc_le_of_tail_le {g : ℝ → ℝ} (hC : 0 ≤ C) (hL : 0 < L)
    (hLT : L ≤ T) (hr : 1 < r) (h1 : ∀ t ∈ Ioc 0 L, g t ≤ C * L ^ (-r))
    (h2 : ∀ t ∈ Ioc L T, g t ≤ C * t ^ (-r)) (hgi : IntegrableOn g (Ioc 0 T)) :
    ∫ t in Ioc 0 T, g t ≤ C * (r / (r - 1) * L ^ (1 - r)) := by
  have hr' : 0 < r - 1 := sub_pos.2 hr
  have hi : IntegrableOn (fun t => C * t ^ (-r)) (Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt (neg_lt_neg hr) hL).const_mul C
  rw [← Ioc_union_Ioc_eq_Ioc hL.le hLT] at hgi ⊢
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hgi.left_of_union
    hgi.right_of_union]
  have h3 : ∫ t in Ioc 0 L, g t ≤ C * L ^ (1 - r) := by
    refine (setIntegral_mono_on hgi.left_of_union (integrableOn_const (by simp)) measurableSet_Ioc
      h1).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hL.le, sub_zero, smul_eq_mul,
      sub_eq_add_neg 1 r, Real.rpow_add hL, Real.rpow_one]
    ring
  have h4 : ∫ t in Ioc L T, g t ≤ C * (L ^ (1 - r) / (r - 1)) := by
    refine (setIntegral_mono_on hgi.right_of_union (hi.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc h2).trans ((setIntegral_mono_set hi (ae_restrict_of_forall_mem
        measurableSet_Ioi fun t ht => mul_nonneg hC (Real.rpow_nonneg (hL.trans ht).le _))
          (.of_forall fun _ ht => Ioc_subset_Ioi_self ht)).trans_eq ?_)
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (neg_lt_neg hr) hL, neg_add_eq_sub,
      ← neg_sub r 1, neg_div_neg_eq]
  refine (add_le_add h3 h4).trans_eq ?_
  field_simp
  ring

/-- **The mean of a truncated random variable from a bounded range of its tail.** Let
`P (t ≤ V) ≤ C t ^ (-r)` for `t ∈ [L, T]`, where `r > 1`. Then the mean of `min K V` on the event
`L ≤ V` is at most `C r / (r - 1) L ^ (1 - r) + K C T ^ (-r)`. -/
theorem setIntegral_min_le_of_tail_le (hV : Measurable V) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 < L)
    (hLT : L ≤ T) (hr : 1 < r)
    (h : ∀ t ∈ Icc L T, P.real {ω | t ≤ V ω} ≤ C * t ^ (-r)) :
    ∫ ω in {ω | L ≤ V ω}, min K (V ω) ∂P ≤
      C * (r / (r - 1) * L ^ (1 - r)) + K * (C * T ^ (-r)) := by
  have hT : 0 < T := hL.trans_le hLT
  have hLm : MeasurableSet {ω | L ≤ V ω} := measurableSet_le measurable_const hV
  have hTm : MeasurableSet {ω | T ≤ V ω} := measurableSet_le measurable_const hV
  set U : Ω → ℝ := {ω | L ≤ V ω}.indicator fun ω => min T (V ω) with hU
  have hUm : Measurable U := (measurable_const.min hV).indicator hLm
  have hU0 (ω : Ω) : 0 ≤ U ω := indicator_nonneg (fun ω hω => le_min hT.le (hL.le.trans hω)) ω
  have hUT (ω : Ω) : U ω ≤ T := indicator_le' (fun _ _ => min_le_left _ _) (fun _ _ => hT.le) ω
  have hUi : Integrable U P := .of_bound hUm.aestronglyMeasurable T
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hU0 ω)]; exact hUT ω)
  have hanti : Antitone fun t => P.real {ω | t ≤ U ω} := fun s t hst =>
    measureReal_mono fun ω hω => hst.trans hω
  have h1 : ∫ ω, U ω ∂P ≤ C * (r / (r - 1) * L ^ (1 - r)) := by
    rw [hUi.integral_eq_integral_Ioc_meas_le (.of_forall hU0) (.of_forall hUT)]
    have hsub {t : ℝ} (ht : 0 < t) : {ω | t ≤ U ω} ⊆ {ω | L ≤ V ω ∧ t ≤ V ω} := fun ω hω => by
      by_cases hω' : L ≤ V ω
      · exact ⟨hω', (hω.trans_eq (indicator_of_mem hω' _)).trans (min_le_right _ _)⟩
      · exact absurd (hω.trans_eq (indicator_of_notMem hω' _)) (not_le.2 ht)
    refine setIntegral_Ioc_le_of_tail_le hC hL hLT hr (fun t ht => ?_)
      (fun t ht => ?_) (.of_bound (by simp) hanti.measurable.aestronglyMeasurable (P.real univ)
        (.of_forall fun t => by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_mono (subset_univ _)))
    · exact (measureReal_mono fun ω hω => (hsub ht.1 hω).1).trans (h L ⟨le_rfl, hLT⟩)
    · exact (measureReal_mono fun ω hω => (hsub (hL.trans ht.1) hω).2).trans (h t ⟨ht.1.le, ht.2⟩)
  have hTi : Integrable ({ω | T ≤ V ω}.indicator fun _ => K) P :=
    (integrable_const K).indicator hTm
  rw [← integral_indicator hLm]
  refine (integral_mono_of_nonneg (.of_forall fun ω => indicator_nonneg (fun ω hω =>
    le_min hK (hL.le.trans hω)) ω) (hUi.add hTi) (.of_forall fun ω => ?_)).trans ?_
  · beta_reduce
    by_cases hω : L ≤ V ω
    · by_cases hω' : T ≤ V ω
      · simp only [Pi.add_apply, indicator_of_mem (show ω ∈ {ω | T ≤ V ω} from hω'),
          indicator_of_mem (show ω ∈ {ω | L ≤ V ω} from hω)]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left (hU0 ω))
      · simp only [hU, Pi.add_apply, indicator_of_notMem (show ω ∉ {ω | T ≤ V ω} from hω'),
          indicator_of_mem (show ω ∈ {ω | L ≤ V ω} from hω), add_zero, min_eq_right
            (not_le.1 hω').le]
        exact min_le_right _ _
    · rw [indicator_of_notMem (show ω ∉ {ω | L ≤ V ω} from hω)]
      exact add_nonneg (hU0 ω) (indicator_nonneg (fun _ _ => hK) ω)
  · rw [integral_add' hUi hTi, integral_indicator_const K hTm, smul_eq_mul, mul_comm (P.real _)]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left (h T ⟨hLT, le_rfl⟩) hK)

/-- **The second moment of a bounded random variable from a bounded range of its tail.** Let
`0 ≤ V ≤ K` and `P (t ≤ V) ≤ C t ^ (-r)` for `t ∈ [L, T]`, where `r > 1`. The square of `V` is at
most `L ^ 2` or at most `K V`. -/
theorem integral_sq_le_of_tail_le [IsProbabilityMeasure P] (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVK : ∀ ω, V ω ≤ K) (hC : 0 ≤ C) (hL : 0 < L) (hLT : L ≤ T) (hr : 1 < r)
    (h : ∀ t ∈ Icc L T, P.real {ω | t ≤ V ω} ≤ C * t ^ (-r)) :
    ∫ ω, V ω ^ 2 ∂P ≤
      L ^ 2 + K * (C * (r / (r - 1) * L ^ (1 - r)) + K * (C * T ^ (-r))) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have hK : 0 ≤ K := (hV0 ω₀).trans (hVK ω₀)
  have hLm : MeasurableSet {ω | L ≤ V ω} := measurableSet_le measurable_const hV
  have hVi : Integrable V P := .of_bound hV.aestronglyMeasurable K
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hV0 ω)]; exact hVK ω)
  have h1 := setIntegral_min_le_of_tail_le hV hC hK hL hLT hr h
  simp only [min_eq_right (hVK _)] at h1
  rw [← integral_indicator hLm] at h1
  refine (integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg (V ω))
    ((integrable_const (L ^ 2)).add ((hVi.indicator hLm).const_mul K))
    (.of_forall fun ω => ?_)).trans ?_
  · by_cases hω : ω ∈ {ω | L ≤ V ω}
    · simp only [Pi.add_apply, indicator_of_mem hω]
      nlinarith [hVK ω, hV0 ω, sq_nonneg L]
    · simp only [Pi.add_apply, indicator_of_notMem hω, mul_zero, add_zero]
      exact pow_le_pow_left₀ (hV0 ω) (not_le.1 hω).le 2
  · rw [integral_add' (integrable_const _) ((hVi.indicator hLm).const_mul K), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h1 hK) _

/-- **The exponential moment of a bounded random variable from its tail.** If
`P (t ≤ V) ≤ C exp (-2 θ t)` for all `t ≥ 0`, then `E exp (θ V) ≤ 3 C`. The upper bound for `V` does
not enter. -/
theorem integral_exp_mul_le_of_tail_le {θ : ℝ} (hV : Measurable V) (hV0 : ∀ ω, 0 ≤ V ω)
    (hVK : ∀ ω, V ω ≤ K) (hθ : 0 < θ) (hC : 0 ≤ C)
    (h : ∀ t, 0 ≤ t → P.real {ω | t ≤ V ω} ≤ C * Real.exp (-(2 * θ * t))) :
    ∫ ω, Real.exp (θ * V ω) ∂P ≤ 3 * C := by
  set T : ℝ := Real.exp (θ * max K 0) with hT
  have hT1 : 1 ≤ T := Real.one_le_exp (by positivity)
  have hUT (ω : Ω) : Real.exp (θ * V ω) ≤ T :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hVK ω).trans (le_max_left _ _)) hθ.le)
  have h1 := setIntegral_min_le_of_tail_le (P := P) (V := fun ω => Real.exp (θ * V ω)) (C := C)
    (K := T) (L := 1) (T := T) (r := 2) (hV.const_mul θ).exp hC (by positivity) one_pos hT1
    one_lt_two fun t ht => by
      have ht0 : 0 < t := one_pos.trans_le ht.1
      refine (measureReal_mono fun ω hω => ?_).trans ((h (Real.log t / θ)
        (div_nonneg (Real.log_nonneg ht.1) hθ.le)).trans_eq ?_)
      · rw [mem_ofPred_eq, div_le_iff₀' hθ]
        exact (Real.log_le_iff_le_exp ht0).2 hω
      · rw [Real.rpow_def_of_pos ht0]
        congr 2
        field_simp
  have h2 : {ω | 1 ≤ Real.exp (θ * V ω)} = univ :=
    eq_univ_of_forall fun ω => Real.one_le_exp (mul_nonneg hθ.le (hV0 ω))
  simp only [min_eq_right (hUT _), h2, setIntegral_univ, Real.one_rpow] at h1
  have h3 : T * (C * T ^ (-2 : ℝ)) ≤ C := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    calc T * (C * (T ^ 2)⁻¹) = C * T⁻¹ := by field_simp
      _ ≤ C * 1 := by gcongr; exact inv_le_one_of_one_le₀ hT1
      _ = C := mul_one C
  linarith

end MeasureTheory
