/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact

/-!
# Margins and smoothed margins of homogeneous predictors

Let `m i w` be the margin of the example `i` under the weights `w`, for finitely many examples. The
margins are positively homogeneous: `m i (c • w) = c ^ L * m i w` for `c > 0`, with `L > 0`. The
normalized margin of `w` is `(⨅ i, m i w) / ‖w‖ ^ L`, which does not change if `w` is multiplied by
a positive number. The exponential loss gives the smoothed margin
`-log (∑ i, exp (-m i w)) / ‖w‖ ^ L`.

* `neg_log_sum_exp_neg_le`, `exists_le_neg_log_sum_exp_neg_add_log_card`: the smooth minimum
  `-log (∑ i, exp (-a i))` is at most every `a i`, and at least one `a i` minus `log n`.
* `tendsto_sum_comp_smul_atTop_zero`, `iInf_sum_comp_eq_zero`: if `w` has positive margins, then the
  total loss tends to `0` along the ray of `w`, so its infimum is `0`. It is not attained if the
  loss is positive.
* `exists_isMaxOn_iInf_div_norm_rpow`: in finite dimension a weight vector of maximal normalized
  margin exists.
* `tendsto_neg_log_sum_exp_neg_smul_div_atTop`: along a ray, the smoothed margin tends to the
  normalized margin.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Propositions 10.1 and 10.2.
-/

public section

open Filter Finset Topology

variable {ι : Type*} [Fintype ι]

section SmoothMinimum

/-- The smooth minimum `-log (∑ i, exp (-a i))` is at most every `a i`. -/
theorem neg_log_sum_exp_neg_le (a : ι → ℝ) (i : ι) :
    -Real.log (∑ j, Real.exp (-a j)) ≤ a i := by
  rw [neg_le, ← Real.log_exp (-a i)]
  exact Real.log_le_log (Real.exp_pos _)
    (single_le_sum (f := fun j ↦ Real.exp (-a j)) (fun j _ ↦ (Real.exp_pos _).le) (mem_univ i))

/-- Some `a i` is at most the smooth minimum `-log (∑ i, exp (-a i))` plus the logarithm of the
number of indices. -/
theorem exists_le_neg_log_sum_exp_neg_add_log_card [Nonempty ι] (a : ι → ℝ) :
    ∃ i, a i ≤ -Real.log (∑ j, Real.exp (-a j)) + Real.log (Fintype.card ι) := by
  obtain ⟨i, hi⟩ := Finite.exists_min a
  refine ⟨i, ?_⟩
  have h : ∑ j, Real.exp (-a j) ≤ Fintype.card ι * Real.exp (-a i) := by
    simpa using sum_le_card_nsmul univ (fun j ↦ Real.exp (-a j)) _ fun j _ ↦
      Real.exp_le_exp.2 (neg_le_neg (hi j))
  have h' := Real.log_le_log (sum_pos (fun j _ ↦ Real.exp_pos _) univ_nonempty) h
  rw [Real.log_mul (by simp) (Real.exp_pos _).ne', Real.log_exp] at h'
  linarith

end SmoothMinimum

variable {E : Type*} {m : ι → E → ℝ} {L : ℝ} {w : E} {ℓ : ℝ → ℝ}

section Loss

variable [SMul ℝ E]

/-- **The loss tends to zero along a direction with positive margins.** If the margins are
positively homogeneous of degree `L > 0`, all margins of `w` are positive, and the loss `ℓ` tends to
`0` at infinity, then the total loss of `c • w` tends to `0` as `c → ∞`. -/
theorem tendsto_sum_comp_smul_atTop_zero (hL : 0 < L)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) (hℓ : Tendsto ℓ atTop (𝓝 0))
    (hw : ∀ i, 0 < m i w) : Tendsto (fun c : ℝ ↦ ∑ i, ℓ (m i (c • w))) atTop (𝓝 0) := by
  have h (i : ι) : Tendsto (fun c : ℝ ↦ ℓ (m i (c • w))) atTop (𝓝 0) := by
    refine hℓ.comp (((tendsto_rpow_atTop hL).atTop_mul_const (hw i)).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with c hc using (hm i c hc w).symm
  simpa using tendsto_finsetSum univ fun i _ ↦ h i

/-- **The infimum of the loss of a separable problem is zero.** Let the margins be positively
homogeneous of degree `L > 0`, and let `ℓ` be nonnegative, antitone, and tend to `0` at infinity. If
the total loss of some `w` is less than `ℓ 0`, then the infimum of the total loss is `0`. -/
theorem iInf_sum_comp_eq_zero (hL : 0 < L)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) (hℓ0 : ∀ x, 0 ≤ ℓ x)
    (hℓa : Antitone ℓ) (hℓ : Tendsto ℓ atTop (𝓝 0)) (hw : ∑ i, ℓ (m i w) < ℓ 0) :
    ⨅ v, ∑ i, ℓ (m i v) = 0 := by
  have : Nonempty E := ⟨w⟩
  have hpos (i : ι) : 0 < m i w := by
    by_contra! h
    exact ((hℓa h).trans (single_le_sum (f := fun j ↦ ℓ (m j w)) (fun j _ ↦ hℓ0 _)
      (mem_univ i))).not_gt hw
  have hbdd : BddBelow (Set.range fun v ↦ ∑ i, ℓ (m i v)) :=
    ⟨0, Set.forall_mem_range.2 fun v ↦ sum_nonneg fun i _ ↦ hℓ0 _⟩
  exact le_antisymm (ge_of_tendsto' (tendsto_sum_comp_smul_atTop_zero hL hm hℓ hpos)
    fun c ↦ ciInf_le hbdd _) (le_ciInf fun v ↦ sum_nonneg fun i _ ↦ hℓ0 _)

end Loss

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype ι] in
/-- The normalized margin does not change if the weights are multiplied by a positive number. -/
theorem iInf_smul_div_norm_rpow (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v)
    {c : ℝ} (hc : 0 < c) (w : E) : (⨅ i, m i (c • w)) / ‖c • w‖ ^ L = (⨅ i, m i w) / ‖w‖ ^ L := by
  have hcL := Real.rpow_pos_of_pos hc L
  simp only [hm _ c hc, ← Real.mul_iInf_of_nonneg hcL.le]
  rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg w)]
  exact mul_div_mul_left _ _ hcL.ne'

omit [Fintype ι] in
/-- **A weight vector of maximal margin exists.** If the margins are continuous and positively
homogeneous on a nontrivial space of finite dimension, then some `u` with `‖u‖ = 1` maximizes the
normalized margin over all nonzero weights. -/
theorem exists_isMaxOn_iInf_div_norm_rpow [FiniteDimensional ℝ E] [Nontrivial E] [Finite ι]
    [Nonempty ι]
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) (hcont : ∀ i, Continuous (m i)) :
    ∃ u : E, ‖u‖ = 1 ∧ IsMaxOn (fun w ↦ (⨅ i, m i w) / ‖w‖ ^ L) {0}ᶜ u := by
  cases nonempty_fintype ι
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hinf : Continuous fun w ↦ ⨅ i, m i w := by
    simpa only [← inf'_univ_eq_ciInf] using Continuous.finset_inf'_apply _ fun i _ ↦ hcont i
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hinf.continuousOn
  rw [mem_sphere_zero_iff_norm] at hu
  refine ⟨u, hu, fun w hw ↦ ?_⟩
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have h := hmax (mem_sphere_zero_iff_norm.2 h1)
  simp only [Set.mem_ofPred_eq] at h ⊢
  rw [← iInf_smul_div_norm_rpow hm (inv_pos.2 hw0) w, h1, hu]
  simpa using h

/-- **Along a ray, the smoothed margin tends to the normalized margin.** The margins are positively
homogeneous of degree `L > 0`, and `w ≠ 0`. -/
theorem tendsto_neg_log_sum_exp_neg_smul_div_atTop [Nonempty ι] (hL : 0 < L)
    (hm : ∀ i, ∀ c : ℝ, 0 < c → ∀ v, m i (c • v) = c ^ L * m i v) (hw : w ≠ 0) :
    Tendsto (fun c : ℝ ↦ -Real.log (∑ i, Real.exp (-m i (c • w))) / ‖c • w‖ ^ L) atTop
      (𝓝 ((⨅ i, m i w) / ‖w‖ ^ L)) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hnorm : Tendsto (fun c : ℝ ↦ ‖c • w‖ ^ L) atTop atTop := by
    refine (tendsto_rpow_atTop hL).comp ?_
    simpa only [norm_smul] using tendsto_norm_atTop_atTop.atTop_mul_const hw0
  have hlow : Tendsto (fun c : ℝ ↦ (⨅ i, m i w) / ‖w‖ ^ L -
      Real.log (Fintype.card ι) / ‖c • w‖ ^ L) atTop (𝓝 ((⨅ i, m i w) / ‖w‖ ^ L)) := by
    simpa using tendsto_const_nhds.sub (hnorm.const_div_atTop (Real.log (Fintype.card ι)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc
    rw [← iInf_smul_div_norm_rpow hm hc w, ← sub_div]
    obtain ⟨i, hi⟩ := exists_le_neg_log_sum_exp_neg_add_log_card fun i ↦ m i (c • w)
    gcongr
    linarith [ciInf_le (Set.finite_range fun i ↦ m i (c • w)).bddBelow i]
  · filter_upwards [eventually_gt_atTop 0] with c hc
    rw [← iInf_smul_div_norm_rpow hm hc w]
    gcongr
    exact le_ciInf fun i ↦ neg_log_sum_exp_neg_le (fun i ↦ m i (c • w)) i
