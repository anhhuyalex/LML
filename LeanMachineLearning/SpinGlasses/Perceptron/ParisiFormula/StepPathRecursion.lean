/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.IntegrableRecursion
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.WeightedGaussianRecursion

/-!
# The Parisi recursion of a step path

A step path is given by a partition `0 = ζ 0 < ζ 1 < … < ζ k = 1` and by values
`0 = q 0 ≤ q 1 ≤ … ≤ q k`. It is the nondecreasing function on `[0, 1)` with the value `q (i + 1)`
on `[ζ i, ζ (i + 1))`. Equal consecutive values are allowed. For a function `f` and a total variance
`T ≥ q k`, the recursion of the path has `k + 1` levels: the level `p < k` has the weight `ζ p` and
the variance `q (p + 1) - q p`, and the last level has the weight `1` and the variance `T - q k`.
The value of the path is the recursion at `0`.

The two functionals of the Ising perceptron are values of this kind; see `VariationalFormula.lean`.

## Main declarations

* `SpinGlasses.IsStepPath`, `SpinGlasses.stepPath`: the data of a step path, and the function.
* `SpinGlasses.stepPathRecursion`: the value of the recursion.
* `SpinGlasses.stepPathRecursion_eq_of_ae_eq`: it depends only on the function, not on the
  partition.
* `SpinGlasses.stepPathRecursion_le_log_integral_exp`, `SpinGlasses.integral_le_stepPathRecursion`:
  the value is between `𝔼 f(√T G)` and `log 𝔼 exp f(√T G)`.
* `SpinGlasses.stepPathRecursion_add_const_of_integrable`: an additive constant in the function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

/-- **The data of a step path:** a partition `0 = ζ 0 < … < ζ k = 1` of `[0, 1]`, and values
`0 = q 0 ≤ q 1 ≤ … ≤ q k`. The path has the value `q (i + 1)` on `[ζ i, ζ (i + 1))`. -/
structure IsStepPath (k : ℕ) (ζ q : ℕ → ℝ) : Prop where
  weight_zero : ζ 0 = 0
  weight_last : ζ k = 1
  strictMonoOn_weight : StrictMonoOn ζ (Iic k)
  value_zero : q 0 = 0
  monotoneOn_value : MonotoneOn q (Iic k)

/-- **The step path** with the data `(k, ζ, q)`. It is the distribution function of the measure
`∑ p < k, (q (p + 1) - q p) • dirac (ζ p)`, and it has the value `q (i + 1)` on
`[ζ i, ζ (i + 1))`. -/
noncomputable def stepPath (k : ℕ) (ζ q : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ p ∈ Finset.range k, if ζ p ≤ u then q (p + 1) - q p else 0

/-- **The value of the recursion of a step path** for the function `f` and the total variance `T`:
the level `p < k` has the weight `ζ p` and the variance `q (p + 1) - q p`, and the last level has
the weight `ζ k` and the variance `T - q k`. -/
noncomputable def stepPathRecursion (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) : ℝ :=
  parisiRecursion f (k + 1) ζ (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) 0

variable {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

theorem stepPath_def (k : ℕ) (ζ q : ℕ → ℝ) (u : ℝ) :
    stepPath k ζ q u = ∑ p ∈ Finset.range k, if ζ p ≤ u then q (p + 1) - q p else 0 := rfl

theorem stepPathRecursion_def (f : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    stepPathRecursion f T k ζ q = parisiRecursion f (k + 1) ζ
      (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) 0 := rfl

namespace IsStepPath

variable (h : IsStepPath k ζ q)
include h

/-- A step path has at least one interval. -/
theorem one_le : 1 ≤ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact absurd (h.weight_zero.symm.trans h.weight_last) zero_ne_one
  · exact hk

theorem weight_nonneg {p : ℕ} (hp : p ≤ k) : 0 ≤ ζ p :=
  h.weight_zero ▸ h.strictMonoOn_weight.monotoneOn (mem_Iic.2 k.zero_le) hp p.zero_le

theorem weight_le_one {p : ℕ} (hp : p ≤ k) : ζ p ≤ 1 :=
  h.weight_last ▸ h.strictMonoOn_weight.monotoneOn hp self_mem_Iic hp

/-- Only the first weight of a step path is `0`. -/
theorem weight_pos {p : ℕ} (h0 : 0 < p) (hp : p ≤ k) : 0 < ζ p :=
  h.weight_zero ▸ h.strictMonoOn_weight (mem_Iic.2 k.zero_le) hp h0

/-- The lengths of the intervals of a step path are nonnegative. -/
theorem weight_sub_nonneg {p : ℕ} (hp : p < k) : 0 ≤ ζ (p + 1) - ζ p :=
  sub_nonneg.2 (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 hp.le) (mem_Iic.2 hp) p.le_succ)

theorem value_nonneg {p : ℕ} (hp : p ≤ k) : 0 ≤ q p :=
  h.value_zero ▸ h.monotoneOn_value (mem_Iic.2 k.zero_le) hp p.zero_le

theorem value_le_succ {p : ℕ} (hp : p < k) : q p ≤ q (p + 1) :=
  h.monotoneOn_value hp.le (Nat.succ_le_of_lt hp) p.le_succ

/-- The last value of a step path is the largest one. -/
theorem value_le_last {p : ℕ} (hp : p ≤ k) : q p ≤ q k :=
  h.monotoneOn_value hp self_mem_Iic hp

/-- The increments of the values are nonnegative, with the total variance `T` at the end. -/
theorem increment_nonneg (hT : q k ≤ T) {p : ℕ} (hp : p < k + 1) :
    0 ≤ Function.update q (k + 1) T (p + 1) - q p := by
  rcases (Nat.lt_succ_iff.1 hp).eq_or_lt with rfl | hp
  · simpa using hT
  · rw [Function.update_of_ne (by omega)]
    exact sub_nonneg.2 (h.value_le_succ hp)

/-- The path has the value `q (i + 1)` on the interval `[ζ i, ζ (i + 1))`. -/
theorem stepPath_of_mem_Ico {i : ℕ} (hi : i < k) {u : ℝ} (hu : u ∈ Ico (ζ i) (ζ (i + 1))) :
    stepPath k ζ q u = q (i + 1) := by
  have e : ∀ p ∈ Finset.range k, (if ζ p ≤ u then q (p + 1) - q p else 0) =
      if p ∈ Finset.range (i + 1) then q (p + 1) - q p else 0 := fun p hp => by
    have hp := Finset.mem_range.1 hp
    refine ite_cond_congr (propext ⟨fun hpu => ?_, fun hpi => ?_⟩)
    · by_contra hpi
      have := h.strictMonoOn_weight.monotoneOn (mem_Iic.2 (Nat.succ_le_of_lt hi)) hp.le
        (Nat.le_of_not_lt (Finset.mem_range.not.1 hpi))
      exact absurd (this.trans hpu) (not_le.2 hu.2)
    · exact (h.strictMonoOn_weight.monotoneOn hp.le hi.le
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hpi))).trans hu.1
  rw [stepPath_def, Finset.sum_congr rfl e, Finset.sum_ite_mem, Finset.inter_eq_right.2
    (Finset.range_subset_range.2 (Nat.succ_le_of_lt hi))]
  rw [Finset.sum_range_sub, h.value_zero, sub_zero]

/-- A step path is nondecreasing. -/
theorem monotone_stepPath : Monotone (stepPath k ζ q) := fun u v huv =>
  Finset.sum_le_sum fun p hp => by
    have := sub_nonneg.2 (h.value_le_succ (Finset.mem_range.1 hp))
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h1.trans huv) h2, this, le_rfl]

theorem stepPath_nonneg (u : ℝ) : 0 ≤ stepPath k ζ q u :=
  Finset.sum_nonneg fun p hp => by
    have := sub_nonneg.2 (h.value_le_succ (Finset.mem_range.1 hp))
    split_ifs <;> [exact this; exact le_rfl]

/-- The largest value of the path is `q k`. -/
theorem stepPath_le (u : ℝ) : stepPath k ζ q u ≤ q k := by
  calc stepPath k ζ q u ≤ ∑ p ∈ Finset.range k, (q (p + 1) - q p) :=
        Finset.sum_le_sum fun p hp => by
          have := sub_nonneg.2 (h.value_le_succ (Finset.mem_range.1 hp))
          split_ifs <;> [exact le_rfl; exact this]
    _ = q k := by rw [Finset.sum_range_sub, h.value_zero, sub_zero]

/-- The largest value of a step path is a bound that holds on `(0, 1)`. -/
theorem value_le_of_forall_stepPath_le {T : ℝ} (hT : ∀ u ∈ Ioo (0 : ℝ) 1, stepPath k ζ q u ≤ T) :
    q k ≤ T := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := h.one_le; omega⟩
  have hlt : ζ j < 1 := h.weight_last ▸ h.strictMonoOn_weight (mem_Iic.2 j.le_succ) self_mem_Iic
    j.lt_succ_self
  have h0 := h.weight_nonneg j.le_succ
  have hm : (ζ j + 1) / 2 ∈ Ico (ζ j) (ζ (j + 1)) := by
    rw [h.weight_last]; constructor <;> linarith
  rw [← h.stepPath_of_mem_Ico j.lt_succ_self hm]
  exact hT _ ⟨by linarith, by linarith⟩

end IsStepPath

/-- A step path is measurable. -/
@[fun_prop]
theorem measurable_stepPath (k : ℕ) (ζ q : ℕ → ℝ) : Measurable (stepPath k ζ q) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    .ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

/-- A step path is constant on an interval to the right of every point. -/
theorem eventually_stepPath_eq (k : ℕ) (ζ q : ℕ → ℝ) (u : ℝ) :
    ∀ᶠ v in 𝓝[>] u, stepPath k ζ q v = stepPath k ζ q u := by
  have h : ∀ᶠ v in 𝓝[>] u, ∀ p ∈ Finset.range k, (ζ p ≤ v ↔ ζ p ≤ u) :=
    (Finset.eventually_all _).2 fun p _ => by
      rcases le_or_gt (ζ p) u with hp | hp
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact iff_of_true (hp.trans (mem_Ioi.1 hv).le) hp
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hp)] with v hv
        exact iff_of_false (not_le.2 hv) (not_le.2 hp)
  filter_upwards [h] with v hv
  exact Finset.sum_congr rfl fun p hp => ite_cond_congr (propext (hv p hp))

/-- Two step paths that agree almost everywhere on `(0, 1)` agree on `[0, 1)`. -/
theorem stepPath_eq_of_ae_eq {k' : ℕ} {ζ' q' : ℕ → ℝ}
    (h : stepPath k ζ q =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' q') {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : stepPath k ζ q u = stepPath k' ζ' q' u := by
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hu.2).1
    ((eventually_stepPath_eq k ζ q u).and (eventually_stepPath_eq k' ζ' q' u))
  have hlt : u < min b 1 := lt_min hb hu.2
  have hae : ∀ᵐ v ∂volume.restrict (Ioo u (min b 1)), stepPath k ζ q v = stepPath k' ζ' q' v :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hu.1 (min_le_right _ _)) le_rfl) h
  have : NeZero (volume.restrict (Ioo u (min b 1))) := ⟨by simpa using hlt⟩
  obtain ⟨v, hv, hv'⟩ := (hae.and (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨h1, h2⟩ := hb' ⟨hv'.1, hv'.2.trans_le (min_le_left _ _)⟩
  exact h1.symm.trans (hv.trans h2)

/-- Two finite measures `∑ p, c p • dirac (ζ p)` with the same distribution function have the same
atoms. -/
private theorem sum_ite_eq_of_forall_sum_ite_le {r r' : ℕ} {ζ ζ' c c' : ℕ → ℝ}
    (h : ∀ u, ∑ p ∈ Finset.range r, (if ζ p ≤ u then c p else 0) =
      ∑ p ∈ Finset.range r', (if ζ' p ≤ u then c' p else 0)) (u : ℝ) :
    ∑ p ∈ Finset.range r, (if ζ p = u then c p else 0) =
      ∑ p ∈ Finset.range r', (if ζ' p = u then c' p else 0) := by
  have hev : ∀ (r : ℕ) (ζ c : ℕ → ℝ), ∀ᶠ v in 𝓝[<] u,
      ∑ p ∈ Finset.range r, (if ζ p = u then c p else 0) =
        ∑ p ∈ Finset.range r, (if ζ p ≤ u then c p else 0) -
          ∑ p ∈ Finset.range r, (if ζ p ≤ v then c p else 0) := fun r ζ c => by
    have h : ∀ᶠ v in 𝓝[<] u, ∀ p ∈ Finset.range r, (ζ p ≤ v ↔ ζ p < u) :=
      (Finset.eventually_all _).2 fun p _ => by
        rcases lt_or_ge (ζ p) u with hp | hp
        · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hp)] with v hv
          exact iff_of_true hv.le hp
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact iff_of_false (not_le.2 ((mem_Iio.1 hv).trans_le hp)) (not_lt.2 hp)
    filter_upwards [h] with v hv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := hv p hp
    rcases lt_trichotomy (ζ p) u with h1 | h1 | h1
    · simp [h1.ne, h1.le, this.2 h1]
    · simp [h1, show ¬ u ≤ v from fun h2 => (h1 ▸ this.1 (h1 ▸ h2)).false]
    · simp [h1.ne', not_le.2 h1, mt this.1 h1.le.not_gt]
  obtain ⟨v, h1, h2⟩ := ((hev r ζ c).and (hev r' ζ' c')).exists
  rw [h1, h2, h u, h v]

namespace IsStepPath

variable (h : IsStepPath k ζ q)
include h

/-- The distribution function of the variances of the recursion: the path on `[0, 1)`, and the total
variance `T` from `1` on. -/
theorem sum_increment_eq (u : ℝ) :
    ∑ p ∈ Finset.range (k + 1),
        (if ζ p ≤ u then Function.update q (k + 1) T (p + 1) - q p else 0) =
      if 1 ≤ u then T else stepPath k ζ q u := by
  have e : ∑ p ∈ Finset.range k,
      (if ζ p ≤ u then Function.update q (k + 1) T (p + 1) - q p else 0) = stepPath k ζ q u :=
    Finset.sum_congr rfl fun p hp => by
      rw [Function.update_of_ne (by have := Finset.mem_range.1 hp; omega)]
  rw [Finset.sum_range_succ, e, h.weight_last, Function.update_self]
  split_ifs with hu
  · have : stepPath k ζ q u = q k := by
      rw [stepPath_def, ← sub_zero (q k), ← h.value_zero, ← Finset.sum_range_sub]
      exact Finset.sum_congr rfl fun p hp =>
        ite_eq_left ((h.weight_le_one (Finset.mem_range.1 hp).le).trans hu)
    rw [this]; ring
  · rw [add_zero]

/-- The weights of the `k + 1` levels are strictly increasing. -/
theorem strictMonoOn_weight_Iio : StrictMonoOn ζ (Iio (k + 1)) :=
  h.strictMonoOn_weight.mono fun _ hp => Nat.lt_succ_iff.1 hp

theorem sum_increment : ∑ p ∈ Finset.range (k + 1),
    (Function.update q (k + 1) T (p + 1) - q p) = T := by
  have := h.sum_increment_eq (T := T) 1
  rw [ite_eq_left le_rfl] at this
  exact (Finset.sum_congr rfl fun p hp => (ite_eq_left (h.weight_le_one
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)))).symm).trans this

end IsStepPath

/-- Two step paths that are equal as functions give the same measure
`∑ p ≤ k, δ p ^ 2 • dirac (ζ p)` of the recursion, where `δ p ^ 2` is the variance at the
level `p`. -/
theorem sum_sq_sqrt_increment_eq_of_ae_eq {k' : ℕ} {ζ' q' : ℕ → ℝ} (h : IsStepPath k ζ q)
    (h' : IsStepPath k' ζ' q') (hT : q k ≤ T) (hT' : q' k' ≤ T)
    (hae : stepPath k ζ q =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' q') (u : ℝ) :
    ∑ p ∈ Finset.range (k + 1),
        (if ζ p = u then √(Function.update q (k + 1) T (p + 1) - q p) ^ 2 else 0) =
      ∑ p ∈ Finset.range (k' + 1),
        (if ζ' p = u then √(Function.update q' (k' + 1) T (p + 1) - q' p) ^ 2 else 0) := by
  have hsq : ∀ {k : ℕ} {ζ q : ℕ → ℝ}, IsStepPath k ζ q → q k ≤ T →
      ∑ p ∈ Finset.range (k + 1),
          (if ζ p = u then √(Function.update q (k + 1) T (p + 1) - q p) ^ 2 else 0) =
        ∑ p ∈ Finset.range (k + 1),
          (if ζ p = u then Function.update q (k + 1) T (p + 1) - q p else 0) := fun h hT =>
    Finset.sum_congr rfl fun p hp => by
      rw [Real.sq_sqrt (h.increment_nonneg hT (Finset.mem_range.1 hp))]
  rw [hsq h hT, hsq h' hT']
  refine sum_ite_eq_of_forall_sum_ite_le (fun u => ?_) u
  rw [h.sum_increment_eq, h'.sum_increment_eq]
  split_ifs with hu
  · rfl
  · rcases lt_or_ge u 0 with hu0 | hu0
    · have hz : ∀ {k : ℕ} {ζ q : ℕ → ℝ}, IsStepPath k ζ q → stepPath k ζ q u = 0 := fun h =>
        Finset.sum_eq_zero fun p hp => ite_eq_right
          (not_le.2 (hu0.trans_le (h.weight_nonneg (Finset.mem_range.1 hp).le)))
      rw [hz h, hz h']
    · exact stepPath_eq_of_ae_eq hae ⟨hu0, not_le.1 hu⟩

/-- **The value of the recursion depends only on the step path as a function,** and not on the
partition or the values that represent it. -/
theorem stepPathRecursion_eq_of_ae_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {k' : ℕ} {ζ' q' : ℕ → ℝ} (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q') (hT : q k ≤ T)
    (hT' : q' k' ≤ T) (hae : stepPath k ζ q =ᵐ[volume.restrict (Ioo 0 1)] stepPath k' ζ' q') :
    stepPathRecursion f T k ζ q = stepPathRecursion f T k' ζ' q' :=
  congrFun (parisiRecursion_eq_of_forall_sum_eq hf hO h.strictMonoOn_weight_Iio
    h'.strictMonoOn_weight_Iio (sum_sq_sqrt_increment_eq_of_ae_eq h h' hT hT' hae)) 0

/-- **The last level as a terminal function** (the form of Eq. (2.4) in the paper): the recursion of
a step path is the recursion with `k` levels that starts from
`x ↦ log 𝔼 exp f(x + √(T - q k) G)`. -/
theorem stepPathRecursion_eq_parisiRecursion (f : ℝ → ℝ) (T : ℝ) (h : IsStepPath k ζ q) :
    stepPathRecursion f T k ζ q = parisiRecursion
      (fun x => Real.log (∫ y, Real.exp (f (x + √(T - q k) * y)) ∂gaussianReal 0 1)) k ζ
        (fun p => √(q (p + 1) - q p)) 0 := by
  rw [stepPathRecursion_def, parisiRecursion_add_levels f 1 k]
  refine congrFun ((congrArg (parisiRecursion · k ζ _) (funext fun x => ?_)).trans
    (parisiRecursion_congr _ (fun _ _ => rfl) fun p hp => ?_)) 0
  · simp only [parisiRecursion_succ, parisiRecursion_zero, add_zero, h.weight_last, logMeanExp_one,
      Function.update_self]
  · rw [Function.update_of_ne (by omega)]

/-- **The value at a constant path** (Eq. (2.6)): for the constant path `r = q 1`, with one
interval, it is `𝔼 log 𝔼' exp f(√r G + √(T - r) G')`. -/
theorem stepPathRecursion_of_one_interval (f : ℝ → ℝ) (T : ℝ) (h : IsStepPath 1 ζ q) :
    stepPathRecursion f T 1 ζ q = ∫ x, Real.log (∫ y, Real.exp
      (f (√(q 1) * x + √(T - q 1) * y)) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  simp only [stepPathRecursion_eq_parisiRecursion f T h, parisiRecursion_succ, parisiRecursion_zero,
    h.weight_zero, logMeanExp_zero, h.value_zero, zero_add, sub_zero]

/-- The constant path with the value `r` on `[0, 1)`, with one interval. -/
theorem isStepPath_const {r : ℝ} (hr : 0 ≤ r) :
    IsStepPath 1 (fun p => p) (fun p => if p = 0 then 0 else r) where
  weight_zero := Nat.cast_zero
  weight_last := Nat.cast_one
  strictMonoOn_weight := Nat.strictMono_cast.strictMonoOn _
  value_zero := rfl
  monotoneOn_value := fun p _ p' _ hpp' => by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp only [ite_true]; split_ifs <;> [exact le_rfl; exact hr]
    · simp only [hp.ne', (hp.trans_le hpp').ne', ite_false, le_refl]

/-- The constant path with the value `r` is equal to `r` on `[0, ∞)`. -/
theorem stepPath_const (r : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    stepPath 1 (fun p => p) (fun p => if p = 0 then 0 else r) u = r := by
  simp [stepPath_def, hu]

/-- The path with the values `i / d`, for `d ≥ 0`, on the partition `0 = ζ 0 < … < ζ k = 1`: it
has the value `(i + 1) / d` on `[ζ i, ζ (i + 1))`. -/
theorem isStepPath_natCast_div (hζ0 : ζ 0 = 0) (hζk : ζ k = 1) (hζ : StrictMonoOn ζ (Iic k))
    {d : ℝ} (hd : 0 ≤ d) : IsStepPath k ζ fun i => (i : ℝ) / d where
  weight_zero := hζ0
  weight_last := hζk
  strictMonoOn_weight := hζ
  value_zero := by simp
  monotoneOn_value := fun _ _ _ _ hij => div_le_div_of_nonneg_right (Nat.cast_le.2 hij) hd

/-- The standard deviation of the sum of all steps of the recursion of a path is `√T`. -/
theorem sqrt_sum_sq_sqrt_increment (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    √(∑ p ∈ Finset.range (k + 1), √(Function.update q (k + 1) T (p + 1) - q p) ^ 2) = √T := by
  rw [Finset.sum_congr rfl fun p hp =>
    Real.sq_sqrt (h.increment_nonneg hT (Finset.mem_range.1 hp)), h.sum_increment]

/-- The weights of the recursion of a step path are in `[0, 1]`. -/
theorem IsStepPath.weight_mem_Icc (h : IsStepPath k ζ q) : ∀ p < k + 1, ζ p ∈ Icc (0 : ℝ) 1 :=
  fun _ hp => ⟨h.weight_nonneg (Nat.lt_succ_iff.1 hp), h.weight_le_one (Nat.lt_succ_iff.1 hp)⟩

/-- **The bounds of the value of a path for an integrable function:** the value is between
`𝔼 f(√T G)` and `log 𝔼 exp f(√T G)`, if both are finite. -/
theorem stepPathRecursion_mem_Icc_of_integrable (hf : Measurable f)
    (hi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion f T k ζ q ∈ Icc (∫ y, f (√T * y) ∂gaussianReal 0 1)
      (Real.log (∫ y, Real.exp (f (√T * y)) ∂gaussianReal 0 1)) := by
  have := parisiRecursion_mem_Icc_of_integrable hf (r := k + 1) (ζ := ζ) (x := 0)
    (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) h.weight_mem_Icc
  simp only [sqrt_sum_sq_sqrt_increment h hT, zero_add] at this
  exact (this hi he).1

/-- An additive constant in an integrable function is an additive constant in the value of a step
path. -/
theorem stepPathRecursion_add_const_of_integrable (hf : Measurable f)
    (hi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (he : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ q) (hT : q k ≤ T) (c : ℝ) :
    stepPathRecursion (fun x => f x + c) T k ζ q = stepPathRecursion f T k ζ q + c := by
  have := parisiRecursion_add_const_of_integrable hf c (r := k + 1) (ζ := ζ) (x := 0)
    (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) h.weight_mem_Icc
  simp only [sqrt_sum_sq_sqrt_increment h hT, zero_add] at this
  exact this hi he

/-- The value of a path is nondecreasing in the function, for integrable functions. -/
theorem stepPathRecursion_le_stepPathRecursion_of_integrable {g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ x, f x ≤ g x)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hgi : Integrable (fun y => g (√T * y)) (gaussianReal 0 1))
    (hge : Integrable (fun y => Real.exp (g (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion f T k ζ q ≤ stepPathRecursion g T k ζ q := by
  have := parisiRecursion_le_parisiRecursion_of_integrable hf hg hfg (r := k + 1) (ζ := ζ) (x := 0)
    (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) h.weight_mem_Icc
  simp only [sqrt_sum_sq_sqrt_increment h hT, zero_add] at this
  exact this hfi hgi hge

/-- **The error of an upper truncation,** uniformly in the path: if `-J ≤ g ≤ f`, then the values of
`f` and `g` differ by at most `exp J * 𝔼 (exp f(√T G) - exp g(√T G))`. -/
theorem stepPathRecursion_sub_le_of_integrable {g : ℝ → ℝ} {J : ℝ} (hf : Measurable f)
    (hg : Measurable g) (hgJ : ∀ x, -J ≤ g x) (hgf : ∀ x, g x ≤ f x)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion f T k ζ q - stepPathRecursion g T k ζ q ≤
      Real.exp J * ∫ y, (Real.exp (f (√T * y)) - Real.exp (g (√T * y))) ∂gaussianReal 0 1 := by
  have := exp_parisiRecursion_sub_le_of_integrable hf hg hgJ hgf (r := k + 1) (ζ := ζ) (x := 0)
    (t := 0) (fun p => √(Function.update q (k + 1) T (p + 1) - q p)) h.weight_mem_Icc
    h.strictMonoOn_weight_Iio.monotoneOn ⟨le_rfl, zero_le_one⟩ fun p hp => (h.weight_mem_Icc p hp).1
  simp only [sqrt_sum_sq_sqrt_increment h hT, zero_add, sub_zero, one_mul, zero_mul] at this
  have h1 := (Real.add_one_le_exp _).trans (this hfi hfe)
  rw [stepPathRecursion_def, stepPathRecursion_def]
  linarith

/-- A measurable function of linear growth and its exponential are integrable at a Gaussian variable
of any variance. -/
theorem integrable_mul_and_integrable_exp_of_isBigO (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (c : ℝ) :
    Integrable (fun y => f (c * y)) (gaussianReal 0 1) ∧
      Integrable (fun y => Real.exp (f (c * y))) (gaussianReal 0 1) :=
  ⟨by simpa using integrable_comp_gaussianReal_of_isBigO hf hO 0 c,
    by simpa using integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO 1 0 c⟩

/-- **The annealed upper bound:** the value of a path is at most `log 𝔼 exp f(√T G)`, because all
the weights are at most `1`. -/
theorem stepPathRecursion_le_log_integral_exp (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    stepPathRecursion f T k ζ q ≤ Real.log (∫ y, Real.exp (f (√T * y)) ∂gaussianReal 0 1) :=
  (stepPathRecursion_mem_Icc_of_integrable hf
    (integrable_mul_and_integrable_exp_of_isBigO hf hO √T).1
    (integrable_mul_and_integrable_exp_of_isBigO hf hO √T).2 h hT).2

/-- **The lower bound by the mean:** the value of a path is at least `𝔼 f(√T G)`, because all the
weights are nonnegative. -/
theorem integral_le_stepPathRecursion (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsStepPath k ζ q) (hT : q k ≤ T) :
    ∫ y, f (√T * y) ∂gaussianReal 0 1 ≤ stepPathRecursion f T k ζ q :=
  (stepPathRecursion_mem_Icc_of_integrable hf
    (integrable_mul_and_integrable_exp_of_isBigO hf hO √T).1
    (integrable_mul_and_integrable_exp_of_isBigO hf hO √T).2 h hT).1

/-- A bound of the function is a bound of the value of every path. -/
theorem abs_stepPathRecursion_le (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (T : ℝ) (k : ℕ)
    (ζ q : ℕ → ℝ) : |stepPathRecursion f T k ζ q| ≤ C :=
  abs_parisiRecursion_le hf hC _ _ _ _

/-- The value of a path is a measurable function of a parameter of the terminal function. -/
theorem measurable_stepPathRecursion_left {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    Measurable fun θ => stepPathRecursion (f θ) T k ζ q :=
  (measurable_uncurry_parisiRecursion hf (k + 1) ζ
    fun p => √(Function.update q (k + 1) T (p + 1) - q p)).comp
      (measurable_prodMk_right (y := (0 : ℝ)))

end SpinGlasses
