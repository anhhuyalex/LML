/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion

/-!
# Common refinements of step paths

Any two step paths can be written with the same partition. Integrals of functions that are constant
on the intervals of a partition are finite sums.

## Main declarations

* `SpinGlasses.IsStepPath.exists_refinement`: a step path on a given finer partition.
* `SpinGlasses.exists_common_refinement`: two step paths with the same partition.
* `SpinGlasses.IsStepPath.integral_eq_sum`: the integral over `[ζ j, 1]` of a function that is
  constant on the intervals.
* `SpinGlasses.IsStepPath.exists_last_level`: levels above the first one with the last value can be
  left out.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace SpinGlasses

variable {k k' : ℕ} {ζ ζ' q q' : ℕ → ℝ}

/-- The product of two step paths with the same partition is a step path. -/
theorem IsStepPath.mul (h : IsStepPath k ζ q) (h' : IsStepPath k ζ q') :
    IsStepPath k ζ fun p => q p * q' p where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := by rw [h.value_zero, zero_mul]
  monotoneOn_value _ ha _ hb hab := mul_le_mul (h.monotoneOn_value ha hb hab)
    (h'.monotoneOn_value ha hb hab) (h'.value_nonneg ha) (h.value_nonneg hb)

/-- Every point of `[0, 1)` is in one of the intervals of the partition. -/
theorem IsStepPath.exists_mem_Ico (h : IsStepPath k ζ q) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃ i < k, u ∈ Ico (ζ i) (ζ (i + 1)) := by
  have hex : ∃ n, u < ζ n := ⟨k, h.weight_last ▸ hu.2⟩
  have hk : Nat.find hex ≤ k := Nat.find_min' hex (h.weight_last ▸ hu.2)
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    have := Nat.find_spec hex
    rw [h0, h.weight_zero] at this
    exact absurd hu.1 (not_le.2 this)
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨i, by omega, not_lt.1 (Nat.find_min hex (by omega)), by
    have := Nat.find_spec hex
    rwa [hi] at this⟩

/-- If the values of a step path are the images under `θ` of the values of another step path with
the same partition, then the same holds for the paths as functions on `[0, 1)`. Nothing is assumed
about the values at `0`, which do not belong to the paths. -/
theorem IsStepPath.stepPath_eq_comp {q' : ℕ → ℝ} (h : IsStepPath k ζ q)
    (h' : IsStepPath k ζ q') {θ : ℝ → ℝ} (hθ : ∀ i < k, q' (i + 1) = θ (q (i + 1))) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : stepPath k ζ q' u = θ (stepPath k ζ q u) := by
  obtain ⟨i, hi, hui⟩ := h.exists_mem_Ico hu
  rw [h.stepPath_of_mem_Ico hi hui, h'.stepPath_of_mem_Ico hi hui, hθ i hi]

/-- The image of a step path under a function, as a function on `[0, 1)`. -/
theorem IsStepPath.stepPath_comp (h : IsStepPath k ζ q) {θ : ℝ → ℝ}
    (h' : IsStepPath k ζ fun i => θ (q i)) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    stepPath k ζ (fun i => θ (q i)) u = θ (stepPath k ζ q u) :=
  h.stepPath_eq_comp h' (fun _ _ => rfl) hu

/-- A nondecreasing function `θ` with `θ 0 = 0` of the values of a step path gives the values of a
step path. -/
theorem IsStepPath.comp (h : IsStepPath k ζ q) {θ : ℝ → ℝ} (hθ : Monotone θ) (h0 : θ 0 = 0) :
    IsStepPath k ζ fun i => θ (q i) :=
  { h with
    value_zero := by rw [h.value_zero, h0]
    monotoneOn_value := hθ.comp_monotoneOn h.monotoneOn_value }

/-- If step paths converge almost everywhere, then so do their images under a continuous
nondecreasing function `θ` with `θ 0 = 0`. -/
theorem ae_tendsto_stepPath_comp {ι : Type*} {l : Filter ι} {k : ι → ℕ} {ζ q : ι → ℕ → ℝ}
    (h : ∀ i, IsStepPath (k i) (ζ i) (q i)) {θ : ℝ → ℝ} (hθ : Monotone θ) (hθc : Continuous θ)
    (h0 : θ 0 = 0) {p : ℝ → ℝ} (hlim : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i => stepPath (k i) (ζ i) (q i) u) l (𝓝 (p u))) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i => stepPath (k i) (ζ i) (fun j => θ (q i j)) u) l (𝓝 (θ (p u))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hlim] with u hu h1
  exact ((hθc.tendsto _).comp h1).congr fun i =>
    ((h i).stepPath_comp ((h i).comp hθ h0) ⟨hu.1.le, hu.2⟩).symm

/-- **The values of a step path on a finer partition.** If the partition `ξ` contains all the points
of the partition `ζ`, then the path has the same values as the step path with the partition `ξ` and
the values `stepPath k ζ q (ξ i)`. -/
theorem IsStepPath.exists_refinement (h : IsStepPath k ζ q) {K : ℕ} {ξ b : ℕ → ℝ}
    (hξ : IsStepPath K ξ b) (hsub : ∀ p ≤ k, ∃ j ≤ K, ξ j = ζ p) :
    ∃ a, IsStepPath K ξ a ∧ a K ≤ q k ∧
      ∀ u ∈ Ico (0 : ℝ) 1, stepPath K ξ a u = stepPath k ζ q u := by
  set a : ℕ → ℝ := fun i => if i = 0 then 0 else stepPath k ζ q (ξ (i - 1)) with ha
  have hpath : IsStepPath K ξ a :=
    { weight_zero := hξ.weight_zero
      weight_last := hξ.weight_last
      strictMonoOn_weight := hξ.strictMonoOn_weight
      value_zero := rfl
      monotoneOn_value := fun i _ j hj hij => by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp only [ha, ite_true]
          split_ifs <;> [exact le_rfl; exact h.stepPath_nonneg _]
        · simp only [ha, hi.ne', (hi.trans_le hij).ne', ite_false]
          have hj := mem_Iic.1 hj
          exact h.monotone_stepPath (hξ.strictMonoOn_weight.monotoneOn (mem_Iic.2 (by omega))
            (mem_Iic.2 (by omega)) (by omega)) }
  refine ⟨a, hpath, ?_, fun u hu => ?_⟩
  · simp only [ha, (Nat.one_le_iff_ne_zero.1 hξ.one_le), ite_false]
    exact h.stepPath_le _
  · obtain ⟨i, hi, hui⟩ := hξ.exists_mem_Ico hu
    rw [hpath.stepPath_of_mem_Ico hi hui]
    simp only [ha, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun p hp => ite_cond_congr (propext
      ⟨fun hp' => hp'.trans hui.1, fun hp' => ?_⟩)
    obtain ⟨j, hj, hjp⟩ := hsub p (Finset.mem_range.1 hp).le
    rw [← hjp]
    refine hξ.strictMonoOn_weight.monotoneOn hj hi.le
      (Nat.lt_succ_iff.1 (lt_of_not_ge fun hij => ?_))
    exact absurd (hξ.strictMonoOn_weight.monotoneOn (mem_Iic.2 (Nat.succ_le_of_lt hi)) hj hij)
      (not_le.2 (hjp ▸ hp'.trans_lt hui.2))

/-- A finite set of points of `[0, 1]` that contains `0` and `1` is a partition. -/
private theorem exists_partition (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hS : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1) :
    ∃ K ξ, IsStepPath K ξ (fun _ => 0) ∧ ∀ x ∈ S, ∃ j ≤ K, ξ j = x := by
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem h0)
  set e := S.orderEmbOfFin hK
  have hmem : ∀ x ∈ S, ∃ j, e j = x := fun x hx => by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  refine ⟨K, fun i => e (Fin.ofNat (K + 1) i), ⟨?_, ?_, fun i hi j hj hij => ?_, rfl,
    monotoneOn_const⟩, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := hmem 0 h0
    exact le_antisymm (hj ▸ e.monotone (Fin.zero_le j)) (hS _ (S.orderEmbOfFin_mem hK _)).1
  · obtain ⟨j, hj⟩ := hmem 1 h1
    refine le_antisymm (hS _ (S.orderEmbOfFin_mem hK _)).2 (hj ▸ e.monotone ?_)
    rw [Fin.le_def, Fin.val_ofNat, Nat.mod_eq_of_lt K.lt_succ_self]
    exact Nat.lt_succ_iff.1 j.isLt
  · refine e.strictMono ?_
    rw [Fin.lt_def, Fin.val_ofNat, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_iff.2 hi), Nat.mod_eq_of_lt (Nat.lt_succ_iff.2 hj)]
    exact hij
  · obtain ⟨j, hj⟩ := hmem x hx
    exact ⟨j, Nat.lt_succ_iff.1 j.isLt, by simpa using hj⟩

/-- **Common refinement:** two step paths can be written with the same partition, and the largest
values do not increase. -/
theorem exists_common_refinement (h : IsStepPath k ζ q) (h' : IsStepPath k' ζ' q') :
    ∃ K ξ a a', IsStepPath K ξ a ∧ IsStepPath K ξ a' ∧ a K ≤ q k ∧ a' K ≤ q' k' ∧
      (∀ u ∈ Ico (0 : ℝ) 1, stepPath K ξ a u = stepPath k ζ q u) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, stepPath K ξ a' u = stepPath k' ζ' q' u := by
  have hm : ∀ {k : ℕ} (ζ : ℕ → ℝ) {p : ℕ}, p ≤ k → ζ p ∈ (Finset.range (k + 1)).image ζ :=
    fun ζ p hp => Finset.mem_image_of_mem ζ (Finset.mem_range.2 (Nat.lt_succ_of_le hp))
  obtain ⟨K, ξ, hξ, hS⟩ := exists_partition
    ((Finset.range (k + 1)).image ζ ∪ (Finset.range (k' + 1)).image ζ')
    (Finset.mem_union_left _ (h.weight_zero ▸ hm ζ k.zero_le))
    (Finset.mem_union_left _ (h.weight_last ▸ hm ζ le_rfl)) fun x hx => by
      rcases Finset.mem_union.1 hx with hx | hx <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      · have hp := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
        exact ⟨h.weight_nonneg hp, h.weight_le_one hp⟩
      · have hp := Nat.lt_succ_iff.1 (Finset.mem_range.1 hp)
        exact ⟨h'.weight_nonneg hp, h'.weight_le_one hp⟩
  obtain ⟨a, ha, ha1, ha2⟩ := h.exists_refinement hξ fun p hp =>
    hS _ (Finset.mem_union_left _ (hm ζ hp))
  obtain ⟨a', ha', ha1', ha2'⟩ := h'.exists_refinement hξ fun p hp =>
    hS _ (Finset.mem_union_right _ (hm ζ' hp))
  exact ⟨K, ξ, a, a', ha, ha', ha1, ha1', ha2, ha2'⟩

/-- **The integral of a function that is constant on the intervals** of the partition: if `g = c i`
on `[ζ i, ζ (i + 1))`, then `∫ g` over `[ζ j, 1]` is `∑ i ≥ j, (ζ (i + 1) - ζ i) c i`. -/
theorem IsStepPath.integral_eq_sum (h : IsStepPath k ζ q) {g : ℝ → ℝ} {c : ℕ → ℝ}
    (hg : ∀ i < k, ∀ u ∈ Ico (ζ i) (ζ (i + 1)), g u = c i) {j : ℕ} (hj : j ≤ k) :
    ∫ u in (ζ j)..1, g u = ∑ i ∈ Finset.Ico j k, (ζ (i + 1) - ζ i) * c i := by
  have hae : ∀ i ∈ Ico j k, ∀ᵐ u, u ∈ uIoc (ζ i) (ζ (i + 1)) → g u = c i := fun i hi => by
    have hle := (h.strictMonoOn_weight hi.2.le (mem_Iic.2 (Nat.succ_le_of_lt hi.2))
      i.lt_succ_self).le
    filter_upwards [Measure.ae_ne volume (ζ (i + 1))] with u hu hu'
    rw [uIoc_of_le hle] at hu'
    exact hg i hi.2 u ⟨hu'.1.le, lt_of_le_of_ne hu'.2 hu⟩
  rw [← h.weight_last, ← intervalIntegral.sum_integral_adjacent_intervals_Ico hj fun i hi =>
    (intervalIntegrable_const (c := c i)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 ((hae i hi).mono fun u hu hu' => (hu hu').symm))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [intervalIntegral.integral_congr_ae (hae i (Finset.mem_Ico.1 hi)),
    intervalIntegral.integral_const, smul_eq_mul]

/-- **The last level of a step path.** If a step path has its last value from the level `i + 1` on,
then it is also a step path whose last level is `i + 1`, with the same weights up to the level `i`.
-/
theorem IsStepPath.exists_last_level (h : IsStepPath k ζ q) {i : ℕ} (hi : i < k)
    (he : q (i + 1) = q k) : ∃ ξ : ℕ → ℝ, IsStepPath (i + 1) ξ q ∧ ξ i = ζ i ∧
      stepPath (i + 1) ξ q = stepPath k ζ q := by
  have hi' : i ∈ Iic k := hi.le
  have h1 : ζ i < 1 := h.weight_last ▸ h.strictMonoOn_weight hi' self_mem_Iic hi
  refine ⟨fun j => if j ≤ i then ζ j else 1, ⟨by simp [h.weight_zero], by simp, ?_, h.value_zero,
    h.monotoneOn_value.mono (Iic_subset_Iic.2 hi)⟩, by simp, funext fun u => ?_⟩
  · intro a ha b hb hab
    dsimp only
    rw [mem_Iic] at ha hb
    rw [ite_eq_left (by omega : a ≤ i)]
    split_ifs with hbi
    · exact h.strictMonoOn_weight (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) hab
    · exact (h.strictMonoOn_weight.monotoneOn (mem_Iic.2 (by omega)) hi' (by omega)).trans_lt h1
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
    rw [stepPath_def, stepPath_def, Finset.sum_range_add _ (i + 1) n]
    have h0 : ∑ x ∈ Finset.range n, (if ζ (i + 1 + x) ≤ u then
        q (i + 1 + x + 1) - q (i + 1 + x) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hc (y : ℕ) (hy : y ≤ n) : q (i + 1 + y) = q (i + 1) := le_antisymm
        (he ▸ h.monotoneOn_value (mem_Iic.2 (by omega)) self_mem_Iic (by omega))
        (h.monotoneOn_value (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))
      simp only [show i + 1 + x + 1 = i + 1 + (x + 1) by omega, hc _ hx, hc _ hx.le, sub_self,
        ite_self]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    simp only [show x ≤ i by omega, ite_true]

end SpinGlasses
