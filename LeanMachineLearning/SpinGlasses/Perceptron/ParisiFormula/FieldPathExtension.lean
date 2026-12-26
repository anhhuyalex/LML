/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath

/-!
# The step path of a hierarchical magnetic field

The field path of the enriched model with `r` cascade levels is a nondecreasing vector
`h : Fin (r + 1) → ℝ` of nonnegative numbers. The functionals of step paths in this library use
paths `ℕ → ℝ` that start at `0`. This file translates one into the other.

## Main declarations

* `SpinGlasses.extendFieldPath`: extension of `h : Fin (r + 1) → ℝ` to `ℕ → ℝ` with `h_ext 0 = 0`
  and `h_ext (i + 1) = h i` for `i ≤ r`.
* `SpinGlasses.isStepPath_extendFieldPath`: it is a step path on the partition of the cascade.
* `SpinGlasses.IsStepPath.integral_eq_sum_fin`: the integral of a step function over a tail
  `[ζ j, 1]` of the partition, as a sum over the levels `Fin (r + 1)`.
* `SpinGlasses.integral_stepPath_extendFieldPath_eq_sum`: the case of one path.
* `SpinGlasses.integral_stepPath_extendFieldPath_mul`: the integral of a product of two such paths.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

/-- Extension of `h : Fin (r + 1) → ℝ` to `ℕ → ℝ` with `h_ext 0 = 0` and `h_ext (i + 1) = h i`
for `i ≤ r`, matching the convention of `IsStepPath (r + 1)`. -/
def extendFieldPath {r : ℕ} (h : Fin (r + 1) → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if hi : i ≤ r + 1 then h ⟨i - 1, by omega⟩ else h (Fin.last r)

theorem extendFieldPath_zero {r : ℕ} (h : Fin (r + 1) → ℝ) : extendFieldPath h 0 = 0 := by
  simp [extendFieldPath]

theorem extendFieldPath_succ {r : ℕ} (h : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    extendFieldPath h (i.val + 1) = h i := by
  have hi : i.val + 1 ≤ r + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 i.isLt)
  simp [extendFieldPath, hi]

theorem monotoneOn_extendFieldPath {r : ℕ} {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    MonotoneOn (extendFieldPath h) (Set.Iic (r + 1)) := by
  intro i hi j hj hij
  rw [Set.mem_Iic] at hi hj
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [extendFieldPath_zero]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [extendFieldPath_zero]
    · simp only [extendFieldPath, hj0, ↓reduceIte, hj, ↓reduceDIte]
      exact h0.trans (hm (Fin.zero_le _))
  · have hj0 : j ≠ 0 := by omega
    simp only [extendFieldPath, hi0, hj0, ↓reduceIte, hi, hj, ↓reduceDIte]
    exact hm (Fin.mk_le_mk.2 (by omega))

/-- The increments of the extended path are nonnegative. -/
theorem extendFieldPath_le_succ {r : ℕ} {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {p : ℕ} (hp : p ≤ r) : extendFieldPath h p ≤ extendFieldPath h (p + 1) :=
  monotoneOn_extendFieldPath h0 hm (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) p.le_succ

/-- The extended path of `h` is a step path on the cascade partition `0 < ζ 0 < ⋯ < ζ (r-1) < 1`. -/
theorem isStepPath_extendFieldPath {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) :
    IsStepPath (r + 1) cascadePartition[r, ζ]
      (extendFieldPath h) where
  weight_zero := by simp
  weight_last := by simp
  value_zero := extendFieldPath_zero h
  monotoneOn_value := monotoneOn_extendFieldPath h0 hm
  strictMonoOn_weight := (isStepPath_cascade (q := fun _ => 0) hζ0 hζ1 hmono
    (fun _ _ _ _ _ => le_rfl) rfl).strictMonoOn_weight

/-- **The integral of a step function over a tail of the partition**, as a sum over `Fin (r + 1)`:
if `g` has the value `c i` on `[ζ i, ζ (i + 1))`, then
`∫_{ζ j}^1 g = ∑_{i ≥ j} (ζ (i + 1) - ζ i) c i`. -/
theorem IsStepPath.integral_eq_sum_fin {r : ℕ} {ζ h : ℕ → ℝ} (hh : IsStepPath (r + 1) ζ h)
    {g : ℝ → ℝ} {c : Fin (r + 1) → ℝ}
    (hg : ∀ i : Fin (r + 1), ∀ u ∈ Set.Ico (ζ i.val) (ζ (i.val + 1)), g u = c i)
    (j : Fin (r + 1)) :
    ∫ u in ζ j.val..1, g u =
      ∑ i : Fin (r + 1), (ζ (i.val + 1) - ζ i.val) * c i * (if j ≤ i then 1 else 0) := by
  have h1 := hh.integral_eq_sum (g := g)
    (c := fun i => if hi : i < r + 1 then c ⟨i, hi⟩ else 0)
    (fun i hi u hu => by simp only [hi, ↓reduceDIte, hg ⟨i, hi⟩ u hu]) j.isLt.le
  have hfilter : Ico j.val (r + 1) = {i ∈ range (r + 1) | j.val ≤ i} := by
    ext i
    simp [and_comm]
  rw [h1, hfilter, sum_filter, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [Nat.lt_succ_iff.1 i.isLt]

/-- The tail integral of the step path of `q`: `∫_{ζ j}^1 q = ∑_{i ≥ j} (ζ (i + 1) - ζ i) q_i`. -/
theorem integral_stepPath_extendFieldPath_eq_sum {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {q : Fin (r + 1) → ℝ}
    (q0 : 0 ≤ q 0) (hqm : Monotone q) (j : Fin (r + 1)) :
    ∫ u in cascadePartition[r, ζ] j.val..1,
        stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u =
      ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * (if j ≤ i then 1 else 0) := by
  have hq := isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm
  exact hq.integral_eq_sum_fin (fun i u hu => by
    rw [hq.stepPath_of_mem_Ico i.isLt hu, extendFieldPath_succ]) j

/-- The overlap term `½ ∫₀¹ h q` of two step paths on the cascade partition is the sum
`½ ∑ᵢ (ζ_{i+1} - ζ_i) q_i h_i`. -/
theorem integral_stepPath_extendFieldPath_mul {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {h q : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) (q0 : 0 ≤ q 0) (hqm : Monotone q) :
    ∫ u in (0 : ℝ)..1, stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath h) u *
        stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u =
      ∑ i : Fin (r + 1), (cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val) *
        q i * h i := by
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hq := isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm
  have h1 := hh.integral_eq_sum_fin (g := fun u =>
      stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath h) u *
        stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath q) u) (c := fun i => q i * h i)
    (fun i u hu => by
      rw [hh.stepPath_of_mem_Ico i.isLt hu, hq.stepPath_of_mem_Ico i.isLt hu,
        extendFieldPath_succ, extendFieldPath_succ]
      exact mul_comm _ _) 0
  rw [Fin.val_zero, hh.weight_zero] at h1
  rw [h1]
  exact sum_congr rfl fun i _ => by rw [ite_eq_left (Fin.zero_le i), mul_one, mul_assoc]

end SpinGlasses
