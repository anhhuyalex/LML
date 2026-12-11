/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverage

/-!
# Averages over the hypercube of a bounded function: range and Lipschitz bound

For means `x ∈ [-1, 1]^ι` the average `⟨g⟩_x = ∑_η ∏_i (1 + x_i η_i) / 2 · g(η)` of a function with
values in `[m, M]` lies in `[m, M]` and is `2 M`-Lipschitz in `x` for the `ℓ¹` norm (the case
`h = M`, `c = 1` of Talagrand's Lemma 6.3.3, `abs_div_sum_prod_sub_le`).
-/

@[expose] public section

open Finset

section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The average of a function with values in `[m, M]` lies in `[m, M]`.** -/
theorem sum_prod_mul_mem_Icc {x : ι → K} (hx : ∀ i, |x i| ≤ 1) {g : (ι → ℤˣ) → K} {m M : K}
    (hm : ∀ η, m ≤ g η) (hM : ∀ η, g η ≤ M) :
    m ≤ ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * g η ∧
      ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * g η ≤ M := by
  have hw := prod_one_add_mul_div_two_nonneg hx
  have h1 := sum_prod_one_add_mul_div_two x
  constructor
  · calc m = ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * m := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hm η) (hw η)
  · calc _ ≤ ∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * M :=
        sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hM η) (hw η)
      _ = M := by rw [← sum_mul, h1, one_mul]

/-- **The average of a function bounded by `M` is `2 M`-Lipschitz in the means** for the `ℓ¹` norm:
`|⟨g⟩_x - ⟨g⟩_y| ≤ 2 M ∑_i |x_i - y_i|`. -/
theorem abs_sum_prod_mul_sub_le {x y : ι → K} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    {g : (ι → ℤˣ) → K} {M : K} (hM : 0 < M) (hg : ∀ η, |g η| ≤ M) :
    |∑ η, (∏ j, (1 + x j * ((η j : ℤ) : K)) / 2) * g η -
        ∑ η, (∏ j, (1 + y j * ((η j : ℤ) : K)) / 2) * g η| ≤ 2 * M * ∑ i, |x i - y i| := by
  have h := abs_div_sum_prod_sub_le hx hy (g := g) (h := fun _ => M) (c := fun _ => 1)
    (fun _ => hM) hg (fun i η => by
      rw [one_mul, abs_div, abs_of_pos (two_pos (α := K))]
      rw [div_le_iff₀ two_pos]
      calc |g (Function.update η i 1) - g (Function.update η i (-1))|
          ≤ |g (Function.update η i 1)| + |g (Function.update η i (-1))| := abs_sub _ _
        _ ≤ M * 2 := by linarith [hg (Function.update η i 1), hg (Function.update η i (-1))])
    (fun i η => by simp [hM.le])
  have hden : ∀ z : ι → K, (∀ i, |z i| ≤ 1) →
      ∑ η : ι → ℤˣ, (∏ j, (1 + z j * ((η j : ℤ) : K)) / 2) * M = M := fun z _ => by
    rw [← sum_mul, sum_prod_one_add_mul_div_two, one_mul]
  rw [hden x hx, hden y hy, ← sub_div, abs_div, abs_of_pos hM, div_le_iff₀ hM] at h
  calc _ ≤ (∑ i, 2 * 1 * |x i - y i|) * M := h
    _ = 2 * M * ∑ i, |x i - y i| := by
      simp only [mul_one, ← mul_sum]
      ring

end
