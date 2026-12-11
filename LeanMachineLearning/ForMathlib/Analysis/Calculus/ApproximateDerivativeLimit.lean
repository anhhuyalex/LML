/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Approximate derivatives, limits and telescoping sums

Three elementary estimates used to pass from an approximate derivative to a statement about the
function (Talagrand's Lemma 6.4.10 and Theorem 6.4.13) and from an increment bound to a bound on
the sequence (Theorem 6.4.8).

* `norm_sub_sub_smul_le_of_norm_derivWithin_sub_le`: if the right derivative of `f` on `[a, b)` is
  within `δ` of a constant `c` then `‖f b - f a - (b - a) • c‖ ≤ (b - a) δ`.
* `norm_sub_le_of_norm_derivWithin_sub_le_of_tendsto`: if functions `f i` with a common value at
  `0` have right derivatives within `ε i` of a common function and `f i γ → P` along a filter
  on which `ε → 0`, then `‖f i γ - P‖ ≤ γ ε i`.
* `norm_sub_smul_le_log_of_norm_sub_succ_le`: if `‖u n - u (n - 1) - P‖ ≤ K / n` for `n ≥ 2` then
  `‖u N - N • P‖ ≤ ‖u 1 - P‖ + K log N`.
-/

@[expose] public section

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mean value inequality for an approximate right derivative.** If `f : ℝ → E` is continuous on
`[a, b]` and its right derivative at each `t ∈ [a, b)` is within `δ` of a constant `c`, then
`‖f b - f a - (b - a) • c‖ ≤ (b - a) δ`. -/
theorem norm_sub_sub_smul_le_of_norm_derivWithin_sub_le {f : ℝ → E} {a b δ : ℝ} {c : E}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧ ‖d - c‖ ≤ δ) :
    ‖f b - f a - (b - a) • c‖ ≤ (b - a) * δ := by
  choose! d hd1 hd2 using hd
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (f := fun t => f t - t • c) (f' := fun t => d t - c) (C := δ)
    (hf.sub (continuous_id.smul continuous_const).continuousOn)
    (fun t ht => (hd1 t ht).sub ((hasDerivWithinAt_id t _).smul_const c) |>.congr_deriv
      (by simp)) hd2 b ⟨hab, le_rfl⟩
  simpa [sub_smul, sub_sub_sub_comm, mul_comm] using h

/-- **A family whose right derivatives are `ε i`-close to a common function converges at rate
`γ ε i`.** If the functions `f i` are continuous on `[0, γ]`, agree at `0`, have right derivatives
on `[0, γ)` within `ε i` of a common function `h`, `ε → 0` and `f i γ → P` along a filter `l`,
then `‖f i γ - P‖ ≤ γ ε i` for every `i`. -/
theorem norm_sub_le_of_norm_derivWithin_sub_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ → E} {h : ℝ → E} {ε : ι → ℝ} {γ : ℝ} {P : E} (hγ : 0 ≤ γ)
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 γ))
    (hd : ∀ i, ∀ t ∈ Ico 0 γ, ∃ d, HasDerivWithinAt (f i) d (Ici t) t ∧ ‖d - h t‖ ≤ ε i)
    (h0 : ∀ i j, f i 0 = f j 0) (hε : Tendsto ε l (𝓝 0)) (hlim : Tendsto (fun i => f i γ) l (𝓝 P))
    (i : ι) : ‖f i γ - P‖ ≤ γ * ε i := by
  have key : ∀ j, ‖f i γ - f j γ‖ ≤ γ * (ε i + ε j) := fun j => by
    have hdm : ∀ t ∈ Ico 0 γ, ∃ d, HasDerivWithinAt (fun x => f i x - f j x) d (Ici t) t ∧
        ‖d - (0 : E)‖ ≤ ε i + ε j := fun t ht => by
      obtain ⟨d1, h1, h1'⟩ := hd i t ht
      obtain ⟨d2, h2, h2'⟩ := hd j t ht
      refine ⟨d1 - d2, h1.sub h2, ?_⟩
      rw [sub_zero]
      calc ‖d1 - d2‖ = ‖(d1 - h t) - (d2 - h t)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖d1 - h t‖ + ‖d2 - h t‖ := norm_sub_le _ _
        _ ≤ ε i + ε j := add_le_add h1' h2'
    have := norm_sub_sub_smul_le_of_norm_derivWithin_sub_le hγ ((hf i).sub (hf j)) hdm
    simpa [h0 i j, mul_comm] using this
  have hlim' : Tendsto (fun j => ‖f i γ - f j γ‖) l (𝓝 ‖f i γ - P‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have hlim2 : Tendsto (fun j => γ * (ε i + ε j)) l (𝓝 (γ * (ε i + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hε)
  simpa using le_of_tendsto_of_tendsto hlim' hlim2 (Eventually.of_forall key)

/-- **Telescoping with a logarithmic error.** If the increments of `u : ℕ → E` are within `K / n` of
a constant `P`, then `‖u N - N • P‖ ≤ ‖u 1 - P‖ + K log N`. -/
theorem norm_sub_smul_le_log_of_norm_sub_succ_le {u : ℕ → E} {P : E} {K : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → ‖u n - u (n - 1) - P‖ ≤ K / n) (N : ℕ) (hN : 1 ≤ N) :
    ‖u N - (N : ℝ) • P‖ ≤ ‖u 1 - P‖ + K * Real.log N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h 2 le_rfl)
    linarith [this]
  have htel : u (n + 1) - u 1 - (n : ℝ) • P =
      ∑ i ∈ Finset.range n, (u (i + 2) - u (i + 1) - P) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.sum_range_sub
      (fun i => u (i + 1)) n, ← Nat.cast_smul_eq_nsmul ℝ]
  have hbound : ‖u (n + 1) - u 1 - (n : ℝ) • P‖ ≤
      K * ∑ i ∈ Finset.range n, ((i + 2 : ℕ) : ℝ)⁻¹ := by
    rw [htel, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simpa [div_eq_mul_inv] using h (i + 2) (by omega)
  have hharm : ∑ i ∈ Finset.range n, ((i + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log (n + 1 : ℕ) := by
    have h1 := harmonic_le_one_add_log (n + 1)
    rw [harmonic, Finset.sum_range_succ'] at h1
    push_cast at h1 ⊢
    have : ∑ i ∈ Finset.range n, ((i : ℝ) + 1 + 1)⁻¹ = ∑ i ∈ Finset.range n, ((i : ℝ) + 2)⁻¹ :=
      Finset.sum_congr rfl fun i _ => by ring_nf
    linarith
  calc ‖u (n + 1) - ((n + 1 : ℕ) : ℝ) • P‖
      = ‖(u (n + 1) - u 1 - (n : ℝ) • P) + (u 1 - P)‖ := by
        congr 1; push_cast; rw [add_smul, one_smul]; abel
    _ ≤ ‖u (n + 1) - u 1 - (n : ℝ) • P‖ + ‖u 1 - P‖ := norm_add_le _ _
    _ ≤ K * Real.log (n + 1 : ℕ) + ‖u 1 - P‖ := by
        exact add_le_add_left (hbound.trans (mul_le_mul_of_nonneg_left hharm hK)) _
    _ = ‖u 1 - P‖ + K * Real.log (n + 1 : ℕ) := add_comm _ _
