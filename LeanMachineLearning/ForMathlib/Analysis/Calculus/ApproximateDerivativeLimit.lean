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

Elementary estimates used to pass from an approximate derivative to a statement about the
function (Talagrand's Lemma 6.4.10 and Theorem 6.4.13) and from an increment bound to a bound on
the sequence (Theorem 6.4.8).

* `norm_sub_sub_smul_le_of_norm_derivWithin_sub_le`, `norm_sub_sub_smul_le_of_norm_deriv_sub_le`:
  if the (right) derivative of `f` on `[a, b)`, resp. the derivative on `(a, b)` with `f` continuous
  on `[a, b]`, is within `δ` of a constant `c` then `‖f b - f a - (b - a) • c‖ ≤ (b - a) δ`.
* `norm_sub_le_of_norm_deriv_sub_le`: two such functions agreeing at `0` are `γ (ε + δ)`-close on
  `[0, γ]`.
* `norm_sub_le_of_norm_deriv_sub_le_of_tendsto`, `exists_tendsto_norm_sub_le_of_norm_deriv_sub_le`:
  if functions `f i` with a common value at `0` have derivatives within `ε i` of a common function
  on `(0, γ)`, `ε → 0` along a filter, then (when `f i γ → P`, resp. in a complete space) the limit
  `P` exists and `‖f i γ - P‖ ≤ γ ε i`.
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

/-- **Mean value inequality for an approximate derivative on an open interval.** If `f : ℝ → E` is
continuous on `[a, b]` and differentiable on `(a, b)` with derivative within `δ` of a constant `c`,
then `‖f b - f a - (b - a) • c‖ ≤ (b - a) δ`. -/
theorem norm_sub_sub_smul_le_of_norm_deriv_sub_le {f : ℝ → E} {a b δ : ℝ} {c : E}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt f d t ∧ ‖d - c‖ ≤ δ) :
    ‖f b - f a - (b - a) • c‖ ≤ (b - a) * δ := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have h1 : ∀ a' ∈ Ioo a b, ‖f b - f a' - (b - a') • c‖ ≤ (b - a') * δ := fun a' ha' =>
    norm_sub_sub_smul_le_of_norm_derivWithin_sub_le ha'.2.le
      (hf.mono (Icc_subset_Icc ha'.1.le le_rfl)) fun t ht => by
        obtain ⟨d, hd1, hd2⟩ := hd t ⟨ha'.1.trans_le ht.1, ht.2⟩
        exact ⟨d, hd1.hasDerivWithinAt, hd2⟩
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hfa : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
    exact (hf a ⟨le_rfl, hlt.le⟩).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hc : Tendsto (fun a' => ‖f b - f a' - (b - a') • c‖) (𝓝[>] a)
      (𝓝 ‖f b - f a - (b - a) • c‖) :=
    ((tendsto_const_nhds.sub hfa).sub ((tendsto_const_nhds.sub hid).smul tendsto_const_nhds)).norm
  have hc2 : Tendsto (fun a' => (b - a') * δ) (𝓝[>] a) (𝓝 ((b - a) * δ)) :=
    (tendsto_const_nhds.sub hid).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hc hc2 (by
    filter_upwards [Ioo_mem_nhdsGT hlt] with a' ha' using h1 a' ha')

/-- **Two functions whose derivatives are close to a common function and that agree at `0` are
close on `[0, γ]`.** -/
theorem norm_sub_le_of_norm_deriv_sub_le {f g : ℝ → E} {h : ℝ → E} {ε δ γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ContinuousOn f (Icc 0 γ)) (hg : ContinuousOn g (Icc 0 γ))
    (hdf : ∀ t ∈ Ioo 0 γ, ∃ d, HasDerivAt f d t ∧ ‖d - h t‖ ≤ ε)
    (hdg : ∀ t ∈ Ioo 0 γ, ∃ d, HasDerivAt g d t ∧ ‖d - h t‖ ≤ δ) (h0 : f 0 = g 0) :
    ‖f γ - g γ‖ ≤ γ * (ε + δ) := by
  have hdm : ∀ t ∈ Ioo 0 γ, ∃ d, HasDerivAt (fun x => f x - g x) d t ∧
      ‖d - (0 : E)‖ ≤ ε + δ := fun t ht => by
    obtain ⟨d1, h1, h1'⟩ := hdf t ht
    obtain ⟨d2, h2, h2'⟩ := hdg t ht
    refine ⟨d1 - d2, h1.sub h2, ?_⟩
    rw [sub_zero]
    calc ‖d1 - d2‖ = ‖(d1 - h t) - (d2 - h t)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖d1 - h t‖ + ‖d2 - h t‖ := norm_sub_le _ _
      _ ≤ ε + δ := add_le_add h1' h2'
  have := norm_sub_sub_smul_le_of_norm_deriv_sub_le hγ (hf.sub hg) hdm
  simpa [h0, mul_comm] using this

/-- **A family whose derivatives are `ε i`-close to a common function converges at rate
`γ ε i`.** If the functions `f i` are continuous on `[0, γ]`, agree at `0`, are differentiable on
`(0, γ)` with derivative within `ε i` of a common function `h`, `ε → 0` and `f i γ → P` along a
filter `l`, then `‖f i γ - P‖ ≤ γ ε i` for every `i`. -/
theorem norm_sub_le_of_norm_deriv_sub_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℝ → E} {h : ℝ → E} {ε : ι → ℝ} {γ : ℝ} {P : E} (hγ : 0 ≤ γ)
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 γ))
    (hd : ∀ i, ∀ t ∈ Ioo 0 γ, ∃ d, HasDerivAt (f i) d t ∧ ‖d - h t‖ ≤ ε i)
    (h0 : ∀ i j, f i 0 = f j 0) (hε : Tendsto ε l (𝓝 0)) (hlim : Tendsto (fun i => f i γ) l (𝓝 P))
    (i : ι) : ‖f i γ - P‖ ≤ γ * ε i := by
  have hlim' : Tendsto (fun j => ‖f i γ - f j γ‖) l (𝓝 ‖f i γ - P‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have hlim2 : Tendsto (fun j => γ * (ε i + ε j)) l (𝓝 (γ * (ε i + 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add hε)
  simpa using le_of_tendsto_of_tendsto hlim' hlim2 (Eventually.of_forall fun j =>
    norm_sub_le_of_norm_deriv_sub_le hγ (hf i) (hf j) (hd i) (hd j) (h0 i j))

/-- **The limit exists in a complete space.** Under the hypotheses of
`norm_sub_le_of_norm_deriv_sub_le_of_tendsto` without the convergence of `f i γ`, in a complete
space the values `f i γ` converge along `l` to some `P`, and `‖f i γ - P‖ ≤ γ ε i`. -/
theorem exists_tendsto_norm_sub_le_of_norm_deriv_sub_le [CompleteSpace E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {f : ι → ℝ → E} {h : ℝ → E} {ε : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 γ))
    (hd : ∀ i, ∀ t ∈ Ioo 0 γ, ∃ d, HasDerivAt (f i) d t ∧ ‖d - h t‖ ≤ ε i)
    (h0 : ∀ i j, f i 0 = f j 0) (hε : Tendsto ε l (𝓝 0)) :
    ∃ P : E, Tendsto (fun i => f i γ) l (𝓝 P) ∧ ∀ i, ‖f i γ - P‖ ≤ γ * ε i := by
  have hcauchy : Cauchy (Filter.map (fun i => f i γ) l) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun r hr => ?_⟩
    have hsmall : ∀ᶠ i in l, ε i < r / (2 * (γ + 1)) :=
      hε.eventually (gt_mem_nhds (by positivity))
    refine ⟨(fun i => f i γ) '' {i | ε i < r / (2 * (γ + 1))}, Filter.image_mem_map hsmall, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [dist_eq_norm]
    refine (norm_sub_le_of_norm_deriv_sub_le hγ (hf i) (hf j) (hd i) (hd j) (h0 i j)).trans_lt ?_
    have hi' : ε i < r / (2 * (γ + 1)) := hi
    have hj' : ε j < r / (2 * (γ + 1)) := hj
    calc γ * (ε i + ε j) ≤ γ * (r / (γ + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hγ
          rw [show r / (γ + 1) = r / (2 * (γ + 1)) + r / (2 * (γ + 1)) by field_simp; ring]
          linarith
      _ < r := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  obtain ⟨P, hP⟩ := CompleteSpace.complete hcauchy
  have hlim : Tendsto (fun i => f i γ) l (𝓝 P) := hP
  exact ⟨P, hlim, norm_sub_le_of_norm_deriv_sub_le_of_tendsto hγ hf hd h0 hε hlim⟩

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

/-- `1 / √n ≤ 2 (√n - √(n - 1))` for `n ≥ 1`. -/
theorem inv_sqrt_le_two_mul_sqrt_sub_sqrt {n : ℝ} (hn : 1 ≤ n) :
    1 / √n ≤ 2 * (√n - √(n - 1)) := by
  have ha : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have hb : 0 ≤ √(n - 1) := Real.sqrt_nonneg _
  have ha2 : √n ^ 2 = n := Real.sq_sqrt (by linarith)
  have hb2 : √(n - 1) ^ 2 = n - 1 := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ ha]
  nlinarith [sq_nonneg (√n - √(n - 1))]

/-- **Telescoping with a square-root error.** If the increments of `u : ℕ → E` from `n₀ ≥ 1` on are
within `K / √n` of a constant `P`, then `‖u N - N • P‖ ≤ ‖u n₀ - n₀ • P‖ + 2 K √N` for `N ≥ n₀`. -/
theorem norm_sub_smul_le_sqrt_of_norm_sub_succ_le {u : ℕ → E} {P : E} {K : ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (h : ∀ n : ℕ, n₀ ≤ n → ‖u (n + 1) - u n - P‖ ≤ K / √n) (N : ℕ)
    (hN : n₀ ≤ N) :
    ‖u N - (N : ℝ) • P‖ ≤ ‖u n₀ - (n₀ : ℝ) • P‖ + 2 * K * √N := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h n₀ le_rfl)
    have hs : 0 < √(n₀ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn₀)
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hs)
  have hmain : ∀ N : ℕ, n₀ ≤ N →
      ‖u N - (N : ℝ) • P‖ ≤ ‖u n₀ - (n₀ : ℝ) • P‖ + 2 * K * (√((N : ℝ) - 1) - √((n₀ : ℝ) - 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₀.trans hn
      have hstep : ‖u (n + 1) - ((n + 1 : ℕ) : ℝ) • P‖ ≤ ‖u n - (n : ℝ) • P‖ + K / √n := by
        calc ‖u (n + 1) - ((n + 1 : ℕ) : ℝ) • P‖
            = ‖(u n - (n : ℝ) • P) + (u (n + 1) - u n - P)‖ := by
              congr 1; push_cast; rw [add_smul, one_smul]; abel
          _ ≤ ‖u n - (n : ℝ) • P‖ + ‖u (n + 1) - u n - P‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_right (h n hn) _
      have hk : K / √n ≤ 2 * K * (√(n : ℝ) - √((n : ℝ) - 1)) := by
        have := mul_le_mul_of_nonneg_left (inv_sqrt_le_two_mul_sqrt_sub_sqrt hn1) hK
        calc K / √n = K * (1 / √n) := by ring
          _ ≤ _ := by linarith
      have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
      rw [hcast]
      linarith
  refine (hmain N hN).trans ?_
  have : 0 ≤ √((n₀ : ℝ) - 1) := Real.sqrt_nonneg _
  have h2 : √((N : ℝ) - 1) ≤ √N := Real.sqrt_le_sqrt (by linarith)
  nlinarith [mul_nonneg hK this, mul_le_mul_of_nonneg_left h2 hK]
