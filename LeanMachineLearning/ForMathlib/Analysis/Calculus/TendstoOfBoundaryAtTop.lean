/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.TendstoOfTendstoDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Convergence of functions from the convergence of their derivatives and a condition at infinity

Let `F i` and `f` be functions on `[a, ∞)` such that the derivatives of the `F i` are uniformly
bounded and converge pointwise to the derivative of `f`. If `F i x` is close to `f x` for large `x`,
in the order of quantifiers `∀ ε, ∀ᶠ x, ∀ᶠ i`, then `F i a → f a`. The function `f` need only be
continuous at the end point `a`.

## Main result

* `tendsto_of_tendsto_hasDerivAt_of_eventually_atTop`.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- **Integration of a convergence of derivatives from infinity.** The values may lie in any real
Banach space. -/
theorem tendsto_of_tendsto_hasDerivAt_of_eventually_atTop {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {l : Filter ι} [l.IsCountablyGenerated]
    {F F' : ι → ℝ → E} {f f' : ℝ → E} {a C : ℝ}
    (hF : ∀ᶠ i in l, ∀ x ∈ Ici a, HasDerivAt (F i) (F' i x) x)
    (hf : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (hfa : ContinuousWithinAt f (Ici a) a)
    (hbound : ∀ᶠ i in l, ∀ x ∈ Ici a, ‖F' i x‖ ≤ C)
    (hlim : ∀ x ∈ Ioi a, Tendsto (fun i => F' i x) l (𝓝 (f' x)))
    (htop : ∀ ε > 0, ∀ᶠ x in atTop, ∀ᶠ i in l, ‖F i x - f x‖ ≤ ε) :
    Tendsto (fun i => F i a) l (𝓝 (f a)) := by
  -- first the convergence at the points `x > a`
  have hx {x : ℝ} (hx : a < x) : Tendsto (fun i => F i x) l (𝓝 (f x)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨y, hy, hxy⟩ := ((htop (ε / 3) (by positivity)).and (eventually_ge_atTop x)).exists
    have hsub : uIcc x y ⊆ Ioi a := by
      rw [uIcc_of_le hxy]
      exact fun z hz => hx.trans_le hz.1
    have h1 : Tendsto (fun i => F i y - F i x) l (𝓝 (f y - f x)) :=
      tendsto_sub_of_tendsto_hasDerivAt (g := fun _ => C)
        (hF.mono fun i hi z hz => hi z (hsub hz).le) (fun z hz => hf z (hsub hz))
        intervalIntegrable_const
        (hbound.mono fun i hi z hz => hi z (hsub (uIoc_subset_uIcc hz)).le)
        fun z hz => hlim z (hsub (uIoc_subset_uIcc hz))
    filter_upwards [hy, Metric.tendsto_nhds.1 h1 (ε / 3) (by positivity)] with i hi1 hi2
    rw [dist_eq_norm] at hi2 ⊢
    have h2 : F i x - f x = (F i y - f y) - ((F i y - F i x) - (f y - f x)) := by abel
    rw [h2]
    linarith [norm_sub_le (F i y - f y) ((F i y - F i x) - (f y - f x))]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hC : 0 < |C| + 1 := by positivity
  have h1 : ∀ᶠ x in 𝓝[>] a, ‖f x - f a‖ < ε / 3 := by
    have := Metric.tendsto_nhds.1 (hfa.mono Ioi_subset_Ici_self) (ε / 3) (by positivity)
    simpa only [dist_eq_norm] using this
  have h2 : ∀ᶠ x in 𝓝[>] a, x < a + ε / (3 * (|C| + 1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_add_of_pos_right a (by positivity)))
  obtain ⟨x, ⟨hx1, hx2⟩, hax⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  filter_upwards [hF, hbound, Metric.tendsto_nhds.1 (hx hax) (ε / 3) (by positivity)]
    with i hi1 hi2 hi3
  rw [dist_eq_norm] at hi3 ⊢
  have h3 : ‖F i a - F i x‖ ≤ (|C| + 1) * ‖a - x‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hi1 z hz).hasDerivWithinAt)
      (fun z hz => (hi2 z hz).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)))
      (convex_Ici a) (mem_Ici.2 (le_of_lt hax)) (mem_Ici.2 le_rfl)
  have h4 : (|C| + 1) * ‖a - x‖ ≤ ε / 3 := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hax)]
    calc _ ≤ (|C| + 1) * (ε / (3 * (|C| + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  have h5 : F i a - f a = (F i a - F i x) + (F i x - f x) + (f x - f a) := by abel
  rw [h5]
  linarith [norm_add₃_le (a := F i a - F i x) (b := F i x - f x) (c := f x - f a)]
