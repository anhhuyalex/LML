/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Second differences at a point of differentiability

The second difference `p (t + y) + p (t - y) - 2 p t` of a function that is differentiable at `t` is
`o(y)`. If `y D i` is bounded by the second differences of functions `f i` that converge to `p`,
then `D i → 0`. In statistical mechanics `f i` is the free energy, and `D i` is a mean deviation of
an observable.

## Main declarations

* `HasDerivAt.tendsto_inv_smul_second_difference`
* `tendsto_zero_of_mul_le_second_difference`
-/

@[expose] public section

open Filter Topology

/-- The second difference of a function that is differentiable at `t` is `o(y)`. -/
theorem HasDerivAt.tendsto_inv_smul_second_difference {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : 𝕜 → E} {p' : E} {t : 𝕜}
    (hp : HasDerivAt p p' t) :
    Tendsto (fun y => y⁻¹ • (p (t + y) + p (t - y) - (2 : ℕ) • p t)) (𝓝[≠] 0) (𝓝 0) := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hp
  have h2 := h1.comp (f := fun y : 𝕜 => -y) (x := 𝓝[≠] 0)
    ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds |> fun h =>
      tendsto_nhdsWithin_iff.2 ⟨h, eventually_mem_nhdsWithin.mono fun y hy => neg_ne_zero.2 hy⟩)
  have h := h1.sub h2
  rw [sub_self] at h
  refine h.congr fun y => ?_
  simp only [Function.comp_apply, inv_neg, ← sub_eq_add_neg]
  rw [neg_smul, sub_neg_eq_add, ← smul_add, two_nsmul]
  congr 1
  abel

/-- **A quantity dominated by second differences tends to zero at a point of differentiability.**
Let `D i ≥ 0` and, for every small `y > 0`, let `y D i` be at most the second difference
`f i (t + y) + f i (t - y) - 2 f i t`, up to an error that tends to `0` for fixed `y`. If `f i`
converges pointwise near `t` to a function that is differentiable at `t`, then `D i → 0`. -/
theorem tendsto_zero_of_mul_le_second_difference {ι : Type*} {l : Filter ι} {f e : ι → ℝ → ℝ}
    {p : ℝ → ℝ} {D : ι → ℝ} {t : ℝ} (hD : ∀ᶠ i in l, 0 ≤ D i)
    (h : ∀ᶠ y in 𝓝[>] 0, ∀ᶠ i in l,
      y * D i ≤ f i (t + y) + f i (t - y) - 2 * f i t + e i y)
    (hf : ∀ᶠ s in 𝓝 t, Tendsto (fun i => f i s) l (𝓝 (p s)))
    (he : ∀ᶠ y in 𝓝[>] 0, Tendsto (fun i => e i y) l (𝓝 0)) (hp : DifferentiableAt ℝ p t) :
    Tendsto D l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => hD.mono fun i hi => ha.trans_le hi, fun ε hε => ?_⟩
  have hadd : Tendsto (fun y => t + y) (𝓝[>] 0) (𝓝 t) :=
    (Continuous.tendsto' (by fun_prop) _ _ (add_zero t)).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun y => t - y) (𝓝[>] 0) (𝓝 t) :=
    (Continuous.tendsto' (by fun_prop) _ _ (sub_zero t)).mono_left nhdsWithin_le_nhds
  have hlt := (hp.hasDerivAt.tendsto_inv_smul_second_difference.mono_left
    (nhdsGT_le_nhdsNE 0)).eventually_lt_const hε
  obtain ⟨y, hy, hy0, h, he, hf1, hf2⟩ := (hlt.and (eventually_mem_nhdsWithin.and
    (h.and (he.and ((hadd.eventually hf).and (hsub.eventually hf)))))).exists
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inv_mul_lt_iff₀ hy0] at hy
  have hlim := ((hf1.add hf2).sub (hf.self_of_nhds.const_mul 2)).add he
  rw [add_zero] at hlim
  filter_upwards [h, hlim.eventually_lt_const hy] with i h1 h2
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) (le_of_lt hy0)
