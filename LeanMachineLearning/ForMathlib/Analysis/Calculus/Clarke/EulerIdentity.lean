/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Calculus.Clarke.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Euler's identity for Clarke's generalized gradient

Let `Ψ t` be maps of a normed space which move the points near `x` with velocity `u` at `t = 0`, and
let `f` be Lipschitz near `x`. If the difference quotients `(f (Ψ t y) - f y) / t` converge to `d`
as `y → x` and `t → 0`, then every generalized gradient `ζ` at `x` satisfies `ζ u = d`. So all
generalized gradients have the same value in the direction `u`, although `f` need not be
differentiable.

This applies to functions which depend smoothly on a homogeneous map. Let `f y = g (m y)` with
`m (c • y) = c ^ L • m y` for `c > 0`, where `m` has values in a normed space and `g` is strictly
differentiable at `m x` with derivative `g'`. Then `ζ x = L * g' (m x)`.

* `LipschitzOnWith.tendsto_slope_of_tendsto_slope_comp`: the difference quotients of `f` in the
  direction `u` converge, also if the base point moves.
* `TauCeti.apply_eq_of_mem_clarkeSubdiff_of_tendsto_slope_comp`: the identity `ζ u = d`.
* `TauCeti.apply_eq_of_mem_clarkeSubdiff_comp_of_map_eq_smul`: the value `d` for `f = g ∘ m` if
  `m (Ψ t y) = φ t • m y`.
* `TauCeti.apply_self_eq_of_mem_clarkeSubdiff_comp_of_homogeneous`, `…_comp_of_forall_pos`: Euler's
  identity `ζ x = L * g' (m x)`.
* `TauCeti.apply_self_eq_of_mem_clarkeSubdiff_of_forall_pos`: Euler's identity `ζ x = L * f x` for a
  positively homogeneous function `f` of degree `L`.

For functions which are differentiable at `x`, Euler's identity is Mathlib's
`HasFDerivAt.apply_self_eq_smul_of_homogeneous`.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Lemma 9.2, for homogeneous functions on
  `ℝ^d`, and Lemma 10.2.
* Z. Ji and M. Telgarsky, *Directional convergence and alignment in deep learning*, NeurIPS 2020.
-/

public section

open Asymptotics Filter Set Topology
open scoped NNReal

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → ℝ} {x u : E} {K : ℝ≥0} {U : Set E} {Ψ : ℝ → E → E} {φ : ℝ → ℝ}
  {d L : ℝ} {g : F → ℝ} {g' : F →L[ℝ] ℝ} {m : E → F}

/-- **Difference quotients along a family of maps.** Let `f` be Lipschitz near `x`. If
`(Ψ t y - y) / t` tends to `u` and `(f (Ψ t y) - f y) / t` tends to `d` as `y → x` and `t → 0`, then
`(f (y + t • u) - f y) / t` tends to `d`. -/
theorem LipschitzOnWith.tendsto_slope_of_tendsto_slope_comp (hf : LipschitzOnWith K f U)
    (hU : U ∈ 𝓝 x)
    (hΨ : Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (Ψ p.2 p.1 - p.1)) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 u))
    (h : Tendsto (fun p : E × ℝ ↦ (f (Ψ p.2 p.1) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 d)) :
    Tendsto (fun p : E × ℝ ↦ (f (p.1 + p.2 • u) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 d) := by
  have hy : Tendsto (Prod.fst : E × ℝ → E) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 x) := tendsto_fst
  have ht : Tendsto (Prod.snd : E × ℝ → ℝ) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hne : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[≠] 0, p.2 ≠ 0 :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have h₁ : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[≠] 0, p.1 + p.2 • u ∈ U := by
    refine (hy.add (ht.smul_const u)).eventually_mem ?_
    simpa using hU
  have h₂ : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[≠] 0, Ψ p.2 p.1 ∈ U := by
    have := (hy.add (ht.smul hΨ)).eventually_mem (s := U) (by simpa using hU)
    filter_upwards [this, hne] with p hp hp0
    simpa [smul_inv_smul₀ hp0] using hp
  have hrest : Tendsto (fun p : E × ℝ ↦ K * ‖u - p.2⁻¹ • (Ψ p.2 p.1 - p.1)‖) (𝓝 x ×ˢ 𝓝[≠] 0)
      (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u)).sub hΨ).norm.const_mul (K : ℝ)
  refine h.congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ hrest)
  filter_upwards [h₁, h₂, hne] with p hp₁ hp₂ hp0
  have hnorm : ‖p.1 + p.2 • u - Ψ p.2 p.1‖ = |p.2| * ‖u - p.2⁻¹ • (Ψ p.2 p.1 - p.1)‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ hp0]
    congr 1
    abel
  have hlip := hf.dist_le_mul _ hp₁ _ hp₂
  rw [Real.dist_eq, dist_eq_norm, hnorm] at hlip
  rw [dist_comm, Real.dist_eq]
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, div_le_iff₀ (by positivity)]
  exact hlip.trans_eq (by ring)

namespace TauCeti

/-- **Generalized gradients along a family of maps.** Let `f` be Lipschitz near `x`. If
`(Ψ t y - y) / t` tends to `u` and `(f (Ψ t y) - f y) / t` tends to `d` as `y → x` and `t → 0`, then
`ζ u = d` for every generalized gradient `ζ` of `f` at `x`. -/
theorem apply_eq_of_mem_clarkeSubdiff_of_tendsto_slope_comp (hf : LipschitzOnWith K f U)
    (hU : U ∈ 𝓝 x)
    (hΨ : Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (Ψ p.2 p.1 - p.1)) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 u))
    (h : Tendsto (fun p : E × ℝ ↦ (f (Ψ p.2 p.1) - f p.1) / p.2) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 d))
    {ζ : StrongDual ℝ E} (hζ : ζ ∈ clarkeSubdiff f x) : ζ u = d := by
  have hslope := hf.tendsto_slope_of_tendsto_slope_comp hU hΨ h
  have hpos : clarkeDirDeriv f x u = (d : EReal) := by
    rw [clarkeDirDeriv_def]
    exact ((continuous_coe_real_ereal.tendsto _).comp (hslope.mono_left
      (Filter.prod_mono le_rfl (nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht)))).limsup_eq
  have hneg : clarkeDirDeriv f x (-u) = ((-d : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]
    have hmap : Tendsto (fun p : E × ℝ ↦ (p.1, -p.2)) (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 x ×ˢ 𝓝[≠] 0) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using (tendsto_snd.mono_right nhdsWithin_le_nhds : Tendsto (Prod.snd : E × ℝ → ℝ)
          (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 0)).neg
      · filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
        exact neg_ne_zero.2 (ne_of_gt hp)
    refine ((continuous_coe_real_ereal.tendsto _).comp
      ((hslope.comp hmap).neg.congr fun p ↦ ?_)).limsup_eq
    simp [div_neg]
  have h₁ := mem_clarkeSubdiff_iff.1 hζ u
  have h₂ := mem_clarkeSubdiff_iff.1 hζ (-u)
  rw [hpos, EReal.coe_le_coe_iff] at h₁
  rw [hneg, map_neg, EReal.coe_le_coe_iff] at h₂
  linarith

/-- **Generalized gradients of a smooth function of an equivariant map.** Let
`m (Ψ t y) = φ t • m y` for `y` near `x` and small `t`, where `φ 0 = 1`, `φ'(0) = L`, and
`(Ψ t y - y) / t` tends to `u` as `y → x` and `t → 0`. Let `m` be continuous at `x`, let `g` be
strictly differentiable at `m x` with derivative `g'`, and let `y ↦ g (m y)` be Lipschitz near `x`.
Then `ζ u = L * g' (m x)` for every generalized gradient `ζ` of this function at `x`. -/
theorem apply_eq_of_mem_clarkeSubdiff_comp_of_map_eq_smul
    (hf : LipschitzOnWith K (fun y ↦ g (m y)) U) (hU : U ∈ 𝓝 x) (hm : ContinuousAt m x)
    (hg : HasStrictFDerivAt g g' (m x))
    (hΨ : Tendsto (fun p : E × ℝ ↦ p.2⁻¹ • (Ψ p.2 p.1 - p.1)) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 u))
    (hφ : HasDerivAt φ L 0) (hφ0 : φ 0 = 1)
    (h : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[≠] 0, m (Ψ p.2 p.1) = φ p.2 • m p.1) {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ clarkeSubdiff (fun y ↦ g (m y)) x) : ζ u = L * g' (m x) := by
  refine apply_eq_of_mem_clarkeSubdiff_of_tendsto_slope_comp hf hU hΨ ?_ hζ
  have hmy : Tendsto (fun p : E × ℝ ↦ m p.1) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 (m x)) :=
    hm.tendsto.comp tendsto_fst
  have hφt : Tendsto (fun p : E × ℝ ↦ φ p.2) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 1) :=
    (hφ0 ▸ hφ.continuousAt.tendsto).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hquot : Tendsto (fun p : E × ℝ ↦ (φ p.2 - 1) / p.2) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 L) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hφ).comp tendsto_snd).congr fun p ↦ ?_
    simp [slope_def_field, hφ0]
  have hpair : Tendsto (fun p : E × ℝ ↦ (φ p.2 • m p.1, m p.1)) (𝓝 x ×ˢ 𝓝[≠] 0)
      (𝓝 (m x, m x)) := by
    simpa using (hφt.smul hmy).prodMk_nhds hmy
  have hO : (fun p : E × ℝ ↦ φ p.2 • m p.1 - m p.1) =O[𝓝 x ×ˢ 𝓝[≠] 0] fun p ↦ p.2 := by
    refine ((isBigO_refl (fun p : E × ℝ ↦ p.2) _).smul ((hquot.smul hmy).isBigO_one ℝ)).congr'
      ?_ (.of_forall fun p ↦ by simp)
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    rw [smul_smul, mul_div_cancel₀ _ hp, sub_smul, one_smul]
  have hrest := ((hg.isLittleO.comp_tendsto hpair).trans_isBigO hO).tendsto_div_nhds_zero
  have hlim := hrest.add (hquot.mul ((g'.continuous.tendsto _).comp hmy))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [h] with p hp
  simp only [Function.comp_apply, hp, map_sub, map_smul, smul_eq_mul]
  ring

/-- **Euler's identity for generalized gradients of a smooth function of a homogeneous map.** Let
`m ((1 + t) • y) = (1 + t) ^ L • m y` for `y` near `x` and small `t`, let `m` be continuous at `x`,
let `g` be strictly differentiable at `m x` with derivative `g'`, and let `y ↦ g (m y)` be Lipschitz
near `x`. Then `ζ x = L * g' (m x)` for every generalized gradient `ζ` of this function at `x`. -/
theorem apply_self_eq_of_mem_clarkeSubdiff_comp_of_homogeneous
    (hf : LipschitzOnWith K (fun y ↦ g (m y)) U) (hU : U ∈ 𝓝 x) (hm : ContinuousAt m x)
    (hg : HasStrictFDerivAt g g' (m x))
    (h : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[≠] 0, m ((1 + p.2) • p.1) = (1 + p.2) ^ L • m p.1)
    {ζ : StrongDual ℝ E} (hζ : ζ ∈ clarkeSubdiff (fun y ↦ g (m y)) x) :
    ζ x = L * g' (m x) := by
  refine apply_eq_of_mem_clarkeSubdiff_comp_of_map_eq_smul (Ψ := fun t y ↦ (1 + t) • y)
    (φ := fun t ↦ (1 + t) ^ L) hf hU hm hg ?_ ?_ (by simp) h hζ
  · refine (tendsto_fst : Tendsto (Prod.fst : E × ℝ → E) _ _).congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with p hp
    rw [add_smul, one_smul, add_sub_cancel_left, inv_smul_smul₀ hp]
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := L) (Or.inl (by simp))

/-- **Euler's identity for generalized gradients of a smooth function of a homogeneous map**, if
`m (c • y) = c ^ L • m y` for all `c > 0` and all `y`. The map `m` is continuous at `x`, the
function `g` is strictly differentiable at `m x` with derivative `g'`, and `y ↦ g (m y)` is
Lipschitz near `x`. -/
theorem apply_self_eq_of_mem_clarkeSubdiff_comp_of_forall_pos
    (hf : LipschitzOnWith K (fun y ↦ g (m y)) U) (hU : U ∈ 𝓝 x) (hm : ContinuousAt m x)
    (hg : HasStrictFDerivAt g g' (m x)) (h : ∀ c : ℝ, 0 < c → ∀ y, m (c • y) = c ^ L • m y)
    {ζ : StrongDual ℝ E} (hζ : ζ ∈ clarkeSubdiff (fun y ↦ g (m y)) x) :
    ζ x = L * g' (m x) := by
  refine apply_self_eq_of_mem_clarkeSubdiff_comp_of_homogeneous hf hU hm hg ?_ hζ
  have ht : Tendsto (Prod.snd : E × ℝ → ℝ) (𝓝 x ×ˢ 𝓝[≠] 0) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  filter_upwards [ht.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with p hp
  exact h _ (by linarith) _

/-- **Euler's identity for generalized gradients** of a function which is Lipschitz near `x` and
satisfies `f (c • y) = c ^ L * f y` for all `c > 0` and all `y`. -/
theorem apply_self_eq_of_mem_clarkeSubdiff_of_forall_pos (hf : LipschitzOnWith K f U)
    (hU : U ∈ 𝓝 x) (h : ∀ c : ℝ, 0 < c → ∀ y, f (c • y) = c ^ L * f y) {ζ : StrongDual ℝ E}
    (hζ : ζ ∈ clarkeSubdiff f x) : ζ x = L * f x :=
  apply_self_eq_of_mem_clarkeSubdiff_comp_of_forall_pos (g := id) hf hU
    (hf.continuousOn.continuousAt hU) (hasStrictFDerivAt_id (f x)) h hζ

end TauCeti
