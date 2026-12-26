/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Convexity of a function in terms of another function

A function `h` of a real variable is a convex function of `g` if
`(g c - g b) * (h b - h a) ≤ (g b - g a) * (h c - h b)` for `a < b < c`. For a strictly increasing
`g` this says that `h ∘ g⁻¹` is convex, and it avoids the inverse function. For differentiable
functions, `h` is then above its tangents as a function of `g`, and `h' / g'` is nondecreasing.

## Main results

* `deriv_mul_sub_le_of_slope_le`: `h` is above its tangents.
* `monotone_deriv_div_of_slope_le`: `h' / g'` is nondecreasing.
* `exists_supporting_slope_of_slope_le`: `h` has a supporting line at every point where `g` is not
  extremal, also if neither function is differentiable.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934, for
  the convexity of one function with respect to another.
-/

@[expose] public section

open Filter Topology Set

variable {f g h : ℝ → ℝ}

/-- If `h` is a convex function of `g`, then it lies above its tangents: the slope of `h` as a
function of `g` at the point `a` is `h' a / g' a`. -/
theorem deriv_mul_sub_le_of_slope_le (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (hs : ∀ a b c, a < b → b < c → (g c - g b) * (h b - h a) ≤ (g b - g a) * (h c - h b))
    (a c : ℝ) : deriv h a * (g c - g a) ≤ deriv g a * (h c - h a) := by
  have hc {F : ℝ → ℝ} (hF : Differentiable ℝ F) {l : Filter ℝ} (hl : l ≤ 𝓝 a) :
      Tendsto (fun b => F c - F b) l (𝓝 (F c - F a)) :=
    tendsto_const_nhds.sub ((hF.continuous.tendsto a).mono_left hl)
  have hd {F : ℝ → ℝ} (hF : Differentiable ℝ F) {l : Filter ℝ} (hl : l ≤ 𝓝[≠] a) :
      Tendsto (slope F a) l (𝓝 (deriv F a)) := (hF a).hasDerivAt.tendsto_slope.mono_left hl
  rcases lt_trichotomy a c with hac | rfl | hac
  · refine le_of_tendsto_of_tendsto ((hd hh (nhdsGT_le_nhdsNE a)).mul (hc hg nhdsWithin_le_nhds))
      ((hd hg (nhdsGT_le_nhdsNE a)).mul (hc hh nhdsWithin_le_nhds)) ?_
    filter_upwards [Ioo_mem_nhdsGT hac] with b hb
    rw [slope_def_field, slope_def_field, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hb.1).le
    linarith [hs a b c hb.1 hb.2]
  · simp
  · refine le_of_tendsto_of_tendsto ((hd hh (nhdsLT_le_nhdsNE a)).mul (hc hg nhdsWithin_le_nhds))
      ((hd hg (nhdsLT_le_nhdsNE a)).mul (hc hh nhdsWithin_le_nhds)) ?_
    filter_upwards [Ioo_mem_nhdsLT hac] with b hb
    have e (F : ℝ → ℝ) : slope F a b = (F a - F b) / (a - b) := by
      rw [slope_comm, slope_def_field]
    rw [e, e, div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hb.2).le
    linarith [hs c b a hb.1 hb.2]

/-- If `h` is a convex function of `g`, then `h' / g'` is nondecreasing. -/
theorem monotone_deriv_div_of_slope_le (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (h0 : ∀ x, 0 < deriv g x)
    (hs : ∀ a b c, a < b → b < c → (g c - g b) * (h b - h a) ≤ (g b - g a) * (h c - h b)) :
    Monotone fun x => deriv h x / deriv g x := by
  refine monotone_iff_forall_lt.2 fun a c hac => ?_
  have hd := sub_pos.2 (strictMono_of_deriv_pos h0 hac)
  have h1 := deriv_mul_sub_le_of_slope_le hg hh hs a c
  have h2 := deriv_mul_sub_le_of_slope_le hg hh hs c a
  calc deriv h a / deriv g a ≤ (h c - h a) / (g c - g a) := by
        rw [div_le_div_iff₀ (h0 a) hd]; linarith
    _ ≤ deriv h c / deriv g c := by rw [div_le_div_iff₀ hd (h0 c)]; linarith

/-- If `f` is a convex function of `g`, then it is constant on a flat piece `[a, b]` of `g` that has
smaller values of `g` on its left and larger values on its right, and there is a supporting line. -/
theorem exists_supporting_slope_of_slope_le (hg : Monotone g)
    (hfg : ∀ a b c, a < b → b < c → (g c - g b) * (f b - f a) ≤ (g b - g a) * (f c - f b))
    {a b u v : ℝ} (hab : g a = g b) (hu : g u < g a) (hv : g b < g v) :
    (∀ y, g y = g a → f y = f a) ∧ ∃ β, ∀ y, 0 ≤ f y - f a - β * (g y - g a) := by
  have hc {y z : ℝ} (hy : g y = g a) (hz : g z = g a) (hyz : y < z) : f y = f z := by
    have h1 := hfg u y z (hg.reflect_lt (hu.trans_eq hy.symm)) hyz
    have h2 := hfg y z v hyz (hg.reflect_lt (hz.trans_lt (hab.trans_lt hv)))
    rw [hy, hz, sub_self, zero_mul] at h1 h2
    exact (sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (sub_pos.2 hu)).1 h1)).antisymm
      (sub_nonpos.1 (nonpos_of_mul_nonpos_right h2 (by linarith)))
  have hflat (y : ℝ) (hy : g y = g a) : f y = f a := by
    rcases lt_trichotomy y a with h | rfl | h
    exacts [hc hy rfl h, rfl, (hc rfl hy h).symm]
  let S : Set ℝ := {y | g y < g a}
  let σ : ℝ → ℝ := fun y => (f a - f y) / (g a - g y)
  refine ⟨hflat, sSup (σ '' S), fun y => ?_⟩
  have hle {y z : ℝ} (hy : g y < g a) (hz : g a < g z) :
      σ y ≤ (f z - f a) / (g z - g a) := by
    simp only [σ]
    rw [div_le_div_iff₀ (sub_pos.2 hy) (sub_pos.2 hz)]
    linarith [hfg y a z (hg.reflect_lt hy) (hg.reflect_lt hz)]
  rcases lt_trichotomy (g y) (g a) with h | h | h
  · have h1 := le_csSup ⟨_, forall_mem_image.2 fun z (hz : g z < g a) => hle hz (hab.trans_lt hv)⟩
      (mem_image_of_mem σ (show y ∈ S from h))
    rw [div_le_iff₀ (sub_pos.2 h)] at h1
    linarith
  · simp [h, hflat y h]
  · have hS : S.Nonempty := ⟨u, hu⟩
    have h1 := csSup_le (hS.image σ) (forall_mem_image.2 fun z (hz : g z < g a) => hle hz h)
    rw [le_div_iff₀ (sub_pos.2 h)] at h1
    linarith
