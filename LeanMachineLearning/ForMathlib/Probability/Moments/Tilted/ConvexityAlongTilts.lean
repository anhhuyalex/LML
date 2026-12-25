/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Exponential tilts preserve convexity of one function in terms of another

Let `μ` be a measure on `ℝ` and let `M x f` be the mean of `f` under the tilted measure with the
density `exp (x y)`. Let `g` be strictly increasing, and let `f` be a convex function of `g`. Then
`M x f` is a convex function of `M x g`, as `x` varies. For the Gaussian law, `M x f` is the mean of
`f` after a Gaussian step from a multiple of `x`, so the theorem says that a tilted Gaussian step
preserves this convexity.

"`f` is a convex function of `g`" is stated without the inverse of `g`, by the slopes: for `a < b`
and `b < c`, `(g c - g b) * (f b - f a) ≤ (g b - g a) * (f c - f b)`. So the theorem can be applied
repeatedly.

The proof is the variation-diminishing property of the kernel `exp (x y)` for three points. For
`x₁ < x₂ < x₃`, a combination of the three densities that annihilates `1` and `g` is nonnegative
outside an interval `[a, b]` and nonpositive in it. The difference of `f` and its chord in `g`
through `a` and `b` has the same signs.

## Main results

* `MeasureTheory.integral_tilted_mul_lt`: the mean of a strictly increasing function is strictly
  increasing in the tilt, unless the measure is concentrated at one point.
* `MeasureTheory.integral_tilted_mul_slope_le`: the preservation of convexity.

## References

* S. Karlin, *Total Positivity*, Stanford University Press, 1968, for variation-diminishing kernels.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MeasureTheory

variable {μ : Measure ℝ} {f g : ℝ → ℝ} {x x' x₁ x₂ x₃ : ℝ}

/-- The mean under a tilted measure as an integral with a density. -/
private theorem integral_tilted_mul_eq (f : ℝ → ℝ) (x : ℝ) :
    ∫ y, f y ∂μ.tilted (fun y => x * y) =
      ∫ y, Real.exp (x * y) / (∫ z, Real.exp (x * z) ∂μ) * f y ∂μ := by
  simp only [integral_tilted, smul_eq_mul]

/-- Integrability of the density times a function. -/
private theorem integrable_density_mul (hf : Integrable f (μ.tilted fun y => x * y)) :
    Integrable (fun y => Real.exp (x * y) / (∫ z, Real.exp (x * z) ∂μ) * f y) μ := by
  by_cases h : Integrable (fun y => Real.exp (x * y)) μ
  · simpa only [smul_eq_mul, mul_div_assoc, div_mul_eq_mul_div, mul_comm, mul_left_comm] using
      ((integrable_tilted_iff h f).1 hf).div_const (∫ z, Real.exp (x * z) ∂μ)
  · simp [integral_undef h]

/-- The tilted density has the integral `1`. -/
private theorem integral_density_mul_const [NeZero μ]
    (h : Integrable (fun y => Real.exp (x * y)) μ) (c : ℝ) :
    ∫ y, Real.exp (x * y) / (∫ z, Real.exp (x * z) ∂μ) * c ∂μ = c := by
  rw [integral_mul_const, integral_div, div_self (integral_exp_pos h).ne', one_mul]

/-- **The mean of a strictly increasing function is strictly increasing in the tilt,** unless the
measure is concentrated at one point. -/
theorem integral_tilted_mul_lt (hg : StrictMono g) (hμ : ∀ b, ¬ ∀ᵐ y ∂μ, y = b) (hx : x < x')
    (h : Integrable (fun y => Real.exp (x * y)) μ) (h' : Integrable (fun y => Real.exp (x' * y)) μ)
    (hgi : Integrable g (μ.tilted fun y => x * y))
    (hgi' : Integrable g (μ.tilted fun y => x' * y)) :
    ∫ y, g y ∂μ.tilted (fun y => x * y) < ∫ y, g y ∂μ.tilted (fun y => x' * y) := by
  have : NeZero μ := ⟨fun h0 => hμ 0 (by simp [h0])⟩
  set Z := ∫ y, Real.exp (x * y) ∂μ with hZ
  set Z' := ∫ y, Real.exp (x' * y) ∂μ with hZ'
  have hZ0 : 0 < Z := integral_exp_pos h
  have hZ0' : 0 < Z' := integral_exp_pos h'
  have hd : 0 < x' - x := sub_pos.2 hx
  -- the two densities are equal at `b`
  let b := Real.log (Z' / Z) / (x' - x)
  let D : ℝ → ℝ := fun y => Real.exp (x' * y) / Z' - Real.exp (x * y) / Z
  have hD (y : ℝ) : D y = Real.exp (x * y) / Z' * (Real.exp ((x' - x) * y) -
      Real.exp ((x' - x) * b)) := by
    have h1 : Real.exp ((x' - x) * b) = Z' / Z := by
      rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by positivity)]
    have h2 : Real.exp (x' * y) = Real.exp (x * y) * Real.exp ((x' - x) * y) := by
      rw [← Real.exp_add]; ring_nf
    simp only [D, h1, h2]; field_simp
  have hpos (y : ℝ) (hy : y ≠ b) : 0 < D y * (g y - g b) := by
    have hc : 0 < Real.exp (x * y) / Z' := by positivity
    rw [hD, mul_assoc]
    refine mul_pos hc ?_
    rcases hy.lt_or_gt with hy | hy
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy hd)))
        (sub_neg.2 (hg hy))
    · exact mul_pos (sub_pos.2 (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy hd)))
        (sub_pos.2 (hg hy))
  have hnn (y : ℝ) : 0 ≤ D y * (g y - g b) := by
    rcases eq_or_ne y b with rfl | hy
    exacts [by simp, (hpos y hy).le]
  have i1 := integrable_density_mul hgi
  have i2 := integrable_density_mul hgi'
  have i3 := (h.div_const Z).mul_const (g b)
  have i4 := (h'.div_const Z').mul_const (g b)
  have e (y : ℝ) : D y * (g y - g b) = (Real.exp (x' * y) / Z' * g y - Real.exp (x * y) / Z * g y) -
      (Real.exp (x' * y) / Z' * g b - Real.exp (x * y) / Z * g b) := by
    simp only [D]; ring
  have hint : Integrable (fun y => D y * (g y - g b)) μ := by
    simp only [e]
    exact (i2.sub i1).sub (i4.sub i3)
  have h0 : ∫ y, D y * (g y - g b) ∂μ =
      ∫ y, g y ∂μ.tilted (fun y => x' * y) - ∫ y, g y ∂μ.tilted (fun y => x * y) := by
    simp only [e, integral_tilted_mul_eq]
    rw [integral_sub (by exact i2.sub i1) (by exact i4.sub i3), integral_sub i2 i1,
      integral_sub i4 i3]
    simp only [hZ, hZ', integral_density_mul_const h, integral_density_mul_const h']
    ring
  refine sub_pos.1 (h0 ▸ (integral_nonneg hnn).lt_of_ne fun h1 => hμ b ?_)
  refine ((integral_eq_zero_iff_of_nonneg hnn hint).1 h1.symm).mono fun y hy => ?_
  by_contra hne
  exact (hpos y hne).ne' hy

/-- The difference of `f` and its chord in `g` through `a` and `b` is nonnegative outside `[a, b]`
and nonpositive in `[a, b]`. -/
private theorem sub_chord_sign (hg : StrictMono g)
    (hfg : ∀ a b c, a < b → b < c → (g c - g b) * (f b - f a) ≤ (g b - g a) * (f c - f b))
    {a b : ℝ} (hab : a < b) (y : ℝ) :
    (y ∈ Icc a b → f y - f a - (f b - f a) / (g b - g a) * (g y - g a) ≤ 0) ∧
      (y ∉ Icc a b → 0 ≤ f y - f a - (f b - f a) / (g b - g a) * (g y - g a)) := by
  have hG : 0 < g b - g a := sub_pos.2 (hg hab)
  have e : f y - f a - (f b - f a) / (g b - g a) * (g y - g a) =
      ((g b - g a) * (f y - f a) - (f b - f a) * (g y - g a)) / (g b - g a) := by
    field_simp
  rw [e]
  refine ⟨fun hy => div_nonpos_of_nonpos_of_nonneg ?_ hG.le, fun hy => div_nonneg ?_ hG.le⟩
  · rcases hy.1.eq_or_lt with rfl | h1
    · simp
    rcases hy.2.eq_or_lt with rfl | h2
    · exact (by ring : _ = (0 : ℝ)).le
    linarith [hfg a y b h1 h2]
  · rcases lt_or_ge y a with h1 | h1
    · linarith [hfg y a b h1 hab]
    · linarith [hfg a b y hab (not_le.1 fun h2 => hy ⟨h1, h2⟩)]

/-- A convex combination of a decreasing and an increasing exponential is at most `1` exactly on a
compact interval, or it is at least `1` everywhere. -/
private theorem exists_Icc_of_exp_add_exp {p q s t : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (ht : 0 < t) (c : ℝ) :
    (∀ y, c ≤ p * Real.exp (-(s * y)) + q * Real.exp (t * y)) ∨
      ∃ a b, a < b ∧ ∀ y, y ∈ Icc a b ↔ p * Real.exp (-(s * y)) + q * Real.exp (t * y) ≤ c := by
  let E : ℝ → ℝ := fun y => p * Real.exp (-(s * y)) + q * Real.exp (t * y)
  have hE : Continuous E := by fun_prop
  have hexp (r : ℝ) : ConvexOn ℝ univ fun y => Real.exp (r * y) :=
    (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ r)).congr fun y _ => by simp
  have hc : ConvexOn ℝ univ E :=
    (((hexp (-s)).smul hp.le).add ((hexp t).smul hq.le)).congr fun y _ => by simp [E]
  by_cases h : ∀ y, c ≤ E y
  · exact .inl h
  push Not at h
  obtain ⟨y₀, hy₀⟩ := h
  refine .inr ?_
  let S := {y | E y ≤ c}
  have hcl : IsClosed S := isClosed_le hE continuous_const
  have hlin (r : ℝ) : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hsub : S ⊆ Icc (-(c / p / s)) (c / q / t) := fun y hy => by
    have h1 : p * -(s * y) ≤ c := (mul_le_mul_of_nonneg_left (hlin _) hp.le).trans
      ((le_add_of_nonneg_right (by positivity)).trans hy)
    have h2 : q * (t * y) ≤ c := (mul_le_mul_of_nonneg_left (hlin _) hq.le).trans
      ((le_add_of_nonneg_left (by positivity)).trans hy)
    constructor
    · rw [neg_le, le_div_iff₀ hs, le_div_iff₀ hp]; linarith
    · rw [le_div_iff₀ ht, le_div_iff₀ hq]; linarith
  have hcomp : IsCompact S := isCompact_Icc.of_isClosed_subset hcl hsub
  have hS0 : y₀ ∈ S := hy₀.le
  have hconn : IsPreconnected S := by
    have := (hc.convex_le c).isPreconnected
    simpa only [mem_univ, true_and] using this
  have hSI : S = Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact ⟨⟨y₀, hS0⟩, hconn⟩ hcomp
  refine ⟨sInf S, sSup S, ?_, fun y => by rw [← hSI]; rfl⟩
  -- the set contains a neighbourhood of `y₀`
  obtain ⟨y, hy, hyS⟩ : ∃ y, y₀ < y ∧ y ∈ S := by
    have h1 : ∀ᶠ y in 𝓝[>] y₀, E y < c :=
      nhdsWithin_le_nhds (hE.continuousAt.eventually_lt continuousAt_const hy₀)
    obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨y, h3, h2.le⟩
  exact ((csInf_le hcomp.bddBelow hS0).trans_lt hy).trans_le (le_csSup hcomp.bddAbove hyS)

/-- The combination of three densities that is used in the proof, as a factor of a function. -/
private theorem integral_comb {p q : ℝ} {F : ℝ → ℝ}
    (h₁ : Integrable F (μ.tilted fun y => x₁ * y)) (h₂ : Integrable F (μ.tilted fun y => x₂ * y))
    (h₃ : Integrable F (μ.tilted fun y => x₃ * y)) :
    Integrable (fun y => (p / (∫ z, Real.exp (x₁ * z) ∂μ) * Real.exp (x₁ * y) +
        q / (∫ z, Real.exp (x₃ * z) ∂μ) * Real.exp (x₃ * y) -
          (p + q) / (∫ z, Real.exp (x₂ * z) ∂μ) * Real.exp (x₂ * y)) * F y) μ ∧
      ∫ y, (p / (∫ z, Real.exp (x₁ * z) ∂μ) * Real.exp (x₁ * y) +
        q / (∫ z, Real.exp (x₃ * z) ∂μ) * Real.exp (x₃ * y) -
          (p + q) / (∫ z, Real.exp (x₂ * z) ∂μ) * Real.exp (x₂ * y)) * F y ∂μ =
        p * ∫ y, F y ∂μ.tilted (fun y => x₁ * y) + q * ∫ y, F y ∂μ.tilted (fun y => x₃ * y) -
          (p + q) * ∫ y, F y ∂μ.tilted (fun y => x₂ * y) := by
  have i₁ := (integrable_density_mul h₁).const_mul p
  have i₂ := (integrable_density_mul h₂).const_mul (p + q)
  have i₃ := (integrable_density_mul h₃).const_mul q
  have e (c Z t F : ℝ) : c / Z * t * F = c * (t / Z * F) := by ring
  simp only [sub_mul, add_mul _ _ (F _), e, integral_tilted_mul_eq]
  exact ⟨(i₁.add i₃).sub i₂, by
    rw [integral_sub (by exact i₁.add i₃) i₂, integral_add i₁ i₃]
    simp only [integral_const_mul]⟩

/-- A combination of the three densities is nonnegative, or it has the signs of the difference of
`f` and a chord in `g`. -/
private theorem comb_nonneg_or_exists_chord (hg : StrictMono g)
    (hfg : ∀ a b c, a < b → b < c → (g c - g b) * (f b - f a) ≤ (g b - g a) * (f c - f b))
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (w : ℝ) :
    (∀ y, 0 ≤ u * Real.exp (x₁ * y) + v * Real.exp (x₃ * y) - w * Real.exp (x₂ * y)) ∨
      ∃ α β, ∀ y, 0 ≤ (u * Real.exp (x₁ * y) + v * Real.exp (x₃ * y) - w * Real.exp (x₂ * y)) *
        (f y - α - β * g y) := by
  have e (y : ℝ) : u * Real.exp (x₁ * y) + v * Real.exp (x₃ * y) - w * Real.exp (x₂ * y) =
      Real.exp (x₂ * y) *
        (u * Real.exp (-((x₂ - x₁) * y)) + v * Real.exp ((x₃ - x₂) * y) - w) := by
    have h1 : Real.exp (x₁ * y) = Real.exp (x₂ * y) * Real.exp (-((x₂ - x₁) * y)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (x₃ * y) = Real.exp (x₂ * y) * Real.exp ((x₃ - x₂) * y) := by
      rw [← Real.exp_add]; ring_nf
    rw [h1, h3]; ring
  simp only [e]
  rcases exists_Icc_of_exp_add_exp hu hv (sub_pos.2 h12) (sub_pos.2 h23) w with
    h | ⟨a, b, hab, h⟩
  · exact .inl fun y => mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (h y))
  refine .inr ⟨f a - (f b - f a) / (g b - g a) * g a, (f b - f a) / (g b - g a), fun y => ?_⟩
  have hs := sub_chord_sign hg hfg hab y
  have e' : f y - (f a - (f b - f a) / (g b - g a) * g a) - (f b - f a) / (g b - g a) * g y =
      f y - f a - (f b - f a) / (g b - g a) * (g y - g a) := by ring
  rw [e', mul_assoc]
  refine mul_nonneg (Real.exp_pos _).le ?_
  by_cases hy : y ∈ Icc a b
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 ((h y).1 hy)) (hs.1 hy)
  · exact mul_nonneg (sub_nonneg.2 (not_le.1 fun h' => hy ((h y).2 h')).le) (hs.2 hy)

/-- If the measure is concentrated at `b`, then every tilted mean is the value at `b`. -/
private theorem integral_tilted_mul_of_ae_eq [IsProbabilityMeasure (μ.tilted fun y => x * y)]
    {b : ℝ} (hb : ∀ᵐ y ∂μ, y = b) (F : ℝ → ℝ) : ∫ y, F y ∂μ.tilted (fun y => x * y) = F b := by
  have h : ∀ᵐ y ∂μ.tilted (fun y => x * y), F y = F b :=
    (tilted_absolutelyContinuous μ _).ae_le (hb.mono fun y hy => congrArg F hy)
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

/-- The mean of the difference of `f` and an affine function of `g`. -/
private theorem integral_sub_affine {ν : Measure ℝ} [IsProbabilityMeasure ν] (hf : Integrable f ν)
    (hg : Integrable g ν) (α β : ℝ) : Integrable (fun y => f y - α - β * g y) ν ∧
      ∫ y, (f y - α - β * g y) ∂ν = ∫ y, f y ∂ν - α - β * ∫ y, g y ∂ν := by
  have i : Integrable (fun y => f y - α) ν := hf.sub (integrable_const α)
  refine ⟨i.sub (hg.const_mul β), ?_⟩
  rw [integral_sub i (hg.const_mul β), integral_sub hf (integrable_const α), integral_const_mul]
  simp

/-- **Exponential tilts preserve convexity in terms of another function.** Let `g` be strictly
increasing and let `f` be a convex function of `g`, in the form of the inequality of the slopes.
Then the mean of `f` under the measures tilted by `exp (x y)` is a convex function of the mean of
`g`, in the same form. -/
theorem integral_tilted_mul_slope_le (hg : StrictMono g)
    (hfg : ∀ a b c, a < b → b < c → (g c - g b) * (f b - f a) ≤ (g b - g a) * (f c - f b))
    (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hi : ∀ x ∈ ({x₁, x₂, x₃} : Set ℝ), Integrable (fun y => Real.exp (x * y)) μ ∧
      Integrable f (μ.tilted fun y => x * y) ∧ Integrable g (μ.tilted fun y => x * y)) :
    (∫ y, g y ∂μ.tilted (fun y => x₃ * y) - ∫ y, g y ∂μ.tilted (fun y => x₂ * y)) *
        (∫ y, f y ∂μ.tilted (fun y => x₂ * y) - ∫ y, f y ∂μ.tilted (fun y => x₁ * y)) ≤
      (∫ y, g y ∂μ.tilted (fun y => x₂ * y) - ∫ y, g y ∂μ.tilted (fun y => x₁ * y)) *
        (∫ y, f y ∂μ.tilted (fun y => x₃ * y) - ∫ y, f y ∂μ.tilted (fun y => x₂ * y)) := by
  obtain ⟨e₁, f₁, g₁⟩ := hi x₁ (by simp)
  obtain ⟨e₂, f₂, g₂⟩ := hi x₂ (by simp)
  obtain ⟨e₃, f₃, g₃⟩ := hi x₃ (by simp)
  rcases eq_or_ne μ 0 with rfl | h0
  · simp
  have : NeZero μ := ⟨h0⟩
  have p₁ := isProbabilityMeasure_tilted e₁
  have p₂ := isProbabilityMeasure_tilted e₂
  have p₃ := isProbabilityMeasure_tilted e₃
  by_cases hμ : ∃ b, ∀ᵐ y ∂μ, y = b
  · -- all the means are the values at `b`
    obtain ⟨b, hb⟩ := hμ
    simp only [integral_tilted_mul_of_ae_eq hb, sub_self, mul_zero, le_refl]
  have hμ' := fun b h => hμ ⟨b, h⟩
  have hq := sub_pos.2 (integral_tilted_mul_lt hg hμ' h12 e₁ e₂ g₁ g₂)
  have hp := sub_pos.2 (integral_tilted_mul_lt hg hμ' h23 e₂ e₃ g₂ g₃)
  set G₁ := ∫ y, g y ∂μ.tilted fun y => x₁ * y
  set G₂ := ∫ y, g y ∂μ.tilted fun y => x₂ * y
  set G₃ := ∫ y, g y ∂μ.tilted fun y => x₃ * y
  have hZ₁ := integral_exp_pos e₁
  have hZ₃ := integral_exp_pos e₃
  -- the combination of the densities annihilates `1` and `g`
  obtain ⟨-, hf⟩ := integral_comb (p := G₃ - G₂) (q := G₂ - G₁) f₁ f₂ f₃
  obtain ⟨i1, h1⟩ := integral_comb (μ := μ) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃)
    (p := G₃ - G₂) (q := G₂ - G₁) (integrable_const (1 : ℝ)) (integrable_const _)
    (integrable_const _)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at i1 h1
  refine sub_nonneg.1 (le_of_le_of_eq ?_ (hf.trans (by ring)))
  rcases comb_nonneg_or_exists_chord hg hfg h12 h23 (div_pos hp hZ₁) (div_pos hq hZ₃)
    ((G₃ - G₂ + (G₂ - G₁)) / ∫ z, Real.exp (x₂ * z) ∂μ) with h | ⟨α, β, h⟩
  · -- the combination is nonnegative with the integral `0`, so it is `0`
    have h2 := (integral_eq_zero_iff_of_nonneg h i1).1 (h1.trans (by ring))
    refine (integral_eq_zero_of_ae (h2.mono fun y hy => ?_)).ge
    have hy' : _ = (0 : ℝ) := hy
    simp only [hy', zero_mul, Pi.zero_apply]
  · have h₁ := integral_sub_affine f₁ g₁ α β
    have h₂ := integral_sub_affine f₂ g₂ α β
    have h₃ := integral_sub_affine f₃ g₃ α β
    have h4 := (integral_nonneg h).trans_eq (integral_comb h₁.1 h₂.1 h₃.1).2
    rw [h₁.2, h₂.2, h₃.2] at h4
    rw [hf]
    exact h4.trans_eq (by ring)

end MeasureTheory
