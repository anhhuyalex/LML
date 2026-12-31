/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Convergence of derivatives of convex functions at a point of differentiability

If convex functions `f i` converge pointwise to `g` on an open interval around `0` and `g` is
differentiable at `0`, then the derivatives `(f i)'(0)` converge to `g'(0)`.  The proof squeezes
`(f i)'(x)` between secant slopes of `f i` on either side of `x`; the secant slopes of `g` converge
to `g'(x)`, so a secant point `y` close to `x` is chosen first, then the index filter is passed to
the limit.  This is the positive counterpart of
`not_differentiableAt_of_convexOn_tendsto_of_derivative_gap`, where a derivative gap forces a
corner.

## Main declarations

* `tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo`: the statement at any point `x` of an open
  interval, for any filter `l` and scalar derivative values `d i`.
* `ConvexOn.continuousAt_deriv`: the derivative of a differentiable convex function is continuous.
* `ConvexOn.abs_deriv_sub_deriv_le`: the quantitative form for two convex functions.
-/

@[expose] public section

open Set Filter
open scoped Topology

/-- **Derivatives of pointwise-convergent convex functions converge at a point where the limit is
differentiable.**  Let `f i` be convex on `(a, b)` with derivative `d i` at `x ∈ (a, b)` for
`l`-eventually all `i`, and suppose `f i` converges to `g` pointwise on `(a, b)` along `l`.  If `g`
is differentiable at `x`, then `d i → deriv g x`. -/
theorem tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo
    {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {d : ι → ℝ}
    {g : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hconv : ∀ᶠ i in l, ConvexOn ℝ (Ioo a b) (f i))
    (hderiv : ∀ᶠ i in l, HasDerivAt (f i) (d i) x)
    (hlim : ∀ y ∈ Ioo a b, Tendsto (fun i => f i y) l (𝓝 (g y)))
    (hg : DifferentiableAt ℝ g x) :
    Tendsto d l (𝓝 (deriv g x)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have hsec := hg.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)
    have hlo : ∀ᶠ y in 𝓝[<] x, a < y :=
      (show ∀ᶠ y in 𝓝 x, a < y from Ioi_mem_nhds hx.1).filter_mono inf_le_left
    have hneg : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
    obtain ⟨y, hya, hyx, hcy⟩ :=
      (hlo.and (hneg.and (hsec.eventually (Ioi_mem_nhds hc)))).exists
    have hy : y ∈ Ioo a b := ⟨hya, hyx.trans hx.2⟩
    have hT : Tendsto (fun i => slope (f i) x y) l (𝓝 (slope g x y)) := by
      simp only [slope_def_field]
      exact ((hlim y hy).sub (hlim x hx)).div_const _
    filter_upwards [hT.eventually (Ioi_mem_nhds hcy), hconv, hderiv] with i hi hci hdi
    have hb := hci.slope_le_of_hasDerivAt hy hx hyx hdi
    rw [slope_comm] at hb
    exact hi.trans_le hb
  · have hsec := hg.hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
    have hhi : ∀ᶠ y in 𝓝[>] x, y < b :=
      (show ∀ᶠ y in 𝓝 x, y < b from Iio_mem_nhds hx.2).filter_mono inf_le_left
    have hpos : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    obtain ⟨y, hyb, hxy, hyc⟩ :=
      (hhi.and (hpos.and (hsec.eventually (Iio_mem_nhds hc)))).exists
    have hy : y ∈ Ioo a b := ⟨hx.1.trans hxy, hyb⟩
    have hT : Tendsto (fun i => slope (f i) x y) l (𝓝 (slope g x y)) := by
      simp only [slope_def_field]
      exact ((hlim y hy).sub (hlim x hx)).div_const _
    filter_upwards [hT.eventually (Iio_mem_nhds hyc), hconv, hderiv] with i hi hci hdi
    exact (hci.le_slope_of_hasDerivAt hx hy hxy hdi).trans_lt hi

/-- **The derivative of a differentiable convex function is continuous.** It is enough that `f` is
convex on a neighbourhood `S` of `x` and differentiable near `x`. -/
theorem ConvexOn.continuousAt_deriv {f : ℝ → ℝ} {S : Set ℝ} {x : ℝ} (hf : ConvexOn ℝ S f)
    (hS : S ∈ 𝓝 x) (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) : ContinuousAt (deriv f) x := by
  obtain ⟨r, hr, hrS⟩ := Metric.eventually_nhds_iff.1 ((show ∀ᶠ y in 𝓝 x, y ∈ S from hS).and hd)
  simp only [Real.dist_eq] at hrS
  have hsub {y : ℝ} (hy : |y - x| < r / 2) {z : ℝ} (hz : z ∈ Ioo (x - r / 2) (x + r / 2)) :
      |z + (y - x) - x| < r := by
    have := abs_lt.1 hy
    exact abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hnear : ∀ᶠ y in 𝓝 x, |y - x| < r / 2 := by
    exact Metric.eventually_nhds_iff.2 ⟨r / 2, half_pos hr, fun _ h => (Real.dist_eq _ _) ▸ h⟩
  refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (f := fun y z => f (z + (y - x)))
    (a := x - r / 2) (b := x + r / 2) ⟨by linarith, by linarith⟩ ?_ ?_ (fun z hz => ?_)
      hd.self_of_nhds
  · filter_upwards [hnear] with y hy
    refine ((hf.translate_left (c := y - x)).subset (fun z hz => ?_) (convex_Ioo _ _)).congr
      fun z _ => rfl
    simpa only [mem_preimage, add_comm] using (hrS (hsub hy hz)).1
  · filter_upwards [hd] with y hy
    exact HasDerivAt.comp_add_const x (y - x) (by simpa using hy.hasDerivAt)
  · have hc : ContinuousAt f z := (hrS (by
      simpa using hsub (y := x) (by simpa using half_pos hr) hz)).2.continuousAt
    refine hc.tendsto.comp ?_
    simpa using ((continuous_id.sub (continuous_const (y := x))).const_add z).tendsto (x := x)

/-- **Two close convex functions have close derivatives** (Panchenko, *The Sherrington–Kirkpatrick
Model*, Lemma 3.2).  Let `f` and `g` be convex on `S`, with derivatives `f'` and `g'` at `x`, and
let `g₁` and `g₂` be the derivatives of `g` at `x - y` and `x + y`.  Then
`|f' - g'| ≤ g₂ - g₁ + δ / y`, where `δ` is the sum of `|f - g|` over the three points `x - y`,
`x`, `x + y`.  The derivatives of `f` away from `x` are not used. -/
theorem ConvexOn.abs_deriv_sub_deriv_le {S : Set ℝ} {f g : ℝ → ℝ} {x y f' g' g₁ g₂ : ℝ}
    (hf : ConvexOn ℝ S f) (hg : ConvexOn ℝ S g) (hy : 0 < y) (h₁ : x - y ∈ S) (h₂ : x + y ∈ S)
    (hf' : HasDerivAt f f' x) (hg' : HasDerivAt g g' x)
    (hg₁ : HasDerivAt g g₁ (x - y)) (hg₂ : HasDerivAt g g₂ (x + y)) :
    |f' - g'| ≤ g₂ - g₁ +
      (|f (x + y) - g (x + y)| + |f (x - y) - g (x - y)| + |f x - g x|) / y := by
  have hx : x ∈ S := hf.1.ordConnected.out h₁ h₂ ⟨by linarith, by linarith⟩
  have hlt₁ : x - y < x := by linarith
  have hlt₂ : x < x + y := by linarith
  have mul : ∀ {a b : ℝ}, a ≤ b / y → y * a ≤ b := fun h => by rwa [le_div_iff₀' hy] at h
  have mul' : ∀ {a b : ℝ}, b / y ≤ a → b ≤ y * a := fun h => by rwa [div_le_iff₀' hy] at h
  have f1 := hf.le_slope_of_hasDerivAt hx h₂ hlt₂ hf'
  have f2 := hf.slope_le_of_hasDerivAt h₁ hx hlt₁ hf'
  have g1 := hg.slope_le_of_hasDerivAt hx h₂ hlt₂ hg₂
  have g2 := hg.le_slope_of_hasDerivAt h₁ hx hlt₁ hg₁
  have g3 := hg.le_slope_of_hasDerivAt hx h₂ hlt₂ hg'
  have g4 := hg.slope_le_of_hasDerivAt h₁ hx hlt₁ hg'
  simp only [slope_def_field, add_sub_cancel_left, sub_sub_cancel] at f1 f2 g1 g2 g3 g4
  have e : y * (g₂ - g₁ + (|f (x + y) - g (x + y)| + |f (x - y) - g (x - y)| + |f x - g x|) / y) =
      y * g₂ - y * g₁ + (|f (x + y) - g (x + y)| + |f (x - y) - g (x - y)| + |f x - g x|) := by
    field_simp
  refine le_of_mul_le_mul_left (a := y) ?_ hy
  rw [e, ← abs_of_pos hy, ← abs_mul, abs_of_pos hy, mul_sub]
  have := abs_le.1 (le_refl |f (x + y) - g (x + y)|)
  have := abs_le.1 (le_refl |f (x - y) - g (x - y)|)
  have := abs_le.1 (le_refl |f x - g x|)
  rw [abs_le]
  constructor <;> linarith [mul f1, mul' f2, mul' g1, mul g2, mul g3, mul' g4]
