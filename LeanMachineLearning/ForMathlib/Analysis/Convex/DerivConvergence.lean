/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Convergence of derivatives of convex functions at a point of differentiability

If convex functions `f i` converge pointwise to `g` on an open interval around `x` and `g` is
differentiable at `x`, then the derivatives `(f i)'(x)` converge to `g'(x)`.  This needs only that
`(f i)'(x)` is the slope of a supporting line of `f i` at `x`.  The proof squeezes this slope
between secant slopes of `f i` on either side of `x`; the secant slopes of `g` converge
to `g'(x)`, so a secant point `y` close to `x` is chosen first, then the index filter is passed to
the limit.  This is the positive counterpart of
`not_differentiableAt_of_convexOn_tendsto_of_derivative_gap`, where a derivative gap forces a
corner.

## Main declarations

* `eventually_lt_of_forall_add_mul_sub_le`: a right derivative of the limit bounds the slopes of
  supporting lines from above.
* `tendsto_deriv_of_forall_add_mul_sub_le`: convergence of the slopes of supporting lines.
* `tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo`: the statement at any point `x` of an open
  interval, for any filter `l` and scalar derivative values `d i`.
* `ConvexOn.continuousAt_deriv`: the derivative of a differentiable convex function is continuous.
* `ConvexOn.abs_deriv_sub_deriv_le`: the quantitative form for two convex functions.
-/

@[expose] public section

open Set Filter
open scoped Topology

/-- **An upper bound for the limits of slopes of supporting lines.** At the point `x` let `f i` have
a supporting line with the slope `d i`, and let `f i` converge to `g` pointwise on a neighbourhood
of `x` in `[x, ∞)`. If `g` has the right derivative `g'` at `x` and `g' < c`, then `d i < c` for
`l`-eventually all `i`. -/
theorem eventually_lt_of_forall_add_mul_sub_le {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    {d : ι → ℝ} {g : ℝ → ℝ} {g' c x : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝[≥] x)
    (hf : ∀ y ∈ S, ∀ᶠ i in l, f i x + d i * (y - x) ≤ f i y)
    (hlim : ∀ y ∈ S, Tendsto (fun i => f i y) l (𝓝 (g y))) (hg : HasDerivWithinAt g g' (Ici x) x)
    (hc : g' < c) : ∀ᶠ i in l, d i < c := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hg.mono Ioi_subset_Ici_self)
  have hS' : ∀ᶠ y in 𝓝[>] x, y ∈ S := nhdsWithin_mono x Ioi_subset_Ici_self hS
  have hx : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  obtain ⟨y, hyS, hxy, hy⟩ := (hS'.and (hx.and
    (h1.eventually (Iio_mem_nhds hc)))).exists
  have hT := ((hlim y hyS).sub (hlim x (mem_of_mem_nhdsWithin self_mem_Ici hS))).div_const (y - x)
  rw [← slope_def_field] at hT
  filter_upwards [hT.eventually (Iio_mem_nhds hy), hf y hyS] with i hi hfi
  exact ((le_div_iff₀ (sub_pos.2 hxy)).2 (by linarith)).trans_lt hi

/-- **An upper bound for the limits of slopes of supporting lines at nearby points.** At every point
`t ∈ S` let `f i` have a supporting line with the slope `d i t`, where `S` is a neighbourhood of `x`
in `[x, ∞)`, and let `f i` converge to `g` pointwise on `S`. If `g` has the right derivative `g'` at
`x` and `g' < c`, then for all `t > x` near `x` the bound `d i t < c` holds for `l`-eventually all
`i`. -/
theorem eventually_eventually_lt_of_forall_add_mul_sub_le {ι : Type*} {l : Filter ι}
    {f d : ι → ℝ → ℝ} {g : ℝ → ℝ} {g' c x : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝[≥] x)
    (hf : ∀ t ∈ S, ∀ y ∈ S, ∀ᶠ i in l, f i t + d i t * (y - t) ≤ f i y)
    (hlim : ∀ y ∈ S, Tendsto (fun i => f i y) l (𝓝 (g y))) (hg : HasDerivWithinAt g g' (Ici x) x)
    (hc : g' < c) : ∀ᶠ t in 𝓝[>] x, ∀ᶠ i in l, d i t < c := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hg.mono Ioi_subset_Ici_self)
  have h2 : Tendsto (fun t => 2 * t - x) (𝓝[>] x) (𝓝[>] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left ?_ nhdsWithin_le_nhds, ?_⟩
    · have h : Continuous fun t : ℝ => 2 * t - x := by fun_prop
      simpa [two_mul] using h.tendsto x
    · filter_upwards [self_mem_nhdsWithin] with t (ht : x < t)
      exact mem_Ioi.2 (by linarith)
  -- the slope between `t` and `2 * t - x` converges to `g'`
  have h3 : Tendsto (fun t => 2 * slope g x (2 * t - x) - slope g x t) (𝓝[>] x) (𝓝 g') := by
    simpa [two_mul] using ((h1.comp h2).const_mul 2).sub h1
  have hS' : ∀ᶠ y in 𝓝[>] x, y ∈ S := nhdsWithin_mono x Ioi_subset_Ici_self hS
  filter_upwards [hS', h2.eventually hS', h3.eventually (Iio_mem_nhds hc), self_mem_nhdsWithin]
    with t ht hy htc (hxt : x < t)
  have hT := ((hlim _ hy).sub (hlim t ht)).div_const (t - x)
  have e : (g (2 * t - x) - g t) / (t - x) = 2 * slope g x (2 * t - x) - slope g x t := by
    have : t - x ≠ 0 := (sub_pos.2 hxt).ne'
    rw [slope_def_field, slope_def_field, show 2 * t - x - x = 2 * (t - x) by ring]
    field_simp
    ring
  rw [e] at hT
  filter_upwards [hT.eventually (Iio_mem_nhds htc), hf t ht _ hy] with i hi hfi
  exact ((le_div_iff₀ (sub_pos.2 hxt)).2 (by linarith)).trans_lt hi

/-- **Slopes of supporting lines converge at a point where the limit is differentiable.** At the
point `x` let `f i` have a supporting line with the slope `d i`, and let `f i` converge to `g`
pointwise on a neighbourhood of `x`. If `g` is differentiable at `x`, then `d i → deriv g x`. The
functions `f i` need not be convex or differentiable. -/
theorem tendsto_deriv_of_forall_add_mul_sub_le {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ}
    {d : ι → ℝ} {g : ℝ → ℝ} {x : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 x)
    (hf : ∀ y ∈ S, ∀ᶠ i in l, f i x + d i * (y - x) ≤ f i y)
    (hlim : ∀ y ∈ S, Tendsto (fun i => f i y) l (𝓝 (g y))) (hg : DifferentiableAt ℝ g x) :
    Tendsto d l (𝓝 (deriv g x)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => eventually_lt_of_forall_add_mul_sub_le
    (mem_nhdsWithin_of_mem_nhds hS) hf hlim hg.hasDerivAt.hasDerivWithinAt hc⟩
  -- the lower bound is the upper bound for the reflected functions
  have hg' : HasDerivAt (fun y => g (-y)) (-deriv g x) (-x) := by
    have h : HasDerivAt g (deriv g x) (-(-x)) := by simpa only [neg_neg] using hg.hasDerivAt
    simpa [Function.comp_def] using h.scomp (-x) (hasDerivAt_neg (-x))
  have h := eventually_lt_of_forall_add_mul_sub_le (f := fun i y => f i (-y)) (d := fun i => -d i)
    (S := Neg.neg ⁻¹' S) (mem_nhdsWithin_of_mem_nhds
      (continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_neg])))
    (fun y hy => (hf _ hy).mono fun i hi => by rw [neg_neg]; linarith) (fun y hy => hlim _ hy)
    hg'.hasDerivWithinAt (neg_lt_neg hc)
  exact h.mono fun i hi => neg_lt_neg_iff.1 hi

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
    Tendsto d l (𝓝 (deriv g x)) :=
  tendsto_deriv_of_forall_add_mul_sub_le (Ioo_mem_nhds hx.1 hx.2) (fun _ hy =>
    (hconv.and hderiv).mono fun _ hi =>
      hi.1.add_mul_sub_le_of_hasDerivWithinAt hx hy hi.2.hasDerivWithinAt) hlim hg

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
