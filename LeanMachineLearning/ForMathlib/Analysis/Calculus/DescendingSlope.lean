/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The descending slope of a real function on a normed group

The **descending slope** of `f : E → ℝ` at `x` is
`slope(f, x) = limsup_{y → x} (f x - f y)⁺ / ‖y - x‖`
(notation in the scope `DescendingSlope`). It replaces the gradient norm in the Poincaré and
Herbst inequalities for functions that are only Lipschitz.

* Finite radius. For a Lipschitz `g`, the supremum of the difference quotient over `‖h‖ ≤ r`
  lies in `[0, A]` (`LipschitzWith.iSup_max_sub_div_norm_nonneg`,
  `LipschitzWith.iSup_max_sub_div_norm_le`), is measurable in `x`
  (`LipschitzWith.measurable_iSup_max_sub_div_norm`), and decreases to the slope as `r ↓ 0`.
* Hence the slope of a Lipschitz function is measurable
  (`LipschitzWith.measurable_limsup_max_sub_div_norm`) and its square is integrable for every
  finite measure (`LipschitzWith.integrable_limsup_max_sub_div_norm_sq`).
* At a point where `f` has derivative `L`, the slope is at most `‖L‖`
  (`HasFDerivAt.limsup_max_sub_div_norm_le`), because the increments of `f` are at most
  `(‖L‖ + ε) ‖y - x‖` nearby (`HasFDerivAt.eventually_norm_sub_le`, for maps between normed spaces).
* For a locally Lipschitz `f`: the slope is nonnegative, it depends only on the germ of `f`
  (`Filter.EventuallyEq.limsup_max_sub_div_norm_eq`), and it does not increase under truncation
  `max (-M) (min M f)` and grows by at most `B` under multiplication by a `1`-Lipschitz cutoff
  with values in `[0, 1]` when `|f| ≤ B`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

/-- The **descending slope** `limsup_{y → x} (f x - f y)⁺ / ‖y - x‖` of `f` at `x`. -/
scoped[DescendingSlope] notation "slope(" f ", " x ")" =>
  Filter.limsup (fun y => max (f x - f y) 0 / ‖y - x‖) (nhds x)

open scoped DescendingSlope

local notation "descent(" g ", " x ", " h ")" => max (g x - g (x + h)) 0 / ‖h‖
local notation "descentSup(" E ", " g ", " x ", " r ")" =>
  ⨆ h : {h : E // ‖h‖ ≤ r}, descent(g, x, (Subtype.val h))
local notation "radius(" n ")" => (1 / ((n : ℝ) + 1))

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] {A : ℝ≥0} {g : E → ℝ}

/-- The difference quotient `(g x - g (x + h))⁺ / ‖h‖` of an `A`-Lipschitz `g` is at most `A`. -/
theorem LipschitzWith.max_sub_div_norm_le (hg : LipschitzWith A g) (x h : E) :
    descent(g, x, h) ≤ A := by
  have hbound : g x - g (x + h) ≤ (A : ℝ) * ‖h‖ := by
    have hdist := hg.dist_le_mul x (x + h)
    rw [show dist x (x + h) = ‖h‖ by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left], Real.dist_eq] at hdist
    exact (le_abs_self _).trans hdist
  exact div_le_of_le_mul₀ (norm_nonneg _) A.coe_nonneg
    (max_le hbound (mul_nonneg A.coe_nonneg (norm_nonneg _)))

/-- For a Lipschitz `g`, the difference quotients `(g x - g (x + h))⁺ / ‖h‖` over `‖h‖ ≤ r` are
bounded above. -/
theorem LipschitzWith.bddAbove_range_max_sub_div_norm (hg : LipschitzWith A g) (x : E) (r : ℝ) :
    BddAbove (range fun h : {h : E // ‖h‖ ≤ r} => descent(g, x, h.val)) :=
  ⟨A, by rintro _ ⟨h, rfl⟩; exact hg.max_sub_div_norm_le x h.val⟩

/-- The finite-radius descending slope `⨆_{‖h‖ ≤ r} (g x - g (x + h))⁺ / ‖h‖` is nonnegative. -/
theorem LipschitzWith.iSup_max_sub_div_norm_nonneg (hg : LipschitzWith A g) (x : E) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ descentSup(E, g, x, r) :=
  (div_nonneg (le_max_right _ _) (norm_nonneg _)).trans
    (le_ciSup (hg.bddAbove_range_max_sub_div_norm x r)
      (⟨0, by simpa using hr⟩ : {h : E // ‖h‖ ≤ r}))

/-- The finite-radius descending slope of an `A`-Lipschitz function is at most `A`. -/
theorem LipschitzWith.iSup_max_sub_div_norm_le (hg : LipschitzWith A g) (x : E) {r : ℝ}
    (hr : 0 ≤ r) : descentSup(E, g, x, r) ≤ A := by
  have : Nonempty {h : E // ‖h‖ ≤ r} := ⟨⟨0, by simpa using hr⟩⟩
  exact ciSup_le fun h => hg.max_sub_div_norm_le x h.val

/-- The finite-radius descending slope of a Lipschitz function is measurable: it is a supremum
of continuous functions, hence lower semicontinuous. -/
theorem LipschitzWith.measurable_iSup_max_sub_div_norm [MeasurableSpace E]
    [OpensMeasurableSpace E] (hg : LipschitzWith A g) (r : ℝ) :
    Measurable (fun x => descentSup(E, g, x, r)) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup
    (f := fun (h : {h : E // ‖h‖ ≤ r}) (x : E) => descent(g, x, h.val))
    (fun x => hg.bddAbove_range_max_sub_div_norm x r)
  intro h
  exact (((hg.continuous.sub (hg.continuous.comp (continuous_id.add continuous_const))).max
    continuous_const).div_const _).lowerSemicontinuous

/-- As the radius `1 / (n + 1)` shrinks to `0`, the finite-radius descending slope of a Lipschitz
function decreases to its descending slope. -/
theorem LipschitzWith.tendsto_iSup_max_sub_div_norm (hg : LipschitzWith A g) (x : E) :
    Tendsto (fun n : ℕ => descentSup(E, g, x, radius(n))) atTop (𝓝 slope(g, x)) := by
  have hr (n : ℕ) : 0 ≤ radius(n) := by positivity
  have hbdd : BddBelow (range fun n : ℕ => descentSup(E, g, x, radius(n))) :=
    ⟨0, fun _ ⟨n, hn⟩ => hn ▸ hg.iSup_max_sub_div_norm_nonneg x (hr n)⟩
  have anti : Antitone (fun n : ℕ => descentSup(E, g, x, radius(n))) := by
    intro n m hnm
    have hnm' : radius(m) ≤ radius(n) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
    have : Nonempty {h : E // ‖h‖ ≤ radius(m)} := ⟨⟨0, by simpa using hr m⟩⟩
    refine ciSup_le fun h => le_ciSup (hg.bddAbove_range_max_sub_div_norm x (radius(n)))
      ⟨h.val, h.property.trans hnm'⟩
  have hle (y : E) : max (g x - g y) 0 / ‖y - x‖ ≤ A := by
    simpa only [add_sub_cancel] using hg.max_sub_div_norm_le x (y - x)
  -- Including the zero displacement makes the slope zero at an isolated point.
  have hco : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => max (g x - g y) 0 / ‖y - x‖) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.frequently (Eventually.of_forall fun _ =>
        div_nonneg (le_max_right _ _) (norm_nonneg _)))
  have heq : (⨅ n : ℕ, descentSup(E, g, x, radius(n))) = slope(g, x) := by
    apply le_antisymm
    · have hbounded := isBoundedUnder_of_eventually_le (f := 𝓝 x) (Eventually.of_forall hle)
      refine le_limsup_of_le hbounded fun b hb => ?_
      obtain ⟨n, -, hn⟩ := Metric.nhds_basis_closedBall_inv_nat_succ.mem_iff.mp hb
      have : Nonempty {h : E // ‖h‖ ≤ radius(n)} := ⟨⟨0, by simpa using hr n⟩⟩
      refine (ciInf_le hbdd n).trans (ciSup_le fun h => ?_)
      have hx : x + h.val ∈ Metric.closedBall x (radius(n)) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact h.property
      have hh := hn hx
      change max (g x - g (x + h.val)) 0 / ‖x + h.val - x‖ ≤ b at hh
      simpa only [add_sub_cancel_left] using hh
    · refine le_ciInf fun n => limsup_le_of_le hco ?_
      filter_upwards [Metric.closedBall_mem_nhds x (show 0 < radius(n) by positivity)] with y hy
      have hy' : ‖y - x‖ ≤ radius(n) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have h := le_ciSup (hg.bddAbove_range_max_sub_div_norm x (radius(n)))
        (⟨y - x, hy'⟩ : {h : E // ‖h‖ ≤ radius(n)})
      simpa only [add_sub_cancel] using h
  rw [← heq]
  exact tendsto_atTop_ciInf anti hbdd

/-- The descending slope of an `A`-Lipschitz function is at most `A` at every point. -/
theorem LipschitzWith.limsup_max_sub_div_norm_le (hg : LipschitzWith A g) (x : E) :
    slope(g, x) ≤ A := by
  have hc : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => max (g x - g y) 0 / ‖y - x‖) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun y => div_nonneg (le_max_right _ _) (norm_nonneg _)).frequently
  refine limsup_le_of_le hc (Eventually.of_forall fun y => ?_)
  simpa only [add_sub_cancel] using hg.max_sub_div_norm_le x (y - x)

/-- The nonnegative descending slope of a Lipschitz function is measurable. -/
theorem LipschitzWith.measurable_limsup_max_sub_div_norm
    [MeasurableSpace E] [OpensMeasurableSpace E] (hg : LipschitzWith A g) :
    Measurable (fun x => slope(g, x)) :=
  measurable_of_tendsto_metrizable (fun n => hg.measurable_iSup_max_sub_div_norm (radius(n)))
    (tendsto_pi_nhds.mpr hg.tendsto_iSup_max_sub_div_norm)

/-- The squared descending slope of a Lipschitz function is integrable for any finite measure. -/
theorem LipschitzWith.integrable_limsup_max_sub_div_norm_sq
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hg : LipschitzWith A g) :
    Integrable (fun x => slope(g, x) ^ 2) μ := by
  have hm : Measurable (fun x => slope(g, x) ^ 2) :=
    hg.measurable_limsup_max_sub_div_norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((A : ℝ) ^ 2) (ae_of_all _ fun x => ?_)
  refine le_of_tendsto ((hg.tendsto_iSup_max_sub_div_norm x).pow 2).norm
    (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (hg.iSup_max_sub_div_norm_nonneg x (by positivity))
    (hg.iSup_max_sub_div_norm_le x (by positivity)) 2

end Lipschitz

/-- Near a point where `f` has the derivative `L`, the increments of `f` are at most
`(‖L‖ + ε) ‖y - x‖`. -/
theorem HasFDerivAt.eventually_norm_sub_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {L : E →L[𝕜] F} {x : E} (hd : HasFDerivAt f L x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ (‖L‖ + ε) * ‖y - x‖ := by
  filter_upwards [hd.isLittleO.def hε] with y hy
  calc ‖f y - f x‖ ≤ ‖f y - f x - L (y - x)‖ + ‖L (y - x)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f y - f x - L (y - x)) (L (y - x))
    _ ≤ ε * ‖y - x‖ + ‖L‖ * ‖y - x‖ := add_le_add hy (L.le_opNorm _)
    _ = _ := by ring

/-- The descending slope at a differentiability point is bounded by the norm of the derivative. -/
theorem HasFDerivAt.limsup_max_sub_div_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {L : E →L[ℝ] ℝ} {x : E} (hd : HasFDerivAt f L x) :
    slope(f, x) ≤ ‖L‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => max (f x - f y) 0 / ‖y - x‖) :=
    IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ => div_nonneg (le_max_right _ _) (norm_nonneg _)).frequently
  apply limsup_le_of_le hc
  filter_upwards [hd.eventually_norm_sub_le hε] with y hy
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (max_le (le_trans ?_ hy) (by positivity))
  rw [norm_sub_rev, Real.norm_eq_abs]
  exact le_abs_self _

section LocallyLipschitz

variable {E : Type*} [NormedAddCommGroup E] {f g : E → ℝ}

local notation "decQuot(" f ", " x ", " y ")" => max (f x - f y) 0 / ‖y - x‖

private theorem decQuot_nonneg (f : E → ℝ) (x y : E) :
    0 ≤ decQuot(f, x, y) := div_nonneg (le_max_right _ _) (norm_nonneg _)

private theorem isBoundedUnder_le_decQuot (hf : LocallyLipschitz f) (x : E) :
    IsBoundedUnder (· ≤ ·) (𝓝 x) (fun y => decQuot(f, x, y)) := by
  obtain ⟨K, s, hs, hK⟩ := hf x
  apply isBoundedUnder_of_eventually_le (a := (K : ℝ))
  filter_upwards [hs] with y hy
  have hd := hK.dist_le_mul x (mem_of_mem_nhds hs) y hy
  rw [show dist x y = ‖y - x‖ by rw [dist_comm, dist_eq_norm], Real.dist_eq] at hd
  exact div_le_of_le_mul₀ (norm_nonneg _) K.coe_nonneg
    (max_le ((le_abs_self _).trans hd) (mul_nonneg K.coe_nonneg (norm_nonneg _)))

/-- The descending slope is nonnegative wherever the function is locally Lipschitz. -/
theorem LocallyLipschitz.limsup_max_sub_div_norm_nonneg (hf : LocallyLipschitz f) (x : E) :
    0 ≤ slope(f, x) :=
  le_limsup_of_frequently_le (Eventually.of_forall (decQuot_nonneg f x)).frequently
    (isBoundedUnder_le_decQuot hf x)

/-- **Comparison of descending slopes.** If, near `x`, the difference quotients of `g` exceed
those of the locally Lipschitz `f` by at most `B`, then `slope(g, x) ≤ slope(f, x) + B`. -/
theorem LocallyLipschitz.limsup_max_sub_div_norm_le_add {x : E} {B : ℝ}
    (hf : LocallyLipschitz f) (h : ∀ᶠ y in 𝓝 x, decQuot(g, x, y) ≤ decQuot(f, x, y) + B) :
    slope(g, x) ≤ slope(f, x) + B := by
  have hfco : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => decQuot(f, x, y)) :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall (decQuot_nonneg f x)).frequently
  have hgco : IsCoboundedUnder (· ≤ ·) (𝓝 x) (fun y => decQuot(g, x, y)) :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall (decQuot_nonneg g x)).frequently
  have hfb := isBoundedUnder_le_decQuot hf x
  rw [← limsup_add_const (𝓝 x) (fun y => decQuot(f, x, y)) B hfb hfco]
  exact limsup_le_limsup h hgco (isBoundedUnder_le_add hfb isBoundedUnder_const)

/-- The descending slope at `x` depends only on the germ of the function at `x`. -/
theorem Filter.EventuallyEq.limsup_max_sub_div_norm_eq {x : E} (h : f =ᶠ[𝓝 x] g) :
    slope(f, x) = slope(g, x) := by
  have hx := h.eq_of_nhds
  apply limsup_congr
  filter_upwards [h] with y hy using by rw [hx, hy]

private theorem max_sub_zero_le_of_monotone_of_lipschitzWith {F : ℝ → ℝ} (hF : Monotone F)
    (hL : LipschitzWith 1 F) (x y : ℝ) :
    max (F x - F y) 0 ≤ max (x - y) 0 := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right (sub_nonpos.mpr (hF hxy))]
    exact le_max_right _ _
  · rw [max_eq_left (sub_nonneg.mpr (hF hyx)), max_eq_left (sub_nonneg.mpr hyx)]
    have h := hL.dist_le_mul x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (hF hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)] using h

/-- Truncating a locally Lipschitz function to `[-M, M]` does not increase its descending
slope. -/
theorem LocallyLipschitz.limsup_max_sub_div_norm_truncate_le (hf : LocallyLipschitz f) (M : ℝ)
    (x : E) : slope((fun y => max (-M) (min M (f y))), x) ≤ slope(f, x) := by
  let F (t : ℝ) := max (-M) (min M t)
  have hm : Monotone F := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  have hL : LipschitzWith 1 F := (LipschitzWith.id.const_min _).const_max _
  simpa only [add_zero] using hf.limsup_max_sub_div_norm_le_add (x := x) (B := 0)
    (g := fun y => F (f y)) (Eventually.of_forall fun y => by
      rw [add_zero]
      exact div_le_div_of_nonneg_right (max_sub_zero_le_of_monotone_of_lipschitzWith hm hL _ _)
        (norm_nonneg _))

/-- Multiplying a locally Lipschitz `f` with `|f| ≤ B` by a `1`-Lipschitz cutoff `φ` with values in
`[0, 1]` raises the descending slope by at most `B`. -/
theorem LocallyLipschitz.limsup_max_sub_div_norm_mul_le_add {φ : E → ℝ}
    (hφ : LipschitzWith 1 φ) (hφ₀ : ∀ x, 0 ≤ φ x) (hφ₁ : ∀ x, φ x ≤ 1)
    (hf : LocallyLipschitz f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x : E) :
    slope((fun y => φ y * f y), x) ≤ slope(f, x) + B := by
  have hB₀ : 0 ≤ B := (abs_nonneg (f x)).trans (hB x)
  refine hf.limsup_max_sub_div_norm_le_add (g := fun y : E => φ y * f y) (x := x)
    (B := B) (Eventually.of_forall fun y => ?_)
  by_cases hxy : y = x
  · simp [hxy, hB₀]
  have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hφd := hφ.dist_le_mul x y
  rw [show dist x y = ‖y - x‖ by rw [dist_comm, dist_eq_norm],
    Real.dist_eq, NNReal.coe_one, one_mul] at hφd
  have h1 : φ x * (f x - f y) ≤ max (f x - f y) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hφ₀ x)).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hφ₁ x))
  have h2 : (φ x - φ y) * f y ≤ B * ‖y - x‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm B]
    exact mul_le_mul hφd (hB y) (abs_nonneg _) hnorm.le
  have hsub : φ x * f x - φ y * f y = φ x * (f x - f y) + (φ x - φ y) * f y := by
    ring
  have hmax : max (φ x * f x - φ y * f y) 0 ≤ max (f x - f y) 0 + B * ‖y - x‖ := by
    rw [hsub]
    exact max_le (add_le_add h1 h2) (add_nonneg (le_max_right _ _) (mul_nonneg hB₀ hnorm.le))
  change max (φ x * f x - φ y * f y) 0 / ‖y - x‖ ≤ max (f x - f y) 0 / ‖y - x‖ + B
  apply (div_le_iff₀ hnorm).mpr
  rw [add_mul, div_mul_cancel₀ _ hnorm.ne']
  exact hmax

end LocallyLipschitz
