/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.Basic

/-!
# An observable lies between the one-sided derivatives of the limiting free energy

Let `X i` and `b i` be random functions on finite sets, and let `n i → ∞`. Suppose that the mean
free energy of `X i + x b i`, divided by `n i`, converges to `p x` for `x` near `t`, and that the
free energy fluctuates less than `n i`. Then `b i / n i` lies, up to a small error, between the left
and the right derivative of `p` at `t`, on average over the Gibbs measure with the coefficient `t`.

This holds at every point `t`, and not only at the points where `p` is differentiable. At such a
point the interval has one element, and `b i / n i` is close to `p' t`.

The proof uses one inequality. If `φ x` is the free energy, `m` is a number and `y > 0`, then
`y ⟨(b - m)⁺⟩ₜ ≤ log 2 + (φ (t + y) - φ t - y m)⁺`, by Jensen's inequality. Divide by `y n i`, and
let first `i` and then `y` tend to its limit. The left derivative follows with `-b` in place of `b`.

## Main results

* `ProbabilityTheory.mul_integral_integral_max_sub_count_tilted_le`: the inequality for the mean
  over the randomness.
* `ProbabilityTheory.tendsto_integral_integral_max_div_sub_of_hasDerivWithinAt_Ioi`: the bound by
  the right derivative.
* `ProbabilityTheory.tendsto_integral_integral_max_sub_div_of_hasDerivWithinAt_Iio`: the bound by
  the left derivative.
* `ProbabilityTheory.tendsto_integral_integral_abs_div_sub_of_hasDerivAt`: the case of a
  differentiable limit.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 3.8, for a Gaussian
  term of the energy and a differentiable limit.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace ProbabilityTheory

section FiniteSystem

variable {α Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X b : Ω → α → ℝ}

/-- **The mean excess of an observable over a number `m`.** Let `φ x` be the free energy of
`X + x b`. For `y > 0`, the mean of `(b - m)⁺` under the Gibbs measure with the coefficient `t`,
multiplied by `y`, is at most `log 2 + (𝔼 φ (t + y) - 𝔼 φ t - y m)⁺`, up to the fluctuations of the
free energy at the points `t` and `t + y`. -/
theorem mul_integral_integral_max_sub_count_tilted_le
    (hX : ∀ a, AEMeasurable (fun ω => X ω a) P) (hb : ∀ a, Integrable (fun ω => b ω a) P)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (X ω a))) P) {φ : ℝ → Ω → ℝ}
    (hφ : ∀ x ω, φ x ω = Real.log (∑ a, Real.exp (X ω a + x * b ω a))) {y : ℝ} (hy : 0 ≤ y)
    (t m : ℝ) :
    y * ∫ ω, ∫ a, max (b ω a - m) 0 ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ∂P ≤
      Real.log 2 + max (∫ ω, φ (t + y) ω ∂P - ∫ ω, φ t ω ∂P - y * m) 0 +
        (∫ ω, |φ (t + y) ω - ∫ ω', φ (t + y) ω' ∂P| ∂P + ∫ ω, |φ t ω - ∫ ω', φ t ω' ∂P| ∂P) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = ∫ ω, φ x ω ∂P := ⟨_, fun _ => rfl⟩
  simp only [← hF]
  have hi (x : ℝ) : Integrable (fun ω => |φ x ω - F x|) P := by
    have h := (hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ x).1
    simp only [← hφ] at h
    exact (h.sub (integrable_const _)).abs
  have hle (ω : Ω) :
      y * ∫ a, max (b ω a - m) 0 ∂(Measure.count.tilted fun c => X ω c + t * b ω c) ≤
        Real.log 2 + max (F (t + y) - F t - y * m) 0 +
          (|φ (t + y) ω - F (t + y)| + |φ t ω - F t|) := by
    have h := mul_integral_max_zero_le_log_two_add_max_cgf (X := fun a => b ω a - m)
      (μ := Measure.count.tilted fun c => X ω c + t * b ω c) hy .of_finite
    have hcgf := cgf_add_const (μ := Measure.count.tilted fun c => X ω c + t * b ω c) (X := b ω)
      (t := y) .of_finite (-m)
    simp only [← sub_eq_add_neg, mul_neg] at hcgf
    rw [hcgf, cgf_tilted .of_finite _ _ .of_finite] at h
    simp only [integral_count, add_assoc, ← add_mul, ← hφ] at h
    refine h.trans ?_
    rw [add_assoc]
    refine add_le_add_right (max_le ?_ ?_) _
    · linarith [le_max_left (F (t + y) - F t - y * m) 0, le_abs_self (φ (t + y) ω - F (t + y)),
        neg_abs_le (φ t ω - F t)]
    · positivity
  rw [← integral_const_mul, ← integral_add (hi _) (hi _)]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg hy (integral_nonneg fun _ =>
    le_max_right _ _)) ((integrable_const _).add ((hi (t + y)).add (hi t)))
      (ae_of_all _ hle)).trans_eq ?_
  rw [integral_add' (integrable_const _) ((hi _).add (hi _))]
  simp

end FiniteSystem

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {X b : ∀ i, Ω i → α i → ℝ} {φ : ∀ i, ℝ → Ω i → ℝ}
  {n : ι → ℝ} {p : ℝ → ℝ} {t d : ℝ}

/-- **An observable is at most the right derivative of the limiting free energy.** Let `φ i x` be
the free energy of `X i + x b i`, and let `n i → ∞`. Suppose that `𝔼 φ i x / n i` converges to `p x`
and that `𝔼|φ i x - 𝔼 φ i x| = o(n i)`, for `x = t` and for `x > t` close to `t`. If `p` has the
right derivative `d` at `t`, then `𝔼⟨(b i / n i - d)⁺⟩ → 0` for the Gibbs measure with the
coefficient `t`. -/
theorem tendsto_integral_integral_max_div_sub_of_hasDerivWithinAt_Ioi
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : Tendsto n l atTop)
    (hp : ∀ᶠ x in 𝓝[≥] t, Tendsto (fun i => (∫ ω, φ i x ω ∂P i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝[≥] t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd : HasDerivWithinAt p d (Set.Ioi t) t) :
    Tendsto (fun i => ∫ ω, ∫ a, max (b i ω a / n i - d) 0
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P i) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (integral_nonneg fun _ =>
    integral_nonneg fun _ => le_max_right _ _), fun ε hε => ?_⟩
  -- a step `y` for which the difference quotient is close to the derivative
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1 hd
  obtain ⟨x, hx, hxt, hpx, hvx⟩ := ((hslope.eventually_lt_const (lt_add_of_pos_right d hε)).and
    (eventually_mem_nhdsWithin.and ((hp.filter_mono (nhdsWithin_mono t Set.Ioi_subset_Ici_self)).and
      (hv.filter_mono (nhdsWithin_mono t Set.Ioi_subset_Ici_self))))).exists
  obtain ⟨y, rfl⟩ : ∃ y, x = t + y := ⟨x - t, by ring⟩
  have hy : 0 < y := by simpa using hxt
  rw [slope_def_field, add_sub_cancel_left, div_lt_iff₀ hy] at hx
  have hlim := ((tendsto_const_nhds (x := Real.log 2)).div_atTop hn).add
    ((((hpx.sub (hp.self_of_nhdsWithin Set.self_mem_Ici)).sub_const (y * d)).max
      (tendsto_const_nhds (x := (0 : ℝ)))).add (hvx.add (hv.self_of_nhdsWithin Set.self_mem_Ici)))
  have hlt : 0 + (max (p (t + y) - p t - y * d) 0 + (0 + 0)) < y * ε := by
    simp only [add_zero, zero_add]
    exact max_lt (by linarith) (mul_pos hy hε)
  filter_upwards [hlim.eventually_lt_const hlt, hn.eventually_gt_atTop 0, hX, hb, hZ] with
    i hi hn hX hb hZ
  rcases isEmpty_or_nonempty (α i) with _ | _
  · simpa [integral_of_isEmpty] using hε
  have h := mul_integral_integral_max_sub_count_tilted_le hX hb hZ (hφ i) hy.le t (n i * d)
  have hscale (z : ℝ) : max (z - n i * d) 0 = n i * max (z / n i - d) 0 := by
    rw [mul_max_of_nonneg _ _ hn.le, mul_sub, mul_div_cancel₀ _ hn.ne', mul_zero]
  simp only [hscale, integral_const_mul] at h
  refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ hi) hy.le
  have hmax : max ((∫ ω, φ i (t + y) ω ∂P i) - (∫ ω, φ i t ω ∂P i) - y * (n i * d)) 0 / n i =
      max ((∫ ω, φ i (t + y) ω ∂P i) / n i - (∫ ω, φ i t ω ∂P i) / n i - y * d) 0 := by
    rw [← max_div_div_right hn.le, zero_div]
    congr 1
    field_simp
  rw [mul_left_comm, ← le_div_iff₀' hn] at h
  simpa only [add_div, hmax, add_assoc] using h

/-- **An observable is at least the left derivative of the limiting free energy.** Let `φ i x` be
the free energy of `X i + x b i`, and let `n i → ∞`. Suppose that `𝔼 φ i x / n i` converges to `p x`
and that `𝔼|φ i x - 𝔼 φ i x| = o(n i)`, for `x = t` and for `x < t` close to `t`. If `p` has the
left derivative `d` at `t`, then `𝔼⟨(d - b i / n i)⁺⟩ → 0` for the Gibbs measure with the
coefficient `t`. -/
theorem tendsto_integral_integral_max_sub_div_of_hasDerivWithinAt_Iio
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : Tendsto n l atTop)
    (hp : ∀ᶠ x in 𝓝[≤] t, Tendsto (fun i => (∫ ω, φ i x ω ∂P i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝[≤] t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd : HasDerivWithinAt p d (Set.Iio t) t) :
    Tendsto (fun i => ∫ ω, ∫ a, max (d - b i ω a / n i) 0
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P i) l (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => -x) (𝓝[≥] (-t)) (𝓝[≤] t) := by
    simpa using tendsto_neg_nhdsGE_neg (a := t)
  have hd' : HasDerivWithinAt (fun x => p (-x)) (-d) (Set.Ioi (-t)) (-t) := by
    have h := HasDerivWithinAt.scomp (-t) (h := fun x : ℝ => -x) (h' := -1)
      (t' := Set.Iio t) (by rwa [neg_neg])
      (hasDerivAt_neg (-t)).hasDerivWithinAt (s := Set.Ioi (-t)) fun x hx => by
        simpa using neg_lt.1 (Set.mem_Ioi.1 hx)
    simpa [Function.comp_def] using h
  refine (tendsto_integral_integral_max_div_sub_of_hasDerivWithinAt_Ioi (b := fun i ω a => -b i ω a)
    (φ := fun i x => φ i (-x)) hX (hb.mono fun i hb a => (hb a).neg) hZ
    (fun i x ω => by simp only [hφ, neg_mul, mul_neg]) hn (hneg.eventually hp) (hneg.eventually hv)
    hd').congr fun i => ?_
  simp only [neg_mul_neg, neg_div, sub_neg_eq_add, neg_add_eq_sub]

/-- **An observable is close to the derivative of the limiting free energy.** Let `φ i x` be the
free energy of `X i + x b i`, and let `n i → ∞`. Suppose that `𝔼 φ i x / n i` converges to `p x` and
that `𝔼|φ i x - 𝔼 φ i x| = o(n i)` for every `x` near `t`, and that `p` has the derivative `d` at
`t`. Then `𝔼⟨|b i / n i - d|⟩ → 0` for the Gibbs measure with the coefficient `t`. -/
theorem tendsto_integral_integral_abs_div_sub_of_hasDerivAt
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : Tendsto n l atTop)
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, φ i x ω ∂P i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd : HasDerivAt p d t) :
    Tendsto (fun i => ∫ ω, ∫ a, |b i ω a / n i - d|
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P i) l (𝓝 0) := by
  have h := (tendsto_integral_integral_max_div_sub_of_hasDerivWithinAt_Ioi hX hb hZ hφ hn
    (hp.filter_mono nhdsWithin_le_nhds) (hv.filter_mono nhdsWithin_le_nhds)
      hd.hasDerivWithinAt).add
    (tendsto_integral_integral_max_sub_div_of_hasDerivWithinAt_Iio hX hb hZ hφ hn
      (hp.filter_mono nhdsWithin_le_nhds) (hv.filter_mono nhdsWithin_le_nhds) hd.hasDerivWithinAt)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hX, hb] with i hX hb
  have hE (a : α i) : AEMeasurable (fun ω => X i ω a + t * b i ω a) (P i) :=
    (hX a).add ((hb a).aemeasurable.const_mul t)
  have hc (a : α i) : Integrable (fun ω => b i ω a / n i) (P i) := (hb a).div_const (n i)
  have h1 := MeasureTheory.integrable_integral_count_tilted_of_integrable
    (Y := fun ω a => max (b i ω a / n i - d) 0) hE fun a =>
      ((hc a).sub (integrable_const d)).pos_part
  have h2 := MeasureTheory.integrable_integral_count_tilted_of_integrable
    (Y := fun ω a => max (d - b i ω a / n i) 0) hE fun a =>
      ((integrable_const d).sub (hc a)).pos_part
  rw [← integral_add h1 h2]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [← integral_add .of_finite .of_finite]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simpa [max_comm] using (max_zero_add_max_neg_zero_eq_abs_self (b i ω a / n i - d))

end ProbabilityTheory
