/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
public import TauCeti.Analysis.Convex.Function.Topology
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ConcentrationAtDifferentiability

/-!
# An observable is close to the derivative of the limiting free energy

Let `X i` and `b i` be random functions on finite sets, and let `n i → ∞`. If the mean free energy
of `X i + x b i`, divided by `n i`, converges to `p x` for every `x`, then `b i / n i` is close to
the number `p' t` under the Gibbs measure, at every point `t` where `p` is differentiable. The limit
`p` is convex, so it is differentiable at all but countably many points.

The exceptional points depend on `p` only. A change of `X i` that is small compared with `n i` does
not change `p`. So one field `t` serves for all small perturbations of the energy at the same time.

Along an ultrafilter, the limit `p` exists as soon as the free energies at `0` and the observables
are of the order `n i`. This replaces the choice of a subsequence.

## Main results

* `ProbabilityTheory.tendsto_integral_integral_abs_div_sub_deriv`: the mean deviation of `b i / n i`
  from `p' t` tends to `0`.
* `ProbabilityTheory.exists_convexOn_tendsto_integral_log_sum_exp_div`: the limit `p` along an
  ultrafilter.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 3.8.
-/

@[expose] public section

open Filter Topology MeasureTheory Finset

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι} {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {X b : ∀ i, Ω i → α i → ℝ} {φ : ∀ i, ℝ → Ω i → ℝ}
  {n : ι → ℝ} {p : ℝ → ℝ} {t : ℝ}

/-- **An observable is close to the derivative of the limiting free energy.** Let `φ i x` be the
free energy of `X i + x b i`, and let `n i → ∞`. Suppose that `𝔼 φ i x / n i` converges to `p x` and
that `𝔼|φ i x - 𝔼 φ i x| = o(n i)` for every `x` near `t`, and that `p` is differentiable at `t`.
Then `𝔼⟨|b i / n i - p' t|⟩ → 0` for the Gibbs measure with the coefficient `t`. -/
theorem tendsto_integral_integral_abs_div_sub_deriv
    (hX : ∀ᶠ i in l, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in l, ∀ a, Integrable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in l, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hφ : ∀ i x ω, φ i x ω = Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)))
    (hn : Tendsto n l atTop)
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i => (∫ ω, φ i x ω ∂P i) / n i) l (𝓝 (p x)))
    (hv : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ ω, |φ i x ω - ∫ ω', φ i x ω' ∂P i| ∂P i) / n i) l (𝓝 0))
    (hd : DifferentiableAt ℝ p t) :
    Tendsto (fun i => ∫ ω, ∫ a, |b i ω a / n i - deriv p t|
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P i) l (𝓝 0) := by
  set m : ι → ℝ := fun i => ∫ ω, ∫ a, b i ω a
    ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c) ∂P i
  have hm : Tendsto (fun i => m i / n i) l (𝓝 (deriv p t)) := by
    obtain ⟨a, b, ht, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hp
    refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := a) (b := b)
      (f := fun i x => (∫ ω, φ i x ω ∂P i) / n i) ht ?_ ?_ (fun x hx => hab hx) hd
    · filter_upwards [hn.eventually_gt_atTop 0, hX, hb, hZ] with i hi hX hb hZ
      rcases isEmpty_or_nonempty (α i) with _ | _
      · simpa [hφ] using convexOn_const (0 : ℝ) (convex_Ioo a b)
      have h := (convexOn_integral_log_sum_exp_add_mul hX hb hZ).smul (inv_nonneg.2 hi.le)
      simp only [hφ, div_eq_inv_mul]
      exact h.subset (Set.subset_univ _) (convex_Ioo _ _)
    · filter_upwards [hX, hb, hZ] with i hX hb hZ
      rcases isEmpty_or_nonempty (α i) with _ | _
      · simpa [hφ, m, integral_of_isEmpty] using hasDerivAt_const t (0 : ℝ)
      simp only [hφ]
      exact (hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ t).2.div_const _
  have h0 := (tendsto_div_integral_integral_abs_sub_count_tilted hX hb hZ hφ hn hp hv hd
    (m := m) fun _ => rfl).add (tendsto_iff_norm_sub_tendsto_zero.1 hm)
  rw [add_zero] at h0
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => integral_nonneg fun _ =>
    abs_nonneg _) ?_ h0
  filter_upwards [hn.eventually_gt_atTop 0, hX, hb] with i hi hX hb
  rcases isEmpty_or_nonempty (α i) with _ | _
  · simpa [integral_of_isEmpty] using norm_nonneg (m i / n i - deriv p t)
  have hint : Integrable (fun ω => ∫ a, |b i ω a - m i|
      ∂(Measure.count.tilted fun c => X i ω c + t * b i ω c)) (P i) :=
    integrable_integral_count_tilted_of_integrable
      (fun a => (hX a).add ((hb a).aemeasurable.const_mul t))
      fun a => ((hb a).sub (integrable_const _)).abs
  rw [← integral_div]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((hint.div_const (n i)).add (integrable_const ‖m i / n i - deriv p t‖))
    (.of_forall fun ω => ?_)).trans_eq ?_
  · have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure (α i)))
      (f := fun c => X i ω c + t * b i ω c) .of_finite
    simp only [Pi.add_apply]
    rw [← integral_div]
    refine (integral_mono (g := fun a => |b i ω a - m i| / n i + ‖m i / n i - deriv p t‖)
      .of_finite .of_finite fun a => ?_).trans_eq
        ((integral_add .of_finite (integrable_const _)).trans (by simp))
    simp only
    rw [← abs_of_pos hi, ← abs_div, abs_of_pos hi, sub_div]
    exact abs_sub_le _ _ _
  · rw [integral_add' (hint.div_const _) (integrable_const _)]
    simp

/-- **The limit of the free energies along an ultrafilter.** If the mean free energy at `0` and the
functions `b i` are of the order `n i`, then the mean free energies of `X i + x b i`, divided by
`n i`, converge along an ultrafilter for every `x`, and the limit is convex in `x`. -/
theorem exists_convexOn_tendsto_integral_log_sum_exp_div [∀ i, Nonempty (α i)] {U : Ultrafilter ι}
    (hX : ∀ᶠ i in U, ∀ a, AEMeasurable (fun ω => X i ω a) (P i))
    (hb : ∀ᶠ i in U, ∀ a, AEMeasurable (fun ω => b i ω a) (P i))
    (hZ : ∀ᶠ i in U, Integrable (fun ω => Real.log (∑ a, Real.exp (X i ω a))) (P i))
    (hn : ∀ᶠ i in U, 0 < n i) {C K : ℝ} (hbC : ∀ᶠ i in U, ∀ ω a, |b i ω a| ≤ C * n i)
    (hK : ∀ᶠ i in U, |∫ ω, Real.log (∑ a, Real.exp (X i ω a)) ∂P i| ≤ K * n i) :
    ∃ p : ℝ → ℝ, ConvexOn ℝ Set.univ p ∧ ∀ x, Tendsto (fun i =>
      (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i) / n i) U (𝓝 (p x)) := by
  have hbi : ∀ᶠ i in U, ∀ a, Integrable (fun ω => b i ω a) (P i) := by
    filter_upwards [hb, hbC] with i hb hbC a
    exact .of_bound (hb a).aestronglyMeasurable (C * n i) (ae_of_all _ fun ω => hbC ω a)
  have hlim (x : ℝ) : ∃ y, Tendsto (fun i =>
      (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i) / n i) U (𝓝 y) := by
    suffices h : ∀ᶠ i in U, (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i) / n i ∈
        Set.Icc (-(K + |x| * C)) (K + |x| * C) by
      obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map _) (le_principal_iff.2 h)
      exact ⟨y, hy⟩
    filter_upwards [hX, hbi, hZ, hn, hbC, hK] with i hX hb hZ hn hbC hK
    refine abs_le.1 ?_
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have h (ω) : |Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) -
        Real.log (∑ a, Real.exp (X i ω a))| ≤ |x| * (C * n i) := by
      have h := abs_log_sum_exp_sub_le_of_forall (X i ω) (fun a => x * b i ω a) 0
        (M := |x| * (C * n i)) fun a => by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left (hbC ω a) (abs_nonneg x)
      simpa only [Pi.zero_apply, add_zero, zero_add, add_comm] using h
    have hx := (hasDerivAt_integral_log_sum_exp_add_mul_random hX hb hZ x).1
    have h' := abs_integral_le_integral_abs.trans
      (integral_mono (hx.sub hZ).abs (integrable_const _) h)
    rw [integral_sub' hx hZ, integral_const, probReal_univ, one_smul] at h'
    linarith [abs_sub_abs_le_abs_sub (∫ ω, Real.log (∑ a, Real.exp (X i ω a + x * b i ω a)) ∂P i)
      (∫ ω, Real.log (∑ a, Real.exp (X i ω a)) ∂P i)]
  choose p hp using hlim
  refine ⟨p, TauCeti.convexOn_of_tendsto (l := (U : Filter ι)) ?_ fun x _ => hp x, hp⟩
  filter_upwards [hX, hbi, hZ, hn] with i hX hb hZ hn
  simp only [div_eq_inv_mul]
  exact (convexOn_integral_log_sum_exp_add_mul hX hb hZ).smul (inv_nonneg.2 hn.le)

end ProbabilityTheory
