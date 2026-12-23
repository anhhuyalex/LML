/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.InfimumBelowOne
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer

/-!
# Replica symmetry from a bound of the curvature

Let `L` bound the second derivatives of all functions in the recursion that starts from the
activation `f` of the Ising perceptron. A path `q` with the mean `c` loses at most `L² / 4` times
its variance in the pattern term, and it gains `1 / 4` of its variance in the entropy. So for
`α L² ≤ 1` the constant path `c` is at least as good as `q`, and a constant path attains the infimum
in the variational formula. The function `f` does not have to be convex, bounded or nonpositive.

For an even `f` the minimizer is the constant path `0`. For `f x = log cosh (β x)` the bound is
`L = β²`, and the condition `α β⁴ ≤ 1` is necessary and sufficient: beyond it no constant path is a
minimizer, by `SpinGlasses.perceptronParisiValue_lt_const_log_cosh`.

## Main results

* `SpinGlasses.stepPathRecursion_const_add_variance_le_of_curvature`: a path and its mean.
* `SpinGlasses.exists_const_minimizer_of_curvature`: a constant minimizer exists if `α L² ≤ 1`.
* `SpinGlasses.perceptronParisiValue_eq_of_even_of_curvature`: even activations.
* `SpinGlasses.IsMonotonePath.coe_add_variance_le_of_curvature`: the growth of the functional.
* `SpinGlasses.IsMonotonePath.ae_eq_const_of_curvature`,
  `SpinGlasses.IsMonotonePath.ae_eq_zero_of_even_of_curvature`: for `α L² < 1` all minimizers are
  constant, and for an even activation the minimizer is unique.
* `SpinGlasses.exists_const_minimizer_log_cosh_add`: the activations `log cosh (β x + b)`.
* `SpinGlasses.exists_const_minimizer_log_cosh_iff`: the sharp condition `α β⁴ ≤ 1` for `b = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {D D₂ L α β b c : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- **The variational functional at a path and at its mean.** Let `L` bound the second derivatives
in the recursion that starts from `f`. If the mean `c` of the path `q` is less than `1`, then
`α V(q) + S(q)` exceeds `α V(c) + S(c)` by at least `(1 - α L²) / 4` times the variance of `q`. -/
theorem stepPathRecursion_const_add_variance_le_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) (hc1 : c < 1) :
    ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) +
          isingEntropy (stepPath 1 (fun p => p) κ[c]) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have h1 := mul_le_mul_of_nonneg_left
    (stepPathRecursion_integral_sub_le hf hD hf' hD₂ hL h hq hc) hα
  have h2 := isingEntropy_const_add_variance_le h hc hc1
  generalize ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 = W at h1 h2 ⊢
  refine le_trans ?_ (add_le_add (EReal.coe_le_coe_iff.2 h1) h2)
  rw [add_comm (isingEntropy _), ← add_assoc, ← EReal.coe_add]
  exact add_le_add_left (EReal.coe_le_coe_iff.2 (by linarith)) _

/-- The variational functional has a minimum over the constant paths `c ∈ [0, 1]`, for a Lipschitz
activation. -/
theorem exists_isMinOn_const_of_lipschitzWith {K : NNReal} (hf : LipschitzWith K f) (α : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1, IsMinOn (fun c : ℝ =>
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) (Icc 0 1) c := by
  have e (c : ℝ) : (fun p : ℕ => κ[(0 : ℝ)] p + c * (κ[(1 : ℝ)] p - κ[(0 : ℝ)] p)) = κ[c] :=
    funext fun p => by by_cases hp : p = 0 <;> simp [hp]
  have h := continuous_stepPathRecursion_segment hf 1 1 (fun p => p) κ[0] κ[1]
  simp only [e] at h
  refine LowerSemicontinuousOn.exists_isMinOn ⟨0, by norm_num⟩ isCompact_Icc ?_
  refine ((continuous_coe_real_ereal.comp (h.const_mul α)).lowerSemicontinuous.add'
    lowerSemicontinuous_isingEntropy_const fun c => ?_).lowerSemicontinuousOn _
  exact EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- **Replica symmetry from a bound of the curvature.** Let `L` bound the second derivatives of all
functions in the recursion that starts from `f`. If `α L² ≤ 1`, then a constant path attains the
infimum in the variational formula of the Ising perceptron. -/
theorem exists_const_minimizer_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue f α : EReal) =
      ((α * stepPathRecursion f 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  have hlip := hf.lipschitzWith_of_abs_deriv_le hD
  have hm := hf.continuous.measurable
  have hO := hlip.isBigO_one_add_abs
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_const_of_lipschitzWith hlip α
  refine ⟨c, hc, le_antisymm (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα
    (isStepPath_const hc.1) (by simpa using hc.2)) ?_⟩
  rw [coe_perceptronParisiValue hm hO hα, ← iInf_isStepPath_lt_one_eq hm hO]
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_
  have hm' := h.integral_mem_Icc
  refine (hmin ⟨hm'.1, hm'.2.trans hq.le⟩).trans (le_trans (add_le_add_left
    (EReal.coe_le_coe_iff.2 ?_) _) (stepPathRecursion_const_add_variance_le_of_curvature hf hD hf'
      hD₂ hL hα h hq.le rfl (hm'.2.trans_lt hq)))
  exact le_add_of_nonneg_right (mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _))

/-- **Even activations:** if `f` is even and `α L² ≤ 1`, then the constant path `0` attains the
infimum, and the variational value is the annealed value `α log 𝔼 exp f(G)`. -/
theorem perceptronParisiValue_eq_of_even_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) :
    perceptronParisiValue f α = α * Real.log (∫ y, Real.exp (f y) ∂gaussianReal 0 1) := by
  obtain ⟨c, hc, h⟩ := exists_const_minimizer_of_curvature hf hD hf' hD₂ hL hα hαL
  have hlip := hf.lipschitzWith_of_abs_deriv_le hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain rfl : c = 0 := by
    by_contra hc0
    refine (perceptronParisiValue_lt_const_of_even (C := D) hf.continuous.measurable (fun x y => ?_)
      heven hα hc fun h0 => absurd h0 hc0).ne h
    refine (hlip.dist_le_mul x y).trans ?_
    rw [Real.coe_toNNReal _ hD0]
    exact mul_le_mul_of_nonneg_left (by rw [Real.dist_eq]; linarith) hD0
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero,
    stepPathRecursion_zero_path] at h
  exact EReal.coe_eq_coe_iff.1 h

/-! ### Uniqueness -/

/-- The variational functional at any step path exceeds the variational value by at least
`(1 - α L²) / 4` times the variance of the path. -/
private theorem coe_add_variance_le_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) (h : IsStepPath k ζ q) (hq : q k ≤ 1)
    (hc : c = ∫ u in (0 : ℝ)..1, stepPath k ζ q u) :
    ((perceptronParisiValue f α + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 : ℝ) : EReal) ≤
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  have hcm : c ∈ Icc 0 (q k) := hc ▸ h.integral_mem_Icc
  rcases (hcm.2.trans hq).lt_or_eq with hc1 | hc1
  · refine le_trans ?_
      (stepPathRecursion_const_add_variance_le_of_curvature hf hD hf' hD₂ hL hα h hq hc hc1)
    rw [EReal.coe_add, EReal.coe_add, add_right_comm]
    exact add_le_add_left (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα
      (isStepPath_const hcm.1) (by simpa using hc1.le)) _
  · -- a path with the mean `1` has no variance
    have h1 : ∫ u in (0 : ℝ)..1, (stepPath k ζ q u - c) ^ 2 ≤ 0 := by
      have h2 : c ^ 2 = ∫ u in (0 : ℝ)..1, stepPath k ζ q u := by rw [← hc, hc1, one_pow]
      rw [h.integral_sub_sq hc, sub_nonpos, h2]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((h.intervalIntegrable_mul h.monotone_stepPath.intervalIntegrable).congr
          fun u _ => (sq _).symm) h.monotone_stepPath.intervalIntegrable fun u _ => ?_
      exact pow_le_of_le_one (h.stepPath_nonneg u) ((h.stepPath_le u).trans hq) two_ne_zero
    refine le_trans (EReal.coe_le_coe_iff.2 ?_)
      (perceptronParisiValue_le_stepPathRecursion_add_isingEntropy hm hO hα h hq)
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (1 - α * L ^ 2) / 4 by linarith) h1]

/-- The second moments of the distances to numbers `m n → m` in `[0, 1]` converge along step paths
that converge in mean. -/
private theorem tendsto_integral_sq_sub {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) {k : ℕ → ℕ}
    {ζ p : ℕ → ℕ → ℝ} (hp : ∀ n, IsStepPath (k n) (ζ n) (p n)) (hp1 : ∀ n, p n (k n) ≤ 1)
    {m : ℕ → ℝ} {c : ℝ} (hm : ∀ n, m n ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hmc : Tendsto m atTop (𝓝 c))
    (h : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |stepPath (k n) (ζ n) (p n) u - q u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, (stepPath (k n) (ζ n) (p n) u - m n) ^ 2) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, (q u - c) ^ 2)) := by
  have hi {r : ℝ → ℝ} (hr : IsMonotonePath 1 r) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
      IntervalIntegrable (fun u => (r u - a) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine .of_bound (by simp) ((hr.aemeasurable.sub_const a).pow_const 2).aestronglyMeasurable 1
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    have h := hr.mem_Icc u hu
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith [h.1, ha.2], by linarith [h.2, ha.1]⟩)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using (h.const_mul 2).add ((hmc.sub_const c).abs.const_mul 2))
  have hpm := (hp n).isMonotonePath (hp1 n)
  have i3 := (hpm.intervalIntegrable.sub hq.intervalIntegrable).abs.const_mul 2
  have e : 2 * (∫ u in (0 : ℝ)..1, |stepPath (k n) (ζ n) (p n) u - q u|) + 2 * |m n - c| =
      ∫ u in (0 : ℝ)..1, (2 * |stepPath (k n) (ζ n) (p n) u - q u| + 2 * |m n - c|) := by
    rw [intervalIntegral.integral_add i3 intervalIntegrable_const,
      intervalIntegral.integral_const_mul]
    simp
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hi hpm (hm n)) (hi hq hc), e]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((hi hpm (hm n)).sub (hi hq hc)).abs
      (i3.add intervalIntegrable_const) fun u hu => ?_)
  have h1 := hpm.mem_Icc u hu
  have h2 := hq.mem_Icc u hu
  have h3 := hm n
  generalize stepPath (k n) (ζ n) (p n) u = a at h1 ⊢
  rw [show (a - m n) ^ 2 - (q u - c) ^ 2 = (a - m n + (q u - c)) * (a - q u - (m n - c)) by ring,
    abs_mul, ← mul_add]
  exact mul_le_mul (abs_le.2 ⟨by linarith [h1.1, h2.1, h3.2, hc.2], by
    linarith [h1.2, h2.2, h3.1, hc.1]⟩) (abs_sub _ _) (abs_nonneg _) two_pos.le

/-- **Growth of the variational functional.** Let `L` bound the second derivatives in the recursion
that starts from `f`, and let `α L² ≤ 1`. The variational functional at a monotone path `q` exceeds
the variational value by at least `(1 - α L²) / 4` times the variance of `q`. -/
theorem IsMonotonePath.coe_add_variance_le_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 ≤ 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) :
    ((perceptronParisiValue f α + (1 - α * L ^ 2) / 4 *
        ∫ u in (0 : ℝ)..1, (q u - ∫ v in (0 : ℝ)..1, q v) ^ 2 : ℝ) : EReal) ≤
      ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q := by
  rcases eq_top_or_lt_top (isingEntropy q) with ht | ht
  · rw [ht, EReal.coe_add_top]
    exact le_top
  have hm := hf.continuous.measurable
  have hO := (hf.lipschitzWith_of_abs_deriv_le hD).isBigO_one_add_abs
  lift isingEntropy q to ℝ using
    ⟨ht.ne, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩ with s hs
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := hq.exists_seq_isStepPath
  have hmn (n : ℕ) := (hr n).1.integral_mem_Icc
  have hmc : Tendsto (fun n => ∫ u in (0 : ℝ)..1, stepPath (n + 1) (ξ n) (r n) u) atTop
      (𝓝 (∫ v in (0 : ℝ)..1, q v)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlr)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (hr n).1.monotone_stepPath.intervalIntegrable hq.intervalIntegrable]
    exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hsq := tendsto_integral_sq_sub hq (fun n => (hr n).1) (fun n => (hr n).2.1)
    (fun n => ⟨(hmn n).1, (hmn n).2.trans (hr n).2.1⟩)
    (isClosed_Icc.mem_of_tendsto hmc (.of_forall fun n =>
      ⟨(hmn n).1, (hmn n).2.trans (hr n).2.1⟩)) hmc hlr
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  refine le_of_tendsto_of_tendsto' ((hsq.const_mul _).const_add _)
    (((tendsto_stepPathRecursion_monotonePathRecursion hm hO hq (fun n => (hr n).1)
      (fun n => (hr n).2.1) hlr).const_mul α).add_const s) fun n => ?_
  rw [← EReal.coe_le_coe_iff, EReal.coe_add (α * _), hs]
  exact (SpinGlasses.coe_add_variance_le_of_curvature hf hD hf' hD₂ hL hα hαL (hr n).1 (hr n).2.1
    rfl).trans (add_le_add_right (isingEntropy_mono (hr n).1.monotone_stepPath.intervalIntegrable
      hq.intervalIntegrable (hr n).2.2) _)

/-- **All minimizers are constant if `α L² < 1`:** a monotone path that attains the infimum in the
variational formula is almost everywhere equal to its mean. -/
theorem IsMonotonePath.ae_eq_const_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (hα : 0 ≤ α) (hαL : α * L ^ 2 < 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) + isingEntropy q =
      perceptronParisiValue f α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = ∫ v in (0 : ℝ)..1, q v :=
  hq.ae_eq_const_of_add_mul_integral_sq_sub_le (by linarith)
    (hq.coe_add_variance_le_of_curvature hf hD hf' hD₂ hL hα hαL.le) hqP

/-- **Uniqueness for even activations:** if `f` is even and `α L² < 1`, then the constant path `0`
is the only minimizer of the variational formula. -/
theorem IsMonotonePath.ae_eq_zero_of_even_of_curvature (hf : Differentiable ℝ f)
    (hD : ∀ x, |deriv f x| ≤ D) (hf' : Differentiable ℝ (deriv f))
    (hD₂ : ∀ x, |deriv (deriv f) x| ≤ D₂)
    (hL : ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) →
      ∀ x, |deriv (deriv (parisiRecursion f r ζ δ)) x| ≤ L)
    (heven : ∀ x, f (-x) = f x) (hα : 0 ≤ α) (hαL : α * L ^ 2 < 1) {q : ℝ → ℝ}
    (hq : IsMonotonePath 1 q) (hqP : ((α * monotonePathRecursion f 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue f α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = 0 := by
  have h := hq.ae_eq_const_of_curvature hf hD hf' hD₂ hL hα hαL hqP
  have hlip := hf.lipschitzWith_of_abs_deriv_le hD
  have hO := hlip.isBigO_one_add_abs
  have hm := hf.continuous.measurable
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hc : ∫ v in (0 : ℝ)..1, q v ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨u, hu, hu'⟩ := (h.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact hu ▸ hq.mem_Icc u hu'
  generalize ∫ v in (0 : ℝ)..1, q v = c at h hc
  suffices hc0 : c = 0 by rwa [hc0] at h
  by_contra hc0
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hp := isStepPath_const hc.1
  have hp1 : (if 1 = 0 then 0 else c) ≤ 1 := by simpa using hc.2
  have hae : q =ᵐ[volume.restrict (Ioo 0 1)] stepPath 1 (fun p => p) κ[c] := by
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with u hu hu'
    rw [hu, stepPath_const c hu'.1.le]
  rw [monotonePathRecursion_congr_ae hm hO hq (hp.isMonotonePath hp1) hae,
    monotonePathRecursion_stepPath hm hO hp hp1, isingEntropy_congr_ae hae] at hqP
  refine (perceptronParisiValue_lt_const_of_even (C := D) hm (fun x y => ?_) heven hα hc
    fun h0 => absurd h0 hc0).ne' hqP
  refine (hlip.dist_le_mul x y).trans ?_
  rw [Real.coe_toNNReal _ hD0]
  exact mul_le_mul_of_nonneg_left (by rw [Real.dist_eq]; linarith) hD0

/-! ### The activation `log cosh (β x + b)` -/

/-- The derivatives of `x ↦ log cosh (β x + b)`. -/
theorem deriv_log_cosh_mul_add (β b : ℝ) :
    Differentiable ℝ (fun x => Real.log (Real.cosh (β * x + b))) ∧
      (deriv fun x => Real.log (Real.cosh (β * x + b))) = (fun x => β * Real.tanh (β * x + b)) ∧
      Differentiable ℝ (fun x => β * Real.tanh (β * x + b)) ∧
      deriv (fun x => β * Real.tanh (β * x + b)) =
        fun x => β ^ 2 * (1 - Real.tanh (β * x + b) ^ 2) := by
  have h (x : ℝ) : HasDerivAt (fun x => β * x + b) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).add_const b
  have h1 (x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (β * x + b)))
      (β * Real.tanh (β * x + b)) x := by
    rw [mul_comm]
    exact (Real.hasDerivAt_log_cosh (β * x + b)).comp x (h x)
  have h2 (x : ℝ) : HasDerivAt (fun x => β * Real.tanh (β * x + b))
      (β ^ 2 * (1 - Real.tanh (β * x + b) ^ 2)) x := by
    have h' : HasDerivAt (fun x => Real.tanh (β * x + b))
        ((1 - Real.tanh (β * x + b) ^ 2) * β) x :=
      HasDerivAt.comp (h₂ := Real.tanh) x (Real.hasDerivAt_tanh_one_sub_sq (β * x + b)) (h x)
    exact (h'.const_mul β).congr_deriv (by ring)
  exact ⟨fun x => (h1 x).differentiableAt, funext fun x => (h1 x).deriv,
    fun x => (h2 x).differentiableAt, funext fun x => (h2 x).deriv⟩

/-- **The bound `L = β²` for `log cosh (β x + b)`:** all functions in the recursion with weights in
`[0, 1]` have a second derivative of absolute value at most `β²`. -/
theorem curvature_log_cosh_mul_add (β b : ℝ) :
    (∀ x, |deriv (fun x => Real.log (Real.cosh (β * x + b))) x| ≤ |β|) ∧
      (∀ x, |deriv (deriv fun x => Real.log (Real.cosh (β * x + b))) x| ≤ β ^ 2) ∧
      ∀ (r : ℕ) (ζ δ : ℕ → ℝ), (∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) → ∀ x, |deriv (deriv
        (parisiRecursion (fun x => Real.log (Real.cosh (β * x + b))) r ζ δ)) x| ≤ β ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv_log_cosh_mul_add β b
  have ht (x : ℝ) : 0 ≤ 1 - Real.tanh (β * x + b) ^ 2 := by
    linarith [Real.tanh_sq_lt_one (β * x + b)]
  have hb : ∀ x, |deriv (fun x => Real.log (Real.cosh (β * x + b))) x| ≤ |β| := fun x => by
    rw [h2, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg β) (Real.abs_tanh_lt_one _).le
  have hb' : ∀ x, |deriv (deriv fun x => Real.log (Real.cosh (β * x + b))) x| ≤ β ^ 2 := fun x => by
    rw [h2, h4, abs_of_nonneg (mul_nonneg (sq_nonneg β) (ht x))]
    exact mul_le_of_le_one_right (sq_nonneg β) (by linarith [sq_nonneg (Real.tanh (β * x + b))])
  refine ⟨hb, hb', fun r ζ δ hζ x => abs_deriv_deriv_parisiRecursion_le h1 hb (h2 ▸ h3) hb'
    (fun x => (abs_le.1 (hb' x)).1) (fun x => ?_) δ hζ x⟩
  rw [h2, h4]
  exact le_of_eq (by ring)

/-- **Replica symmetry for `log cosh (β x + b)`:** if `α β⁴ ≤ 1`, then a constant path attains the
infimum in the variational formula of the Ising perceptron. -/
theorem exists_const_minimizer_log_cosh_add (hα : 0 ≤ α) (hαβ : α * β ^ 4 ≤ 1) (b : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x + b))) α : EReal) =
        ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x + b))) 1 1 (fun p => p)
          κ[c] : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c]) := by
  obtain ⟨h1, h2, h3, -⟩ := deriv_log_cosh_mul_add β b
  obtain ⟨h4, h5, h6⟩ := curvature_log_cosh_mul_add β b
  exact exists_const_minimizer_of_curvature h1 h4 (h2 ▸ h3) h5 h6 hα (by rwa [← pow_mul])

/-- **The annealed value for `log cosh (β x)`:** if `α β⁴ ≤ 1`, then the variational value of the
Ising perceptron is `α β² / 2`. -/
theorem perceptronParisiValue_log_cosh (hα : 0 ≤ α) (hαβ : α * β ^ 4 ≤ 1) :
    perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α = α * (β ^ 2 / 2) := by
  obtain ⟨h1, h2, h3, -⟩ := deriv_log_cosh_mul_add β 0
  obtain ⟨h4, h5, h6⟩ := curvature_log_cosh_mul_add β 0
  rw [← h2] at h3
  simp only [add_zero] at h1 h3 h4 h5 h6
  rw [perceptronParisiValue_eq_of_even_of_curvature h1 h4 h3 h5 h6
    (fun x => by rw [mul_neg, Real.cosh_neg]) hα (by rwa [← pow_mul])]
  have h := logMeanExp_log_cosh_gaussianReal 0 β
  simp only [logMeanExp_one, zero_add, Real.cosh_zero, Real.log_one] at h
  rw [h]

/-- **The sharp condition for `log cosh (β x)`:** a constant path attains the infimum in the
variational formula of the Ising perceptron if and only if `α β⁴ ≤ 1`. -/
theorem exists_const_minimizer_log_cosh_iff (hα : 0 ≤ α) :
    (∃ c ∈ Icc (0 : ℝ) 1,
      (perceptronParisiValue (fun x => Real.log (Real.cosh (β * x))) α : EReal) =
        ((α * stepPathRecursion (fun x => Real.log (Real.cosh (β * x))) 1 1 (fun p => p)
          κ[c] : ℝ) : EReal) + isingEntropy (stepPath 1 (fun p => p) κ[c])) ↔ α * β ^ 4 ≤ 1 := by
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ?_⟩
  · by_contra! h1
    exact (perceptronParisiValue_lt_const_log_cosh h1 hc).ne h
  · simpa only [add_zero] using exists_const_minimizer_log_cosh_add hα h 0

end SpinGlasses
