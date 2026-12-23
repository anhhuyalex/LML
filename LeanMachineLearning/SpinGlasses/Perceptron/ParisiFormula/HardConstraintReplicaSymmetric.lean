/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TruncatedLogConvergence
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogTailApproximation
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogTailOverlapDerivative
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraintSmallDensity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetricMinimizer

/-!
# The number of solutions of the half-space constraints on the discrete cube

Let `x a`, `a < M`, be independent standard Gaussian patterns in `ℝ^N`, with `M / N → α`. This file
proves Gardner's formula for the number of the configurations `σ ∈ {-1, 1}^N` with
`N^(-1/2) ∑ i, σ i x a i ≥ τ` for all `a`, if `2 · 10⁹ (1 + τ²) α ≤ 1`.

The variational formula gives the free energies for the concave penalties `-n (τ - x)₊`. Their
minimizers are constant paths, with a growth constant that does not depend on `n`. For `n → ∞` the
functionals converge, uniformly on compact sets of constants, to the functional of the half-space.
Hence the values and the minimizers converge.

## Main results

* `SpinGlasses.exists_const_tendsto_integral_abs_log_max_ncard_halfspace_sub`: the limit is the
  minimum over the constant paths, and the minimizer is unique.
* `SpinGlasses.eq_mul_of_forall_mul_add_isingEntropy_const_le`: the equation for a constant
  minimizer, for any differentiable function in place of the energy term.
* `SpinGlasses.exists_fixed_point_tendsto_integral_abs_log_max_ncard_halfspace_sub`: the explicit
  formula with the two fixed-point equations, in mean, with and without truncation, and in
  probability.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Section 9.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {α τ c r : ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- The mean logarithm of the conditional probability of the half-space. -/
local macro "𝓛[" τ:term ", " c:term "]" : term =>
  `(∫ z, Real.log ((gaussianReal 0 1).real (Ici (($τ - √$c * z) / √(1 - $c)))) ∂gaussianReal 0 1)

/-- The functional of the half-space at the constant path `c`. -/
local macro "Φ[" τ:term ", " α:term ", " c:term "]" : term =>
  `($α * 𝓛[$τ, $c] + (isingEntropy (stepPath 1 (fun p => p) κ[$c])).toReal)

/-! ### Concave penalties -/

/-- The penalty `-A (τ - x)₊` is nonpositive, zero on `[τ, ∞)`, concave and of bounded
oscillation. -/
theorem neg_mul_max_sub_zero_properties {A : ℝ} (hA : 0 ≤ A) (τ : ℝ) :
    (∀ x, -(A * max (τ - x) 0) ≤ 0) ∧ (∀ x, τ ≤ x → -(A * max (τ - x) 0) = 0) ∧
      ConcaveOn ℝ univ (fun x => -(A * max (τ - x) 0)) ∧
      ∀ x y, |-(A * max (τ - x) 0) - -(A * max (τ - y) 0)| ≤ A * (1 + |x - y|) := by
  refine ⟨fun x => neg_nonpos.2 (by positivity), fun x hx => by
    rw [max_eq_right (sub_nonpos.2 hx), mul_zero, neg_zero], ?_, fun x y => ?_⟩
  · have h : ConvexOn ℝ univ fun x : ℝ => max (τ - x) 0 :=
      ((convexOn_const τ convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const 0 convex_univ)
    exact (h.smul hA).neg
  · rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hA]
    refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans ?_) hA
    rw [sub_sub_sub_cancel_left]
    linarith

/-- **The recursion at constant paths for steep penalties** converges to the mean logarithm of the
conditional probability of the half-space, uniformly in the constant `c ∈ [0, T]` for `T < 1`. -/
theorem eventually_stepPathRecursion_const_sub_mem_Icc (τ : ℝ) {T ε : ℝ} (hT : T < 1)
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ c ∈ Icc 0 T,
      stepPathRecursion (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[c] - 𝓛[τ, c] ∈
        Icc 0 ε := by
  obtain ⟨δ, hδ, H⟩ := exists_integral_log_integral_exp_sub_log_gaussianTail_le
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2) τ (Real.sqrt_pos.2 (sub_pos.2 hT)) hε
  have h1 : Tendsto (fun n : ℕ => Real.exp (-(n * δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  filter_upwards [h1.eventually_le_const hδ] with n hn c hc
  have hp := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  have h := H (u := fun x => -(n * max (τ - x) 0)) (by fun_prop) hp.1 hp.2.1 (fun x hx => ?_)
    (Y := fun z => √c * z) (by fun_prop) (.of_forall fun z => ?_) (c := √(1 - c))
    (Real.sqrt_le_sqrt (by linarith [hc.2]))
  · rw [stepPathRecursion_of_one_interval _ _ (isStepPath_const hc.1)]
    exact h.2.2
  · refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hn
    exact mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith)) n.cast_nonneg
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]
    exact mul_le_of_le_one_left (abs_nonneg z) (Real.sqrt_le_one.2 (hc.2.trans hT.le))

/-- The weights `exp (-n (τ - x)₊)` converge pointwise to the indicator function of the
half-line. -/
theorem tendsto_exp_neg_mul_max_sub (τ x : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(n * max (τ - x) 0))) atTop
      (𝓝 ((Ici τ).indicator 1 x)) := by
  by_cases hx : x ∈ Ici τ
  · simp only [indicator_of_mem hx, max_eq_right (sub_nonpos.2 (mem_Ici.1 hx)), mul_zero,
      neg_zero, Real.exp_zero, Pi.one_apply, tendsto_const_nhds]
  · rw [indicator_of_notMem hx]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const
      (lt_max_of_lt_left (sub_pos.2 (not_le.1 hx))))

/-- The functional at constant paths attains its minimum on `[0, 1 / 4]`. -/
private theorem exists_isMinOn_const_halfspace (α τ : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), IsMinOn (fun c => Φ[τ, α, c]) (Icc 0 (1 / 4)) c := by
  have hV : ContinuousOn (fun c => 𝓛[τ, c]) (Icc 0 (1 / 4)) :=
    ContinuousOn.integral_log_gaussianTail_overlap (ρ := fun _ => 1) continuousOn_const
      continuousOn_id continuousOn_const fun x hx => hx.2.trans_lt (by norm_num)
  refine LowerSemicontinuousOn.exists_isMinOn ⟨0, by norm_num⟩ isCompact_Icc
    ((hV.const_mul α).lowerSemicontinuousOn.add fun c hc y hy => ?_)
  have hS {c : ℝ} (hc : c ∈ Icc (0 : ℝ) (1 / 4)) := coe_toReal_isingEntropy_const
    ⟨hc.1, hc.2.trans_lt (by norm_num)⟩
  have h := (lowerSemicontinuous_isingEntropy_const.lowerSemicontinuousOn (Icc 0 (1 / 4))) c hc y
    ((EReal.coe_lt_coe_iff.2 hy).trans_eq (hS hc))
  filter_upwards [h, self_mem_nhdsWithin] with x hx hx'
  exact EReal.coe_lt_coe_iff.1 (hx.trans_eq (hS hx').symm)

/-- The growth of the functional of a penalty at constant paths, as an inequality in `ℝ`. -/
private theorem exists_const_forall_add_sq_sub_le_penalty (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) (n : ℕ) :
    ∃ m ∈ Icc (0 : ℝ) (1 / 4), perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α =
        α * stepPathRecursion (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[m] +
          (isingEntropy (stepPath 1 (fun p => p) κ[m])).toReal ∧
      ∀ c ∈ Ico (0 : ℝ) 1, perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α +
        (c - m) ^ 2 / 1000 ≤
          α * stepPathRecursion (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[c] +
          (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal := by
  obtain ⟨h1, h2, h3, h4⟩ := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  obtain ⟨m, hm, he, H⟩ := exists_const_forall_add_integral_sq_sub_le_of_concaveOn
      h4 h1 h2 h3 hα hατ
  refine ⟨m, hm, ?_, fun c hc => ?_⟩
  · rw [← coe_toReal_isingEntropy_const ⟨hm.1, hm.2.trans_lt (by norm_num)⟩, ← EReal.coe_add] at he
    exact EReal.coe_injective he
  · have hp := isStepPath_const hc.1
    have h := H _ (hp.isMonotonePath (T := 1) (by simpa using hc.2.le))
    rw [monotonePathRecursion_stepPath (by fun_prop) (isBigO_of_oscillation h4) hp
      (by simpa using hc.2.le), ← coe_toReal_isingEntropy_const hc, ← EReal.coe_add,
      integral_congr_of_eqOn_Ico (g' := fun _ => (c - m) ^ 2) (fun u hu => by
        rw [stepPath_const c hu.1]) (left_mem_Icc.2 zero_le_one)] at h
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using EReal.coe_le_coe_iff.1 h

/-- **The variational values of the penalties** converge to the minimum over the constant paths,
and the functional of the hard constraint has quadratic growth. -/
private theorem exists_const_tendsto_perceptronParisiValue_penalty (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ m ∈ Icc (0 : ℝ) (1 / 4), Tendsto (fun n : ℕ => perceptronParisiValue
        (fun x => -(n * max (τ - x) 0)) α) atTop (𝓝 Φ[τ, α, m]) ∧
      ∀ c ∈ Ico (0 : ℝ) 1, Φ[τ, α, m] + (c - m) ^ 2 / 1000 ≤ Φ[τ, α, c] := by
  choose m hm he H using fun n => exists_const_forall_add_sq_sub_le_penalty hα hατ n
  obtain ⟨c, hc, hmin⟩ := exists_isMinOn_const_halfspace α τ
  have hc1 : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1, hc.2.trans_lt (by norm_num)⟩
  have hV (d : ℝ) (hd : d ∈ Ico (0 : ℝ) 1) : Tendsto (fun n : ℕ => α * stepPathRecursion
      (fun x => -(n * max (τ - x) 0)) 1 1 (fun p => p) κ[d] +
        (isingEntropy (stepPath 1 (fun p => p) κ[d])).toReal) atTop (𝓝 Φ[τ, α, d]) := by
    refine Tendsto.add_const _ (Tendsto.const_mul α
        (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩))
    · filter_upwards [eventually_stepPathRecursion_const_sub_mem_Icc τ hd.2 one_pos] with n hn
      exact ha.trans_le (sub_nonneg.1 (hn d ⟨hd.1, le_rfl⟩).1)
    · filter_upwards [eventually_stepPathRecursion_const_sub_mem_Icc τ hd.2
        (half_pos (sub_pos.2 ha))] with n hn
      linarith [(hn d ⟨hd.1, le_rfl⟩).2]
  have hlow : ∀ᶠ n : ℕ in atTop,
      Φ[τ, α, c] ≤ perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α := by
    filter_upwards [eventually_stepPathRecursion_const_sub_mem_Icc τ (T := 1 / 4) (by norm_num)
      one_pos] with n hn
    refine (hmin (hm n)).trans (le_of_le_of_eq (add_le_add ?_ le_rfl) (he n).symm)
    exact mul_le_mul_of_nonneg_left (sub_nonneg.1 (hn _ (hm n)).1) hα
  have hP : Tendsto (fun n : ℕ => perceptronParisiValue (fun x => -(n * max (τ - x) 0)) α) atTop
      (𝓝 Φ[τ, α, c]) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hV c hc1) hlow
      (.of_forall fun n => (le_add_of_nonneg_right (by positivity)).trans (H n c hc1))
  have hmc : Tendsto m atTop (𝓝 c) := by
    have h0 := (((hV c hc1).sub hP).const_mul 1000).sqrt
    rw [sub_self, mul_zero, Real.sqrt_zero] at h0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) h0)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact Real.abs_le_sqrt (by linarith [H n c hc1])
  refine ⟨c, hc, hP, fun d hd => le_of_tendsto_of_tendsto'
    (hP.add (((hmc.const_sub d).pow 2).div_const 1000)) (hV d hd) fun n => H n d hd⟩

/-- **The number of solutions of the half-space constraints on the discrete cube (Gardner's
formula).** Let `2 · 10⁹ (1 + τ²) α ≤ 1`. There is a constant `c ∈ [0, 1 / 4]`, which is the unique
minimizer of the functional

`Φ(d) = α 𝔼 log ℙ(ξ ≥ (τ - √d z) / √(1 - d)) + S(d)` on `[0, 1)`,

where `S(d)` is the entropy of the constant path `d`, with quadratic growth. For every sequence with
`M N / N → α`, the logarithm of the fraction of the configurations `σ ∈ {-1, 1}^N` that satisfy the
`M N` constraints `N^(-1/2) ∑ i, σ i x a i ≥ τ`, truncated at `-N / 112` and divided by `N`,
converges to `Φ(c)` in mean. The limit is above the level of the truncation, and it is the
variational value of the half-line. -/
theorem exists_const_tendsto_integral_abs_log_max_ncard_halfspace_sub (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4),
      (∀ d ∈ Ico (0 : ℝ) 1, Φ[τ, α, c] + (d - c) ^ 2 / 1000 ≤ Φ[τ, α, d]) ∧
      -(1 / 112) < Φ[τ, α, c] ∧
      perceptronWeightParisiValue ((Ici τ).indicator 1) α = (Φ[τ, α, c] : ℝ) ∧
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
          (({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N)) - Φ[τ, α, c]|
            ∂patternLaw[M N, N]) atTop (𝓝 0) := by
  obtain ⟨c, hc, hP, H⟩ := exists_const_tendsto_perceptronParisiValue_penalty hα hατ
  have hp (n : ℕ) := neg_mul_max_sub_zero_properties n.cast_nonneg τ
  have hατ' : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112 := by linarith [mul_nonneg hα (sq_nonneg τ)]
  have hexp (x : ℝ) : (Ici τ).indicator (1 : ℝ → ℝ) x ≤ 1 := indicator_le_self' (by simp) x
  have hV : perceptronWeightParisiValue ((Ici τ).indicator 1) α = (Φ[τ, α, c] : ℝ) := by
    refine tendsto_nhds_unique ((tendsto_perceptronWeightParisiValue (l := atTop)
      (w := fun (n : ℕ) x => Real.exp (-(n * max (τ - x) 0))) (fun n => by fun_prop)
      (fun n x => ?_) (fun n x => Real.exp_le_one_iff.2 ((hp n).1 x))
      (measurable_one.indicator measurableSet_Ici) le_rfl hexp
      (tendsto_exp_neg_mul_max_sub τ) hα).congr fun n => perceptronWeightParisiValue_exp
        (by fun_prop) (isBigO_of_oscillation (hp n).2.2.2) hα)
      ((continuous_coe_real_ereal.tendsto _).comp hP)
    by_cases hx : x ∈ Ici τ
    · simp only [indicator_of_mem hx, (hp n).2.1 x hx, Real.exp_zero, Pi.one_apply, le_refl]
    · simp only [indicator_of_notMem hx, (Real.exp_pos _).le]
  refine ⟨c, hc, H, (neg_lt_neg hατ').trans_le (ge_of_tendsto' hP fun n =>
    neg_mul_le_perceptronParisiValue_of_nonpos (by fun_prop) (isBigO_of_oscillation (hp n).2.2.2)
      (hp n).1 (hp n).2.1 hα hατ'), hV, fun M hM => ?_⟩
  have h := tendsto_integral_abs_log_max_ncard_sub_toReal (C := Ici τ) measurableSet_Ici
    Subset.rfl hα hατ' hM
  rw [hV, EReal.toReal_coe] at h
  simpa only [mem_Ici] using h

/-! ### The equation for the minimizer -/

/-- The slope of the entropy between two constant paths: if `c = 𝔼 tanh² (z √r)` and
`d = 𝔼 tanh² (z √t)`, then `S(d) - S(c) ≤ t (d - c) / 2`. -/
theorem toReal_isingEntropy_const_sub_le {d t : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) (ht : 0 ≤ t)
    (hdt : d = ∫ z, Real.tanh (z * √t) ^ 2 ∂gaussianReal 0 1) :
    (isingEntropy (stepPath 1 (fun p => p) κ[d])).toReal -
      (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal ≤ t * (d - c) / 2 := by
  have h := le_isingEntropy (stepPath 1 (fun p => p) κ[c]) (isStepPath_const ht)
  rw [← coe_toReal_isingEntropy_const hc, EReal.coe_le_coe_iff,
    integral_congr_of_eqOn_Ico (g' := fun _ => t * c) (fun u hu => by
      rw [stepPath_const t hu.1, stepPath_const c hu.1]) (left_mem_Icc.2 zero_le_one)] at h
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h
  rw [isingEntropy_const ht hdt, EReal.toReal_coe]
  linarith

/-- The mean value theorem for a function on `[0, 1)` with the derivative `-ρ / 2`. -/
private theorem exists_sub_eq_mul_of_hasDerivAt_neg_div_two {V ρ : ℝ → ℝ} {a b : ℝ}
    (hV : ContinuousOn V (Ico 0 1)) (hV' : ∀ d ∈ Ioo (0 : ℝ) 1, HasDerivAt V (-ρ d / 2) d)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) : ∃ x ∈ Ioo a b, V a - V b = ρ x / 2 * (b - a) := by
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope V (fun d => -ρ d / 2) hab
    (hV.mono fun x hx => ⟨ha.trans hx.1, hx.2.trans_lt hb⟩)
    fun x hx => hV' x ⟨ha.trans_lt hx.1, hx.2.trans hb⟩
  refine ⟨x, hx, ?_⟩
  rw [eq_div_iff (sub_pos.2 hab).ne'] at h
  linarith

/-- **The equation for a constant minimizer.** Let `V` be continuous on `[0, 1)`, with the
derivative `-ρ / 2` on `(0, 1)`, where `ρ ≥ 0` is continuous on `[0, 1)`. If `c = 𝔼 tanh² (z √r)`
minimizes `α V(d) + S(d)` over the constants `d ∈ [0, 1)`, then `r = α ρ(c)`. The point `c = 0` is
allowed. -/
theorem eq_mul_of_forall_mul_add_isingEntropy_const_le {V ρ : ℝ → ℝ} (hα : 0 ≤ α)
    (hV : ContinuousOn V (Ico 0 1)) (hV' : ∀ d ∈ Ioo (0 : ℝ) 1, HasDerivAt V (-ρ d / 2) d)
    (hρ : ContinuousOn ρ (Ico 0 1)) (hρ0 : 0 ≤ ρ c) (hc : c ∈ Ico (0 : ℝ) 1) (hr : 0 ≤ r)
    (hcr : c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (hmin : ∀ d ∈ Ico (0 : ℝ) 1, α * V c + (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal ≤
      α * V d + (isingEntropy (stepPath 1 (fun p => p) κ[d])).toReal) : r = α * ρ c := by
  set G : ℝ → ℝ := fun t => ∫ z, Real.tanh (z * √t) ^ 2 ∂gaussianReal 0 1
  change c = G r at hcr
  have hGc : Continuous G := continuous_integral_tanh_sq_sqrt (gaussianReal 0 1)
  have hG0 (t : ℝ) : 0 ≤ G t := integral_nonneg fun z => sq_nonneg _
  -- the inequality from one value of the field
  have key {t : ℝ} (ht : 0 ≤ t) (h1 : G t < 1) : α * (V c - V (G t)) ≤ t * (G t - c) / 2 := by
    linarith [hmin _ ⟨hG0 t, h1⟩, toReal_isingEntropy_const_sub_le hc ht rfl]
  have hmvt {a b : ℝ} := exists_sub_eq_mul_of_hasDerivAt_neg_div_two (a := a) (b := b) hV hV'
  have hG1 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝 r, G t < 1 ∧ |G t - c| < δ :=
    (hGc.continuousAt.eventually_lt_const (hcr.symm.trans_lt hc.2)).and
      ((hGc.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)).mono fun t ht => by
        rwa [hcr, ← Real.dist_eq])
  refine le_antisymm ?_ ?_
  · rcases hr.eq_or_lt with rfl | hr0
    · positivity
    by_contra! h
    obtain ⟨s, hs, hsr⟩ := exists_between h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((hρ.const_mul α) c hc).eventually_lt_const hs)
    obtain ⟨t, ⟨ht1, ht2⟩, hst, htr⟩ := (((hG1 hδ).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsLT hsr)).exists
    have ht0 : 0 ≤ t := (mul_nonneg hα hρ0).trans (hs.trans hst).le
    have hlt : G t < c := hcr ▸ strictMonoOn_integral_tanh_sq_sqrt ht0 hr htr
    obtain ⟨x, hx, he⟩ := hmvt (hG0 t) hlt hc.2
    have h1 : α * ρ x < s := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hx.2)]
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at ht2
      linarith [hx.1], (hG0 t).trans hx.1.le, hx.2.trans hc.2⟩
    have h2 := mul_lt_mul_of_pos_right (h1.trans hst) (sub_pos.2 hlt)
    have h3 := key ht0 ht1
    rw [← neg_sub, he] at h3
    linarith
  · by_contra! h
    obtain ⟨s, hrs, hs⟩ := exists_between h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      (((hρ.const_mul α) c hc).eventually_const_lt hs)
    obtain ⟨t, ⟨ht1, ht2⟩, hrt, hts⟩ := (((hG1 hδ).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hrs)).exists
    have ht0 : 0 ≤ t := hr.trans hrt.le
    have hlt : c < G t := hcr ▸ strictMonoOn_integral_tanh_sq_sqrt hr ht0 hrt
    obtain ⟨x, hx, he⟩ := hmvt hc.1 hlt ht1
    have h1 : s < α * ρ x := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]
      rw [abs_of_pos (sub_pos.2 hlt)] at ht2
      linarith [hx.2], hc.1.trans hx.1.le, hx.2.trans ht1⟩
    have h2 := mul_lt_mul_of_pos_right (hts.trans h1) (sub_pos.2 hlt)
    have h3 := key ht0 ht1
    rw [he] at h3
    linarith

/-- The inverse Mills ratio of the standard Gaussian law at `(τ - √c z) / √(1 - c)`. -/
local macro "𝓐[" τ:term ", " c:term ", " z:term "]" : term =>
  `(gaussianPDFReal 0 1 (($τ - √$c * $z) / √(1 - $c)) /
    (gaussianReal 0 1).real (Ici (($τ - √$c * $z) / √(1 - $c))))

/-- **Gardner's formula for the discrete cube, with its fixed-point equations.** Let
`2 · 10⁹ (1 + τ²) α ≤ 1`. There are `c ∈ [0, 1 / 4]` and `r ≥ 0` with

`c = 𝔼 tanh² (z √r)`, `r = α / (1 - c) · 𝔼 A((τ - √c z) / √(1 - c))²`,

where `A` is the inverse Mills ratio, such that for every sequence with `M N / N → α` the logarithm
of the fraction of the solutions, truncated at `-N / 112` and divided by `N`, converges in mean to

`ℓ = α 𝔼 log ℙ(ξ ≥ (τ - √c z) / √(1 - c)) + 𝔼 log cosh (√r z) - r (1 - c) / 2`.

The logarithm of the number of the solutions, with `log 0 = 0` and without truncation, divided by
`N`, converges in mean to `log 2 + ℓ`. Moreover, for every `ε > 0` the number of the
solutions is between `2 ^ N exp (N (ℓ - ε))` and `2 ^ N exp (N (ℓ + ε))` with a probability that
tends to one. -/
theorem exists_fixed_point_tendsto_integral_abs_log_max_ncard_halfspace_sub (hα : 0 ≤ α)
    (hατ : 2 * 10 ^ 9 * (1 + τ ^ 2) * α ≤ 1) :
    ∃ c ∈ Icc (0 : ℝ) (1 / 4), ∃ r, 0 ≤ r ∧ c = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1 ∧
      r = α * ((∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c)) ∧
      ∃ ℓ, ℓ = α * 𝓛[τ, c] + ∫ z, Real.log (Real.cosh (√r * z)) ∂gaussianReal 0 1 -
        r * (1 - c) / 2 ∧ ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(N / 112 : ℝ)))
          (({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N)) - ℓ|
            ∂patternLaw[M N, N]) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log
          ({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) - (Real.log 2 + ℓ)|
            ∂patternLaw[M N, N]) atTop (𝓝 0) ∧
        ∀ ε > 0, Tendsto (fun N : ℕ => patternLaw[M N, N].real {x |
          ({σ : Fin N → ℤˣ | ∀ a, τ ≤ patternField[N, σ, x a]}.ncard : ℝ) / 2 ^ N ∉
            Icc (Real.exp (N * (ℓ - ε))) (Real.exp (N * (ℓ + ε)))}) atTop (𝓝 0) := by
  obtain ⟨c, hc, H, hℓ, hV, hlim⟩ :=
    exists_const_tendsto_integral_abs_log_max_ncard_halfspace_sub hα hατ
  have hc1 : c ∈ Ico (0 : ℝ) 1 := ⟨hc.1, hc.2.trans_lt (by norm_num)⟩
  obtain ⟨r, hcr, hr⟩ := exists_integral_tanh_sq_sqrt_eq hc1
  have hr0 := hc.1.trans hcr
  have hVc : ContinuousOn (fun c => 𝓛[τ, c]) (Ico 0 1) :=
    ContinuousOn.integral_log_gaussianTail_overlap (ρ := fun _ => 1) continuousOn_const
      continuousOn_id continuousOn_const fun x hx => hx.2
  have hρc : ContinuousOn (fun c => (∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c)) (Ico 0 1) :=
    (ContinuousOn.integral_sq_gaussianPDFReal_div_measureReal_Ici_overlap
        (ρ := fun _ => 1) (s := Ico 0 1)
      continuousOn_const continuousOn_id continuousOn_const fun x hx => hx.2).div (by fun_prop)
        fun x hx => (sub_pos.2 hx.2).ne'
  have hfix := eq_mul_of_forall_mul_add_isingEntropy_const_le (V := fun c => 𝓛[τ, c])
    (ρ := fun c => (∫ z, 𝓐[τ, c, z] ^ 2 ∂gaussianReal 0 1) / (1 - c)) hα hVc
    (fun d hd => (hasDerivAt_integral_log_gaussianTail_overlap τ hd.1 hd.2).congr_deriv
      (by rw [neg_div, neg_div, div_div, mul_comm (2 : ℝ)])) hρc
    (div_nonneg (integral_nonneg fun z => sq_nonneg _) (sub_nonneg.2 hc1.2.le)) hc1 hr0 hr.symm
    fun d hd => (le_add_of_nonneg_right (by positivity)).trans (H d hd)
  have hS : (isingEntropy (stepPath 1 (fun p => p) κ[c])).toReal =
      ∫ z, Real.log (Real.cosh (√r * z)) ∂gaussianReal 0 1 - r * (1 - c) / 2 := by
    rw [isingEntropy_const hr0 hr.symm, EReal.toReal_coe,
      isingFieldFunctional_of_one_interval (isStepPath_const hr0)]
    simp only [one_ne_zero, ite_false]
    ring
  rw [hS, ← add_sub_assoc] at hℓ hlim hV
  have hατ' : 6144 * (3 + τ ^ 2 / 2) * α < 1 / 112 := by linarith [mul_nonneg hα (sq_nonneg τ)]
  refine ⟨c, hc, r, hr0, hr.symm, hfix, _, rfl, fun M hM => ⟨hlim M hM, ?_, fun ε hε =>
    tendsto_measureReal_notMem_Icc_exp (κ := 1 / 112)
      ((eventually_gt_atTop 0).mono fun N hN => Nat.cast_pos.2 hN) hℓ hε (.of_forall fun N =>
        integrable_log_max_ncard_patternField_mem (C := Ici τ) (neg_nonpos.2 (by positivity))
          measurableSet_Ici N (M N)) (by simpa only [one_div_mul_eq_div] using hlim M hM)⟩⟩
  have h := tendsto_integral_abs_log_ncard_sub_toReal (C := Ici τ) measurableSet_Ici Subset.rfl hα
    hατ' hM
  rwa [hV, EReal.toReal_coe] at h

end SpinGlasses
