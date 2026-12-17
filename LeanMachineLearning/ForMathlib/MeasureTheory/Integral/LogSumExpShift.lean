/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt

/-!
# The mean of a log-partition function as a function of a vector shift

For a finite measure `μ` and an integrable `g : α → (S → ℝ)` with a finite alphabet `S`, the
function `Λ y = ∫ log ∑ₛ exp (g a s + y s) dμ` is the cumulant function of a `|S|`-state spin in
the random field `g`. It is the `|S|`-state analogue of
`MeasureTheory.hasDerivAt_integral_log_two_mul_cosh_add` (for `S = {±1}`, `g a s = s x`,
`y s = s y` one has `log ∑ₛ exp (s (x + y)) = log (2 cosh (x + y))`).
Its derivative in a direction `v` is the mean of the Gibbs weights paired with `v`.

* `log_sum_exp_add_tangent_le`: the tangent plane of `y ↦ log ∑ₛ exp (u s + y s)` lies below it.
* `MeasureTheory.log_sum_exp_integral_le`: Jensen's inequality for `log ∑ₛ exp`.
* `MeasureTheory.integrable_log_sum_exp_add`, `integrable_softmax`: the integrands are integrable.
* `MeasureTheory.integral_log_sum_exp_add_tangent_le`: the same for `Λ`.
* `MeasureTheory.hasDerivAt_integral_log_sum_exp_add_mul`: the directional derivative of `Λ`.
* `MeasureTheory.integral_log_sum_exp_add_sub_inner_le`: a stationary point minimizes the Legendre
  functional `Λ y - ⟨y, m⟩`.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

/-- **Tangent plane of the log-partition function** at `y₀`: its gradient is the Gibbs weight
vector. -/
theorem log_sum_exp_add_tangent_le {S : Type*} [Fintype S] [Nonempty S] (u y₀ y : S → ℝ) :
    Real.log (∑ s, Real.exp (u s + y₀ s)) +
        ∑ s, (Real.exp (u s + y₀ s) / ∑ t, Real.exp (u t + y₀ t)) * (y s - y₀ s) ≤
      Real.log (∑ s, Real.exp (u s + y s)) := by
  set d : S → ℝ := fun s => u s + y₀ s
  set b : S → ℝ := fun s => y s - y₀ s
  have hc := convexOn_log_sum_exp_add_mul d b
  have hd := hasDerivAt_log_sum_exp_add_mul d b 0
  have h := ConvexOn.le_slope_of_hasDerivAt hc (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at h
  simp only [zero_mul, add_zero, one_mul, sub_zero, div_one, d, b] at h
  have e : ∀ s, u s + y₀ s + (y s - y₀ s) = u s + y s := fun s => by ring
  simp only [e] at h
  have e2 : ∑ s, Real.exp (u s + y₀ s) * (y s - y₀ s) / ∑ t, Real.exp (u t + y₀ t) =
      ∑ s, (Real.exp (u s + y₀ s) / ∑ t, Real.exp (u t + y₀ t)) * (y s - y₀ s) := by
    simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div] at e2
  linarith [h, e2]

namespace MeasureTheory

variable {α S : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [Fintype S]
  [Nonempty S] {g : α → S → ℝ}

/-- **Jensen's inequality for the log-partition function**:
`log ∑ₛ exp (𝔼 gₛ) ≤ 𝔼 log ∑ₛ exp gₛ`. -/
theorem log_sum_exp_integral_le [IsProbabilityMeasure μ]
    (hg : ∀ s, Integrable (fun a => g a s) μ) :
    Real.log (∑ s, Real.exp (∫ a, g a s ∂μ)) ≤ ∫ a, Real.log (∑ s, Real.exp (g a s)) ∂μ := by
  let _ : MeasurableSpace S := ⊤
  have hc : ConvexOn ℝ Set.univ fun u : S → ℝ => Real.log (∑ s, Real.exp (u s)) := by
    simpa using convexOn_log_integral_exp (μ := .count) convex_univ (Φ := fun (u : S → ℝ) s => u s)
      (fun s => (LinearMap.proj s : (S → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ) fun _ _ => .of_finite
  have hf : Continuous fun u : S → ℝ => Real.log (∑ s, Real.exp (u s)) :=
    (continuous_finsetSum _ fun s _ => by fun_prop).log fun u =>
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have h := hc.map_integral_le hf.continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _)
    (Integrable.of_eval hg) (integrable_log_sum_exp hg)
  simpa only [eval_integral hg] using h

omit [Nonempty S] in
theorem integrable_log_sum_exp_add (hg : Integrable g μ) (y : S → ℝ) :
    Integrable (fun a => Real.log (∑ s, Real.exp (g a s + y s))) μ :=
  integrable_log_sum_exp fun s =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) s).integrable_comp hg).add
      (integrable_const _)

omit [IsFiniteMeasure μ] in
theorem aestronglyMeasurable_softmax (hg : AEStronglyMeasurable g μ) (y : S → ℝ) (s : S) :
    AEStronglyMeasurable (fun a => Real.exp (g a s + y s) / ∑ t, Real.exp (g a t + y t)) μ := by
  have hc : Continuous fun u : S → ℝ => Real.exp (u s + y s) / ∑ t, Real.exp (u t + y t) :=
    (by fun_prop : Continuous fun u : S → ℝ => Real.exp (u s + y s)).div (by fun_prop)
      fun u => (Finset.sum_pos (fun t _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  exact hc.comp_aestronglyMeasurable hg

omit [IsFiniteMeasure μ] in
theorem aestronglyMeasurable_softmax_mul (hg : AEStronglyMeasurable g μ) (y v : S → ℝ) :
    AEStronglyMeasurable (fun a => ∑ s, (Real.exp (g a s + y s) / ∑ t, Real.exp (g a t + y t)) *
      v s) μ :=
  Finset.univ.aestronglyMeasurable_fun_sum fun s _ =>
    (aestronglyMeasurable_softmax hg y s).mul_const _

theorem integrable_softmax (hg : AEStronglyMeasurable g μ) (y : S → ℝ) (s : S) :
    Integrable (fun a => Real.exp (g a s + y s) / ∑ t, Real.exp (g a t + y t)) μ :=
  Integrable.mono' (integrable_const 1) (aestronglyMeasurable_softmax hg y s)
    (Eventually.of_forall fun a => by
      have hZ : 0 < ∑ t, Real.exp (g a t + y t) :=
        Finset.sum_pos (fun t _ => Real.exp_pos _) Finset.univ_nonempty
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) hZ)]
      exact (div_le_one hZ).2 (Finset.single_le_sum (f := fun t => Real.exp (g a t + y t))
        (fun t _ => (Real.exp_pos _).le) (Finset.mem_univ s)))

/-- **Directional derivative of the mean of the log-partition function.** -/
theorem hasDerivAt_integral_log_sum_exp_add_mul (hg : Integrable g μ) (y v : S → ℝ) :
    HasDerivAt (fun x : ℝ => ∫ a, Real.log (∑ s, Real.exp (g a s + (y s + x * v s))) ∂μ)
      (∫ a, ∑ s, (Real.exp (g a s + y s) / ∑ t, Real.exp (g a t + y t)) * v s ∂μ) 0 := by
  have hF : ∀ x : ℝ, Continuous fun u : S → ℝ =>
      Real.log (∑ s, Real.exp (u s + (y s + x * v s))) := fun x =>
    (contDiff_log_sum_exp (n := 0) (fun s => y s + x * v s)).continuous
  have h0 : Integrable (fun a => Real.log (∑ s, Real.exp (g a s + (y s + 0 * v s)))) μ := by
    simp only [zero_mul, add_zero]
    exact integrable_log_sum_exp_add hg y
  have hF' : AEStronglyMeasurable (fun a => ∑ s, (Real.exp (g a s + (y s + 0 * v s)) /
      ∑ t, Real.exp (g a t + (y t + 0 * v t))) * v s) μ := by
    simp only [zero_mul, add_zero]
    exact aestronglyMeasurable_softmax_mul hg.aestronglyMeasurable y v
  have hd : ∀ a (x : ℝ),
      HasDerivAt (fun x : ℝ => Real.log (∑ s, Real.exp (g a s + (y s + x * v s))))
      (∑ s, (Real.exp (g a s + (y s + x * v s)) /
        ∑ t, Real.exp (g a t + (y t + x * v t))) * v s) x := by
    intro a x
    have := hasDerivAt_log_sum_exp_add_mul (fun s => g a s + y s) v x
    simp only [add_assoc] at this
    convert this using 1
    rw [Finset.sum_div]
    simp only [div_mul_eq_mul_div]
  have hb : ∀ a (x : ℝ), ‖∑ s, (Real.exp (g a s + (y s + x * v s)) /
      ∑ t, Real.exp (g a t + (y t + x * v t))) * v s‖ ≤ ∑ s, |v s| := by
    intro a x
    have hZ : 0 < ∑ t, Real.exp (g a t + (y t + x * v t)) :=
      Finset.sum_pos (fun t _ => Real.exp_pos _) Finset.univ_nonempty
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZ)]
    refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hZ).2 ?_)
    exact Finset.single_le_sum (f := fun t => Real.exp (g a t + (y t + x * v t)))
      (fun t _ => (Real.exp_pos _).le) (Finset.mem_univ s)
  have key := hasDerivAt_integral_of_norm_deriv_le_const (x₀ := 0) (𝕜 := ℝ)
    (F := fun x a => Real.log (∑ s, Real.exp (g a s + (y s + x * v s))))
    (F' := fun x a => ∑ s, (Real.exp (g a s + (y s + x * v s)) /
      ∑ t, Real.exp (g a t + (y t + x * v t))) * v s) (∑ s, |v s|)
    (fun x => (hF x).comp_aestronglyMeasurable hg.aestronglyMeasurable) h0 hF'
    (Eventually.of_forall hb) (Eventually.of_forall hd)
  simpa only [zero_mul, add_zero] using key

/-- **Tangent inequality** for `Λ y = ∫ log ∑ₛ exp (g a s + y s) dμ`: `Λ` lies above its tangent
planes, as `∂ₛ Λ y₀ = ∫ exp (g a s + y₀ s) / ∑ₜ exp (g a t + y₀ t) dμ`. -/
theorem integral_log_sum_exp_add_tangent_le (hg : Integrable g μ) (y₀ y : S → ℝ) :
    ∫ a, Real.log (∑ s, Real.exp (g a s + y₀ s)) ∂μ +
        ∑ s, (y s - y₀ s) * ∫ a, Real.exp (g a s + y₀ s) / ∑ t, Real.exp (g a t + y₀ t) ∂μ ≤
      ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ := by
  have h1 := integrable_log_sum_exp_add hg y₀
  have h2 := fun s => (integrable_softmax hg.aestronglyMeasurable y₀ s).const_mul (y s - y₀ s)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun s _ => h2 s,
    ← integral_add h1 (integrable_finsetSum _ fun s _ => h2 s)]
  refine integral_mono (h1.add (integrable_finsetSum _ fun s _ => h2 s))
    (integrable_log_sum_exp_add hg y) fun a => ?_
  simpa only [Pi.add_apply, Finset.mul_sum, mul_comm] using
    log_sum_exp_add_tangent_le (g a) y₀ y

/-- **The Legendre minimum is attained at a stationary point.** If the Gibbs means at `y₀` equal
`m`, then `y₀` minimizes `y ↦ Λ y - ∑ₛ yₛ mₛ`: this is the vector form of the minimality of the
large deviation function `inf_{m̂} G(m, m̂)` in Zdeborová's Section 2.2.3. -/
theorem integral_log_sum_exp_add_sub_inner_le (hg : Integrable g μ) {y₀ : S → ℝ} {m : S → ℝ}
    (hm : ∀ s, ∫ a, Real.exp (g a s + y₀ s) / ∑ t, Real.exp (g a t + y₀ t) ∂μ = m s)
    (y : S → ℝ) :
    ∫ a, Real.log (∑ s, Real.exp (g a s + y₀ s)) ∂μ - ∑ s, y₀ s * m s ≤
      ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ - ∑ s, y s * m s := by
  have h := integral_log_sum_exp_add_tangent_le hg y₀ y
  simp only [hm, sub_mul, Finset.sum_sub_distrib] at h ⊢
  linarith

end MeasureTheory
