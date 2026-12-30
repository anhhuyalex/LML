/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# The mean of a log-partition function as a function of a vector shift

For a finite measure `μ` and an integrable `g : α → (S → ℝ)` with a finite alphabet `S`, the
function `Λ y = ∫ log ∑ₛ exp (g a s + y s) dμ` is the cumulant function of a `|S|`-state spin in
the random field `g`. It is the `|S|`-state analogue of
`MeasureTheory.hasDerivAt_integral_log_two_mul_cosh_add` (for `S = {±1}`, `g a s = s x`,
`y s = s y` one has `log ∑ₛ exp (s (x + y)) = log (2 cosh (x + y))`).
Its derivative in a direction `v` is the mean of the Gibbs weights paired with `v`.

* `Finset.log_sum_exp_add_const`: a constant can be taken out of `log ∑ₛ exp`.
* `Real.log_mul_sum_exp`: a positive factor of `∑ₛ exp` can be moved into the exponents.
* `log_sum_exp_add_tangent_le`: the tangent plane of `y ↦ log ∑ₛ exp (u s + y s)` lies below it.
* `MeasureTheory.log_sum_exp_integral_le`: Jensen's inequality for `log ∑ₛ exp`.
* `MeasureTheory.integrable_log_sum_exp_add`, `integrable_softmax`: the integrands are integrable.
* `MeasureTheory.integral_log_sum_exp_add_tangent_le`: the same for `Λ`.
* `MeasureTheory.hasDerivAt_integral_log_sum_exp_add_mul`: the directional derivative of `Λ`.
* `MeasureTheory.integral_log_sum_exp_add_sub_inner_le`: a stationary point minimizes the Legendre
  functional `Λ y - ⟨y, m⟩`.
* `MeasureTheory.integral_log_sum_exp_add_const`, `integral_log_sum_exp_add_add_const`,
  `lipschitzWith_integral_log_sum_exp_add`:
  behaviour of `Λ` under shifts.
* `MeasureTheory.exists_integral_softmax_add_eq`: the gradient of `Λ` maps onto the open simplex.
* `MeasureTheory.integral_log_sum_exp_le_add_of_injective`: fewer configurations with smaller
  energies have a smaller mean log-partition function.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

/-- **Adding a constant to every exponent adds it to the log-partition function.** Tau Ceti has the
form with a subtracted constant, `Finset.log_sum_exp_eq_add_log_sum_exp_sub`. -/
theorem Finset.log_sum_exp_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (c : ℝ) : Real.log (∑ i ∈ s, Real.exp (f i + c)) = Real.log (∑ i ∈ s, Real.exp (f i)) + c := by
  simp only [Real.exp_add, ← Finset.sum_mul]
  rw [Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) hs).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- **A positive factor of the partition function is a part of the energy.** -/
theorem Real.log_mul_sum_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    Real.log (c * ∑ i ∈ s, Real.exp (f i)) = Real.log (∑ i ∈ s, Real.exp (Real.log c + f i)) := by
  simp only [Real.exp_add, Real.exp_log hc, Finset.mul_sum]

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
      fun u => (sum_exp_add_pos y u).ne'
  exact hc.comp_aestronglyMeasurable hg

theorem integrable_softmax (hg : AEStronglyMeasurable g μ) (y : S → ℝ) (s : S) :
    Integrable (fun a => Real.exp (g a s + y s) / ∑ t, Real.exp (g a t + y t)) μ :=
  Integrable.mono' (integrable_const 1) (aestronglyMeasurable_softmax hg y s)
    (Eventually.of_forall fun a => by
      have hZ : 0 < ∑ t, Real.exp (g a t + y t) := sum_exp_add_pos y (g a)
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
      sum_exp_add_pos (fun t => y t + x * v t) (g a)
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
    (fun x => (hF x).comp_aestronglyMeasurable hg.aestronglyMeasurable) h0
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

omit [Fintype S] [Nonempty S] in
/-- The mean of a log-partition function changes by `c` if the constant `c` is added to the
energy. -/
theorem integral_log_sum_exp_add_const {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {s : Finset ι} (hs : s.Nonempty) {H : Ω → ι → ℝ}
    (hH : ∀ i ∈ s, Integrable (fun ω => H ω i) ν) (c : ℝ) :
    ∫ ω, Real.log (∑ i ∈ s, Real.exp (H ω i + c)) ∂ν =
      ∫ ω, Real.log (∑ i ∈ s, Real.exp (H ω i)) ∂ν + c := by
  have h : Integrable (fun ω => Real.log (∑ i ∈ s, Real.exp (H ω i))) ν :=
    (integrable_log_sum_exp (H := fun ω (i : s) => H ω i) fun i => hH i i.property).congr
      (.of_forall fun ω => congrArg Real.log (Finset.sum_coe_sort s fun i => Real.exp (H ω i)))
  simp only [Finset.log_sum_exp_add_const s hs]
  rw [integral_add h (integrable_const c), integral_const, probReal_univ, one_smul]

/-- **Normalizing the weights of a log-partition function.** For positive weights `w s` with the sum
`W`, the mean of `log ∑ₛ w s exp (E s)` is the mean for the weights `w s / W`, plus `log W`. -/
theorem integral_log_sum_mul_exp_eq_add_log_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i)
    {E : Ω → ι → ℝ} (hE : ∀ i ∈ s, Integrable (fun x => E x i) ν) :
    ∫ x, Real.log (∑ i ∈ s, w i * Real.exp (E x i)) ∂ν =
      ∫ x, Real.log (∑ i ∈ s, w i / (∑ j ∈ s, w j) * Real.exp (E x i)) ∂ν +
        Real.log (∑ i ∈ s, w i) := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  have h := integral_log_sum_exp_add_const (ν := ν) hs
    (H := fun x i => Real.log (w i / ∑ j ∈ s, w j) + E x i)
    (fun i hi => (integrable_const _).add (hE i hi)) (Real.log (∑ i ∈ s, w i))
  refine (integral_congr_ae (ae_of_all _ fun x => congrArg Real.log
    (Finset.sum_congr rfl fun i hi => ?_))).trans (h.trans (congrArg (· + _) (integral_congr_ae
      (ae_of_all _ fun x => congrArg Real.log (Finset.sum_congr rfl fun i hi => ?_)))))
  · rw [Real.exp_add, Real.exp_add, Real.exp_log hW, Real.exp_log (div_pos (hw i hi) hW)]
    field_simp
  · rw [Real.exp_add, Real.exp_log (div_pos (hw i hi) hW)]

/-- Adding a constant to the shift adds the same constant to the mean log-partition function. -/
theorem integral_log_sum_exp_add_add_const [IsProbabilityMeasure μ] (hg : Integrable g μ)
    (y : S → ℝ) (c : ℝ) :
    ∫ a, Real.log (∑ s, Real.exp (g a s + (y s + c))) ∂μ =
      ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ + c := by
  simpa only [add_assoc] using integral_log_sum_exp_add_const Finset.univ_nonempty
    (H := fun a s => g a s + y s) (fun s _ => (hg.eval s).add (integrable_const (y s))) c

/-- The mean log-partition function is `1`-Lipschitz in the shift, for the supremum distance. -/
theorem lipschitzWith_integral_log_sum_exp_add [IsProbabilityMeasure μ] (hg : Integrable g μ) :
    LipschitzWith 1 fun y : S → ℝ => ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ := by
  refine LipschitzWith.of_le_add fun y y' => ?_
  have h : ∀ a, Real.log (∑ s, Real.exp (g a s + y s)) ≤
      Real.log (∑ s, Real.exp (g a s + y' s)) + dist y y' := fun a => by
    have := abs_log_sum_exp_sub_le_of_forall (g a) y y' fun s =>
      (Real.dist_eq (y s) (y' s)).symm.le.trans (dist_le_pi_dist y y' s)
    simp only [fun s => add_comm (y s) (g a s), fun s => add_comm (y' s) (g a s)] at this
    linarith [(abs_le.1 this).2]
  have hint := integrable_log_sum_exp_add hg
  have hadd := integral_add (hint y') (integrable_const (μ := μ) (dist y y'))
  rw [integral_const, probReal_univ, one_smul] at hadd
  exact (integral_mono (hint y) ((hint y').add (integrable_const _)) h).trans_eq hadd

omit [Nonempty S] in
/-- One coordinate bounds the mean log-partition function from below. -/
theorem integral_add_le_integral_log_sum_exp_add [IsProbabilityMeasure μ] (hg : Integrable g μ)
    (y : S → ℝ) (t : S) :
    ∫ a, g a t ∂μ + y t ≤ ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ := by
  have hgt := Integrable.eval hg t
  have h := integral_mono (hgt.add (integrable_const (y t))) (integrable_log_sum_exp_add hg y)
    fun a => by
      rw [Pi.add_apply, ← Real.log_exp (g a t + y t)]
      exact Real.log_le_log (Real.exp_pos _) (single_le_sum
        (f := fun s => Real.exp (g a s + y s)) (fun _ _ => (Real.exp_pos _).le) (mem_univ t))
  simpa [integral_add hgt (integrable_const _)] using h

/-- The Legendre functional `y ↦ Λ y - ⟨y, m⟩` of a mean log-partition function attains its
minimum when every `m s` is positive and `∑ m = 1`. -/
theorem exists_forall_integral_log_sum_exp_add_sub_le [IsProbabilityMeasure μ]
    (hg : Integrable g μ) {m : S → ℝ} (hm : ∀ s, 0 < m s) (hm1 : ∑ s, m s = 1) :
    ∃ y₀ : S → ℝ, ∀ y : S → ℝ,
      ∫ a, Real.log (∑ s, Real.exp (g a s + y₀ s)) ∂μ - ∑ s, y₀ s * m s ≤
        ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ - ∑ s, y s * m s := by
  set F : (S → ℝ) → ℝ := fun y =>
    ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ - ∑ s, y s * m s with hF
  have hshift : ∀ (y : S → ℝ) (c : ℝ), F (fun s => y s + c) = F y := fun y c => by
    simp only [hF, integral_log_sum_exp_add_add_const hg, add_mul, sum_add_distrib, ← mul_sum,
      hm1]
    ring
  -- coercivity: `F` is at least `c + (min m) * (spread of y)`
  obtain ⟨s₀, -, hs₀⟩ := exists_min_image univ m univ_nonempty
  set c : ℝ := univ.inf' univ_nonempty fun t => ∫ a, g a t ∂μ with hc
  have hlow : ∀ y : S → ℝ, (∀ s, 0 ≤ y s) → ∀ s₁, y s₁ = 0 → ∀ t, (∀ s, y s ≤ y t) →
      c + m s₀ * y t ≤ F y := by
    intro y hy s₁ h₁ t ht
    have hsum : m s₁ * y t ≤ ∑ s, (y t - y s) * m s := by
      refine le_of_eq_of_le ?_ (single_le_sum (fun s _ => mul_nonneg (sub_nonneg.2 (ht s))
        (hm s).le) (mem_univ s₁))
      rw [h₁, sub_zero, mul_comm]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hm1, mul_one] at hsum
    have h2 := mul_le_mul_of_nonneg_right (hs₀ s₁ (mem_univ _)) (hy t)
    have h3 : c ≤ ∫ a, g a t ∂μ := inf'_le _ (mem_univ t)
    simp only [hF]
    linarith [integral_add_le_integral_log_sum_exp_add hg y t]
  set R : ℝ := max 0 ((F 0 - c) / m s₀) with hR
  set K : Set (S → ℝ) := Set.univ.pi fun _ => Set.Icc 0 R
  have h0K : (0 : S → ℝ) ∈ K := fun _ _ => ⟨le_rfl, le_max_left _ _⟩
  have hFc : Continuous F :=
    (lipschitzWith_integral_log_sum_exp_add hg).continuous.sub (by fun_prop)
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).exists_isMinOn ⟨0, h0K⟩
    hFc.continuousOn
  refine ⟨y₀, fun y => ?_⟩
  obtain ⟨s₁, -, h₁⟩ := exists_min_image univ y univ_nonempty
  obtain ⟨t, -, ht⟩ := exists_max_image univ y univ_nonempty
  set z : S → ℝ := fun s => y s + -y s₁ with hz
  have hzF : F z = F y := hshift y _
  have hz0 : ∀ s, 0 ≤ z s := fun s => by simp only [hz]; linarith [h₁ s (mem_univ _)]
  change F y₀ ≤ F y
  rw [← hzF]
  by_cases hzR : z t ≤ R
  · exact hy₀ fun s _ => ⟨hz0 s, le_trans (by simp only [hz]; linarith [ht s (mem_univ _)]) hzR⟩
  · have h2 := hlow z hz0 s₁ (by simp [hz]) t fun s => by
      simp only [hz]; linarith [ht s (mem_univ _)]
    have h3 : F 0 - c ≤ m s₀ * z t := by
      rw [← div_le_iff₀' (hm s₀)]
      exact (le_max_right _ _).trans (not_le.1 hzR).le
    exact (hy₀ h0K).trans (by linarith)

/-- **Every interior point of the simplex is a mean Gibbs weight vector**: for integrable random
energies `g` and weights `m s > 0` with `∑ m = 1`, there is a shift `y` whose mean Gibbs weights
are `m`. Equivalently the gradient of `y ↦ ∫ log ∑ₛ exp (gₛ + yₛ)` maps onto the open simplex. -/
theorem exists_integral_softmax_add_eq [IsProbabilityMeasure μ] (hg : Integrable g μ)
    {m : S → ℝ} (hm : ∀ s, 0 < m s) (hm1 : ∑ s, m s = 1) :
    ∃ y : S → ℝ, ∀ s,
      ∫ a, Real.exp (g a s + y s) / ∑ t, Real.exp (g a t + y t) ∂μ = m s := by
  set F : (S → ℝ) → ℝ := fun y =>
    ∫ a, Real.log (∑ s, Real.exp (g a s + y s)) ∂μ - ∑ s, y s * m s with hF
  obtain ⟨y₀, hy₀⟩ := exists_forall_integral_log_sum_exp_add_sub_le hg hm hm1
  refine ⟨y₀, fun s => ?_⟩
  classical
  have hd := (hasDerivAt_integral_log_sum_exp_add_mul hg y₀ (Pi.single s 1)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const (m s))
  have hmin : IsLocalMin (fun x : ℝ => F (fun t => y₀ t + x * Pi.single (M := fun _ => ℝ) s 1 t))
      0 := Eventually.of_forall fun x => by
    simp only [zero_mul, add_zero]
    exact hy₀ _
  have hfun : (fun x : ℝ => F (fun t => y₀ t + x * Pi.single (M := fun _ => ℝ) s 1 t)) =
      fun x => ∫ a, Real.log (∑ t,
        Real.exp (g a t + (y₀ t + x * Pi.single (M := fun _ => ℝ) s 1 t)))
        ∂μ - x * m s - ∑ t, y₀ t * m t := by
    funext x
    have h1 : ∑ t, (y₀ t + x * Pi.single (M := fun _ => ℝ) s 1 t) * m t =
        x * m s + ∑ t, y₀ t * m t := by
      simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, add_comm]
    simp only [hF, h1, sub_add_eq_sub_sub]
  rw [hfun] at hmin
  have h0 := hmin.hasDerivAt_eq_zero ((hd.sub_const (∑ t, y₀ t * m t)).congr_of_eventuallyEq
    (f₁ := fun x => ∫ a, Real.log (∑ t, Real.exp
      (g a t + (y₀ t + x * Pi.single (M := fun _ => ℝ) s 1 t))) ∂μ - x * m s - ∑ t, y₀ t * m t)
    (Eventually.of_forall fun x => by simp [Pi.sub_apply]))
  simpa [Pi.single_apply, sub_eq_zero] using h0

omit [Nonempty S] in
/-- **Fewer configurations with smaller energies.** If `ι : T → S` is injective and
`E t ≤ H (ι t) + k` for all `t`, then `𝔼 log ∑ₜ exp (E t) ≤ 𝔼 log ∑ₛ exp (H s) + k`. -/
theorem integral_log_sum_exp_le_add_of_injective {ν : Measure α} [IsProbabilityMeasure ν]
    {T : Type*} [Fintype T] [Nonempty T] {E : α → T → ℝ} {H : α → S → ℝ}
    (hE : ∀ t, Integrable (fun a => E a t) ν) (hH : ∀ s, Integrable (fun a => H a s) ν)
    {ι : T → S} (hι : Function.Injective ι) {k : ℝ} (h : ∀ a t, E a t ≤ H a (ι t) + k) :
    ∫ a, Real.log (∑ t, Real.exp (E a t)) ∂ν ≤
      (∫ a, Real.log (∑ s, Real.exp (H a s)) ∂ν) + k := by
  have hi := integrable_log_sum_exp fun t => hH (ι t)
  have h1 := integral_mono (integrable_log_sum_exp hE) (hi.add (integrable_const k)) fun a => by
    simp only [Pi.add_apply]
    rw [← Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
    exact Finset.log_sum_exp_mono fun t _ => h a t
  rw [integral_add' hi (integrable_const k), integral_const, probReal_univ, one_smul] at h1
  exact h1.trans (add_le_add_left (integral_log_sum_exp_comp_le_of_injective hH hι) k)

end MeasureTheory
