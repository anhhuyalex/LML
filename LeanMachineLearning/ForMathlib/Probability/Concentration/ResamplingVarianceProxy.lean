/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ChebyshevAssociation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyExpBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstIteration
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstTruncation
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Exponential inequalities with a random variance proxy

Let `f` be a function of independent coordinates. The drop of `f` at `x` in the coordinate `i` is
`(f x - f (update x i y))₊`, where `y` is an independent copy of `x i`, and the rise is
`(f (update x i y) - f x)₊`. Let `V⁺` and `V⁻` be the sums over `i` of the mean squares of the drops
and of the rises, given `x`. By the Efron-Stein inequality `Var f ≤ E V⁺` and `Var f ≤ E V⁻`. This
file contains exponential inequalities under a bound for `V⁺` or `V⁻` by a random variable.

The entropy bounds `ProbabilityTheory.entropy_exp_pi_le_of_sum_lintegral_le` and
`ProbabilityTheory.entropy_exp_pi_le_of_sum_lintegral_rise_le` are the starting point. Their
constants are better than those of the book by a factor of up to two, and so are all constants
below. For example `TauCeti.log_mgf_le_of_efronStein_of_le` has `t² / (a - t²)` in place of
`t² / (2 a - t²)`. The upper tail with `V⁻` and the lower tail with `V⁺` need in addition a bound
for the single rises or drops, since `exp` at a shifted point is compared with `exp` at the point
itself.

In all results the integrability of `f` is a conclusion and not an assumption: a bound for `V⁺` or
`V⁻` by an integrable function makes `f` square integrable.

## Main results

* `ProbabilityTheory.integrable_and_cgf_pi_le_of_drop_le`: the upper tail with an exponential moment
  of `V⁺`.
* `ProbabilityTheory.integrable_and_cgf_pi_le_of_rise_le`: the upper tail with an exponential moment
  of `V⁻`, for bounded rises.
* `ProbabilityTheory.integrable_and_mgf_neg_pi_le_of_rise_le_monotone` and
  `ProbabilityTheory.measureReal_le_integral_sub_le_of_rise_le_monotone`: the lower tail for
  `V⁻ ≤ g (f)` with a nondecreasing function `g`.
* `ProbabilityTheory.integrable_and_mgf_neg_pi_le_of_drop_le_monotone` and
  `ProbabilityTheory.measureReal_le_integral_sub_le_of_drop_le_monotone`: the lower tail for
  `V⁺ ≤ g (f)` with a nondecreasing function `g`, for bounded drops.
* `ProbabilityTheory.integrable_and_cgf_sqrt_pi_le_of_drop_le_mul`: the upper tail of `√f` for
  `V⁺ ≤ W f`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorems 6.16, 6.27, 6.28 and 6.29.
-/

public section

open MeasureTheory Real Set Filter Function
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- The function of the rises in `entropy_exp_pi_le_of_sum_lintegral_rise_le` as an integral. -/
private theorem exp_mul_sub_one_add_one_eq (u : ℝ) :
    exp u * (u - 1) + 1 = u ^ 2 * ∫ θ in (0 : ℝ)..1, θ * exp (θ * u) := by
  have h (θ : ℝ) : HasDerivAt (fun θ ↦ exp (θ * u) * (θ * u - 1)) (u ^ 2 * (θ * exp (θ * u))) θ :=
    (((hasDerivAt_mul_const u).exp).mul ((hasDerivAt_mul_const u).sub_const 1)).congr_deriv
      (by ring)
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ h θ) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- A bound `exp u (u - 1) + 1 ≤ c u²` holds also for all smaller nonnegative arguments. -/
private theorem exp_mul_sub_one_add_one_le_of_le {u w c : ℝ} (hu : 0 < u)
    (hc : exp u * (u - 1) + 1 ≤ c * u ^ 2) (hwu : w ≤ u) :
    exp w * (w - 1) + 1 ≤ c * w ^ 2 := by
  rw [exp_mul_sub_one_add_one_eq, mul_comm c] at hc ⊢
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_of_mul_le_mul_left hc (by positivity)))
    (sq_nonneg w)
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ ↦ ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_left hwu hθ.1)) hθ.1

/-- `exp u (u - 1) + 1 ≤ c u²` for some `u > 0` implies `c > 0`. -/
private theorem pos_of_exp_mul_sub_one_add_one_le {u c : ℝ} (hu : 0 < u)
    (hc : exp u * (u - 1) + 1 ≤ c * u ^ 2) : 0 < c := by
  refine pos_of_mul_pos_left (lt_of_lt_of_le ?_ hc) (sq_nonneg u)
  have h := mul_lt_mul_of_pos_left (add_one_lt_exp (neg_ne_zero.2 hu.ne')) (exp_pos u)
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

section Lower

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
  {g : ℝ → ℝ} {c t : ℝ}

/-- Herbst's argument for the lower tail. The entropy bound for the truncations contains a
nondecreasing function `g` of `X`, which is negatively correlated with `exp (-s X)`. -/
private theorem integrable_and_mgf_neg_le_of_entropy_le_monotone (hX : Integrable X μ)
    (hg : Monotone g) (hgi : Integrable (fun ω ↦ g (X ω)) μ) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h : ∀ n : ℕ, ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * -max (X ω) (-n))) ≤
      c * s ^ 2 * ∫ ω, g (X ω) * exp (s * -max (X ω) (-n)) ∂μ) :
    Integrable (fun ω ↦ exp (-t * X ω)) μ ∧
      mgf X μ (-t) ≤ exp (-t * ∫ ω, X ω ∂μ + c * t ^ 2 * ∫ ω, g (X ω) ∂μ) := by
  have hmin (n : ℕ) (ω : Ω) : min (-X ω) n = -max (X ω) (-n) := by rw [← min_neg_neg, neg_neg]
  have key := integrable_and_mgf_le_of_entropy_min_le (X := fun ω ↦ -X ω)
    (v := 2 * (c * ∫ ω, g (X ω) ∂μ)) hX.neg ht fun n s hs ↦ ?_
  · rw [mgf, integral_neg] at key
    simp only [neg_mul, ← mul_neg, mgf]
    exact ⟨key.1, key.2.trans_eq (congrArg exp (by ring))⟩
  · simp only [hmin]
    have hT : AEMeasurable (fun ω ↦ -max (X ω) (-n)) μ :=
      (hX.aemeasurable.max aemeasurable_const).neg
    have hle (ω : Ω) : -max (X ω) (-n) ≤ n := neg_le.1 (le_max_right _ _)
    have hassoc := integral_comp_mul_integral_comp_le (μ := μ) (X := X) (f := g)
      (g := fun x ↦ -exp (s * -max x (-n))) hg
      (fun x y hxy ↦ neg_le_neg (exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (neg_le_neg (max_le_max_right _ hxy)) hs.1.le))) hgi
      (integrable_exp_mul_of_le s n hs.1.le hT (ae_of_all _ hle)).neg
      ((hgi.mul_exp_mul_of_le hT hs.1.le hle).neg.congr
        (ae_of_all _ fun ω ↦ (mul_neg _ _).symm))
    simp only [mul_neg (g _), integral_neg, mul_neg (∫ ω, g (X ω) ∂μ), neg_le_neg_iff] at hassoc
    exact (h n s hs).trans ((mul_le_mul_of_nonneg_left hassoc (by positivity)).trans_eq (by ring))

omit [IsProbabilityMeasure μ] in
/-- Chernoff's bound for the lower tail with the best rate `r / (2 c)`. -/
private theorem measureReal_le_sub_le_of_mgf_neg_le [IsFiniteMeasure μ] {m r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : Integrable (fun ω ↦ exp (-(r / (2 * c)) * X ω)) μ ∧
      mgf X μ (-(r / (2 * c))) ≤ exp (-(r / (2 * c)) * m + c * (r / (2 * c)) ^ 2)) :
    μ.real {ω | X ω ≤ m - r} ≤ exp (-(r ^ 2 / (4 * c))) := by
  refine (measure_le_le_exp_mul_mgf (m - r) (neg_nonpos.2 (by positivity)) h.1).trans ?_
  refine (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · field_simp
    ring

end Lower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, α i) → ℝ} {g : ℝ → ℝ}
  {a b c t : ℝ}

/-- The entropy at the rate `s`, for `0 ≤ s ≤ t`, if the rises are at most `b`. -/
private theorem entropy_exp_mul_pi_le_of_rise_le (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (hb : 0 < b) (hc : exp (t * b) * (t * b - 1) + 1 ≤ c * (t * b) ^ 2)
    (hfe : Integrable (fun x ↦ f x * exp (s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * exp (s * f x)) (Measure.pi P))
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f (update x i y) ≤ f x + b) :
    (Measure.pi P).entropy (fun x ↦ exp (s * f x)) ≤
      c * s ^ 2 * ∫ x, V x * exp (s * f x) ∂Measure.pi P := by
  have hc0 := pos_of_exp_mul_sub_one_add_one_le (mul_pos ht hb) hc
  refine entropy_exp_pi_le_of_sum_lintegral_rise_le hf hs (by positivity) hfe hVe hV hle
    (hd.mono fun x hx i ↦ (hx i).mono fun y hy ↦ ?_)
  have h0 : 0 ≤ max (f (update x i y) - f x) 0 := le_max_right _ _
  have h1 : max (f (update x i y) - f x) 0 ≤ b := max_le (by linarith) hb.le
  refine (exp_mul_sub_one_add_one_le_of_le (mul_pos ht hb) hc
    (mul_le_mul hst h1 h0 ht.le)).trans_eq (by ring)

/-- **The upper tail with an exponential moment of the drops** (Boucheron, Lugosi and Massart,
Theorem 6.16, with a better constant). Let `V` bound the sum of the mean squared drops of `f`. If
`t² / 2 < a` and `E exp (a V) < ∞`, then
`log E exp (t f) ≤ t E f + t² / (2 a - t²) log E exp (a V)`. The book has `t² / (a - t²)` for
`t² < a`. -/
theorem integrable_and_cgf_pi_le_of_drop_le (hf : Measurable f) (ht : 0 < t) (ha : t ^ 2 < 2 * a)
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hVa : Integrable (fun x ↦ exp (a * V x)) (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) ∧
      cgf f (Measure.pi P) t ≤ t * ∫ x, f x ∂Measure.pi P +
        t ^ 2 / (2 * a - t ^ 2) * cgf V (Measure.pi P) a := by
  have ha0 : 0 < a := by linarith [sq_nonneg t]
  have hVi := integrable_of_integrable_exp_mul
    (aemeasurable_of_aemeasurable_exp_mul ha0.ne' hVa.aemeasurable) hV ha0 hVa
  have hfi : Integrable f (Measure.pi P) :=
    (memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf hVi hV hle).1.integrable one_le_two
  have h := integrable_and_cgf_le_of_entropy_min_le_integral_mul (c := 1 / 2) hfi ht (by norm_num)
    (by linarith) hV hVa fun n s hs ↦ ?_
  · have h1 : 1 / 2 * t ^ 2 / (a - 1 / 2 * t ^ 2) = t ^ 2 / (2 * a - t ^ 2) := by
      rw [← mul_div_mul_left _ _ two_ne_zero]
      ring_nf
    rwa [h1] at h
  · have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
      hH.mul_exp_mul_of_le (hf.min measurable_const).aemeasurable hs.1.le
        fun x ↦ min_le_right (f x) (n : ℝ)
    refine (entropy_exp_pi_le_of_sum_lintegral_le (hf.min measurable_const) hs.1.le
      (hm (hfi.inf (integrable_const _))) (hm hVi) hV
      (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
      ).trans_eq (by ring)

/-- **The upper tail with an exponential moment of the rises** (Boucheron, Lugosi and Massart,
Theorem 6.16, for `b = 1`). Let the rises of `f` be at most `b`, let `V` bound the sum of their mean
squares, and let `exp (t b) (t b - 1) + 1 ≤ c (t b)²`. If `c t² < a` and `E exp (a V) < ∞`, then
`log E exp (t f) ≤ t E f + c t² / (a - c t²) log E exp (a V)`. The constant `c` tends to `1 / 2` if
`t b` tends to zero. The book has `(exp (t b) - 1) / (t b)`, which is larger and tends to `1`. -/
theorem integrable_and_cgf_pi_le_of_rise_le (hf : Measurable f) (ht : 0 < t) (hb : 0 < b)
    (hc : exp (t * b) * (t * b - 1) + 1 ≤ c * (t * b) ^ 2) (ha : c * t ^ 2 < a)
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f (update x i y) ≤ f x + b)
    (hVa : Integrable (fun x ↦ exp (a * V x)) (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) ∧
      cgf f (Measure.pi P) t ≤ t * ∫ x, f x ∂Measure.pi P +
        c * t ^ 2 / (a - c * t ^ 2) * cgf V (Measure.pi P) a := by
  have hc0 := pos_of_exp_mul_sub_one_add_one_le (mul_pos ht hb) hc
  have ha0 : 0 < a := (by positivity : 0 < c * t ^ 2).trans ha
  have hVi := integrable_of_integrable_exp_mul
    (aemeasurable_of_aemeasurable_exp_mul ha0.ne' hVa.aemeasurable) hV ha0 hVa
  have hfi : Integrable f (Measure.pi P) := integrable_neg_iff.1
    ((memLp_and_variance_pi_le_integral_of_sum_lintegral_le (f := -f) hf.neg hVi hV
      (by simpa only [Pi.neg_apply, neg_sub_neg] using hle)).1.integrable one_le_two)
  refine integrable_and_cgf_le_of_entropy_min_le_integral_mul hfi ht hc0 ha hV hVa fun n s hs ↦ ?_
  have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
    hH.mul_exp_mul_of_le (hf.min measurable_const).aemeasurable hs.1.le
      fun x ↦ min_le_right (f x) (n : ℝ)
  exact entropy_exp_mul_pi_le_of_rise_le (hf.min measurable_const) hs.1.le hs.2.le ht hb hc
    (hm (hfi.inf (integrable_const _))) (hm hVi) hV
    (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
    (hd.mono fun x hx i ↦ (hx i).mono fun y hy ↦ by grind)

/-- **The lower tail with a nondecreasing function bounding the rises, exponential moments**
(Boucheron, Lugosi and Massart, Theorem 6.27, with `t² / 2` in place of `t²`). -/
theorem integrable_and_mgf_neg_pi_le_of_rise_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    (ht : 0 ≤ t) :
    Integrable (fun x ↦ exp (-t * f x)) (Measure.pi P) ∧
      mgf f (Measure.pi P) (-t) ≤
        exp (-t * ∫ x, f x ∂Measure.pi P + 1 / 2 * t ^ 2 * ∫ x, g (f x) ∂Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) := integrable_neg_iff.1
    ((memLp_and_variance_pi_le_integral_of_sum_lintegral_le (f := -f) hf.neg hgi hg0
      (by simpa only [Pi.neg_apply, neg_sub_neg] using hle)).1.integrable one_le_two)
  refine integrable_and_mgf_neg_le_of_entropy_le_monotone hfi hg hgi (by norm_num) ht
    fun n s hs ↦ ?_
  have hT : Integrable (fun x ↦ -max (f x) (-n)) (Measure.pi P) :=
    (hfi.sup (integrable_const _)).neg
  have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
    hH.mul_exp_mul_of_le hT.aemeasurable hs.1.le fun x ↦
      neg_le.1 (le_max_right (f x) (-(n : ℝ)))
  exact (entropy_exp_pi_le_of_sum_lintegral_le (f := fun x ↦ -max (f x) (-n))
    (hf.max measurable_const).neg hs.1.le (hm hT) (hm hgi) hg0
    (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
    ).trans_eq (by ring)

/-- **The lower tail with a nondecreasing function bounding the rises** (Boucheron, Lugosi and
Massart, Theorem 6.27, with a better constant). Let `g` be nondecreasing, and let the sum of the
mean squared rises of `f` be at most `g (f)`. Then `P (f ≤ E f - r) ≤ exp (-r² / (2 E g (f)))`. The
book has `4` in place of `2`. -/
theorem measureReal_le_integral_sub_le_of_rise_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ≤
      exp (-(r ^ 2 / (2 * ∫ x, g (f x) ∂Measure.pi P))) := by
  have hm := integral_nonneg_of_ae hg0
  have h := measureReal_le_sub_le_of_mgf_neg_le (c := 1 / 2 * ∫ x, g (f x) ∂Measure.pi P)
    (by positivity) hr (by
      simpa only [mul_right_comm _ (_ ^ 2)] using
        integrable_and_mgf_neg_pi_le_of_rise_le_monotone hf hg hgi hg0 hle (by positivity))
  rwa [← mul_assoc, show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h

/-- **The lower tail with a nondecreasing function bounding the drops, exponential moments**
(Boucheron, Lugosi and Massart, Theorem 6.28, for `b = 1`). The book has the constant
`(exp t - 1) / t`, which is larger than the constant `c` here. -/
theorem integrable_and_mgf_neg_pi_le_of_drop_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    (hb : 0 < b) (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f x ≤ f (update x i y) + b)
    (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hc : exp (t * b) * (t * b - 1) + 1 ≤ c * (t * b) ^ 2) :
    Integrable (fun x ↦ exp (-t * f x)) (Measure.pi P) ∧
      mgf f (Measure.pi P) (-t) ≤
        exp (-t * ∫ x, f x ∂Measure.pi P + c * t ^ 2 * ∫ x, g (f x) ∂Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) :=
    (memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf hgi hg0 hle).1.integrable one_le_two
  refine integrable_and_mgf_neg_le_of_entropy_le_monotone hfi hg hgi hc0 ht fun n s hs ↦ ?_
  have hT : Integrable (fun x ↦ max (f x) (-n)) (Measure.pi P) := hfi.sup (integrable_const _)
  have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
    hH.mul_exp_mul_of_le hT.neg.aemeasurable hs.1.le fun x ↦
      neg_le.1 (le_max_right (f x) (-(n : ℝ)))
  exact entropy_exp_mul_pi_le_of_rise_le (f := fun x ↦ -max (f x) (-n))
    (hf.max measurable_const).neg hs.1.le hs.2.le (hs.1.trans hs.2) hb hc (hm hT.neg) (hm hgi) hg0
    (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
    (hd.mono fun x hx i ↦ (hx i).mono fun y hy ↦ by grind)

/-- **The lower tail with a nondecreasing function bounding the drops** (Boucheron, Lugosi and
Massart, Theorem 6.28, for `b = 1`, with a better constant). Let `g` be nondecreasing, let the sum
of the mean squared drops of `f` be at most `g (f)`, and let the drops be at most `b`. Then
`P (f ≤ E f - r) ≤ exp (-r² / (4 E g (f)))` for `r b ≤ 2 E g (f)`. The book has `4 (e - 1)` in place
of `4`. -/
theorem measureReal_le_integral_sub_le_of_drop_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    (hb : 0 < b) (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f x ≤ f (update x i y) + b)
    {r : ℝ} (hr : 0 ≤ r) (hrb : r * b ≤ 2 * ∫ x, g (f x) ∂Measure.pi P) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ≤
      exp (-(r ^ 2 / (4 * ∫ x, g (f x) ∂Measure.pi P))) := by
  have hm := integral_nonneg_of_ae hg0
  refine measureReal_le_sub_le_of_mgf_neg_le hm hr ?_
  have key := integrable_and_mgf_neg_pi_le_of_drop_le_monotone (c := 1) hf hg hgi hg0 hle hb hd
    (t := r / (2 * ∫ x, g (f x) ∂Measure.pi P)) (by positivity) zero_le_one
    (exp_mul_sub_one_add_one_le_of_le one_pos (by norm_num) (by
      rw [div_mul_eq_mul_div]
      exact div_le_one_of_le₀ hrb (by positivity)))
  rwa [one_mul, mul_comm (_ ^ 2)] at key

/-- **The upper tail of a square root** (Boucheron, Lugosi and Massart, Theorem 6.29, with a better
constant). Let `f ≥ 0` and let the sum of the mean squared drops of `f` be at most `W f`, for a
random variable `W ≥ 0`. If `t² / 2 < a` and `E exp (a W) < ∞`, then
`log E exp (t √f) ≤ t E √f + t² / (2 a - t²) log E exp (a W)`. The book has `t² / (a - t²)` for
`t² < a`. -/
theorem integrable_and_cgf_sqrt_pi_le_of_drop_le_mul {W : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hf0 : 0 ≤ᵐ[Measure.pi P] f) (hW : 0 ≤ᵐ[Measure.pi P] W)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (W x * f x))
    (ht : 0 < t) (ha : t ^ 2 < 2 * a) (hWa : Integrable (fun x ↦ exp (a * W x)) (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * √(f x))) (Measure.pi P) ∧
      cgf (fun x ↦ √(f x)) (Measure.pi P) t ≤ t * ∫ x, √(f x) ∂Measure.pi P +
        t ^ 2 / (2 * a - t ^ 2) * cgf W (Measure.pi P) a := by
  -- The drops of `√f` are at most the drops of `f` divided by `√f`.
  have hsq {x y : ∀ i, α i} (hx : 0 ≤ f x) (hy : 0 ≤ f y) :
      max (√(f x) - √(f y)) 0 ^ 2 ≤ (f x)⁻¹ * max (f x - f y) 0 ^ 2 := by
    rcases le_total (f x) (f y) with h | h
    · rw [max_eq_right (sub_nonpos.2 (sqrt_le_sqrt h)), max_eq_right (sub_nonpos.2 h)]
      simp
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, h.trans_eq h0.symm |>.antisymm hy]
      simp
    rw [max_eq_left (sub_nonneg.2 (sqrt_le_sqrt h)), max_eq_left (sub_nonneg.2 h),
      le_inv_mul_iff₀ h0]
    nth_rw 1 [← sq_sqrt h0.le]
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (sub_nonneg.2 (sqrt_le_sqrt h))) ?_ 2
    nlinarith only [sq_sqrt hx, sq_sqrt hy, sqrt_nonneg (f y), sqrt_le_sqrt h]
  have hle' : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (√(f x) - √(f (update x i y))) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (W x) := by
    filter_upwards [hle, hW, hf0, ae_all_iff.2 fun i ↦ TauCeti.ae_ae_pi_update P i hf0]
      with x hx hWx hfx hu
    have h0 : 0 ≤ (f x)⁻¹ := inv_nonneg.2 hfx
    calc ∑ i, ∫⁻ y, ENNReal.ofReal (max (√(f x) - √(f (update x i y))) 0 ^ 2) ∂(P i)
        ≤ ∑ i, ∫⁻ y, ENNReal.ofReal (f x)⁻¹ *
            ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) :=
          Finset.sum_le_sum fun i _ ↦ lintegral_mono_ae ((hu i).mono fun y hy ↦
            (ENNReal.ofReal_le_ofReal (hsq hfx hy)).trans_eq (ENNReal.ofReal_mul h0))
      _ ≤ ENNReal.ofReal (f x)⁻¹ * ENNReal.ofReal (W x * f x) := by
          simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← Finset.mul_sum]
          exact mul_le_mul_right hx _
      _ ≤ ENNReal.ofReal (W x) := by
          rw [← ENNReal.ofReal_mul h0, mul_left_comm]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hWx inv_mul_le_one)
  exact integrable_and_cgf_pi_le_of_drop_le hf.sqrt ht ha hW hle' hWa

end ProbabilityTheory
