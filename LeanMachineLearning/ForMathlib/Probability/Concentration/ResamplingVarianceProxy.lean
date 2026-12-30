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
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EntropyMethod.ExponentialEfronStein
import TauCeti.Probability.Concentration.EntropyMethod.Herbst
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev

/-!
# Exponential inequalities with a random variance proxy

Let `f` be a function of independent coordinates. The drop of `f` at `x` in the coordinate `i` is
`(f x - f (update x i y))₊`, where `y` is an independent copy of `x i`, and the rise is
`(f (update x i y) - f x)₊`. Let `V⁺` and `V⁻` be the sums over `i` of the mean squares of the drops
and of the rises, given `x`. By the Efron-Stein inequality `Var f ≤ E V⁺` and `Var f ≤ E V⁻`. This
file contains exponential inequalities under a bound for `V⁺` or `V⁻` by a random variable.

`TauCeti.log_mgf_le_of_efronStein_of_le` bounds the upper tail by an exponential moment of `V⁺`. The
upper tail with `V⁻` and the lower tail with `V⁺` need in addition a bound for the single rises or
drops, since `exp` at a shifted point is compared with `exp` at the point itself.

In all results the integrability of `f` is a conclusion and not an assumption: a bound for `V⁺` or
`V⁻` by an integrable function makes `f` square integrable.

## Main results

* `ProbabilityTheory.entropy_exp_pi_le_of_resampling`: a bound for the entropy of `exp (s f)` for
  every real `s`.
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

/-- By convexity, a bound `exp u - 1 ≤ c u` holds also for all smaller nonnegative arguments. -/
private theorem exp_sub_one_le_mul_of_le {u w c : ℝ} (hu : 0 < u) (hc : exp u - 1 ≤ c * u)
    (hw : 0 ≤ w) (hwu : w ≤ u) : exp w - 1 ≤ c * w := by
  have h := convexOn_exp.2 (mem_univ 0) (mem_univ u) (sub_nonneg.2 ((div_le_one hu).2 hwu))
    (div_nonneg hw hu.le) (sub_add_cancel 1 (w / u))
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, div_mul_cancel₀ _ hu.ne'] at h
  calc exp w - 1 ≤ w / u * (exp u - 1) := by linarith
    _ ≤ w / u * (c * u) := mul_le_mul_of_nonneg_left hc (div_nonneg hw hu.le)
    _ = c * w := by field_simp

/-- A function that is bounded above has bounded exponentials. -/
private theorem integrable_mul_exp_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {H Y : Ω → ℝ} (hH : Integrable H μ) (hY : AEMeasurable Y μ) {M s : ℝ} (hs : 0 ≤ s)
    (h : ∀ ω, Y ω ≤ M) : Integrable (fun ω ↦ H ω * exp (s * Y ω)) μ := by
  refine hH.mul_bdd (c := exp (s * M)) (hY.const_mul s).exp.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (h ω) hs)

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
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hT (n : ℕ) : Integrable (fun ω ↦ -max (X ω) (-n)) μ :=
    (hX.sup (integrable_const _)).neg
  have he (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : Integrable (fun ω ↦ exp (s * -max (X ω) (-n))) μ :=
    integrable_exp_mul_of_le s n hs (hT n).aemeasurable
      (ae_of_all _ fun ω ↦ neg_le.1 (le_max_right _ _))
  refine integrable_and_integral_exp_le_of_ae_tendsto (l := atTop)
    (Y := fun (n : ℕ) ω ↦ t * -max (X ω) (-n)) (fun n ↦ he n t ht.le) (ae_of_all _ fun ω ↦ ?_)
    fun n ↦ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈-X ω⌉₊] with n hn
    rw [max_eq_left (neg_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))), mul_neg, neg_mul]
  have key := TauCeti.cgf_le_of_entropy_le (v := 2 * (c * ∫ ω, g (X ω) ∂μ)) (hT n) ht
    (he n t ht.le) fun s hs ↦ ?_
  · rw [← mgf, ← exp_cgf (he n t ht.le)]
    refine exp_le_exp.2 (key.trans (add_le_add ?_ (le_of_eq (by ring))))
    rw [integral_neg, mul_neg, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (integral_mono hX (hX.sup (integrable_const _)) fun ω ↦ le_max_left _ _) ht.le)
  · have hassoc := integral_comp_mul_integral_comp_le (μ := μ) (X := X) (f := g)
      (g := fun x ↦ -exp (s * -max x (-n))) hg
      (fun x y hxy ↦ neg_le_neg (exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (neg_le_neg (max_le_max_right _ hxy)) hs.1.le))) hgi (he n s hs.1.le).neg
      ((integrable_mul_exp_of_le hgi (hT n).aemeasurable hs.1.le fun ω ↦
        neg_le.1 (le_max_right _ (-(n : ℝ)))).neg.congr (ae_of_all _ fun ω ↦ (mul_neg _ _).symm))
    simp only [mul_neg (g _), integral_neg, mul_neg (∫ ω, g (X ω) ∂μ), neg_le_neg_iff] at hassoc
    refine (h n s hs).trans ((mul_le_mul_of_nonneg_left hassoc (by positivity)).trans_eq ?_)
    rw [mgf]
    ring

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

/-- **The entropy under a bound for the mean squared drops.** Let `d = (f x - f (update x i y))₊` be
the drops of `f`, let `V` bound the sum of their mean squares, and let
`-(s d) (exp (-(s d)) - 1) ≤ c d²`. Then `Ent (exp (s f)) ≤ c E[V exp (s f)]`. For `s ≥ 0` the
constant `c = s²` satisfies the assumption, and this is `TauCeti.entropy_exp_le_of_resampling`. For
`s < 0` the constant depends on a bound for the drops. -/
theorem entropy_exp_pi_le_of_resampling (hf : Measurable f) {s : ℝ} (hc : 0 ≤ c)
    (hfe : Integrable (fun x ↦ f x * exp (s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * exp (s * f x)) (Measure.pi P))
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, -(s * max (f x - f (update x i y)) 0) *
      (exp (-(s * max (f x - f (update x i y)) 0)) - 1) ≤ c * max (f x - f (update x i y)) 0 ^ 2) :
    (Measure.pi P).entropy (fun x ↦ exp (s * f x)) ≤
      c * ∫ x, V x * exp (s * f x) ∂Measure.pi P := by
  have hn : 0 ≤ᵐ[Measure.pi P] fun x ↦ c * (V x * exp (s * f x)) :=
    hV.mono fun x hx ↦ mul_nonneg hc (mul_nonneg hx (exp_pos _).le)
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn),
    ofReal_integral_eq_lintegral_ofReal (hVe.const_mul _) hn]
  refine (TauCeti.entropy_exp_le_sum_lintegral_tau hf hfe).trans ?_
  have hu (i : ι) : Measurable fun q : (∀ j, α j) × α i ↦ f (update q.1 i q.2) :=
    hf.comp measurable_update'
  rw [← lintegral_finsetSum _ fun i _ ↦ by
    refine Measurable.lintegral_prod_right ?_
    simp only [uncurry_def]
    have := hu i
    fun_prop]
  refine lintegral_mono_ae ?_
  filter_upwards [hle, hd] with x hx hdx
  rw [mul_comm (V x), mul_left_comm, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right hx _) _)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((hdx i).mono fun y hy ↦ ?_)
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy (exp_pos _).le)

/-- The entropy at the rate `-s`, for `0 ≤ s ≤ t`, if the drops are at most `b`. -/
private theorem entropy_exp_neg_pi_le_of_drop_le (hf : Measurable f) {s : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : 0 < t) (hb : 0 < b) (hc : exp (t * b) - 1 ≤ c * (t * b)) (hc0 : 0 ≤ c)
    (hfe : Integrable (fun x ↦ f x * exp (-s * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * exp (-s * f x)) (Measure.pi P))
    (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f x ≤ f (update x i y) + b) :
    (Measure.pi P).entropy (fun x ↦ exp (-s * f x)) ≤
      c * s ^ 2 * ∫ x, V x * exp (-s * f x) ∂Measure.pi P := by
  refine entropy_exp_pi_le_of_resampling hf (by positivity) hfe hVe hV hle
    (hd.mono fun x hx i ↦ (hx i).mono fun y hy ↦ ?_)
  have h0 : 0 ≤ max (f x - f (update x i y)) 0 := le_max_right _ _
  have h1 : max (f x - f (update x i y)) 0 ≤ b := max_le (by linarith) hb.le
  have h2 := exp_sub_one_le_mul_of_le (mul_pos ht hb) hc (mul_nonneg hs h0)
    (mul_le_mul hst h1 h0 ht.le)
  simp only [neg_mul, neg_neg]
  exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg hs h0)).trans_eq (by ring)

/-- `exp u - 1 ≤ c u` for some `u > 0` implies `c ≥ 1`. -/
private theorem one_le_of_exp_sub_one_le {u : ℝ} (hu : 0 < u) (hc : exp u - 1 ≤ c * u) : 1 ≤ c :=
  le_of_mul_le_mul_right (by linarith [add_one_le_exp u]) hu

/-- **The upper tail with an exponential moment of the rises** (Boucheron, Lugosi and Massart,
Theorem 6.16, for `b = 1`). Let the rises of `f` be at most `b`, let `V` bound the sum of their mean
squares, and let `exp (t b) - 1 ≤ c t b`. If `c t² < a` and `E exp (a V) < ∞`, then
`log E exp (t f) ≤ t E f + c t² / (a - c t²) log E exp (a V)`. -/
theorem integrable_and_cgf_pi_le_of_rise_le (hf : Measurable f) (ht : 0 < t) (hb : 0 < b)
    (hc : exp (t * b) - 1 ≤ c * (t * b)) (ha : c * t ^ 2 < a) (hV : 0 ≤ᵐ[Measure.pi P] V)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (V x))
    (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f (update x i y) ≤ f x + b)
    (hVa : Integrable (fun x ↦ exp (a * V x)) (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) ∧
      cgf f (Measure.pi P) t ≤ t * ∫ x, f x ∂Measure.pi P +
        c * t ^ 2 / (a - c * t ^ 2) * cgf V (Measure.pi P) a := by
  have hc0 : 0 < c := one_pos.trans_le (one_le_of_exp_sub_one_le (mul_pos ht hb) hc)
  have ha0 : 0 < a := (by positivity : 0 < c * t ^ 2).trans ha
  have hVi := integrable_of_integrable_exp_mul
    (aemeasurable_of_aemeasurable_exp_mul ha0.ne' hVa.aemeasurable) hV ha0 hVa
  have hfi : Integrable f (Measure.pi P) := integrable_neg_iff.1
    ((memLp_and_variance_pi_le_integral_of_sum_lintegral_le (f := -f) hf.neg hVi hV
      (by simpa only [Pi.neg_apply, neg_sub_neg] using hle)).1.integrable one_le_two)
  have hF (n : ℕ) : Integrable (fun x ↦ min (f x) n) (Measure.pi P) := hfi.inf (integrable_const _)
  have he (n : ℕ) (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun x ↦ exp (s * min (f x) n)) (Measure.pi P) :=
    integrable_exp_mul_of_le s n hs (hF n).aemeasurable (ae_of_all _ fun x ↦ min_le_right _ _)
  have hlim := integrable_and_integral_exp_le_of_ae_tendsto (l := atTop) (X := fun x ↦ t * f x)
    (B := exp (t * ∫ x, f x ∂Measure.pi P + c * t ^ 2 / (a - c * t ^ 2) * cgf V (Measure.pi P) a))
    (Y := fun (n : ℕ) x ↦ t * min (f x) n) (fun n ↦ he n t ht.le) (ae_of_all _ fun x ↦ ?_)
    fun n ↦ ?_
  · refine ⟨hlim.1, ?_⟩
    rw [cgf, ← log_exp (_ + _)]
    exact log_le_log (mgf_pos hlim.1) hlim.2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈f x⌉₊] with n hn
    rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]
  have hac : c * (a / c) = a := mul_div_cancel₀ a hc0.ne'
  have hVc : (fun x ↦ exp (a / c * (c * V x))) = fun x ↦ exp (a * V x) := by
    simp only [← mul_assoc, div_mul_cancel₀ a hc0.ne']
  have key := cgf_le_of_entropy_le_integral_mul (V := fun x ↦ c * V x) (a := a / c) (hF n) ht
    (he n t ht.le) ((lt_div_iff₀' hc0).2 ha) (hV.mono fun x hx ↦ mul_nonneg hc0.le hx)
    (by rwa [hVc]) fun s hs ↦ ?_
  · have h1 : cgf (fun x ↦ c * V x) (Measure.pi P) (a / c) = cgf V (Measure.pi P) a := by
      simp only [cgf, mgf, hVc]
    have h2 : t ^ 2 / (a / c - t ^ 2) = c * t ^ 2 / (a - c * t ^ 2) := by
      rw [← mul_div_mul_left _ _ hc0.ne', mul_sub, hac]
    rw [← mgf, ← exp_cgf (he n t ht.le)]
    rw [h1, h2] at key
    exact exp_le_exp.2 (key.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (integral_mono (hF n) hfi fun x ↦ min_le_left _ _) ht.le) _))
  · have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
      integrable_mul_exp_of_le hH (hF n).aemeasurable hs.1.le fun x ↦ min_le_right _ _
    have h3 := entropy_exp_neg_pi_le_of_drop_le (f := fun x ↦ -min (f x) n) (V := V)
      (hf.min measurable_const).neg hs.1.le hs.2.le ht hb hc hc0.le
      (by simpa only [neg_mul_neg, Pi.neg_apply] using hm (hF n).neg)
      (by simpa only [neg_mul_neg] using hm hVi) hV
      (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
      (hd.mono fun x hx i ↦ (hx i).mono fun y hy ↦ by grind)
    simp only [neg_mul_neg] at h3
    refine h3.trans_eq ?_
    simp only [mul_assoc c, integral_const_mul]
    ring

/-- **The lower tail with a nondecreasing function bounding the rises, exponential moments**
(Boucheron, Lugosi and Massart, Theorem 6.27). -/
theorem integrable_and_mgf_neg_pi_le_of_rise_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    (ht : 0 ≤ t) :
    Integrable (fun x ↦ exp (-t * f x)) (Measure.pi P) ∧
      mgf f (Measure.pi P) (-t) ≤
        exp (-t * ∫ x, f x ∂Measure.pi P + t ^ 2 * ∫ x, g (f x) ∂Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) := integrable_neg_iff.1
    ((memLp_and_variance_pi_le_integral_of_sum_lintegral_le (f := -f) hf.neg hgi hg0
      (by simpa only [Pi.neg_apply, neg_sub_neg] using hle)).1.integrable one_le_two)
  have key := integrable_and_mgf_neg_le_of_entropy_le_monotone hfi hg hgi zero_le_one ht
    fun n s hs ↦ ?_
  · simpa only [one_mul] using key
  have hT : Integrable (fun x ↦ -max (f x) (-n)) (Measure.pi P) :=
    (hfi.sup (integrable_const _)).neg
  have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
    integrable_mul_exp_of_le hH hT.aemeasurable hs.1.le fun x ↦
      neg_le.1 (le_max_right (f x) (-(n : ℝ)))
  rw [one_mul]
  exact TauCeti.entropy_exp_le_of_resampling (f := fun x ↦ -max (f x) (-n))
    (hf.max measurable_const).neg hs.1.le (hm hT) hg0
    (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
    (hm hgi)

/-- **The lower tail with a nondecreasing function bounding the rises** (Boucheron, Lugosi and
Massart, Theorem 6.27). Let `g` be nondecreasing, and let the sum of the mean squared rises of `f`
be at most `g (f)`. Then `P (f ≤ E f - r) ≤ exp (-r² / (4 E g (f)))`. -/
theorem measureReal_le_integral_sub_le_of_rise_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f (update x i y) - f x) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    {r : ℝ} (hr : 0 ≤ r) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ≤
      exp (-(r ^ 2 / (4 * ∫ x, g (f x) ∂Measure.pi P))) := by
  have hm := integral_nonneg_of_ae hg0
  refine measureReal_le_sub_le_of_mgf_neg_le hm hr ?_
  simpa only [mul_comm (_ ^ 2)] using integrable_and_mgf_neg_pi_le_of_rise_le_monotone hf hg hgi hg0
    hle (t := r / (2 * ∫ x, g (f x) ∂Measure.pi P)) (by positivity)

/-- **The lower tail with a nondecreasing function bounding the drops, exponential moments**
(Boucheron, Lugosi and Massart, Theorem 6.28, for `b = 1` and `c = (exp K - 1) / K`, `t ≤ K`). -/
theorem integrable_and_mgf_neg_pi_le_of_drop_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    (hb : 0 < b) (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f x ≤ f (update x i y) + b)
    (ht : 0 ≤ t) (hc0 : 0 ≤ c) (hc : exp (t * b) - 1 ≤ c * (t * b)) :
    Integrable (fun x ↦ exp (-t * f x)) (Measure.pi P) ∧
      mgf f (Measure.pi P) (-t) ≤
        exp (-t * ∫ x, f x ∂Measure.pi P + c * t ^ 2 * ∫ x, g (f x) ∂Measure.pi P) := by
  have hfi : Integrable f (Measure.pi P) :=
    (memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf hgi hg0 hle).1.integrable one_le_two
  refine integrable_and_mgf_neg_le_of_entropy_le_monotone hfi hg hgi hc0 ht fun n s hs ↦ ?_
  have hT : Integrable (fun x ↦ max (f x) (-n)) (Measure.pi P) := hfi.sup (integrable_const _)
  have hneg (x : ∀ i, α i) : s * -max (f x) (-n) = -s * max (f x) (-n) := by ring
  have hm {H : (∀ i, α i) → ℝ} (hH : Integrable H (Measure.pi P)) :=
    integrable_mul_exp_of_le hH hT.neg.aemeasurable hs.1.le fun x ↦
      neg_le.1 (le_max_right (f x) (-(n : ℝ)))
  simp only [Pi.neg_apply, hneg] at hm ⊢
  exact entropy_exp_neg_pi_le_of_drop_le (f := fun x ↦ max (f x) (-n)) (hf.max measurable_const)
    hs.1.le hs.2.le (hs.1.trans hs.2) hb hc hc0 (hm hT) (hm hgi) hg0
    (hle.mono fun x hx ↦ (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) (by grind) 2)).trans hx)
    (hd.mono fun x hx i ↦ (hx i).mono fun y hy ↦ by grind)

/-- **The lower tail with a nondecreasing function bounding the drops** (Boucheron, Lugosi and
Massart, Theorem 6.28, for `b = 1`). Let `g` be nondecreasing, let the sum of the mean squared drops
of `f` be at most `g (f)`, and let the drops be at most `b`. Then
`P (f ≤ E f - r) ≤ exp (-r² / (4 (e - 1) E g (f)))` for `r b ≤ 2 (e - 1) E g (f)`. -/
theorem measureReal_le_integral_sub_le_of_drop_le_monotone (hf : Measurable f) (hg : Monotone g)
    (hgi : Integrable (fun x ↦ g (f x)) (Measure.pi P)) (hg0 : ∀ᵐ x ∂Measure.pi P, 0 ≤ g (f x))
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (g (f x)))
    (hb : 0 < b) (hd : ∀ᵐ x ∂Measure.pi P, ∀ i, ∀ᵐ y ∂P i, f x ≤ f (update x i y) + b)
    {r : ℝ} (hr : 0 ≤ r) (hrb : r * b ≤ 2 * (exp 1 - 1) * ∫ x, g (f x) ∂Measure.pi P) :
    (Measure.pi P).real {x | f x ≤ ∫ y, f y ∂Measure.pi P - r} ≤
      exp (-(r ^ 2 / (4 * ((exp 1 - 1) * ∫ x, g (f x) ∂Measure.pi P)))) := by
  have hm := integral_nonneg_of_ae hg0
  have hE : 0 ≤ exp 1 - 1 := sub_nonneg.2 (one_le_exp zero_le_one)
  refine measureReal_le_sub_le_of_mgf_neg_le (mul_nonneg hE hm) hr ?_
  have hc : exp (r / (2 * ((exp 1 - 1) * ∫ x, g (f x) ∂Measure.pi P)) * b) - 1 ≤
      (exp 1 - 1) * (r / (2 * ((exp 1 - 1) * ∫ x, g (f x) ∂Measure.pi P)) * b) := by
    refine exp_sub_one_le_mul_of_le one_pos (mul_one _).ge (by positivity) ?_
    rw [div_mul_eq_mul_div]
    exact div_le_one_of_le₀ (hrb.trans_eq (mul_assoc _ _ _)) (by positivity)
  have key := integrable_and_mgf_neg_pi_le_of_drop_le_monotone hf hg hgi hg0 hle hb hd
    (by positivity) hE hc
  rwa [mul_right_comm] at key

/-- **The upper tail of a square root** (Boucheron, Lugosi and Massart, Theorem 6.29). Let `f ≥ 0`
and let the sum of the mean squared drops of `f` be at most `W f`, for a random variable `W ≥ 0`. If
`t² < a` and `E exp (a W) < ∞`, then
`log E exp (t √f) ≤ t E √f + t² / (a - t²) log E exp (a W)`. -/
theorem integrable_and_cgf_sqrt_pi_le_of_drop_le_mul {W : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hf0 : 0 ≤ᵐ[Measure.pi P] f) (hW : 0 ≤ᵐ[Measure.pi P] W)
    (hle : ∀ᵐ x ∂Measure.pi P, ∑ i, ∫⁻ y,
      ENNReal.ofReal (max (f x - f (update x i y)) 0 ^ 2) ∂(P i) ≤ ENNReal.ofReal (W x * f x))
    (ht : 0 < t) (ha : t ^ 2 < a) (hWa : Integrable (fun x ↦ exp (a * W x)) (Measure.pi P)) :
    Integrable (fun x ↦ exp (t * √(f x))) (Measure.pi P) ∧
      cgf (fun x ↦ √(f x)) (Measure.pi P) t ≤ t * ∫ x, √(f x) ∂Measure.pi P +
        t ^ 2 / (a - t ^ 2) * cgf W (Measure.pi P) a := by
  have ha0 : 0 < a := (sq_nonneg t).trans_lt ha
  have hWi := integrable_of_integrable_exp_mul
    (aemeasurable_of_aemeasurable_exp_mul ha0.ne' hWa.aemeasurable) hW ha0 hWa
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
      le_inv_mul_iff₀ h0, ← sq_sqrt h0.le, ← mul_pow, sqrt_sq (sqrt_nonneg _)]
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
  have hi := (memLp_and_variance_pi_le_integral_of_sum_lintegral_le hf.sqrt hWi hW
    hle').1.integrable one_le_two
  obtain ⟨h1, h2⟩ := TauCeti.log_mgf_le_of_efronStein_of_le hf.sqrt hi ht ha hW hle' hWa
  refine ⟨h1, ?_⟩
  rw [mgf_sub_const, log_mul (exp_pos _).ne' (mgf_pos h1).ne', log_exp] at h2
  rw [cgf, cgf]
  linarith

end ProbabilityTheory
