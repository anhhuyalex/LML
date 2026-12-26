/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import LeanMachineLearning.ForMathlib.Probability.InfConvolutionInequality
import LeanMachineLearning.ForMathlib.Probability.WassersteinEntropyInequality

/-!
# The quadratic transportation inequality implies a Poincaré inequality

If `W₂(ν, μ)² ≤ κ D(ν ‖ μ)` for all probability measures `ν`, then every Lipschitz `f` satisfies
`Var_μ f ≤ (κ / 2) ∫ g² dμ`, where `g x` is any bound for the descending slope of `f` at `x`. No
linear structure is needed. On a finite-dimensional normed space this gives the Poincaré inequality
with `g = ‖∇f‖`.

The proof applies the inf-convolution inequality `∫ exp (Q (t f)) dμ ≤ exp (t ∫ f dμ)` and expands
it to second order in `t`: near `x` the inf-convolution loses at most `κ t² g(x)² / 4`. Fatou's
lemma is enough for the passage to the limit.

## Main results

* `TauCeti.evariance_le_of_forall_sq_wassersteinEDist_two_le`: the inequality on metric spaces.
* `TauCeti.poincareInequality_of_forall_sq_wassersteinEDist_two_le`: `T₂(C)` implies the Poincaré
  inequality with constant `C`.

## References

* R. van Handel, *Probability in High Dimension*, Problem 4.14.
-/

open InformationTheory MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped ENNReal NNReal Topology

public section

namespace TauCeti

/-- The second order expansion of the exponential along a sequence `u n` of order `t n → 0`. -/
private theorem tendsto_exp_sub_one_sub_div_sq {u t : ℕ → ℝ} {a : ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ n, t n ≠ 0) (hu : Tendsto (fun n ↦ u n / t n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (exp (u n) - 1 - u n) / t n ^ 2) atTop (𝓝 (a ^ 2 / 2)) := by
  have hu0 : Tendsto u atTop (𝓝 0) := by
    simpa only [div_mul_cancel₀ _ (ht0 _), mul_zero] using hu.mul ht
  have hO : (fun n ↦ u n ^ 2) =O[atTop] fun n ↦ t n ^ 2 :=
    (isBigO_of_div_tendsto_nhds (.of_forall fun n h ↦ absurd h (ht0 n)) a hu).pow 2
  have ho := ((Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hu0).trans_isBigO hO
  have hlim := ho.tendsto_div_nhds_zero.add ((hu.pow 2).div_const 2)
  rw [zero_add] at hlim
  refine hlim.congr fun n ↦ ?_
  have := ht0 n
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  field_simp
  push_cast
  ring

section Metric

variable {X : Type*} [PseudoMetricSpace X] {F : X → ℝ} {K κ : ℝ≥0} {x : X} {t : ℝ}

/-- Completing the square: a slope `G` costs the inf-convolution at most `κ t² G² / 4`. -/
private theorem mul_mul_le_sq_div_add (hκ : κ ≠ 0) (t G d : ℝ) :
    t * (G * d) ≤ d ^ 2 / κ + κ * G ^ 2 / 4 * t ^ 2 := by
  have hκ' : (0 : ℝ) < κ := by positivity
  have h : d ^ 2 / κ + κ * G ^ 2 / 4 * t ^ 2 - t * (G * d) = (d - κ * G * t / 2) ^ 2 / κ := by
    field_simp
    ring
  linarith [show 0 ≤ (d - κ * G * t / 2) ^ 2 / κ by positivity]

private theorem mul_sub_le_mul_add_sq_div (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t)
    (x y : X) : t * F x - κ * K ^ 2 / 4 * t ^ 2 ≤ t * F y + dist x y ^ 2 / κ := by
  have h1 : F x - F y ≤ K * dist x y := (le_abs_self _).trans (hF.dist_le_mul x y)
  linarith [mul_le_mul_of_nonneg_left h1 ht, mul_mul_le_sq_div_add hκ t K (dist x y)]

private theorem bddBelow_range_mul_add_sq_div (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t)
    (x : X) : BddBelow (range fun y ↦ t * F y + dist x y ^ 2 / κ) :=
  ⟨_, forall_mem_range.2 (mul_sub_le_mul_add_sq_div hF hκ ht x)⟩

private theorem iInf_mul_add_sq_div_le (hF : LipschitzWith K F) (hκ : κ ≠ 0) (ht : 0 ≤ t)
    (x : X) : ⨅ y, (t * F y + dist x y ^ 2 / κ) ≤ t * F x := by
  simpa using ciInf_le (bddBelow_range_mul_add_sq_div hF hκ ht x) x

/-- For small `t` only the points near `x` matter in the inf-convolution of `t F` at `x`. -/
private theorem eventually_mul_sub_le_iInf (hF : LipschitzWith K F) (hκ : κ ≠ 0) {G : ℝ}
    (hG : ∀ᶠ y in 𝓝 x, F x - F y ≤ G * dist x y) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ n, 0 < t n) :
    ∀ᶠ n in atTop, t n * F x - κ * G ^ 2 / 4 * t n ^ 2 ≤
      ⨅ y, (t n * F y + dist x y ^ 2 / κ) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hG
  have hlim : Tendsto (fun n ↦ κ * K * t n) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (κ * K : ℝ)
  have : Nonempty X := ⟨x⟩
  filter_upwards [hlim.eventually_lt_const hδ] with n hn
  refine le_ciInf fun y ↦ ?_
  rcases lt_or_ge (dist y x) δ with hy | hy
  · linarith [mul_le_mul_of_nonneg_left (hball hy) (ht0 n).le,
      mul_mul_le_sq_div_add hκ (t n) G (dist x y)]
  · have hκ' : (0 : ℝ) < κ := by positivity
    rw [dist_comm] at hy
    have h1 : F x - F y ≤ K * dist x y := (le_abs_self _).trans (hF.dist_le_mul x y)
    have h2 : t n * (K * dist x y) ≤ dist x y ^ 2 / κ := by
      rw [le_div_iff₀ hκ']
      nlinarith [mul_le_mul_of_nonneg_right (hn.le.trans hy) (dist_nonneg (x := x) (y := y))]
    linarith [mul_le_mul_of_nonneg_left h1 (ht0 n).le,
      show 0 ≤ κ * G ^ 2 / 4 * t n ^ 2 by positivity]

/-- The pointwise second order expansion of the exponential of the inf-convolution of `t F`. -/
private theorem ofReal_sq_div_two_add_le_liminf (hF : LipschitzWith K F) (hκ : κ ≠ 0) {G : ℝ}
    (hG : ∀ᶠ y in 𝓝 x, F x - F y ≤ G * dist x y) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht0 : ∀ n, 0 < t n) :
    ENNReal.ofReal (F x ^ 2 / 2) + ENNReal.ofReal (κ * K ^ 2 / 4) ≤
      liminf (fun n ↦ ENNReal.ofReal ((exp (⨅ y, (t n * F y + dist x y ^ 2 / κ)) - 1) / t n ^ 2
        - F x / t n + κ * K ^ 2 / 4)) atTop + ENNReal.ofReal (κ * G ^ 2 / 4) := by
  set Q : ℕ → ℝ := fun n ↦ ⨅ y, (t n * F y + dist x y ^ 2 / κ)
  have hlo (n : ℕ) : t n * F x - κ * K ^ 2 / 4 * t n ^ 2 ≤ Q n :=
    have : Nonempty X := ⟨x⟩
    le_ciInf (mul_sub_le_mul_add_sq_div hF hκ (ht0 n).le x)
  have hu : Tendsto (fun n ↦ Q n / t n) atTop (𝓝 (F x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n ↦ F x - κ * K ^ 2 / 4 * t n)
      (h := fun _ ↦ F x) ?_ tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
    · simpa only [mul_zero, sub_zero] using (ht.const_mul (κ * K ^ 2 / 4 : ℝ)).const_sub (F x)
    · exact (le_div_iff₀ (ht0 n)).2 (by linarith [hlo n])
    · exact (div_le_iff₀ (ht0 n)).2
        (by linarith [iInf_mul_add_sq_div_le hF hκ (ht0 n).le x])
  have hexp := (tendsto_exp_sub_one_sub_div_sq ht (fun n ↦ (ht0 n).ne') hu).add_const
    (κ * K ^ 2 / 4 - κ * G ^ 2 / 4 : ℝ)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans ?_ (add_le_add ((ENNReal.tendsto_ofReal hexp).liminf_eq.symm.trans_le
    (liminf_le_liminf ?_)) le_rfl)
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    linarith
  · filter_upwards [eventually_mul_sub_le_iInf hF hκ hG ht ht0] with n hn
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : F x / t n - Q n / t n ^ 2 ≤ κ * G ^ 2 / 4 := by
      have := ht0 n
      rw [show F x / t n - Q n / t n ^ 2 = (t n * F x - Q n) / t n ^ 2 by field_simp,
        div_le_iff₀ (by positivity)]
      linarith
    rw [sub_div]
    linarith

/-- The pointwise expansion with a bound `G` for the descending slope which is only attained in the
limit. -/
private theorem ofReal_sq_div_two_add_le_liminf_of_forall (hF : LipschitzWith K F) (hκ : κ ≠ 0)
    {G : ℝ} (hG : ∀ ε > 0, ∀ᶠ y in 𝓝 x, F x - F y ≤ (G + ε) * dist x y) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ n, 0 < t n) :
    ENNReal.ofReal (F x ^ 2 / 2) + ENNReal.ofReal (κ * K ^ 2 / 4) ≤
      liminf (fun n ↦ ENNReal.ofReal ((exp (⨅ y, (t n * F y + dist x y ^ 2 / κ)) - 1) / t n ^ 2
        - F x / t n + κ * K ^ 2 / 4)) atTop + ENNReal.ofReal (κ * G ^ 2 / 4) := by
  have hc : Continuous fun ε ↦ ENNReal.ofReal (κ * (G + ε) ^ 2 / 4) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have hε := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_add
    (liminf (fun n ↦ ENNReal.ofReal ((exp (⨅ y, (t n * F y + dist x y ^ 2 / κ)) - 1) / t n ^ 2
      - F x / t n + κ * K ^ 2 / 4)) atTop)
  rw [add_zero] at hε
  exact ge_of_tendsto hε (eventually_mem_nhdsWithin.mono fun ε hε' ↦
    ofReal_sq_div_two_add_le_liminf hF hκ (hG ε hε') ht ht0)

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The expectation of the second order remainder is at most the constant which was added. -/
private theorem lintegral_exp_iInf_sub_one_div_le (hF : LipschitzWith K F) (hκ : κ ≠ 0)
    (hFi : Integrable F μ) (hF0 : ∫ x, F x ∂μ = 0) (ht : 0 < t)
    (h : ∫⁻ x, ENNReal.ofReal (exp (⨅ y, (t * F y + dist x y ^ 2 / κ))) ∂μ ≤ 1)
    (hm : Measurable fun x ↦ ⨅ y, (t * F y + dist x y ^ 2 / κ)) :
    ∫⁻ x, ENNReal.ofReal ((exp (⨅ y, (t * F y + dist x y ^ 2 / κ)) - 1) / t ^ 2
      - F x / t + κ * K ^ 2 / 4) ∂μ ≤ ENNReal.ofReal (κ * K ^ 2 / 4) := by
  have hexp : Integrable (fun x ↦ exp (⨅ y, (t * F y + dist x y ^ 2 / κ))) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hm.exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (exp_pos _).le)).1 (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  have hle : ∫ x, exp (⨅ y, (t * F y + dist x y ^ 2 / κ)) ∂μ ≤ 1 := by
    rwa [← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun x ↦ (exp_pos _).le),
      ENNReal.ofReal_le_one] at h
  have h1 : Integrable (fun x ↦ (exp (⨅ y, (t * F y + dist x y ^ 2 / κ)) - 1) / t ^ 2) μ :=
    (hexp.sub (integrable_const 1)).div_const _
  have h2 : Integrable (fun x ↦ F x / t) μ := hFi.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal
    (by exact (h1.sub h2).add (integrable_const (κ * K ^ 2 / 4 : ℝ)))]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_add (by exact h1.sub h2) (integrable_const _), integral_sub h1 h2]
    rw [integral_div, integral_div, hF0, integral_sub hexp (integrable_const 1)]
    simp only [integral_const, probReal_univ, one_smul, zero_div, sub_zero]
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) (sq_nonneg t)]
  · refine ae_of_all _ fun x ↦ ?_
    have : Nonempty X := ⟨x⟩
    have hlo := le_ciInf (mul_sub_le_mul_add_sq_div hF hκ ht.le x)
    have h3 := add_one_le_exp (⨅ y, (t * F y + dist x y ^ 2 / κ))
    have h4 (e : ℝ) : (e - 1) / t ^ 2 - F x / t + κ * K ^ 2 / 4 =
        (e - 1 - t * F x + κ * K ^ 2 / 4 * t ^ 2) / t ^ 2 := by field_simp
    refine (div_nonneg ?_ (sq_nonneg t)).trans_eq (h4 _).symm
    linarith

variable [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- The inequality for centred functions: Fatou's lemma for the second order expansion. -/
private theorem lintegral_sq_div_two_le (hκ : κ ≠ 0)
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 2 ν μ ^ 2 ≤ κ * klDiv ν μ) (hF : LipschitzWith K F)
    (hFi : Integrable F μ) (hF0 : ∫ x, F x ∂μ = 0) {g : X → ℝ}
    (hg : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ y in 𝓝 x, F x - F y ≤ (g x + ε) * dist x y) :
    ∫⁻ x, ENNReal.ofReal (F x ^ 2 / 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (κ * g x ^ 2 / 4) ∂μ := by
  let t (n : ℕ) : ℝ := 1 / (n + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have hm (n : ℕ) : Measurable fun x ↦ ⨅ y, (t n * F y + dist x y ^ 2 / κ) :=
    (upperSemicontinuous_ciInf (bddBelow_range_mul_add_sq_div hF hκ (ht0 n).le) fun y ↦
      Continuous.upperSemicontinuous (by fun_prop)).measurable
  have hw (n : ℕ) := lintegral_exp_iInf_sub_one_div_le (μ := μ) hF hκ hFi hF0 (ht0 n) (by
    have := lintegral_exp_iInf_le_of_forall_wassersteinEDist_rpow_le (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top hκ (by simpa using h) (hFi.const_mul (t n))
      (by simpa using bddBelow_range_mul_add_sq_div hF hκ (ht0 n).le)
    simpa [integral_const_mul, hF0] using this) (hm n)
  set w : ℕ → X → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal
    ((exp (⨅ y, (t n * F y + dist x y ^ 2 / κ)) - 1) / t n ^ 2 - F x / t n + κ * K ^ 2 / 4)
  have hwm (n : ℕ) : Measurable (w n) := by
    have := hF.continuous.measurable
    have := hm n
    fun_prop
  refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (κ * K ^ 2 / 4))
    ENNReal.ofReal_ne_top ?_
  calc _ = ∫⁻ x, (ENNReal.ofReal (F x ^ 2 / 2) + ENNReal.ofReal (κ * K ^ 2 / 4)) ∂μ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ x, (liminf (fun n ↦ w n x) atTop + ENNReal.ofReal (κ * g x ^ 2 / 4)) ∂μ :=
        lintegral_mono_ae (hg.mono fun x hx ↦
          ofReal_sq_div_two_add_le_liminf_of_forall hF hκ hx ht ht0)
    _ = ∫⁻ x, liminf (fun n ↦ w n x) atTop ∂μ + ∫⁻ x, ENNReal.ofReal (κ * g x ^ 2 / 4) ∂μ :=
        lintegral_add_left (.liminf hwm) _
    _ ≤ _ := by
        rw [add_comm]
        refine add_le_add le_rfl ((lintegral_liminf_le hwm).trans ?_)
        exact (liminf_le_liminf (.of_forall hw)).trans_eq (liminf_const _)

/-- The case `κ ≠ 0` of `TauCeti.evariance_le_of_forall_sq_wassersteinEDist_two_le`. -/
private theorem evariance_le_of_forall_sq_wassersteinEDist_two_le_of_ne_zero (hκ : κ ≠ 0)
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 2 ν μ ^ 2 ≤ κ * klDiv ν μ) {f : X → ℝ} (hf : LipschitzWith K f)
    (hfi : Integrable f μ) {g : X → ℝ}
    (hg : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ y in 𝓝 x, f x - f y ≤ (g x + ε) * dist x y) :
    evariance f μ ≤ κ / 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  have hF : LipschitzWith K fun x ↦ f x - ∫ y, f y ∂μ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_sub_right] using hf.dist_le_mul x y
  have hle := lintegral_sq_div_two_le hκ h hF (hfi.sub (integrable_const _))
    (by simp [integral_sub hfi (integrable_const _)]) (g := g)
    (by simpa only [sub_sub_sub_cancel_right] using hg)
  have h1 (x : X) : ENNReal.ofReal ((f x - ∫ y, f y ∂μ) ^ 2 / 2) =
      2⁻¹ * ENNReal.ofReal ((f x - ∫ y, f y ∂μ) ^ 2) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have hc : ENNReal.ofReal (2⁻¹ * (κ / 2)) = 2⁻¹ * (κ / 2) := by
    simp [ENNReal.ofReal_mul, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_div_of_pos]
  have h2 (x : X) : ENNReal.ofReal (κ * g x ^ 2 / 4) =
      2⁻¹ * (κ / 2) * ENNReal.ofReal (g x ^ 2) := by
    rw [show κ * g x ^ 2 / 4 = 2⁻¹ * (κ / 2) * g x ^ 2 by ring,
      ENNReal.ofReal_mul (by positivity), hc]
  simp only [h1, h2] at hle
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ (by finiteness),
    mul_assoc, ENNReal.mul_le_mul_iff_right (by simp) (by simp)] at hle
  rwa [evariance_eq_lintegral_ofReal]

/-- **The quadratic transportation inequality implies a Poincaré inequality**, on every metric
space. Suppose that `W₂(ν, μ)² ≤ κ D(ν ‖ μ)` for all probability measures `ν`. If `f` is Lipschitz
and, for almost every `x`, the descending slope of `f` at `x` is at most `g x`, then
`Var_μ f ≤ (κ / 2) ∫ g² dμ`. The function `g` need not be measurable. -/
theorem evariance_le_of_forall_sq_wassersteinEDist_two_le [StandardBorelSpace X]
    (h : ∀ ν : Measure X, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 2 ν μ ^ 2 ≤ κ * klDiv ν μ) {f : X → ℝ} (hf : LipschitzWith K f) {g : X → ℝ}
    (hg : ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ y in 𝓝 x, f x - f y ≤ (g x + ε) * dist x y) :
    evariance f μ ≤ κ / 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  have hmom : HasFiniteMoment 1 μ :=
    hasFiniteMoment_of_forall_wassersteinEDist_ne_top le_rfl fun ν hν hfin ↦
      ne_top_of_le_ne_top (fun hW ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
        (top_le_iff.1 (by simpa [hW] using h ν hν hfin)))
        (wassersteinEDist_mono_exponent one_le_two ν μ)
  have hfi : Integrable f μ := hmom.integrable_of_lipschitzWith hf
  rcases eq_or_ne κ 0 with rfl | hκ
  · -- For `κ = 0` use every positive constant, with the global slope bound `K`.
    have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) / 2 *
        ENNReal.ofReal ((K : ℝ) ^ 2)) atTop (𝓝 (((0 : ℝ≥0) : ℝ≥0∞) / 2 *
          ENNReal.ofReal ((K : ℝ) ^ 2))) :=
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.div_const (ENNReal.tendsto_coe.2
        tendsto_one_div_add_atTop_nhds_zero_nat) (Or.inr two_ne_zero))
        (Or.inr ENNReal.ofReal_ne_top)
    refine (ge_of_tendsto' hlim fun n ↦ ?_).trans (by simp)
    have := evariance_le_of_forall_sq_wassersteinEDist_two_le_of_ne_zero (μ := μ)
      (κ := 1 / ((n : ℝ≥0) + 1)) (by positivity)
      (fun ν hν hfin ↦ (h ν hν hfin).trans (by simp)) hf hfi (g := fun _ ↦ K)
      (ae_of_all _ fun x ε hε ↦ .of_forall fun y ↦ ((le_abs_self _).trans
        (hf.dist_le_mul x y)).trans (by gcongr; linarith))
    simpa using this
  · exact evariance_le_of_forall_sq_wassersteinEDist_two_le_of_ne_zero hκ h hf hfi hg

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ≥0}

/-- **`T₂` implies the Poincaré inequality** (van Handel, Problem 4.14(d)): on a finite-dimensional
normed space, if `W₂(ν, μ)² ≤ 2 C D(ν ‖ μ)` for all probability measures `ν`, then
`Var_μ f ≤ C ∫ ‖∇f‖² dμ` for every smooth `f` with `f` and `‖∇f‖` square integrable. -/
theorem poincareInequality_of_forall_sq_wassersteinEDist_two_le [FiniteDimensional ℝ E]
    (h : ∀ ν : Measure E, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ →
      wassersteinEDist 2 ν μ ^ 2 ≤ 2 * (C : ℝ≥0∞) * klDiv ν μ) : μ.PoincareInequality C := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine Measure.poincareInequality_iff_forall_hasCompactSupport.2 fun f hf hc ↦ ?_
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hdc : Continuous fun x ↦ ‖fderiv ℝ f x‖ := (hf.continuous_fderiv (by simp)).norm
  have hi : Integrable (fun x ↦ ‖fderiv ℝ f x‖ ^ 2) μ :=
    (hdc.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm).integrable_sq
  have hle := evariance_le_of_forall_sq_wassersteinEDist_two_le (κ := 2 * C)
    (by simpa using h) hK (g := fun x ↦ ‖fderiv ℝ f x‖) (ae_of_all _ fun x ε hε ↦ by
      have hd := (hf.differentiable (by simp) x).hasFDerivAt.isLittleO.def hε
      filter_upwards [hd] with y hy
      have h1 := (fderiv ℝ f x).le_opNorm (y - x)
      rw [Real.norm_eq_abs] at hy h1
      rw [dist_comm, dist_eq_norm]
      linarith [neg_abs_le (f y - f x - fderiv ℝ f x (y - x)), neg_abs_le (fderiv ℝ f x (y - x))])
  rw [← ofReal_variance (hf.continuous.memLp_of_hasCompactSupport hc),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ sq_nonneg _)] at hle
  have hC : ((2 * C : ℝ≥0) : ℝ≥0∞) / 2 = ENNReal.ofReal C := by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_comm, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top
  rw [hC, ← ENNReal.ofReal_mul C.coe_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle

end Normed

end TauCeti

end
