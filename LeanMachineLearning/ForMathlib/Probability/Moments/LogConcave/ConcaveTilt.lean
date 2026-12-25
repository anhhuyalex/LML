/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.PoincareApproximation
public import Mathlib.Analysis.Convex.Continuous
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.QuadraticTilt

/-!
# Strongly log-concave tilts of Haar measure: variance and moments of Lipschitz functions

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ₀`
(for instance `volume`) and let `g : E → ℝ` be such that `z ↦ g z + κ ‖z‖²` is concave with
`κ > 0`: the measure `μ₀.tilted g`, with density proportional to `exp (g)`, is `2 κ`-strongly
log-concave (a centered Gaussian of variance `w` is the case `g = -‖z‖² / (2 w)`,
`κ = 1 / (2 w)`, and tilting it by `exp U` with `U` concave keeps the hypothesis). For an
`A`-Lipschitz function `f` of the norm of `E`:

* `ConcaveOn.memLp_and_variance_tilted_le`: Brascamp--Lieb/Poincaré, `Var f ≤ A² / (2 κ)`;
  `ConcaveOn.memLp_and_variance_tilted_restrict_le` is the version for the restriction to a convex
  set `C`, where the hypotheses on `g` and `f` are needed on `C` only;
* `ConcaveOn.integral_sub_integral_pow_tilted_le`: Maurey, Talagrand (3.17),
  `∫ (f - ∫ f) ^ (2 k) ≤ 4 (8 k A² / κ) ^ k`;
* `ConcaveOn.integral_exp_sq_sub_integral_tilted_le_four`: Talagrand (3.16),
  `∫ exp (κ (f - ∫ f)² / (8 A²)) ≤ 4`;
* `ConcaveOn.integral_exp_mul_sub_integral_tilted_stdGaussian_le`: the moment generating
  function, `∫ exp (s (f - ∫ f)) ≤ 4 exp (4 A² s²)`;
* `ConcaveOn.log_integral_exp_mul_sub_mem_Icc_tilted_stdGaussian`: its logarithm,
  `0 ≤ log ∫ exp (s f) - s ∫ f ≤ log 4 + 4 A² s²`;
* `ConcaveOn.memLp_and_variance_tilted_stdGaussian_le` and its moment and exponential versions:
  the same for `(stdGaussian E).tilted U` with `U` concave (`κ = 1 / 2`), through
  `ProbabilityTheory.tilted_stdGaussian_eq_tilted_volume`.

No measurability or integrability hypothesis is needed: concavity makes `g` continuous, and if
`exp g` is not integrable then `μ₀.tilted g = 0` and the conclusions are trivial.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal DescendingSlope

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {g : E → ℝ} {κ : ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ₀.IsAddHaarMeasure] in
/-- Either `exp g` is integrable or the tilted measure is zero. -/
private theorem tilted_eq_zero_or_integrable (g : E → ℝ) :
    μ₀.tilted g = 0 ∨ Integrable (fun x => Real.exp (g x)) μ₀ := by
  by_cases h : Integrable (fun x => Real.exp (g x)) μ₀
  · exact Or.inr h
  · exact Or.inl (tilted_of_not_integrable h)

end MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} [μ₀.IsAddHaarMeasure] {g : E → ℝ} {κ : ℝ}

/-- **Poincaré inequality on a convex set**: if `g + κ ‖·‖²` is concave on `C` and `f` is
`A`-Lipschitz on `C`, then `Var f ≤ A² / (2 κ)` for the measure with density proportional to
`exp g` on `C`. -/
theorem ConcaveOn.memLp_and_variance_tilted_restrict_le {C : Set E} (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ C fun z => g z + κ * ‖z‖ ^ 2) {A : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith A f C) :
    MemLp f 2 ((μ₀.restrict C).tilted g) ∧
      Var[f; (μ₀.restrict C).tilted g] ≤ (A : ℝ) ^ 2 / (2 * κ) := by
  by_cases h0 : (μ₀.restrict C).tilted (fun x => -(-g x)) = 0
  · simp only [neg_neg] at h0
    rw [h0]
    exact ⟨by simp [MemLp], by simp only [variance_zero_measure]; positivity⟩
  obtain ⟨hC0, hint⟩ := ne_zero_and_integrableOn_of_tilted_restrict_ne_zero h0
  have hprob := isProbabilityMeasure_tilted_restrict hC0 hint
  obtain ⟨F, hF, hfF⟩ := hf.extend_real
  have heq : f =ᵐ[(μ₀.restrict C).tilted fun x => -(-g x)] F := (ae_mem_of_tilted_restrict
    (H := fun x => -g x) (hconc.1.nullMeasurableSet μ₀)).mono fun x hx => hfF hx
  obtain ⟨hL, hs, hv⟩ := memLp_and_variance_le_integral_limsup_sq_of_lipschitzOnWith_of_midpoint_gap
    (H := fun x => -g x) hconc.1 hint hC0 (fun x hx y hy => hconc.midpoint_gap_le_neg hx hy) hκ
    (hF.lipschitzOnWith (s := C)) (G := (μ₀.restrict C).tilted g) (by simp only [neg_neg])
  simp only [neg_neg] at hprob heq
  refine ⟨hL.ae_eq heq.symm, (variance_congr heq).trans_le (hv.trans ?_)⟩
  have hle := integral_mono hs (integrable_const ((A : ℝ) ^ 2)) fun x =>
    pow_le_pow_left₀ (hF.locallyLipschitz.limsup_max_sub_div_norm_nonneg x)
      (hF.limsup_max_sub_div_norm_le x) 2
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by simpa using hle) (by positivity)

/-- **Brascamp--Lieb (Poincaré) inequality for a strongly log-concave tilt of Haar measure.**
If `g + κ ‖·‖²` is concave on a finite-dimensional inner product space, `κ > 0`, and `f` is
`A`-Lipschitz, then `f` is square integrable for `μ₀.tilted g` and
`Var f ≤ A² / (2 κ)`. (Gaussian of variance `w`: `κ = 1 / (2 w)`, bound `w A²`.) -/
theorem ConcaveOn.memLp_and_variance_tilted_le (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ Set.univ fun z => g z + κ * ‖z‖ ^ 2) {A : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith A f) :
    MemLp f 2 (μ₀.tilted g) ∧ Var[f; μ₀.tilted g] ≤ (A : ℝ) ^ 2 / (2 * κ) := by
  simpa only [Measure.restrict_univ] using
    hconc.memLp_and_variance_tilted_restrict_le (μ₀ := μ₀) hκ hf.lipschitzOnWith

/-- **Maurey's moment inequality for a strongly log-concave tilt of Haar measure** (Talagrand,
Eq. (3.17)). If `g + κ ‖·‖²` is concave, `κ > 0` and `f` is `A`-Lipschitz, then
`∫ (f - ∫ f) ^ (2 k) ≤ 4 (8 k A² / κ) ^ k` for `μ₀.tilted g`, with integrability part of the
conclusion. -/
theorem ConcaveOn.integral_sub_integral_pow_tilted_le (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ Set.univ fun z => g z + κ * ‖z‖ ^ 2) {A : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith A f) (k : ℕ) :
    Integrable (fun x => (f x - ∫ y, f y ∂μ₀.tilted g) ^ (2 * k)) (μ₀.tilted g) ∧
      ∫ x, (f x - ∫ y, f y ∂μ₀.tilted g) ^ (2 * k) ∂μ₀.tilted g ≤
        4 * (8 * k * (A : ℝ) ^ 2 / κ) ^ k := by
  rcases tilted_eq_zero_or_integrable (μ₀ := μ₀) g with h0 | hint
  · rw [h0]
    exact ⟨integrable_zero_measure, by simp only [integral_zero_measure]; positivity⟩
  have hC0 : μ₀ Set.univ ≠ 0 := (IsOpen.measure_pos μ₀ isOpen_univ Set.univ_nonempty).ne'
  have := ConcaveOn.integral_sub_integral_pow_le_of_lipschitz (μ₀ := μ₀) hC0
    (by rwa [integrableOn_univ]) hκ hconc A.val_nonneg (fun x _ y _ => by
      simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul x y) k
  rwa [Measure.restrict_univ] at this

/-- **Gaussian concentration for a strongly log-concave tilt of Haar measure** (Talagrand,
Eq. (3.16)). If `g + κ ‖·‖²` is concave, `κ > 0` and `f` is `A`-Lipschitz with `A > 0`, then
`∫ exp (κ (f - ∫ f)² / (8 A²)) ≤ 4` for `μ₀.tilted g`. -/
theorem ConcaveOn.integral_exp_sq_sub_integral_tilted_le_four (hκ : 0 < κ)
    (hconc : ConcaveOn ℝ Set.univ fun z => g z + κ * ‖z‖ ^ 2) {A : ℝ≥0} (hA : 0 < A)
    {f : E → ℝ} (hf : LipschitzWith A f) :
    Integrable (fun x => Real.exp (κ / (8 * (A : ℝ) ^ 2) * (f x - ∫ y, f y ∂μ₀.tilted g) ^ 2))
        (μ₀.tilted g) ∧
      ∫ x, Real.exp (κ / (8 * (A : ℝ) ^ 2) * (f x - ∫ y, f y ∂μ₀.tilted g) ^ 2)
        ∂μ₀.tilted g ≤ 4 := by
  rcases tilted_eq_zero_or_integrable (μ₀ := μ₀) g with h0 | hint
  · rw [h0]
    exact ⟨integrable_zero_measure, by simp only [integral_zero_measure]; norm_num⟩
  have hC0 : μ₀ Set.univ ≠ 0 := (IsOpen.measure_pos μ₀ isOpen_univ Set.univ_nonempty).ne'
  have hint' : IntegrableOn (fun x => Real.exp (-(-g x))) Set.univ μ₀ := by simpa using hint
  have := integral_exp_sq_sub_integral_le_four (μ₀ := μ₀) (C := Set.univ) (H := fun x => -g x)
    (κ := κ) hconc.1 hC0 hint'
    (fun x _ y _ => hconc.midpoint_gap_le_neg (Set.mem_univ _) (Set.mem_univ _)) hκ
    (A := (A : ℝ)) (by exact_mod_cast hA) (fun x _ y _ => by
      simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul x y)
  simpa [Measure.restrict_univ] using this

variable {U : E → ℝ}

/-- **A standard Gaussian tilted by `exp U` is a quadratic tilt of Lebesgue measure:**
`(stdGaussian E).tilted U = volume.tilted (U - ‖·‖² / 2)`. If `exp U` is not integrable for
the Gaussian, both sides are zero. -/
theorem ProbabilityTheory.tilted_stdGaussian_eq_tilted_volume (U : E → ℝ) :
    (stdGaussian E).tilted U = (volume : Measure E).tilted fun x => U x - ‖x‖ ^ 2 / 2 := by
  rw [stdGaussian_eq_tilted_volume, tilted_tilted integrable_exp_neg_half_sq_norm]
  congr 1
  funext x
  simp only [Pi.add_apply]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem concaveOn_sub_half_sq_norm_add (hU : ConcaveOn ℝ Set.univ U) :
    ConcaveOn ℝ Set.univ fun z : E => (U z - ‖z‖ ^ 2 / 2) + 1 / 2 * ‖z‖ ^ 2 := by
  have : (fun z : E => (U z - ‖z‖ ^ 2 / 2) + 1 / 2 * ‖z‖ ^ 2) = U :=
    funext fun z => by ring
  rwa [this]

/-- **Gaussian Poincaré inequality for a concave tilt of the standard Gaussian.** If `U` is
concave on a finite-dimensional real inner product space and `f` is `A`-Lipschitz, then `f` is
square integrable for `(stdGaussian E).tilted U` and its variance is at most `A²`, the variance
bound for the untilted Gaussian. This is `ConcaveOn.memLp_and_variance_tilted_le` with
`κ = 1 / 2`. -/
theorem ConcaveOn.memLp_and_variance_tilted_stdGaussian_le (hU : ConcaveOn ℝ Set.univ U)
    {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith A f) :
    MemLp f 2 ((stdGaussian E).tilted U) ∧ Var[f; (stdGaussian E).tilted U] ≤ (A : ℝ) ^ 2 := by
  rw [ProbabilityTheory.tilted_stdGaussian_eq_tilted_volume]
  have h := ConcaveOn.memLp_and_variance_tilted_le (μ₀ := (volume : Measure E))
    (g := fun x => U x - ‖x‖ ^ 2 / 2) (κ := 1 / 2) (by norm_num)
    (concaveOn_sub_half_sq_norm_add hU) hf
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp

/-- **Maurey's moment inequality for a concave tilt of the standard Gaussian** (Talagrand
(3.17) with `κ = 1 / 2`): `∫ (f - ∫ f) ^ (2 k) ≤ 4 (16 k A²) ^ k` for `A`-Lipschitz `f`, with
integrability part of the conclusion. -/
theorem ConcaveOn.integral_sub_integral_pow_tilted_stdGaussian_le (hU : ConcaveOn ℝ Set.univ U)
    {A : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith A f) (k : ℕ) :
    Integrable (fun x => (f x - ∫ y, f y ∂(stdGaussian E).tilted U) ^ (2 * k))
        ((stdGaussian E).tilted U) ∧
      ∫ x, (f x - ∫ y, f y ∂(stdGaussian E).tilted U) ^ (2 * k) ∂(stdGaussian E).tilted U ≤
        4 * (16 * k * (A : ℝ) ^ 2) ^ k := by
  rw [ProbabilityTheory.tilted_stdGaussian_eq_tilted_volume]
  have h := ConcaveOn.integral_sub_integral_pow_tilted_le (μ₀ := (volume : Measure E))
    (g := fun x => U x - ‖x‖ ^ 2 / 2) (κ := 1 / 2) (by norm_num)
    (concaveOn_sub_half_sq_norm_add hU) hf k
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 2
  field_simp
  ring

/-- **Gaussian concentration for a concave tilt of the standard Gaussian** (Talagrand (3.16)
with `κ = 1 / 2`): `∫ exp ((f - ∫ f)² / (16 A²)) ≤ 4` for `A`-Lipschitz `f`, `A > 0`. -/
theorem ConcaveOn.integral_exp_sq_sub_integral_tilted_stdGaussian_le_four
    (hU : ConcaveOn ℝ Set.univ U) {A : ℝ≥0} (hA : 0 < A) {f : E → ℝ} (hf : LipschitzWith A f) :
    Integrable (fun x => Real.exp ((f x - ∫ y, f y ∂(stdGaussian E).tilted U) ^ 2 /
        (16 * (A : ℝ) ^ 2))) ((stdGaussian E).tilted U) ∧
      ∫ x, Real.exp ((f x - ∫ y, f y ∂(stdGaussian E).tilted U) ^ 2 / (16 * (A : ℝ) ^ 2))
        ∂(stdGaussian E).tilted U ≤ 4 := by
  rw [ProbabilityTheory.tilted_stdGaussian_eq_tilted_volume]
  have h := ConcaveOn.integral_exp_sq_sub_integral_tilted_le_four (μ₀ := (volume : Measure E))
    (g := fun x => U x - ‖x‖ ^ 2 / 2) (κ := 1 / 2) (by norm_num)
    (concaveOn_sub_half_sq_norm_add hU) hA hf
  have e : (1 / 2 : ℝ) / (8 * (A : ℝ) ^ 2) = 1 / (16 * (A : ℝ) ^ 2) := by
    have : (A : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h
  simpa only [one_div, inv_mul_eq_div] using h

/-- **The moment generating function of a Lipschitz function** under a concave tilt of the
standard Gaussian: `∫ exp (s (f - ∫ f)) ≤ 4 exp (4 A² s²)` for `A`-Lipschitz `f`, `A > 0`, and
every real `s`, with integrability part of the conclusion. -/
theorem ConcaveOn.integral_exp_mul_sub_integral_tilted_stdGaussian_le
    (hU : ConcaveOn ℝ Set.univ U) {A : ℝ≥0} (hA : 0 < A) {f : E → ℝ} (hf : LipschitzWith A f)
    (s : ℝ) :
    Integrable (fun x => Real.exp (s * (f x - ∫ y, f y ∂(stdGaussian E).tilted U)))
        ((stdGaussian E).tilted U) ∧
      ∫ x, Real.exp (s * (f x - ∫ y, f y ∂(stdGaussian E).tilted U)) ∂(stdGaussian E).tilted U
        ≤ 4 * Real.exp (4 * (A : ℝ) ^ 2 * s ^ 2) := by
  obtain ⟨hint, hle⟩ := hU.integral_exp_sq_sub_integral_tilted_stdGaussian_le_four hA hf
  set m := ∫ y, f y ∂(stdGaussian E).tilted U
  have hA0 : (A : ℝ) ≠ 0 := by positivity
  have hpt : ∀ x, Real.exp (s * (f x - m)) ≤
      Real.exp (4 * (A : ℝ) ^ 2 * s ^ 2) * Real.exp ((f x - m) ^ 2 / (16 * (A : ℝ) ^ 2)) := by
    intro x
    rw [← Real.exp_add, Real.exp_le_exp]
    have e : ((f x - m) / (4 * A) - 2 * A * s) ^ 2
        = (f x - m) ^ 2 / (16 * (A : ℝ) ^ 2) - s * (f x - m) + 4 * (A : ℝ) ^ 2 * s ^ 2 := by
      field_simp
      ring
    linarith [sq_nonneg ((f x - m) / (4 * A) - 2 * A * s)]
  have hcont := hf.continuous
  have h : Integrable (fun x => Real.exp (s * (f x - m))) ((stdGaussian E).tilted U) :=
    (hint.const_mul (Real.exp (4 * (A : ℝ) ^ 2 * s ^ 2))).mono'
      (by fun_prop : Continuous fun x => Real.exp (s * (f x - m))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hpt x)
  refine ⟨h, (integral_mono h (hint.const_mul _) hpt).trans ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **The logarithm of the exponential moment of a Lipschitz function** under a concave tilt of the
standard Gaussian: `log ∫ exp (s f)` is between `s ∫ f` and `s ∫ f + log 4 + 4 A² s²`, for
`A`-Lipschitz `f`, `A > 0`, and every real `s`. -/
theorem ConcaveOn.log_integral_exp_mul_sub_mem_Icc_tilted_stdGaussian
    (hU : ConcaveOn ℝ Set.univ U) {A : ℝ≥0} (hA : 0 < A) {f : E → ℝ} (hf : LipschitzWith A f)
    (s : ℝ) :
    Real.log (∫ x, Real.exp (s * f x) ∂(stdGaussian E).tilted U) -
        s * ∫ x, f x ∂(stdGaussian E).tilted U ∈
      Set.Icc 0 (Real.log 4 + 4 * (A : ℝ) ^ 2 * s ^ 2) := by
  have hfi := (hU.memLp_and_variance_tilted_stdGaussian_le hf).1.integrable one_le_two
  obtain ⟨hi, hle⟩ := hU.integral_exp_mul_sub_integral_tilted_stdGaussian_le hA hf s
  rcases eq_zero_or_isProbabilityMeasure ((stdGaussian E).tilted U) with h0 | h0
  · simp only [h0, integral_zero_measure, Real.log_zero, mul_zero, sub_zero]
    exact ⟨le_rfl, by positivity⟩
  set a := ∫ x, f x ∂(stdGaussian E).tilted U
  have hexp : ∀ x, Real.exp (s * f x) = Real.exp (s * a) * Real.exp (s * (f x - a)) := fun x => by
    rw [← Real.exp_add]
    ring_nf
  have hJ : 0 < ∫ x, Real.exp (s * (f x - a)) ∂(stdGaussian E).tilted U := integral_exp_pos hi
  constructor
  · rw [← integral_const_mul, sub_nonneg]
    exact integral_le_log_integral_exp (hfi.const_mul s)
      ((hi.const_mul (Real.exp (s * a))).congr (.of_forall fun x => (hexp x).symm))
  · simp only [hexp]
    rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp,
      add_sub_cancel_left, ← Real.log_exp (4 * (A : ℝ) ^ 2 * s ^ 2),
      ← Real.log_mul four_ne_zero (Real.exp_pos _).ne']
    exact Real.log_le_log hJ hle
