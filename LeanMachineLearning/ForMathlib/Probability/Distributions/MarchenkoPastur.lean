/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform
public import LeanMachineLearning.ForMathlib.Analysis.Normed.ReciprocalIteration
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesInversion
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Semicircle
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Explicit transforms of the Marchenko–Pastur law

The law is Tau Ceti's `TauCeti.Probability.marchenkoPastur α`, for a ratio `α : ℝ≥0`. For `α > 0`
it is

`max (0, 1 - 1/α) δ₀ + √((λ₊ - x) (x - λ₋)) / (2 π α x) dx`, `λ_± = (1 ± √α)²`

(`TauCeti.Probability.marchenkoPastur_eq_withDensity`), the limit spectrum of `X Xᵀ / N` for an
`M × N` matrix `X` with `M / N → α` (Krzakala–Zdeborová, Exercise 3.1). Tau Ceti proves that its
Stieltjes transform `S` solves `α z S² + (z + α - 1) S + 1 = 0`. This file adds the solution of
this equation in closed form, and its consequences.

* `resolventTransform_marchenkoPastur`: the **Stieltjes transform** at `z ≠ 0` is
  `(p / √α - 1) / z`, where `p² + w p + 1 = 0`, `‖p‖ < 1` and `w = (z - 1 - α) / √α`.
* `resolventTransform_marchenkoPastur_of_neg`: at real `λ < 0`,
  `S (λ) = (1 - α - λ - √((λ - α - 1)² - 4 α)) / (2 α λ)`.
* `tendsto_inv_pi_mul_im_resolventTransform_marchenkoPastur`: **from Stieltjes to the spectrum**,
  `π⁻¹ Im S (x + i ε)` tends to the density at every `x ≠ 0`. Tau Ceti's
  `tendsto_pi_inv_mul_im_resolventTransform_marchenkoPastur_of_mem_Icc` treats the points `x > 0`
  of the closed bulk; here `x` may also lie outside the bulk.
* `norm_sub_le_mul_norm_add_inv_marchenkoPastur`: stability of the equation in the form
  `S = -1 / (α z S + z + α - 1)`, with an explicit constant.
* `hasDerivAt_integral_log_add_of_mem_Icc`, `tendsto_integral_log_add_sub_log_of_mem_Icc`: the
  derivative of the logarithmic potential `u ↦ ∫ log (x + u)` of any law on `[0, Λ]`, and its
  behaviour at infinity.
* `integral_log_add_marchenkoPastur`: the logarithmic potential of the Marchenko–Pastur law.
-/

@[expose] public section

open TauCeti.Probability
open MeasureTheory Set Complex Filter Topology
open scoped Real ENNReal NNReal

namespace ProbabilityTheory

variable {α : ℝ≥0}

/-- The density of the continuous part is nonnegative: it vanishes off `[λ₋, λ₊] ⊆ [0, ∞)`. -/
private theorem density_nonneg (α : ℝ≥0) (x : ℝ) :
    0 ≤ √(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x) := by
  rcases le_or_gt 0 x with hx | hx
  · positivity
  have h : ((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by nlinarith [sq_nonneg (1 + √α)])
      (by nlinarith [sq_nonneg (1 - √α)])
  rw [Real.sqrt_eq_zero_of_nonpos h, zero_div]

/-- **The Stieltjes transform of the Marchenko–Pastur law** (Krzakala–Zdeborová, Exercise 3.1):
`S (z) = (p / √α - 1) / z`, where `p` is the root of `p² + w p + 1 = 0` in the unit disc and
`w = (z - 1 - α) / √α`. -/
theorem resolventTransform_marchenkoPastur (hα : 0 < α) {z p : ℂ} (hz : z ≠ 0)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) (hp1 : ‖p‖ < 1) :
    resolventTransform (marchenkoPastur α) z = (p / (√α : ℝ) - 1) / z := by
  have ha : 0 < √(α : ℝ) := Real.sqrt_pos.2 hα
  have hsq : √(α : ℝ) ^ 2 = α := Real.sq_sqrt α.coe_nonneg
  have hp' : p ^ 2 + (z - (1 + α : ℝ)) / (√α : ℝ) * p + 1 = 0 := by
    rw [← hp]
    push_cast
    ring
  -- `z` lies outside the support, since `‖p‖ = 1` on the bulk
  have hzs : z ∉ ((↑) : ℝ → ℂ) '' (marchenkoPastur α).support := by
    rintro ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h => hz (by simp [h])
    have hxI : x ∈ Icc ((1 - √(α : ℝ)) ^ 2) ((1 + √(α : ℝ)) ^ 2) := by
      rw [support_marchenkoPastur] at hx
      split_ifs at hx
      · exact hx
      · exact hx.resolve_left hx0
    have ht : |(x - 1 - α) / √(α : ℝ)| ≤ 2 := by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
      constructor <;> nlinarith [hxI.1, hxI.2]
    refine ofReal_sub_ne_zero_of_norm_lt_one hp hp1 ht ?_
    push_cast
    exact sub_self _
  rw [eq_div_iff hz, ← resolventTransform_semicircleReal hα hp' hp1,
    resolventTransform_semicircleReal_one_add_eq hzs]
  ring

/-- **The Stieltjes transform of the Marchenko–Pastur law to the left of the spectrum**, in the
form of Krzakala–Zdeborová, Exercise 3.1. -/
theorem resolventTransform_marchenkoPastur_of_neg (hα : 0 < α) {lam : ℝ} (hlam : lam < 0) :
    resolventTransform (marchenkoPastur α) (lam : ℂ) =
      (((1 - α - lam - √((lam - α - 1) ^ 2 - 4 * α)) / (2 * α * lam) : ℝ) : ℂ) := by
  have hs : 0 < √(α : ℝ) := Real.sqrt_pos.2 hα
  have hsq : √(α : ℝ) ^ 2 = α := Real.sq_sqrt α.coe_nonneg
  -- the discriminant is `(A - lam) (B - lam)` with `A = (1 - √α)²` and `B = (1 + √α)²`
  have hD : (lam - α - 1) ^ 2 - 4 * α =
      ((1 - √(α : ℝ)) ^ 2 - lam) * ((1 + √(α : ℝ)) ^ 2 - lam) := by
    linear_combination (2 * lam + 2 - √(α : ℝ) ^ 2 - α) * hsq
  have hA : 0 < (1 - √(α : ℝ)) ^ 2 - lam := by linarith [sq_nonneg (1 - √(α : ℝ))]
  have hAB : (1 - √(α : ℝ)) ^ 2 - lam < (1 + √(α : ℝ)) ^ 2 - lam := by linarith
  have hD0 : 0 ≤ (lam - α - 1) ^ 2 - 4 * α := hD ▸ (mul_pos hA (hA.trans hAB)).le
  have hq := Real.sq_sqrt hD0
  have hq1 : √((lam - α - 1) ^ 2 - 4 * α) < 1 + α - lam :=
    (Real.sqrt_lt' (by linarith [α.coe_nonneg])).2 (by linarith [NNReal.coe_pos.2 hα])
  have hq2 : (1 - √(α : ℝ)) ^ 2 - lam < √((lam - α - 1) ^ 2 - 4 * α) :=
    Real.lt_sqrt_of_sq_lt (by rw [hD, sq]; exact mul_lt_mul_of_pos_left hAB hA)
  generalize √((lam - α - 1) ^ 2 - 4 * α) = q at hq hq1 hq2 ⊢
  have hroot : ((1 + α - lam - q) / (2 * √(α : ℝ))) ^ 2 +
      (lam - 1 - α) / √(α : ℝ) * ((1 + α - lam - q) / (2 * √(α : ℝ))) + 1 = 0 := by
    field_simp
    linear_combination hq + 4 * hsq
  have hp : ‖(((1 + α - lam - q) / (2 * √(α : ℝ)) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity)),
      div_lt_one (by positivity)]
    linarith
  rw [resolventTransform_marchenkoPastur hα (ofReal_ne_zero.2 hlam.ne)
    (by exact_mod_cast congrArg ((↑) : ℝ → ℂ) hroot) hp]
  rw [← ofReal_div, ← ofReal_one, ← ofReal_sub, ← ofReal_div]
  congr 1
  rw [div_div, mul_assoc, ← sq, hsq]
  field_simp
  ring

/-- **From the Stieltjes transform to the spectrum** (Krzakala–Zdeborová, Exercise 3.1): away
from the atom at `0`, `π⁻¹ Im S (x + i ε)` tends to the Marchenko–Pastur density. -/
theorem tendsto_inv_pi_mul_im_resolventTransform_marchenkoPastur (hα : 0 < α) {x : ℝ}
    (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ≥0 => π⁻¹ *
        (resolventTransform (A := ℂ) (marchenkoPastur α) ((x : ℂ) + ε * I)).im) (𝓝[≠] 0)
      (𝓝 (√(((1 + √α) ^ 2 - x) * (x - (1 - √α) ^ 2)) / (2 * π * α * x))) := by
  set d : ℝ → ℝ := fun y =>
    √(((1 + √α) ^ 2 - y) * (y - (1 - √α) ^ 2)) / (2 * π * α * y) with hd
  have hdm : Measurable fun y => ENNReal.ofReal (d y) := by
    simp only [hd]
    fun_prop
  have hMP : marchenkoPastur α = ENNReal.ofReal ((α - 1) / α) • Measure.dirac 0 +
      volume.withDensity fun y => ENNReal.ofReal (d y) := marchenkoPastur_eq_withDensity hα
  have hfin : IsFiniteMeasure (volume.withDensity fun y => ENNReal.ofReal (d y)) :=
    isFiniteMeasure_of_le (marchenkoPastur α) (hMP ▸ Measure.le_add_left le_rfl)
  have hdi : Integrable d := by
    refine ⟨(by fun_prop : Measurable d).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall (density_nonneg α)), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ]
    exact measure_lt_top _ _
  have hcont : ContinuousAt d x := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : (0 : ℝ) < α := hα
    exact mul_ne_zero (by positivity) hx
  have h := tendsto_im_resolventTransform_withDensity hdi (density_nonneg α) hcont
  -- the atom does not contribute, `x` being outside its support
  set δ : Measure ℝ := ENNReal.ofReal ((α - 1) / α) • Measure.dirac 0 with hδ
  have : IsFiniteMeasure δ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hxδ : x ∉ δ.support := by
    refine Measure.notMem_support_iff_exists.2 ⟨{(0 : ℝ)}ᶜ, isOpen_compl_singleton.mem_nhds hx, ?_⟩
    simp [hδ]
  have hatom := ((tendsto_im_resolventTransform_of_notMem_support hxδ).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))).const_mul π⁻¹
  have hsum := hatom.add h
  rw [mul_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz : ((x : ℂ) + ε * I).im ≠ 0 := by
    simpa using NNReal.coe_ne_zero.2 hε
  rw [hMP, resolventTransform_add_measure _ _ hz, add_im]
  ring

/-- The substitution `P = a (z S + 1)`, `w = (z - 1 - a²) / a` turns the equation
`S = -1 / (a² z S + z + a² - 1)` with an error into the semicircle equation `P = -1 / (w + P)`
with an error. -/
private theorem add_inv_add_eq_mul_error {a z S : ℂ} (ha : a ≠ 0)
    (hD : a ^ 2 * z * S + z + a ^ 2 - 1 ≠ 0)
    (hwP : (z - 1 - a ^ 2) / a + a * (z * S + 1) ≠ 0) :
    a * (z * S + 1) + ((z - 1 - a ^ 2) / a + a * (z * S + 1))⁻¹ =
      z * a * (S + (a ^ 2 * z * S + z + a ^ 2 - 1)⁻¹) *
        (1 + a / ((z - 1 - a ^ 2) / a + a * (z * S + 1))) := by
  set w : ℂ := (z - 1 - a ^ 2) / a with hw
  set P : ℂ := a * (z * S + 1) with hP
  set D : ℂ := a ^ 2 * z * S + z + a ^ 2 - 1 with hDdef
  have hDwP : D = a * (w + P + a) := by
    rw [hDdef, hw, hP]
    field_simp
    ring
  have h1 : P ^ 2 + w * P + 1 = z * D * (S + D⁻¹) := by
    rw [mul_add, mul_assoc z D, mul_assoc z D, mul_inv_cancel₀ hD]
    rw [hDdef, hw, hP]
    field_simp
    ring
  rw [show P + (w + P)⁻¹ = (P ^ 2 + w * P + 1) / (w + P) by field_simp; ring, h1]
  generalize S + D⁻¹ = e
  rw [hDwP]
  field_simp

/-- **Stability of the Marchenko–Pastur equation**: an approximate solution `S` of
`S = -1 / (α z S + z + α - 1)` with `Im (z S) ≥ 0` is close to the Stieltjes transform of the
law. The substitution `P = √α (z S + 1)` turns it into the semicircle equation. -/
theorem norm_sub_le_mul_norm_add_inv_marchenkoPastur {α : ℝ} (hα : 0 < α) {z p S : ℂ}
    (hz : 0 < z.im)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) (hpim : 0 < p.im)
    (hS : 0 ≤ (z * S).im) :
    ‖S - (p / (√α : ℝ) - 1) / z‖ ≤
      (1 + ‖p‖ / (-(p⁻¹).im)) * (1 + α / z.im) * ‖S + (α * z * S + z + α - 1)⁻¹‖ := by
  have ha : 0 < √α := Real.sqrt_pos.2 hα
  set a : ℂ := ((√α : ℝ) : ℂ) with haa
  have haC : a ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hsq : a ^ 2 = α := by rw [haa, ← ofReal_pow, Real.sq_sqrt hα.le]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set w : ℂ := (z - 1 - α) / a with hw
  set P : ℂ := a * (z * S + 1) with hP
  set D : ℂ := α * z * S + z + α - 1 with hD
  set e : ℂ := S + D⁻¹ with he
  have hPim : 0 ≤ P.im := by
    rw [hP, haa, im_ofReal_mul, add_im, one_im, add_zero]
    exact mul_nonneg ha.le hS
  have hwim : w.im = z.im / √α := by
    rw [hw, haa, div_ofReal_im, sub_im, sub_im, one_im, ofReal_im, sub_zero, sub_zero]
  have hwim0 : 0 < w.im := hwim ▸ div_pos hz ha
  have hD0 : D ≠ 0 := fun h => by
    have h1 : D.im = z.im + α * (z * S).im := by
      rw [hD, mul_assoc]
      simp only [sub_im, add_im, one_im, ofReal_im, sub_zero, add_zero, im_ofReal_mul]
      ring
    rw [h, zero_im] at h1
    linarith [mul_nonneg hα.le hS]
  have hwP : w.im ≤ ‖w + P‖ := by
    refine le_trans ?_ (abs_im_le_norm _)
    rw [add_im]
    exact (le_add_of_nonneg_right hPim).trans (le_abs_self _)
  have hwP0 : w + P ≠ 0 := norm_pos_iff.1 (hwim0.trans_le hwP)
  have hPeq : P + (w + P)⁻¹ = z * a * e * (1 + a / (w + P)) := by
    simp only [he, hD, hP, hw, ← hsq] at hD0 hwP0 ⊢
    exact add_inv_add_eq_mul_error haC hD0 hwP0
  have hstab := Complex.norm_sub_le_mul_norm_add_neg_inv_add (z := w) (p := p) (s := P) hp hwim0
    hpim hPim
  have hC : 0 ≤ 1 + ‖p‖ / (-(p⁻¹).im) := by
    have := Complex.neg_inv_im_pos hpim
    positivity
  have hnorm : ‖P + (w + P)⁻¹‖ ≤ ‖z‖ * √α * ‖e‖ * (1 + α / z.im) := by
    have hna : ‖a‖ = √α := by rw [haa, norm_real, Real.norm_of_nonneg ha.le]
    rw [hPeq, norm_mul, norm_mul, norm_mul, hna]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_one, norm_div, hna]
    refine add_le_add le_rfl ((div_le_div_of_nonneg_left ha.le hwim0 hwP).trans_eq ?_)
    rw [hwim, div_div_eq_mul_div, Real.mul_self_sqrt hα.le]
  have hdiff : S - (p / a - 1) / z = (P - p) / (a * z) := by
    rw [hP]
    field_simp
    ring
  rw [hdiff, norm_div, norm_mul, haa, norm_real, Real.norm_of_nonneg ha.le,
    div_le_iff₀ (mul_pos ha (norm_pos_iff.2 hz0))]
  refine hstab.trans ((mul_le_mul_of_nonneg_left hnorm hC).trans_eq ?_)
  ring

/-- **The Stieltjes transform of the Marchenko–Pastur law on the negative half-line**, as a real
integral. -/
theorem integral_inv_add_marchenkoPastur (hα : 0 < α) {u : ℝ} (hu : 0 < u) :
    ∫ x, (x + u)⁻¹ ∂marchenkoPastur α
      = (√((u + 1 + α) ^ 2 - 4 * α) - (u + 1 - α)) / (2 * α * u) := by
  have h := resolventTransform_marchenkoPastur_of_neg hα (lam := -u) (by linarith)
  have hres : (fun x : ℝ => resolvent ((-u : ℝ) : ℂ) x)
      = fun x => (((x + u)⁻¹ : ℝ) : ℂ) := by
    funext x
    simp [resolvent, Ring.inverse_eq_inv']
  rw [resolventTransform_def] at h
  simp only [hres] at h
  rw [integral_complex_ofReal, ofReal_inj] at h
  rw [h, ← neg_div_neg_eq (√((u + 1 + α) ^ 2 - 4 * α) - (u + 1 - α))]
  congr 1
  · rw [show (-u - α - 1) ^ 2 = (u + 1 + α) ^ 2 by ring]
    ring
  · ring

/-! ### The logarithmic potential -/

section LogAdd

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {Λ : ℝ}

/-- For a law on `[0, Λ]` and `u > 0`, the function `log (x + u)` is bounded, hence integrable. -/
theorem integrable_log_add_of_mem_Icc (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 Λ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun x => Real.log (x + u)) ν := by
  refine Integrable.of_mem_Icc (Real.log u) (Real.log (Λ + u)) (by fun_prop) ?_
  filter_upwards [hν] with x hx
  exact ⟨Real.log_le_log hu (by linarith [hx.1]),
    Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])⟩

/-- The derivative of the logarithmic potential `u ↦ ∫ log (x + u)` of a law on `[0, Λ]` is
`∫ (x + u)⁻¹`. -/
theorem hasDerivAt_integral_log_add_of_mem_Icc (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 Λ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => ∫ x, Real.log (x + u) ∂ν) (∫ x, (x + u)⁻¹ ∂ν) u := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := ν)
    (F := fun v x => Real.log (x + v)) (F' := fun v x => (x + v)⁻¹)
    (bound := fun _ => 2 / u) (s := Ioi (u / 2)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun v =>
      (Real.measurable_log.comp (measurable_add_const v)).aestronglyMeasurable)
    (integrable_log_add_of_mem_Icc hν hu) (by fun_prop) ?_ (integrable_const _) ?_).2
  all_goals filter_upwards [hν] with x hx v (hv : u / 2 < v)
  · have hxv : u / 2 < x + v := by linarith [hx.1]
    rw [norm_inv, Real.norm_of_nonneg (by linarith), ← inv_div u 2]
    exact inv_anti₀ (by linarith) hxv.le
  · have hxv : 0 < x + v := by linarith [hx.1]
    simpa using ((hasDerivAt_id v).const_add x).log hxv.ne'

/-- The logarithmic potential `∫ log (x + u)` of a law on `[0, Λ]` is `log u + o(1)` as
`u → ∞`. -/
theorem tendsto_integral_log_add_sub_log_of_mem_Icc (hν : ∀ᵐ x ∂ν, x ∈ Icc 0 Λ) :
    Tendsto (fun u => ∫ x, Real.log (x + u) ∂ν - Real.log u) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
    (h := fun u => Λ * u⁻¹) tendsto_const_nhds
    (by simpa using tendsto_inv_atTop_zero.const_mul Λ) ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hI := integrable_log_add_of_mem_Icc hν hu
    have hsub : ∫ x, Real.log (x + u) ∂ν - Real.log u =
        ∫ x, (Real.log (x + u) - Real.log u) ∂ν := by
      rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsub]
  · refine integral_nonneg_of_ae ?_
    filter_upwards [hν] with x hx
    simp only [Pi.zero_apply]
    exact sub_nonneg.2 (Real.log_le_log hu (by linarith [hx.1]))
  · refine (integral_mono_ae (hI.sub (integrable_const _))
      (integrable_const (Λ * u⁻¹)) ?_).trans_eq (by simp)
    filter_upwards [hν] with x hx
    have hxu : 0 < x + u := by linarith [hx.1]
    simp only [Pi.sub_apply]
    rw [← Real.log_div hxu.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hxu hu)).trans ?_
    rw [add_div, div_self hu.ne', add_sub_cancel_right, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hx.2 hu.le

end LogAdd

/-! In the next lemmas, `r u` is the positive root of `a u r² + (u + 1 - a) r = 1`, and
`a⁻¹ log (1 + a r) + u r - log r - 1` is the claimed value of the logarithmic potential. -/

section Root

variable {a : ℝ}

private theorem inv_root_eq (ha : 0 < a) {u r : ℝ} (hr : 0 < r)
    (h : a * u * r ^ 2 + (u + 1 - a) * r = 1) : r⁻¹ = u + (1 + a * r)⁻¹ := by
  have h2 : 0 < 1 + a * r := by positivity
  field_simp
  linear_combination -h

private theorem root_unique (ha : 0 < a) {u q r : ℝ} (hu : 0 < u) (hq : 0 < q) (hr : 0 < r)
    (hqe : a * u * q ^ 2 + (u + 1 - a) * q = 1) (hre : a * u * r ^ 2 + (u + 1 - a) * r = 1) :
    q = r := by
  have hfac : (q - r) * (a * u * (q + r) + (u + 1 - a)) = 0 := by linear_combination hqe - hre
  have hb : 0 < a * u * q + (u + 1 - a) := pos_of_mul_pos_right (a := q) (by nlinarith) hq.le
  have hpos : 0 < a * u * (q + r) + (u + 1 - a) := by
    linarith [mul_pos (mul_pos ha hu) hr, mul_add (a * u) q r]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hpos.ne')

/-- The derivative of the closed form is the root itself: the closed form is stationary in `r`. -/
private theorem hasDerivAt_log_potential_formula (ha : 0 < a) {r : ℝ → ℝ} {u : ℝ}
    (hr : 0 < r u) (h : a * u * r u ^ 2 + (u + 1 - a) * r u = 1) (hd : DifferentiableAt ℝ r u) :
    HasDerivAt (fun u => a⁻¹ * Real.log (1 + a * r u) + u * r u - Real.log (r u) - 1) (r u) u := by
  have h2 : 0 < 1 + a * r u := by positivity
  have hdr := hd.hasDerivAt
  refine ((((((hdr.const_mul a).const_add 1).log h2.ne').const_mul a⁻¹).add
    ((hasDerivAt_id' u).mul hdr)).sub (hdr.log hr.ne') |>.sub_const 1).congr_deriv ?_
  have h3 : a⁻¹ * (a * deriv r u / (1 + a * r u)) = deriv r u * (1 + a * r u)⁻¹ := by
    field_simp
  have h4 : deriv r u / r u = deriv r u * (u + (1 + a * r u)⁻¹) := by
    rw [div_eq_mul_inv, inv_root_eq ha hr h]
  rw [h3, h4]
  ring

/-- The closed form is `log u + o(1)` as `u → ∞`, since `r u` lies between `(u + 1)⁻¹` and
`u⁻¹`. -/
private theorem tendsto_log_potential_formula_sub_log (ha : 0 < a) {r : ℝ → ℝ}
    (hr : ∀ u, 0 < u → 0 < r u)
    (h : ∀ u, 0 < u → a * u * r u ^ 2 + (u + 1 - a) * r u = 1) :
    Tendsto (fun u => a⁻¹ * Real.log (1 + a * r u) + u * r u - Real.log (r u) - 1 - Real.log u)
      atTop (𝓝 0) := by
  have hbounds : ∀ u, 0 < u → 1 - (u + 1)⁻¹ ≤ u * r u ∧ u * r u ≤ 1 := fun u hu => by
    have h1 := hr u hu
    have h2 := inv_root_eq ha h1 (h u hu)
    have h3 : 0 < (1 + a * r u)⁻¹ := by positivity
    have h4 : (1 + a * r u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
    have h5 : r u * (u + (1 + a * r u)⁻¹) = 1 := by rw [← h2, mul_inv_cancel₀ h1.ne']
    have h6 : 1 - (u + 1)⁻¹ = u * (u + 1)⁻¹ := by field_simp; ring
    refine ⟨?_, by nlinarith⟩
    rw [h6]
    refine mul_le_mul_of_nonneg_left (inv_le_of_inv_le₀ h1 ?_) hu.le
    linarith
  have hur : Tendsto (fun u => u * r u) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => 1 - (u + 1)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)).const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
      ((eventually_gt_atTop 0).mono fun u hu => (hbounds u hu).1)
      ((eventually_gt_atTop 0).mono fun u hu => (hbounds u hu).2)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have h := hur.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    field_simp
  have h1 : Tendsto (fun u => a⁻¹ * Real.log (1 + a * r u)) atTop (𝓝 0) := by
    simpa using (((hr0.const_mul a).const_add 1).log (by simp)).const_mul a⁻¹
  have h2 := (h1.add (hur.sub_const 1)).sub (hur.log one_ne_zero)
  rw [sub_self, add_zero, Real.log_one, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Real.log_mul hu.ne' (hr u hu).ne']
  ring

end Root

/-- The real Stieltjes transform `r u = ∫ (x + u)⁻¹` of the Marchenko–Pastur law is positive, solves
`α u r² + (u + 1 - α) r = 1`, and is differentiable. -/
private theorem integral_inv_add_marchenkoPastur_properties (hα : 0 < α) {u : ℝ} (hu : 0 < u) :
    0 < ∫ x, (x + u)⁻¹ ∂marchenkoPastur α ∧
      α * u * (∫ x, (x + u)⁻¹ ∂marchenkoPastur α) ^ 2 +
        (u + 1 - α) * ∫ x, (x + u)⁻¹ ∂marchenkoPastur α = 1 ∧
      DifferentiableAt ℝ (fun u => ∫ x, (x + u)⁻¹ ∂marchenkoPastur α) u := by
  have h := integral_inv_add_marchenkoPastur hα hu
  have hα' : (0 : ℝ) < α := hα
  have hD : (u + 1 - α) ^ 2 < (u + 1 + α) ^ 2 - 4 * α := by nlinarith [mul_pos hα' hu]
  have hD0 : 0 < (u + 1 + α) ^ 2 - 4 * (α : ℝ) := (sq_nonneg _).trans_lt hD
  refine ⟨?_, ?_, ?_⟩
  · rw [h]
    exact div_pos (sub_pos.2 (Real.lt_sqrt_of_sq_lt hD)) (by positivity)
  · have hs := Real.sq_sqrt hD0.le
    rw [h]
    generalize √((u + 1 + α) ^ 2 - 4 * (α : ℝ)) = s at hs ⊢
    field_simp
    linear_combination hs
  · have he : (fun u => ∫ x, (x + u)⁻¹ ∂marchenkoPastur α) =ᶠ[𝓝 u]
        fun u => (√((u + 1 + α) ^ 2 - 4 * α) - (u + 1 - α)) / (2 * α * u) := by
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact integral_inv_add_marchenkoPastur hα hv
    have hd : DifferentiableAt ℝ (fun u : ℝ => (u + 1 + α) ^ 2 - 4 * (α : ℝ)) u := by fun_prop
    exact (((hd.sqrt hD0.ne').sub (by fun_prop)).div (by fun_prop)
      (by positivity)).congr_of_eventuallyEq he

/-- **The logarithmic potential of the Marchenko–Pastur law** (its Shannon transform): for
`c > 0` and `q` the positive root of `α c q² + (c + 1 - α) q = 1`,
`∫ log (x + c) = α⁻¹ log (1 + α q) + c q - log q - 1`. -/
theorem integral_log_add_marchenkoPastur (hα : 0 < α) {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (heq : α * c * q ^ 2 + (c + 1 - α) * q = 1) :
    ∫ x, Real.log (x + c) ∂marchenkoPastur α
      = (α : ℝ)⁻¹ * Real.log (1 + α * q) + c * q - Real.log q - 1 := by
  have hα' : (0 : ℝ) < α := hα
  have hsupp := ae_mem_Icc_zero_marchenkoPastur α
  have hr {u : ℝ} (hu : 0 < u) := integral_inv_add_marchenkoPastur_properties hα hu
  set r : ℝ → ℝ := fun u => ∫ x, (x + u)⁻¹ ∂marchenkoPastur α with hrdef
  set L : ℝ → ℝ := fun u => ∫ x, Real.log (x + u) ∂marchenkoPastur α
  set H : ℝ → ℝ := fun u => (α : ℝ)⁻¹ * Real.log (1 + α * r u) + u * r u - Real.log (r u) - 1
  -- the two sides have the same derivative and the same behaviour at infinity
  have hd : ∀ u, 0 < u → HasDerivAt (fun v => L v - H v) 0 u := fun u hu =>
    ((hasDerivAt_integral_log_add_of_mem_Icc hsupp hu).sub (hasDerivAt_log_potential_formula hα'
      (hr hu).1 (hr hu).2.1 (hr hu).2.2)).congr_deriv (sub_self _)
  have hconst : ∀ u ∈ Ioi (0 : ℝ), L u - H u = L c - H c := fun u hu =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => (hd v hv).deriv) hu hc
  have hzero : L c - H c = 0 := by
    have h := (tendsto_integral_log_add_sub_log_of_mem_Icc hsupp).sub
      (tendsto_log_potential_formula_sub_log hα' (fun u hu => (hr hu).1) fun u hu => (hr hu).2.1)
    rw [sub_zero] at h
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [← hconst u hu]
    ring
  rw [root_unique hα' hc hq (hr hc).1 heq (hr hc).2.1]
  exact sub_eq_zero.1 hzero

end ProbabilityTheory
